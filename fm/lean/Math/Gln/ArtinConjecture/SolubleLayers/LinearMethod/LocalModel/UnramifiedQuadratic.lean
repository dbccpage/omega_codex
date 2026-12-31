import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadraticGenerator
noncomputable section
namespace ArtinSoluble.L.Loc
open C.Rec
variable {p : ℕ} [Fact p.Prime]

theorem finrank_unramifiedQuadratic : Module.finrank ℚ_[p] (Q2 p) = 2 := let ⟨_, _, _, h, s⟩ := Quad.exists_gen p; h.finrank s
theorem unramifiedQuadratic_le_iff_hasQuad {K : PField p} : Q2 p ≤ K ↔ HasQuad K := Quad.le_iff
theorem e2_bijective : Function.Bijective (e2 (p := p)) := by
  have c : Fintype.card (C.Rec.Emb p (Q2 p)) = 2 := card_emb.trans finrank_unramifiedQuadratic
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨Bool.injective_iff.2
    (Classical.epsilon_spec (Fintype.exists_ne_of_one_lt_card (c ▸ one_lt_two) (unramifiedQuadraticInclusion (p := p)))), c.symm⟩
theorem e2_teich (s : Bool) {k : Q2 p} (h : k ^ p ^ 2 = k) : e2 s k = unramifiedQuadraticInclusion k ^ p ^ rot s := by
  obtain ⟨_, _, _, g, sp⟩ := Quad.exists_gen p
  cases s
  · simpa using g.teich sp (σ := unramifiedQuadraticInclusion) (e2_bijective.1.ne Bool.false_ne_true) h
  · simp [e2]
theorem embIn_inclusion {K : PField p} (h : Q2 p ≤ K) (σ : Emb p K) (k : Q2 p) :
    embIn ℂ_[p] σ (IntermediateField.inclusion h k) = e2 (side σ) k := by
  obtain ⟨s, e⟩ := e2_bijective.2 ((cEmb σ).comp (IntermediateField.inclusion h))
  have e (k) : e2 s k = algebraMap _ ℂ_[p] (σ (IntermediateField.inclusion h k)) := DFunLike.congr_fun e k
  suffices side σ = s by rw [this, e]; rfl
  cases s <;> simp only [side, decide_eq_false_iff_not, decide_eq_true_eq]
  · obtain ⟨_, _, _, g, sp⟩ := Quad.exists_gen p
    obtain ⟨t, ht, n, -⟩ := g.exists_teich sp
    refine fun fix => n (unramifiedQuadraticInclusion.injective ?_)
    have := e t
    rw [e2_teich _ ht, fix _ (by rw [← map_pow, ht]), rot, pow_one, ← map_pow] at this
    exact this
  · exact fun x hx => (algebraMap _ ℂ_[p]).injective
      (e ⟨x, (unramifiedQuadratic_le_iff_hasQuad.1 le_rfl).mem _ (by simpa using congrArg Subtype.val hx)⟩).symm
theorem Q2.exists_norm {k : Q2 p} (h : k ≠ 0) : ∃ n : ℤ, ‖k‖ = (p : ℝ) ^ n := by
  obtain ⟨_, _, _, g, sp⟩ := Quad.exists_gen p
  obtain ⟨u, e⟩ := g.exists_norm sp k
  exact ⟨_, e.trans (Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.1 (e ▸ norm_ne_zero_iff.2 h)))⟩
theorem Q2.exists_digit {k : Q2 p} (h : ‖k‖ ≤ 1) : ∃ t : Q2 p, t ^ p ^ 2 = t ∧ ‖k - t‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨_, _, _, g, sp⟩ := Quad.exists_gen p
  obtain ⟨t, ht, l⟩ := (g.digit sp h).exists
  obtain ⟨u, e⟩ := g.exists_norm sp (k - t)
  exact ⟨t, ht, by rw [e] at l ⊢; simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one u (-1)).2 (by simpa using l)⟩
theorem unramifiedQuadratic_eq_adjoin {x : PadicAlgCl p} {d : ℤ} (h : x ^ 2 = d) (hd : ¬ IsSquare (d : ZMod p)) :
    Q2 p = .adjoin ℚ_[p] {x} := 
  Quad.eq_adjoin (b := 0) (c := d) ⟨by simpa using h, fun z e => hd ⟨z, by simpa [sq] using e.symm⟩⟩
instance : IsRingOfIntegersOfClosed (W2 p) := by
  refine ⟨(Quad.isCompact_Z2.image (continuous_algebraMap (PadicAlgCl p) ℂ_[p])).isClosed, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact (norm_algebraMap' _ a).trans_le ha.2
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [norm_algebraMap', norm_algebraMap'] at h
    exact ⟨a / b, ⟨div_mem ha.1 hb.1, (norm_div a b).trans_le (div_le_one_of_le₀ h (norm_nonneg _))⟩, map_div₀ _ _ _⟩
instance : CompactSpace (Z2 p) := isCompact_iff_compactSpace.1 Quad.isCompact_Z2
theorem unramifiedQuadratic_integers_le {K : PField p} (h : Q2 p ≤ K) : W2 p ≤ CompletedUnramifiedIntegers p K := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨subset_closure (Subring.subset_closure (.inl ⟨cEmb K.val, ⟨a, h ha.1⟩, rfl⟩)), (norm_algebraMap' _ a).trans_le ha.2⟩
instance {V : Type} [NormedAddCommGroup V] [NormedSpace (PadicAlgCl p) V] [IsUltrametricDist V] : IsLinearTopology (Z2 p) V := 
  .mk_of_hasBasis (Z2 p) (p := fun _ : {r : ℝ // 0 < r} => True) (S := Submodule (Z2 p) V)
    (s := fun r => ⟨(IsUltrametricDist.ball_openAddSubgroup V r.2).toAddSubmonoid, fun a v h => mem_ball_zero_iff.2
      (((norm_smul a.1 v).trans_le (mul_le_of_le_one_left (norm_nonneg _) a.2.2)).trans_lt (mem_ball_zero_iff.1 h))⟩)
    (Metric.nhds_basis_ball.to_hasBasis (fun r h => ⟨⟨r, h⟩, trivial, subset_rfl⟩) fun r _ => ⟨r, r.2, subset_rfl⟩)

end ArtinSoluble.L.Loc
