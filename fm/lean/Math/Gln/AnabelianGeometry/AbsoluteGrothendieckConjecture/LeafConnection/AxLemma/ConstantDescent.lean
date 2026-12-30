import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AxLemma.CompletedFractionField

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} {B : LatticeWithFormBasis G m} {Y : Gal G B.H0}
  {r : Fin (m + 1) → ℝ} {ν : PS m G.CC → ℝ}

theorem ax_int (H : Subgroup Y.Γ) {t : G.CC} (ht : isAlgebraicOverSubfield G.FF t) :
    IsIntegral (FixedPoints.subfield (H ⊓ Y.res.ker : Subgroup Y.Γ) G.CC) t := by
  obtain ⟨q, hq0, hq, hqt⟩ := ht
  have : q ∈ Polynomial.lifts (algebraMap (FixedPoints.subfield (H ⊓ Y.res.ker : Subgroup Y.Γ) G.CC) G.CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨q.coeff n, fun s => (Y.ker_fix s).1 s.2.2 _ (hq n)⟩, rfl⟩
  obtain ⟨q', rfl⟩ := this
  refine IsAlgebraic.isIntegral ⟨q', fun h => hq0 (by rw [h, map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact hqt

namespace axE
variable {hr : Gen B.β r} (X : axE B Y hr ν)

theorem approx (K0 : Subfield X.E) (h0 : ∀ a, X.J (br B.β a) ∈ K0) (z : X.E) {η : ℝ} (hη : 0 < η) :
    ∃ T0 : Finset G.CC, (∀ t ∈ T0, isAlgebraicOverSubfield G.FF t) ∧
      ∃ z' ∈ Subfield.closure ((K0 : Set X.E) ∪ X.κ '' T0), ‖z - z'‖ < η := by
  classical
  let D : {T0 : Finset G.CC // ∀ t ∈ T0, isAlgebraicOverSubfield G.FF t} → Subfield X.E :=
    fun T0 => Subfield.closure ((K0 : Set X.E) ∪ X.κ '' T0.1)
  haveI : Nonempty {T0 : Finset G.CC // ∀ t ∈ T0, isAlgebraicOverSubfield G.FF t} := ⟨⟨∅, by simp⟩⟩
  have hdir : Directed (· ≤ ·) D := fun T T' =>
    ⟨⟨T.1 ∪ T'.1, fun t ht => (Finset.mem_union.1 ht).elim (T.2 t) (T'.2 t)⟩,
      Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (by simp))),
      Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (by simp)))⟩
  have hκ : ∀ c, X.κ c ∈ (iSup D).topologicalClosure := fun c => by
    have hc : Continuous X.κ := (AddMonoidHomClass.isometry_of_norm X.κ X.κ_norm).continuous
    have h1 : c ∈ closure {s : G.CC | isAlgebraicOverSubfield G.FF s} := G.dense ▸ Set.mem_univ c
    refine map_mem_closure hc h1 fun s hs => ?_
    exact le_iSup D ⟨{s}, by simpa using hs⟩ (Subfield.subset_closure (Or.inr ⟨s, by simp, rfl⟩))
  have hz := X.dense (iSup D).topologicalClosure (iSup D).isClosed_topologicalClosure (fun f hf => by
    induction hf using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, -, rfl⟩ | ⟨a, -, rfl⟩
      · exact (X.J_C c).symm ▸ hκ c
      · exact (iSup D).le_topologicalClosure (le_iSup D ⟨∅, by simp⟩ (Subfield.subset_closure (Or.inl (h0 a))))
    | zero => exact X.J_zero.symm ▸ zero_mem _
    | one => exact X.J_one.symm ▸ one_mem _
    | add x y hx hy ihx ihy => exact (X.J_add (mem_exponentialSumSubring_of_mem_groupRing B hr hx) (mem_exponentialSumSubring_of_mem_groupRing B hr hy)).symm ▸ add_mem ihx ihy
    | neg x hx ihx => exact (X.J_neg (mem_exponentialSumSubring_of_mem_groupRing B hr hx)).symm ▸ neg_mem ihx
    | mul x y hx hy ihx ihy => exact (X.J_mul (mem_exponentialSumSubring_of_mem_groupRing B hr hx) (mem_exponentialSumSubring_of_mem_groupRing B hr hy)).symm ▸ mul_mem ihx ihy) z
  obtain ⟨z', hz', hd⟩ := Metric.mem_closure_iff.1 hz η hη
  obtain ⟨T0, hT0⟩ := (Subfield.mem_iSup_of_directed hdir).1 hz'
  exact ⟨T0.1, T0.2, z', hT0, by rwa [← dist_eq_norm]⟩

theorem ax (H : Subgroup Y.Γ) (z : X.E) (δ : ℝ) {η : ℝ} (hη : 0 < η)
    (hz : ∀ σ ∈ H, Y.res σ = 1 → ‖X.ψ σ z - z‖ ≤ δ) :
    ∃ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∃ v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, v ≠ 0 ∧
      ‖z - X.J u / X.J v‖ ≤ max ((p : ℝ) ^ 2 * δ) η := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  let S0 := X.im (GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) fun _ hf => mem_exponentialSumSubring_of_mem_groupRing B hr hf
  let K0 : Subfield X.E := Subfield.closure S0
  have hη' : 0 < η / (p : ℝ) ^ 2 := by positivity
  obtain ⟨T0, hT0, z', hz', hd⟩ := X.approx K0
    (fun a => Subfield.subset_closure ⟨_, leafCharacter_mem_groupRing B (Set.mem_univ a), rfl⟩) z hη'
  obtain ⟨y, hy, hy'⟩ := ax_abs (S := (H ⊓ Y.res.ker : Subgroup Y.Γ)) Fact.out X.norm_p X.κ (fun s => X.ψ s) K0
    (fun c hc => Subfield.subset_closure ⟨_, ax_C_mem B (fun τ h1 h2 => hc ⟨τ, h1, h2⟩), X.J_C c⟩)
    (fun s x hx => by
      refine (Subfield.closure_le (t := (X.ψ s).eqLocusField (RingHom.id _))).2 ?_ hx
      rintro _ ⟨f, hf, rfl⟩
      exact (X.ψ_J s (mem_exponentialSumSubring_of_mem_groupRing B hr hf)).trans (congrArg X.J (ax_T_fix B Y s.2.1 s.2.2 hf)))
    (fun s c => X.ψ_κ s c) T0 (fun t ht => ax_int H (hT0 t ht)) z' hz' (max δ (η / (p : ℝ) ^ 2)) (fun s => by
      have e : X.ψ s z' - z' = (X.ψ s z - z) + ((z - z') + -X.ψ s (z - z')) := by rw [map_sub]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hz s s.2.1 s.2.2) ?_)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd.le ?_)
      rw [norm_neg, X.ψ_norm]
      exact hd.le)
  obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 hy η hη
  have hfin : ‖z - w‖ ≤ max ((p : ℝ) ^ 2 * δ) η := by
    have e : z - w = (z - z') + ((z' - y) + (y - w)) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hd.le.trans ((div_le_self hη.le hp1).trans (le_max_right _ _))
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy'.trans ?_) ?_)
      · rw [mul_max_of_nonneg _ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
      · rw [← dist_eq_norm]
        exact hw'.le.trans (le_max_right _ _)
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hw
  rw [Subring.closure_eq] at ha hb
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  rcases eq_or_ne v 0 with rfl | hv0
  · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
    rw [X.J_zero, div_zero] at hfin
    rwa [X.J_zero, zero_div]
  · exact ⟨u, hu, v, hv, hv0, hfin⟩

end axE

theorem ax_of (hN : IsNormProperties p) (hP : FractionFieldNormCompletion) : AxDescentStatement p := by
  intro g m G B Y H _ r ν hr hν x hx y hy hy0 δ η hη h
  obtain ⟨X⟩ := nonempty_completedFractionField B Y hN hP hr hν
  have hxR := mem_exponentialSumSubring_of_mem_groupRing B hr hx
  have hyR := mem_exponentialSumSubring_of_mem_groupRing B hr hy
  have hy1 : 0 < ν y := X.J_norm hyR ▸ norm_pos_iff.2 (X.J_ne hyR hy0)
  obtain ⟨u, hu, v, hv, hv0, h1⟩ := X.ax H (X.J x / X.J y) δ hη fun σ h1 h2 => by
    have := h σ h1 h2
    rw [ax_act, ax_act, X.move σ hxR hyR hy0] at this
    exact le_of_mul_le_mul_right this (by positivity)
  refine ⟨u, hu, v, hv, hv0, ?_⟩
  have hv1 : 0 ≤ ν v := X.J_norm (mem_exponentialSumSubring_of_mem_groupRing B hr hv) ▸ norm_nonneg _
  rw [X.frac hxR hyR (mem_exponentialSumSubring_of_mem_groupRing B hr hu) (mem_exponentialSumSubring_of_mem_groupRing B hr hv) hy0 hv0]
  gcongr

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
