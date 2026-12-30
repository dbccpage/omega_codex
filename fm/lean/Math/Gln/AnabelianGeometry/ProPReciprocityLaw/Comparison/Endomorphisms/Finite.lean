import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
open MvPowerSeries MumfordTateTateForms.LG Analytic

variable {g p : ℕ} [Fact p.Prime]

theorem exists_field_of_isAlgebraic {K₀ : IntermediateField ℚ ℂ} {n : ℕ} {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
    {r y Z} (G : IsGoodFibre Φ ι r y Z) (hy : ∀ i, IsAlgebraic ℚ_[p] (ι (Φ.y y i))) :
    ∃ K : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] K ∧ ∀ f ∈ Φ.Reg, ι (f y) ∈ K := by
  have := G.std.fin
  let b := Module.finBasis ℚ K₀
  let L := IntermediateField.adjoin ℚ_[p] (Set.range (Sum.elim (fun j => ι (b j)) fun i => ι (Φ.y y i)))
  have : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨j | i, rfl⟩
    · exact ((IsIntegral.of_finite ℚ (b j)).map (ι.toRatAlgHom.comp K₀.val)).tower_top
    · exact (hy i).isIntegral
  have const (c : IntegersAwayFrom₂ K₀ Φ.b) : ι c ∈ L := by
    have le : IntegersAwayFrom₂ K₀ Φ.b ≤ K₀.toSubring :=
      Subring.closure_le.2 (Set.insert_subset (K₀.inv_mem (natCast_mem K₀ _)) fun _ h => h.1)
    change ι.toRatAlgHom.comp K₀.val ⟨c, le c.2⟩ ∈ L
    rw [← b.sum_repr ⟨c, _⟩, map_sum]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem L _) (IntermediateField.subset_adjoin _ _ ⟨.inl j, rfl⟩)
  have coordinate (i) : ι (Φ.y y i) ∈ L := IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩
  have polynomial (P : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) : ι (MvPolynomial.aeval (Φ.y y) P) ∈ L :=
    MvPolynomial.eval₂_mem (s := L.toSubring.comap ι) (fun _ _ => const _) coordinate
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨A, _, _, monic, -, root⟩ := hΦ.etale
  have integral : IsIntegral L (ι (Φ.a y)) := by
    refine ⟨_, monic.map ((ι.comp (MvPolynomial.aeval (Φ.y y)).toRingHom).codRestrict L polynomial), ?_⟩
    rw [Polynomial.eval₂_map, ← ι.map_zero, ← root y G.integral.mem, Polynomial.hom_eval₂]
    rfl
  have := IntermediateField.adjoin.finiteDimensional (isIntegral_trans (R := ℚ_[p]) _ integral)
  refine ⟨L ⊔ .adjoin ℚ_[p] {ι (Φ.a y)}, inferInstance, fun f hf => ?_⟩
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain rfl | rfl | ⟨i, rfl⟩ := hf
    · exact le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self ℚ_[p] _)
    · exact le_sup_left (a := L) (map_inv₀ ι _ ▸ inv_mem (polynomial _))
    · exact le_sup_left (a := L) (coordinate i)
  | algebraMap c => exact le_sup_left (a := L) (const c)
  | add _ _ _ _ h h' => simpa using add_mem h h'
  | mul _ _ _ _ h h' => simpa using mul_mem h h'

variable {κ : Type} {U : κ → MvPowerSeries (Fin g) ℂ_[p]} {f h : MvPowerSeries (Fin g) ℂ_[p]} {ε : ℝ}

def IsOverFinite (f : MvPowerSeries (Fin g) ℂ_[p]) : Prop :=
  ∃ K : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] K ∧ ∀ d, coeff d f ∈ K

theorem IsOverFinite.add (hf : IsOverFinite f) (hh : IsOverFinite h) : IsOverFinite (f + h) := by
  obtain ⟨K, _, hK⟩ := hf
  obtain ⟨L, _, hL⟩ := hh
  exact ⟨K ⊔ L, inferInstance, fun d =>
    (K ⊔ L).add_mem (le_sup_left (a := K) (hK d)) (le_sup_right (a := K) (hL d))⟩

theorem IsOverFinite.mul (hf : IsOverFinite f) (hh : IsOverFinite h) : IsOverFinite (f * h) := by
  obtain ⟨K, _, hK⟩ := hf
  obtain ⟨L, _, hL⟩ := hh
  refine ⟨K ⊔ L, inferInstance, fun d => ?_⟩
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (le_sup_left (a := K) (hK _)) (le_sup_right (a := K) (hL _))

theorem IsOverFinite.inv (hf : IsOverFinite f) : IsOverFinite f⁻¹ := by
  obtain ⟨K, finite, hK⟩ := hf
  refine ⟨K, finite, fun d => ?_⟩
  induction d using WellFoundedLT.induction with | _ d ih => ?_
  rw [coeff_inv]
  split_ifs
  · exact inv_mem (hK 0)
  refine mul_mem (neg_mem (inv_mem (hK 0))) (sum_mem fun x _ => ?_)
  split_ifs with hx
  exacts [mul_mem (hK _) (ih _ hx), zero_mem _]

theorem exists_isOverFinite_near_aeval (hU : ∀ i, IsOverFinite (U i)) (hb : ∀ i, BoundedBy 1 (U i))
    (hε : 0 < ε) (P : MvPolynomial κ ℂ_[p]) :
    ∃ h, IsOverFinite h ∧ BoundedBy ε (MvPolynomial.aeval U P - h) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)) c ε hε
    have integral : IsIntegral ℚ_[p] (x : ℂ_[p]) :=
      (Algebra.IsIntegral.isIntegral x).map (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
    refine ⟨C (x : ℂ_[p]), ⟨_, IntermediateField.adjoin.finiteDimensional integral, fun d => ?_⟩, ?_⟩
    · rw [coeff_C]
      split_ifs
      exacts [IntermediateField.mem_adjoin_simple_self ℚ_[p] _, zero_mem _]
    · rw [MvPolynomial.aeval_C, ← c_eq_algebraMap, ← map_sub]
      exact boundedBy_C ((dist_eq_norm c x).symm.trans_le hx.le)
  | add P Q hP hQ =>
    obtain ⟨⟨h, hh, b⟩, h', hh', b'⟩ := And.intro hP hQ
    exact ⟨_, hh.add hh', by rw [map_add, add_sub_add_comm]; exact b.add b'⟩
  | mul_X P i hP =>
    obtain ⟨h, hh, b⟩ := hP
    exact ⟨_, hh.mul (hU i), by simpa [sub_mul] using b.mul (hb i)⟩

theorem exists_isOverFinite_near (hU : ∀ i, IsOverFinite (U i)) (hb : ∀ i, BoundedBy 1 (U i))
    (hε : 0 < ε) (hε' : ε < 1) (hf : IsRegularSeries U f) (bf : BoundedBy 1 f) :
    ∃ h, IsOverFinite h ∧ BoundedBy ε (f - h) := by
  obtain ⟨P, Q, bQ, one, eq⟩ := hf
  obtain ⟨h, hh, bh⟩ := exists_isOverFinite_near_aeval hU hb hε P
  obtain ⟨q, hq, bq⟩ := exists_isOverFinite_near_aeval hU hb hε Q
  have unit : ‖constantCoeff q‖ = 1 := by
    have : ‖1 + -constantCoeff q‖ < 1 := by simpa [one, sub_eq_add_neg] using (bq 0).trans_lt hε'
    simpa using (IsUltrametricDist.norm_eq_of_add_norm_lt_max (this.trans_le (by simp))).symm
  have cancel := MvPowerSeries.mul_inv_cancel q fun h => by simp [h] at unit
  refine ⟨_, hh.mul hq.inv, ?_⟩
  convert (bh.sub (one_mul ε ▸ bf.mul bq)).mul
    (boundedBy_inv (by simpa using bQ.sub (boundedBy_mono bq hε'.le)) unit) using 1
  · rw [mul_one]
  · linear_combination q⁻¹ * eq - f * cancel

theorem exists_field_near (hU : ∀ i, IsOverFinite (U i)) (hb : ∀ i, BoundedBy 1 (U i)) (hε : 0 < ε)
    (hε' : ε < 1) {ψ : Fin g → MvPowerSeries (Fin g) ℂ_[p]} (hψ : ∀ a, IsRegularSeries U (ψ a))
    (bψ : ∀ a, BoundedBy 1 (ψ a)) (h₀ : ∀ a, constantCoeff (ψ a) = 0) :
    ∃ K : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] K ∧
      ∀ a, ∃ h, constantCoeff h = 0 ∧ HasCoeffsIn (integers K) h ∧ BoundedBy ε (ψ a - h) := by
  choose h hh bh using fun a => exists_isOverFinite_near hU hb hε hε' (hψ a) (bψ a)
  choose K finite hK using hh
  refine ⟨⨆ a, K a, inferInstance, fun a => ?_⟩
  have near : BoundedBy ε (ψ a - (h a - C (constantCoeff (h a)))) := by
    rw [← sub_add]
    exact (bh a).add (boundedBy_C (by simpa [h₀] using bh a 0))
  refine ⟨_, by simp, fun d => ⟨le_iSup K a ?_, ?_⟩, near⟩
  · rw [map_sub, coeff_C]
    split_ifs
    exacts [sub_mem (hK a d) (hK a 0), sub_mem (hK a d) (zero_mem _)]
  · simpa only [sub_sub_cancel] using (bψ a).sub (boundedBy_mono near hε'.le) d

end MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
