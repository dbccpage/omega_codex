import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.LinearFormsSpecialization.ValuationRingElements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
noncomputable section
open MvPolynomial AbsoluteGrothendieck.L0

theorem exists_coord_div_mem_valuationSubring {K : Type} [Field K] (V : ValuationSubring K) {n : ℕ} (w : Fin n → K) (hw : w ≠ 0) :
    ∃ j0, w j0 ≠ 0 ∧ ∀ j, w j / w j0 ∈ V := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    apply hw
    funext j
    exact absurd ⟨j, Finset.mem_univ j⟩ h
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => V.valuation (w j)) hne
  have h0 : w j0 ≠ 0 := by
    intro h
    apply hw
    funext j
    have := hj0 j (Finset.mem_univ j)
    rw [h, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le')
  refine ⟨j0, h0, fun j => ?_⟩
  rw [← V.valuation_le_one_iff, map_div₀]
  have hpos : V.valuation (w j0) ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  rw [div_le_iff₀ (zero_lt_iff.mpr hpos), one_mul]
  exact hj0 j (Finset.mem_univ j)

theorem aeval_mul_of_isHomogeneous₃ {k K σ : Type} [Field k] [Field K] [Algebra k K] {kk : ℕ} (f : MvPolynomial σ k)
    (hf : f.IsHomogeneous kk) (a : K) (w : σ → K) : aeval (fun j => a * w j) f = a ^ kk * aeval w f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := hf (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hd'
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

theorem map_chowForm_eval (p : ℕ) [Fact p.Prime] {Ω σ : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ}
    (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (s : Fin n → MvPolynomial σ ℂ_[p])
    (φ : MvPolynomial σ ℂ_[p] →ₐ[ℂ_[p]] Ω) :
    MvPolynomial.map φ.toRingHom (aeval (Sum.elim (fun j => C (s j)) X) Ch) = polynomialInSecondVariables p Ch (fun j => φ (s j)) := by
  unfold polynomialInSecondVariables
  have : (mapAlgHom φ).comp (aeval (R := ℂ_[p]) (Sum.elim (fun j => C (s j)) (X : Fin n → MvPolynomial (Fin n) _))) =
      aeval (R := ℂ_[p]) (Sum.elim (fun j => C (φ (s j))) X) := by
    apply MvPolynomial.algHom_ext
    rintro (j | j) <;> simp [mapAlgHom_apply]
  have h2 := congrArg (fun g => g Ch) this
  simp only [AlgHom.comp_apply, mapAlgHom_apply] at h2
  exact h2

theorem linProd_eq_linProd_mul_prod {Ω : Type} [Field Ω] {n δ : ℕ} (c : Ω) (y : Fin δ → Fin n → Ω) (a : Fin δ → Ω)
    (u : Fin δ → Fin n → Ω) (h : ∀ i j, y i j = a i * u i j) : linProd c y = linProd (c * ∏ i, a i) u := by
  simp only [linProd, h, map_mul, mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, map_prod]

theorem exists_unit_coeff_prod_linearForms {K : Type} [Field K] (V : ValuationSubring K) {n δ : ℕ} (u : Fin δ → Fin n → K)
    (hu : ∀ i j, u i j ∈ V) (j0 : Fin δ → Fin n) (h1 : ∀ i, u i (j0 i) = 1) :
    ∃ e, V.valuation (coeff e (∏ i, ∑ j, C (u i j) * X j)) = 1 := by
  classical
  let uV : Fin δ → Fin n → V := fun i j => ⟨u i j, hu i j⟩
  have hone : ∀ i, uV i (j0 i) = 1 := fun i => Subtype.ext (h1 i)
  let PV : MvPolynomial (Fin n) V := ∏ i, ∑ j, C (uV i j) * X j
  have hmap : MvPolynomial.map (SubringClass.subtype V) PV = ∏ i, ∑ j, C (u i j) * X j := by
    simp [PV, uV, map_prod, map_sum]
  have hres : MvPolynomial.map (IsLocalRing.residue V) PV ≠ 0 := by
    simp only [PV, map_prod, map_sum, map_mul, map_C, map_X]
    rw [Finset.prod_ne_zero_iff]
    intro i _ h
    have := congrArg (MvPolynomial.eval (Pi.single (j0 i) (1 : IsLocalRing.ResidueField V))) h
    simp [Pi.single_apply, hone] at this
  obtain ⟨e, he⟩ : ∃ e, coeff e (MvPolynomial.map (IsLocalRing.residue V) PV) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hres (CompatibilityTheory.MvPolynomial.ext _ _ (by simpa using hc))
  rw [CompatibilityTheory.MvPolynomial.coeff_map] at he
  refine ⟨e, ?_⟩
  rw [← hmap, CompatibilityTheory.MvPolynomial.coeff_map]
  have hu' : IsUnit (coeff e PV) := by
    by_contra hn
    exact he ((IsLocalRing.residue_eq_zero_iff _).mpr hn)
  exact (V.valuation_eq_one_iff _).mp hu'

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
