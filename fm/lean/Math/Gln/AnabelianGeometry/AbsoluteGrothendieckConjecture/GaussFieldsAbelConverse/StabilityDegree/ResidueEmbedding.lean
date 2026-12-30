import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.ResidueField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.PolynomialOrthogonality

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

def subfieldIntegersInclusion {K K' : Subfield CC} (h : K ≤ K') : subfieldIntegers₂ K →+* subfieldIntegers₂ K' where
  toFun c := ⟨⟨(c : K), h (c : K).2⟩, c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def residueFieldInducedMap {K K' : Subfield CC} (h : K ≤ K') : subfieldResidueField₂ K →+* subfieldResidueField₂ K' :=
  Ideal.quotientMap (subfieldMaxIdeal K') (subfieldIntegersInclusion h) (fun _ ha => ha)

theorem norm_gaussVariable_le_one (S : gaussFieldSetting p CC) (i : Fin S.g) : ‖S.y i‖ ≤ 1 := by
  have h := S.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]; unfold mvPolynomialGaussNorm
  have : (MvPolynomial.X i : MvPolynomial (Fin S.g) S.C').support.sup
      (fun m => ‖((MvPolynomial.coeff m (MvPolynomial.X i) : S.C') : CC)‖₊) ≤ 1 := by
    apply Finset.sup_le; intro m _
    rw [CompatibilityTheory.MvPolynomial.coeff_X']; split_ifs <;> simp
  exact_mod_cast this

def integralVariable (S : gaussFieldSetting p CC) {E : Subfield CC} (hyE : ∀ i, S.y i ∈ E) (i : Fin S.g) :
    subfieldIntegers₂ E :=
  ⟨⟨S.y i, hyE i⟩, norm_gaussVariable_le_one S i⟩

def residueEvalHom (S : gaussFieldSetting p CC) {E : Subfield CC} (hCE : S.C' ≤ E) (hyE : ∀ i, S.y i ∈ E) :
    MvPolynomial (Fin S.g) (subfieldResidueField₂ S.C') →+* subfieldResidueField₂ E :=
  MvPolynomial.eval₂Hom (residueFieldInducedMap hCE) (fun i => Ideal.Quotient.mk _ (integralVariable S hyE i))

def integralEvalHom (S : gaussFieldSetting p CC) {E : Subfield CC} (hCE : S.C' ≤ E) (hyE : ∀ i, S.y i ∈ E) :
    MvPolynomial (Fin S.g) (subfieldIntegers₂ S.C') →+* subfieldIntegers₂ E :=
  MvPolynomial.eval₂Hom (subfieldIntegersInclusion hCE) (integralVariable S hyE)

abbrev integralPolyInclusion (S : gaussFieldSetting p CC) :
    MvPolynomial (Fin S.g) (subfieldIntegers₂ S.C') →+* MvPolynomial (Fin S.g) S.C' :=
  MvPolynomial.map (subfieldIntegers₂ S.C').subtype

abbrev integralPolyReduction (S : gaussFieldSetting p CC) :
    MvPolynomial (Fin S.g) (subfieldIntegers₂ S.C') →+* MvPolynomial (Fin S.g) (subfieldResidueField₂ S.C') :=
  MvPolynomial.map (Ideal.Quotient.mk _)

theorem coe_integralEvalHom (S : gaussFieldSetting p CC) {E : Subfield CC} (hCE : S.C' ≤ E)
    (hyE : ∀ i, S.y i ∈ E) (P : MvPolynomial (Fin S.g) (subfieldIntegers₂ S.C')) :
    (((integralEvalHom S hCE hyE P : subfieldIntegers₂ E) : E) : CC) = ev S (integralPolyInclusion S P) := by
  have h1 := MvPolynomial.eval₂_comp_left (E.subtype.comp (subfieldIntegers₂ E).subtype) (subfieldIntegersInclusion hCE)
    (integralVariable S hyE) P
  simp only [ev, integralPolyInclusion, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
  exact h1

theorem residueEvalHom_integralPolyReduction (S : gaussFieldSetting p CC) {E : Subfield CC} (hCE : S.C' ≤ E)
    (hyE : ∀ i, S.y i ∈ E) (P : MvPolynomial (Fin S.g) (subfieldIntegers₂ S.C')) :
    residueEvalHom S hCE hyE (integralPolyReduction S P) = Ideal.Quotient.mk _ (integralEvalHom S hCE hyE P) := by
  simp only [residueEvalHom, integralPolyReduction, integralEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
  rw [MvPolynomial.eval₂_comp_left]
  congr 1

theorem norm_coeff_le_norm_ev (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') (m : Fin S.g →₀ ℕ) :
    ‖((P.coeff m : S.C') : CC)‖ ≤ ‖ev S P‖ := by
  rw [norm_ev_eq_gaussNorm]; unfold mvPolynomialGaussNorm
  by_cases hm : m ∈ P.support
  · exact_mod_cast Finset.le_sup (f := fun m => ‖((P.coeff m : S.C') : CC)‖₊) hm
  · have : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    rw [this]; simp

theorem norm_ev_lt_one_iff (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') :
    ‖ev S P‖ < 1 ↔ ∀ m, ‖((P.coeff m : S.C') : CC)‖ < 1 := by
  refine ⟨fun h m => (norm_coeff_le_norm_ev S P m).trans_lt h, fun h => ?_⟩
  rw [norm_ev_eq_gaussNorm]; unfold mvPolynomialGaussNorm
  have : P.support.sup (fun m => ‖((P.coeff m : S.C') : CC)‖₊) < 1 :=
    (Finset.sup_lt_iff (by simp)).mpr fun m _ => by
      rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]; exact h m
  exact_mod_cast this

theorem exists_integralPolyInclusion_eq (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C')
    (hP : ‖ev S P‖ ≤ 1) : ∃ P', integralPolyInclusion S P' = P := by
  have : P ∈ Set.range (MvPolynomial.map (subfieldIntegers₂ S.C').subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, (norm_coeff_le_norm_ev S P m).trans hP⟩, rfl⟩
  exact this

theorem integralPolyReduction_eq_zero_iff (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) (subfieldIntegers₂ S.C')) :
    integralPolyReduction S P = 0 ↔ ‖ev S (integralPolyInclusion S P)‖ < 1 := by
  rw [norm_ev_lt_one_iff, CompatibilityTheory.MvPolynomial.ext_iff]
  simp only [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero, mk_subfieldMaxIdeal_eq_zero, Subring.coe_subtype]

theorem residueEvalHom_injective (S : gaussFieldSetting p CC) {E : Subfield CC} (hCE : S.C' ≤ E)
    (hyE : ∀ i, S.y i ∈ E) : Function.Injective (residueEvalHom S hCE hyE) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective Q
  show integralPolyReduction S P = 0
  rw [integralPolyReduction_eq_zero_iff, ← coe_integralEvalHom S hCE hyE]
  have h := (residueEvalHom_integralPolyReduction S hCE hyE P).symm.trans hQ
  exact (mk_subfieldMaxIdeal_eq_zero _).mp h

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
