import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.Gluing
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding Matrix

section h90
variable {k : Fld} [NumberField k] [IsCMField k]

def sg (k : Fld) [NumberField k] [IsCMField k] : k →+* k := ((IsCMField.complexConj k).toRingEquiv : k →+* k)

theorem complexConjHom_apply (x : k) : sg k x = IsCMField.complexConj k x := rfl

theorem complexConjHom_involutive_apply (x : k) : sg k (sg k x) = x := IsCMField.complexConj_apply_apply k x

theorem exists_theta : ∃ θ : k, sg k θ ≠ θ := by
  by_contra h
  push Not at h
  apply IsCMField.complexConj_ne_one k
  ext x
  simpa [complexConjHom_apply] using h x

theorem sg_ratCast (q : ℚ) : sg k (q : k) = q := map_ratCast _ q

theorem hilbert90_units (u : kˣ) (hu : (u : k) * sg k u = 1) : ∃ w : kˣ, (u : k) = (w⁻¹ : kˣ) * sg k w := by
  obtain ⟨θ, hθ⟩ := exists_theta (k := k)
  have key : ∀ l : k, l + sg k l * u ≠ 0 → ∃ w : kˣ, (u : k) = (w⁻¹ : kˣ) * sg k w := by
    intro l hl
    set b := l + sg k l * u with hb
    have hsb : (u : k) * sg k b = b := by
      rw [hb, map_add, map_mul, complexConjHom_involutive_apply]
      linear_combination (l) * hu
    have hsb0 : sg k b ≠ 0 := fun h => hl (by rw [← hsb, h, mul_zero])
    refine ⟨(Units.mk0 b hl)⁻¹, ?_⟩
    simp only [inv_inv, Units.val_mk0, Units.val_inv_eq_inv_val, map_inv₀]
    field_simp
    linear_combination hsb
  by_cases h1 : (1 : k) + sg k 1 * u = 0
  · refine key θ ?_
    have hu1 : (u : k) = -1 := by rw [map_one] at h1; linear_combination h1
    rw [hu1]
    intro h; apply hθ; linear_combination -h
  · exact key 1 h1

variable {N : ℕ}
def sgG (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) : GL (Fin N) k →* GL (Fin N) k :=
  GeneralLinearGroup.map (sg k)

theorem val_conjGL (γ : GL (Fin N) k) : (sgG k N γ).val = γ.val.map (sg k) := rfl

theorem h90 (t : GL (Fin N) k) (ht : t * sgG k N t = 1) : ∃ γ : GL (Fin N) k, t = γ⁻¹ * sgG k N γ := by
  obtain ⟨θ, hθ⟩ := exists_theta (k := k)
  set T : Matrix (Fin N) (Fin N) k := t.val with hT
  have hTT : T * T.map (sg k) = 1 := by
    have := congrArg Units.val ht
    simpa [val_conjGL] using this
  set P := (-T).charpoly with hP
  have hP0 : P ≠ 0 := (charpoly_monic _).ne_zero
  have hden : ∀ q : ℚ, sg k θ + q ≠ 0 := by
    intro q h
    apply hθ
    have h1 : sg k θ = -q := by linear_combination h
    have h3 : θ = -(q : k) := by rw [← complexConjHom_involutive_apply θ, h1, map_neg, sg_ratCast]
    rw [h1, h3]
  let f : ℚ → k := fun q => (θ + q) / (sg k θ + q)
  have hinj : Function.Injective f := by
    intro q q' hqq
    simp only [f] at hqq
    rw [div_eq_div_iff (hden q) (hden q')] at hqq
    have h3 : (θ - sg k θ) * ((q' : k) - q) = 0 := by linear_combination hqq
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (by linear_combination -h) hθ
    · exact (Rat.cast_injective (by linear_combination h : (q' : k) = q)).symm
  obtain ⟨x, ⟨q, rfl⟩, hx⟩ := ((Set.infinite_range_of_injective hinj).sdiff
    (Polynomial.finite_setOfPred_isRoot hP0)).nonempty
  set l : k := θ + q with hl
  set m : k := sg k θ + q with hm
  have hsl : sg k l = m := by rw [hl, map_add, sg_ratCast]
  have hsm : sg k m = l := by rw [hm, map_add, sg_ratCast, complexConjHom_involutive_apply]
  have hm0 : m ≠ 0 := hden q
  set b : Matrix (Fin N) (Fin N) k := scalar (Fin N) l + scalar (Fin N) m * T with hb
  have hfx : f q = l / m := rfl
  have hdet : b.det ≠ 0 := by
    have e1 : b = scalar (Fin N) m * (scalar (Fin N) (l / m) - -T) := by
      rw [hb, sub_neg_eq_add, mul_add, ← map_mul, mul_div_cancel₀ _ hm0]
    have hP' : (scalar (Fin N) (l / m) - -T).det = P.eval (l / m) := by rw [hP, eval_charpoly]
    rw [e1, det_mul, hP', scalar_apply, det_diagonal, Finset.prod_const]
    exact mul_ne_zero (pow_ne_zero _ hm0) (by rw [← hfx]; exact hx)
  have hsb : T * b.map (sg k) = b := by
    have e2 : b.map (sg k) = scalar (Fin N) m + scalar (Fin N) l * T.map (sg k) := by
      rw [hb, Matrix.map_add _ (map_add (sg k)), Matrix.map_mul]
      simp only [scalar_apply, diagonal_map (map_zero _), hsl, hsm]
    rw [e2, mul_add, ← mul_assoc, ← (scalar_commute m (fun r => Commute.all _ _) T).eq,
      ← (scalar_commute l (fun r => Commute.all _ _) T).eq, mul_assoc, hTT, mul_one, hb, add_comm]
  have hbu : IsUnit b := (isUnit_iff_isUnit_det b).2 (isUnit_iff_ne_zero.2 hdet)
  refine ⟨hbu.unit⁻¹, ?_⟩
  rw [inv_inv, map_inv, eq_mul_inv_iff_mul_eq]
  ext1
  simp only [Units.val_mul, val_conjGL, IsUnit.unit_spec]
  exact hsb
end h90
end ArtinGaloisProofs.MeanTestUnfolding
