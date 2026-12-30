import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.LocalProduct
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.LocalSums
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.ResidueIdeles
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem weilDifferential_update_eq_zero_of_lt_one {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (v : B.HPlace ka K) (z : K) (hz : v.1.valuation z < 1) :
    om (Function.update 0 v ((pi v : K) ^ (-(K0 v) - 1) * z)) = 0 := by
  obtain ⟨-, -, -, -, -, hkill, -, -⟩ := hW
  apply (hkill K0).2 le_rfl
  intro w t ht
  by_cases hw : w = v
  · subst hw
    simp only [Function.update_self]
    rw [map_mul, map_zpow₀, PadicSections.K.RiemannRochSubspace₂.unif_val_eq w (hpi w) ht]
    have hz' : w.1.valuation z ≤ w.1.valuation t := ht.2 z hz
    have hne := B.Voc_unif_ne_zero w ht
    calc w.1.valuation t ^ (-(K0 w) - 1) * w.1.valuation z
        ≤ w.1.valuation t ^ (-(K0 w) - 1) * w.1.valuation t := mul_le_mul' le_rfl hz'
      _ = w.1.valuation t ^ (-(K0 w)) := by
        rw [← zpow_add_one₀ hne]; congr 1; ring
  · simp [Function.update_of_ne hw]

def residueAdditiveForm {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (v : B.HPlace ka K) : PlaceResidueField ka K v →+ ka where
  toFun r := weilDifferentialLocalForm om pi K0 v (resLift v r)
  map_zero' := by
    have h := valuation_resLift_residue_sub_lt_one v 0
    rw [map_zero, ZeroMemClass.coe_zero, sub_zero] at h
    exact weilDifferential_update_eq_zero_of_lt_one hW hpi v _ h
  map_add' a b := by
    have h := valuation_resLift_add_sub_lt_one v a b
    have e : resLift v (a + b) = (resLift v (a + b) - resLift v a - resLift v b) + resLift v a +
        resLift v b := by ring
    show weilDifferentialLocalForm om pi K0 v (resLift v (a + b)) = _
    rw [e, locF_add₂, locF_add₂]
    unfold weilDifferentialLocalForm
    rw [weilDifferential_update_eq_zero_of_lt_one hW hpi v _ h, zero_add]

theorem isHecke_localUnitIdeleOfResidue_mul {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (v : B.HPlace ka K) (r s : (PlaceResidueField ka K v)ˣ) :
    ch (localUnitIdeleOfResidue v (r * s)) = ch (localUnitIdeleOfResidue v r) * ch (localUnitIdeleOfResidue v s) := by
  rw [← map_mul]
  refine hecke_eq_of_congruent_on_conductor hch _ _ (valuation_localUnitIdeleOfResidue v _) (fun w => ?_) fun w _ => ?_
  · simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, map_mul, valuation_localUnitIdeleOfResidue, mul_one]
  · simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, localUnitIdeleOfResidue_apply]
    by_cases hw : w = v
    · subst hw
      simp only [if_true, Units.val_mk0]
      exact valuation_resLift_mul_sub_lt_one w _ _
    · simp only [if_neg hw, Units.val_one, mul_one, sub_self, map_zero]
      exact zero_lt_one

theorem isHecke_localUnitIdeleOfResidue_one {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (v : B.HPlace ka K) :
    ch (localUnitIdeleOfResidue v 1) = 1 := by
  rw [← map_one ch]
  refine hecke_eq_of_congruent_on_conductor hch _ _ (valuation_localUnitIdeleOfResidue v _) (fun w => by simp) fun w _ => ?_
  simp only [localUnitIdeleOfResidue_apply, OneMemClass.coe_one, Pi.one_apply, Units.val_one]
  by_cases hw : w = v
  · subst hw
    simp only [if_true, Units.val_mk0]
    have h := valuation_resLift_residue_sub_lt_one w 1
    simpa using h
  · simp only [if_neg hw, Units.val_one, sub_self, map_zero]
    exact zero_lt_one

def heckeLocalUnitChar {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (v : B.HPlace ka K) : (PlaceResidueField ka K v)ˣ →* Rˣ where
  toFun r := ch (localUnitIdeleOfResidue v r)
  map_one' := isHecke_localUnitIdeleOfResidue_one hch v
  map_mul' r s := isHecke_localUnitIdeleOfResidue_mul hch v r s

theorem sum_units_eq_sum_of_map_zero {F S : Type} [Field F] [Fintype F] [AddCommMonoid S] (f : F → S)
    (h0 : f 0 = 0) : ∑ u : Fˣ, f u = ∑ x : F, f x := by
  have h1 : ∑ u : Fˣ, f u = ∑ x : {x : F // x ≠ 0}, f x :=
    Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
  rw [h1, ← Finset.sum_subtype (Finset.univ.filter (· ≠ 0)) (by simp) f]
  exact Finset.sum_filter_of_ne fun x _ hx => by rintro rfl; exact hx h0

theorem localResidueGaussSum_eq_gaussSum {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (ψ : AddChar ka (PadicAlgCl l)) {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* (PadicAlgCl l)ˣ} (hch : IsHecke M ch) (v : B.HPlace ka K)
    [Fintype (PlaceResidueField ka K v)] :
    localResidueGaussSum ψ om pi K0 ch v =
      gaussSum (MulChar.ofUnitHom (heckeLocalUnitChar hch v)) (ψ.compAddMonoidHom (residueAdditiveForm hW hpi v)) := by
  unfold localResidueGaussSum gaussSum
  rw [finsum_eq_sum_of_fintype]
  rw [← sum_units_eq_sum_of_map_zero (F := PlaceResidueField ka K v) (fun a => (MulChar.ofUnitHom (heckeLocalUnitChar hch v)) a *
    (ψ.compAddMonoidHom (residueAdditiveForm hW hpi v)) a) (by rw [MulChar.map_zero, zero_mul])]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [heckeLocalUnitChar, residueAdditiveForm]
  rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
