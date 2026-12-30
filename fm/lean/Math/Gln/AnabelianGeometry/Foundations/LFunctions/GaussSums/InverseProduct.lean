import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.LocalInverse
import Gln.AnabelianGeometry.Foundations.Curves.Sieve.Basic
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem char_neg_one_mul_localGaussSum_mul_inv_eq_card {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {ψ : AddChar ka (PadicAlgCl l)} (hψ : ψ ≠ 1) {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* (PadicAlgCl l)ˣ} (hch : IsHecke M ch) (v : B.HPlace ka K)
    (hv : v ∈ HeckeConductorPlaces M ch) [Fintype (PlaceResidueField ka K v)] :
    (ch (localUnitIdeleOfResidue v (-1)) : PadicAlgCl l) *
        (localResidueGaussSum ψ om pi K0 ch v * localResidueGaussSum ψ om pi K0 ch⁻¹ v) = Fintype.card (PlaceResidueField ka K v) := by
  rw [localResidueGaussSum_eq_gaussSum hW hpi ψ hch v, localResidueGaussSum_eq_gaussSum hW hpi ψ (isHecke_inv_char hch) v,
    ofUnitHom_heckeLocalUnitChar_inv hch v]
  have h := apply_neg_one_mul_gaussSum_mul_gaussSum_inv (ofUnitHom_heckeLocalUnitChar_ne_one hch v hv)
    (AddChar.IsPrimitive.of_ne_one (compAddMonoidHom_residueAdditiveForm_ne_one hW hpi hψ v))
  rw [← h]
  congr 1
  rw [show (-1 : PlaceResidueField ka K v) = ((-1 : (PlaceResidueField ka K v)ˣ) : PlaceResidueField ka K v) by simp,
    MulChar.ofUnitHom_coe]
  rfl

def negOneIdele₂ : Ide ka K :=
  ⟨fun _ => -1, Set.finite_empty.subset fun v hv => hv (by simp)⟩

theorem prod_conductor_char_neg_one_eq_one {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) :
    ∏ v ∈ HeckeConductorPlaces M ch, ch (localUnitIdeleOfResidue v (-1)) = 1 := by
  rw [← map_prod]
  have hP : ∀ w, ((∏ v ∈ HeckeConductorPlaces M ch, localUnitIdeleOfResidue v (-1) : Ide ka K) : B.HPlace ka K → Kˣ) w =
      ∏ v ∈ HeckeConductorPlaces M ch, ((localUnitIdeleOfResidue v (-1) : Ide ka K) : B.HPlace ka K → Kˣ) w := by
    intro w
    have e := map_prod (Ide ka K).subtype (fun v => localUnitIdeleOfResidue v (-1)) (HeckeConductorPlaces M ch)
    simp only [Subgroup.coe_subtype] at e
    rw [e, Finset.prod_apply]
  have hc : ch (negOneIdele₂ (ka := ka) (K := K)) = 1 := hch.2.1 _ ⟨-1, fun v => rfl⟩
  rw [← hc]
  refine hecke_eq_of_congruent_on_conductor hch _ _ (fun w => ?_) (fun w => ?_) fun w hw => ?_
  · rw [hP, Units.coe_prod, map_prod]
    exact Finset.prod_eq_one fun v _ => valuation_localUnitIdeleOfResidue v _ w
  · simp [negOneIdele₂]
  · rw [hP, Finset.prod_eq_single_of_mem w hw (fun v _ hvw => by
      rw [localUnitIdeleOfResidue_apply, if_neg (fun h => hvw h.symm)]), localUnitIdeleOfResidue_apply, if_pos rfl,
      Units.val_mk0]
    have h := valuation_resLift_residue_sub_lt_one w (-1)
    simpa [negOneIdele₂] using h

theorem gaussSumInverseCharacterProduct_holds : GaussSumInverseCharacterProduct := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv M ch hH
  refine ⟨nCond_inv M ch, ?_⟩
  have hfK := finite_resP_of_isFunField hEnv.1
  let _ : ∀ v : B.HPlace ka K, Fintype (PlaceResidueField ka K v) := fun v => haveI := hfK v; Fintype.ofFinite _
  rw [heckeGaussSum_eq_prod_localResidueGaussSum ψ om pi K0 hfK ch, heckeGaussSum_eq_prod_localResidueGaussSum ψ om pi K0 hfK ch⁻¹]
  set f := HeckeConductorPlaces M ch with hf
  have hcc : (ch (piE pi (-K0 - fD f)) : PadicAlgCl l) *
      ((ch⁻¹ (piE pi (-K0 - fD f)) : (PadicAlgCl l)ˣ) : PadicAlgCl l) = 1 := by
    rw [MonoidHom.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hsign : ∏ v ∈ f, (ch (localUnitIdeleOfResidue v (-1)) : PadicAlgCl l) = 1 := by
    rw [← Units.coe_prod, prod_conductor_char_neg_one_eq_one hH, Units.val_one]
  have hloc : ∏ v ∈ f, (localResidueGaussSum ψ om pi K0 ch v * localResidueGaussSum ψ om pi K0 ch⁻¹ v) =
      ∏ v ∈ f, (Fintype.card (PlaceResidueField ka K v) : PadicAlgCl l) := by
    rw [← one_mul (∏ v ∈ f, (localResidueGaussSum ψ om pi K0 ch v * localResidueGaussSum ψ om pi K0 ch⁻¹ v)), ← hsign,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v hv => char_neg_one_mul_localGaussSum_mul_inv_eq_card hEnv.2.1 hEnv.2.2.2 hEnv.2.2.1 hH v hv
  have hcard : ∏ v ∈ f, (Fintype.card (PlaceResidueField ka K v) : PadicAlgCl l) =
      (Nat.card ka : PadicAlgCl l) ^ (fD f).deg := by
    rw [deg_finsetDivisor, ← Nat.cast_sum, zpow_natCast, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Fintype.card_eq_nat_card, ((base_holds ka K hEnv.1).2.2.2.2.2.2.1 v).2, Nat.cast_pow]
  calc ((ch (piE pi (-K0 - fD f)) : PadicAlgCl l) * ∏ v ∈ f, localResidueGaussSum ψ om pi K0 ch v) *
        (((ch⁻¹ (piE pi (-K0 - fD f)) : (PadicAlgCl l)ˣ) : PadicAlgCl l) *
          ∏ v ∈ f, localResidueGaussSum ψ om pi K0 ch⁻¹ v)
      = ((ch (piE pi (-K0 - fD f)) : PadicAlgCl l) *
          ((ch⁻¹ (piE pi (-K0 - fD f)) : (PadicAlgCl l)ˣ) : PadicAlgCl l)) *
          ∏ v ∈ f, (localResidueGaussSum ψ om pi K0 ch v * localResidueGaussSum ψ om pi K0 ch⁻¹ v) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = _ := by rw [hcc, one_mul, hloc, hcard]

end FunctionFieldLFunctionRoots
end G
end PadicSections
