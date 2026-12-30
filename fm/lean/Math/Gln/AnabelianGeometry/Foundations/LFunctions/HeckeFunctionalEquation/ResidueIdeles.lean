import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.Residues

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem uId_apply (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ)
    (w : B.HPlace ka K) : ((residueLiftIdele f u : Ide ka K) : B.HPlace ka K → Kˣ) w =
      if h : w ∈ f then Units.mk0 (resLift w ((u ⟨w, h⟩ : PlaceResidueField ka K w))) (resLift_ne_zero _ _)
      else 1 := rfl

theorem uId_val (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ)
    (w : B.HPlace ka K) : (((residueLiftIdele f u : Ide ka K) : B.HPlace ka K → Kˣ) w : K) =
      if h : w ∈ f then resLift w ((u ⟨w, h⟩ : PlaceResidueField ka K w)) else 1 := by
  rw [uId_apply]; split_ifs <;> rfl

theorem uId_unit (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ)
    (w : B.HPlace ka K) : w.1.valuation (((residueLiftIdele f u : Ide ka K) : B.HPlace ka K → Kˣ) w : K) = 1 := by
  rw [uId_val]
  split_ifs with h
  · exact valuation_resLift_unit₂ w _
  · exact map_one _

theorem hecke_eq_of_congruent_on_conductor {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (x y : Ide ka K)
    (hx : ∀ v : B.HPlace ka K, v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1)
    (hy : ∀ v : B.HPlace ka K, v.1.valuation ((y : B.HPlace ka K → Kˣ) v : K) = 1)
    (hxy : ∀ v ∈ HeckeConductorPlaces M ch, v.1.valuation (((x : B.HPlace ka K → Kˣ) v : K) -
      ((y : B.HPlace ka K → Kˣ) v : K)) < 1) : ch x = ch y := by
  have h := hecke_eq_one_of_principalUnit_on_conductor hch (x * y⁻¹) (fun v => ?_) (fun v hv => ?_)
  · rw [map_mul, map_inv, mul_inv_eq_one] at h; exact h
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, Units.val_mul,
      map_mul, Units.val_inv_eq_inv_val, map_inv₀, hx v, hy v, inv_one, mul_one]
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, Units.val_mul,
      Units.val_inv_eq_inv_val]
    have hy0 : ((y : B.HPlace ka K → Kˣ) v : K) ≠ 0 := Units.ne_zero _
    have : ((x : B.HPlace ka K → Kˣ) v : K) * ((y : B.HPlace ka K → Kˣ) v : K)⁻¹ - 1 =
        (((x : B.HPlace ka K → Kˣ) v : K) - ((y : B.HPlace ka K → Kˣ) v : K)) *
          ((y : B.HPlace ka K → Kˣ) v : K)⁻¹ := by field_simp
    rw [this, map_mul, map_inv₀, hy v, inv_one, mul_one]
    exact hxy v hv

def ideleResidues (f : Finset (B.HPlace ka K)) (x : Ide ka K) : ∀ w : f, (PlaceResidueField ka K w.1)ˣ :=
  fun w => residueUnit₂ w.1 (((x : B.HPlace ka K → Kˣ) w.1 : K))

theorem hecke_unitIdele_eq_residueLiftIdele {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (x : Ide ka K)
    (hx : ∀ v : B.HPlace ka K, v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1) :
    ch x = ch (residueLiftIdele (HeckeConductorPlaces M ch) (ideleResidues (HeckeConductorPlaces M ch) x)) := by
  refine hecke_eq_of_congruent_on_conductor hch x _ hx (uId_unit _ _) fun v hv => ?_
  rw [uId_val, dif_pos hv]
  exact close_resU v (hx v)

theorem hecke_residueLiftIdele_mul {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (z z' : ∀ w : HeckeConductorPlaces M ch, (PlaceResidueField ka K w.1)ˣ) :
    ch (residueLiftIdele (HeckeConductorPlaces M ch) (z * z')) = ch (residueLiftIdele (HeckeConductorPlaces M ch) z) * ch (residueLiftIdele (HeckeConductorPlaces M ch) z') := by
  rw [← map_mul]
  refine hecke_eq_of_congruent_on_conductor hch _ _ (uId_unit _ _) (fun v => ?_) fun v hv => ?_
  · simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, map_mul, uId_unit, mul_one]
  · simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, uId_val, dif_pos hv,
      Pi.mul_apply, Units.val_mul]
    have h1 := residue_resLift v ((z ⟨v, hv⟩ : PlaceResidueField ka K v) * (z' ⟨v, hv⟩ : PlaceResidueField ka K v))
    have h2 := residue_resLift v (z ⟨v, hv⟩ : PlaceResidueField ka K v)
    have h3 := residue_resLift v (z' ⟨v, hv⟩ : PlaceResidueField ka K v)
    have hm : resLift v (z ⟨v, hv⟩ : PlaceResidueField ka K v) * resLift v (z' ⟨v, hv⟩ : PlaceResidueField ka K v) ∈ v.1 :=
      v.1.mul_mem _ _ (resLift_mem v _) (resLift_mem v _)
    have h4 : IsLocalRing.residue v.1 ⟨_, hm⟩ =
        (z ⟨v, hv⟩ : PlaceResidueField ka K v) * (z' ⟨v, hv⟩ : PlaceResidueField ka K v) := by
      rw [show (⟨_, hm⟩ : v.1) = ⟨_, resLift_mem v _⟩ * ⟨_, resLift_mem v _⟩ from rfl,
        map_mul, h2, h3]
    exact (residue_eq_iff_valuation_sub_lt_one₅ v ⟨_, resLift_mem v _⟩ ⟨_, hm⟩).1 (h1.trans h4.symm)

end FunctionFieldLFunctionRoots
end G
end PadicSections
