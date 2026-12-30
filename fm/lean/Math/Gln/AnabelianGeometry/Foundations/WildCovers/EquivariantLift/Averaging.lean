import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.Stages

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

theorem addMonoidHom_padicInt_smul_eq_toZMod_smul {p : ℕ} [Fact p.Prime] {A B : Type*} [AddCommGroup A] [Module ℤ_[p] A]
    (φ : A →+ (B → ZMod p)) (a : ℤ_[p]) (X : A) :
    φ (a • X) = PadicInt.toZMod a • φ X := by
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range a
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hn
  obtain ⟨b, hb⟩ := hn
  have ha : a = (n : ℤ_[p]) + (p : ℤ_[p]) * b := by rw [mul_comm, hb]; ring
  have hz : PadicInt.toZMod a = (n : ZMod p) := by
    rw [ha, map_add, map_mul, map_natCast, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
  have hp : φ ((p : ℤ_[p]) • (b • X)) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul]
    funext i
    simp [nsmul_eq_mul]
  rw [hz, ha, add_smul, map_add, mul_smul, hp, add_zero, Nat.cast_smul_eq_nsmul, map_nsmul,
    Nat.cast_smul_eq_nsmul]

theorem exists_linear_lift_of_toZMod {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Submodule ℤ_[p] (ι → ℤ_[p])) (φ : Matrix ι ι ℤ_[p] →+ (ι → ZMod p))
    (hφT : ∀ X, φ X ∈ Set.range fun v : T => fun i => PadicInt.toZMod ((v : ι → ℤ_[p]) i)) :
    ∃ Φ0 : Matrix ι ι ℤ_[p] →ₗ[ℤ_[p]] (ι → ℤ_[p]), (∀ X, Φ0 X ∈ T) ∧
      ∀ X, (fun i => PadicInt.toZMod (Φ0 X i)) = φ X := by
  choose v hv using fun ij : ι × ι => hφT (Matrix.single ij.1 ij.2 1)
  refine ⟨{ toFun := fun X => ∑ ij : ι × ι, X ij.1 ij.2 • (v ij : ι → ℤ_[p])
            map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
  · intro X Y
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  · intro c X
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
  · intro X
    exact T.sum_mem fun ij _ => T.smul_mem _ (v ij).2
  · intro X
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hL : (fun i => PadicInt.toZMod ((∑ ij : ι × ι, X ij.1 ij.2 • (v ij : ι → ℤ_[p])) i)) =
        ∑ ij : ι × ι, PadicInt.toZMod (X ij.1 ij.2) •
          (fun i => PadicInt.toZMod ((v ij : ι → ℤ_[p]) i)) := by
      funext i
      simp [Finset.sum_apply, map_sum]
    have hR : φ X = ∑ ij : ι × ι, PadicInt.toZMod (X ij.1 ij.2) •
        φ (Matrix.single ij.1 ij.2 1) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      rw [Fintype.sum_prod_type, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← addMonoidHom_padicInt_smul_eq_toZMod_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hL, hR]
    exact Finset.sum_congr rfl fun ij _ => congrArg _ (hv ij)

theorem exists_equivariant_linear_lift_by_averaging {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Matrix ι ι ℤ_[p])ˣ) [Fintype H] (c : ℤ_[p])
    (hc : c * (Fintype.card H : ℤ_[p]) = 1) (T : Submodule ℤ_[p] (ι → ℤ_[p]))
    (hstab : ∀ g ∈ H, ∀ v ∈ T, (g : Matrix ι ι ℤ_[p]) *ᵥ v ∈ T)
    (φ : Matrix ι ι ℤ_[p] →+ (ι → ZMod p))
    (hφeq : ∀ g ∈ H, ∀ X, φ ((g : Matrix ι ι ℤ_[p]) * X * ((g⁻¹ : (Matrix ι ι ℤ_[p])ˣ) :
      Matrix ι ι ℤ_[p])) = (g : Matrix ι ι ℤ_[p]).map PadicInt.toZMod *ᵥ φ X)
    (Φ0 : Matrix ι ι ℤ_[p] →ₗ[ℤ_[p]] (ι → ℤ_[p])) (hΦ0T : ∀ X, Φ0 X ∈ T)
    (hΦ0r : ∀ X, (fun i => PadicInt.toZMod (Φ0 X i)) = φ X) :
    ∃ Φ : Matrix ι ι ℤ_[p] →ₗ[ℤ_[p]] (ι → ℤ_[p]), (∀ X, Φ X ∈ T) ∧
      (∀ g ∈ H, ∀ X, Φ ((g : Matrix ι ι ℤ_[p]) * X * ((g⁻¹ : (Matrix ι ι ℤ_[p])ˣ) :
        Matrix ι ι ℤ_[p])) = (g : Matrix ι ι ℤ_[p]) *ᵥ Φ X) ∧
      ∀ X, (fun i => PadicInt.toZMod (Φ X i)) = φ X := by
  refine ⟨{ toFun := fun X => c • ∑ g : H, ((g : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) *ᵥ
              Φ0 ((((g : (Matrix ι ι ℤ_[p])ˣ)⁻¹ : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) * X *
                ((g : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]))
            map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
  · intro X Y
    simp only [Matrix.mul_add, Matrix.add_mul, map_add, Matrix.mulVec_add,
      Finset.sum_add_distrib, smul_add]
  · intro a X
    simp only [Matrix.mul_smul, Matrix.smul_mul, LinearMap.map_smul, Matrix.mulVec_smul,
      Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun g _ => smul_comm _ _ _
  · intro X
    exact T.smul_mem c (T.sum_mem fun g _ => hstab _ g.2 _ (hΦ0T _))
  · intro h hh X
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sum,
      ← Equiv.sum_comp (Equiv.mulLeft (⟨h, hh⟩ : H))]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mul_assoc, Units.inv_mul_cancel_left, Matrix.mulVec_mulVec]
  · intro X
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have step : ∀ g : H, (fun i => PadicInt.toZMod
        ((((g : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) *ᵥ
          Φ0 ((((g : (Matrix ι ι ℤ_[p])ˣ)⁻¹ : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) * X *
            ((g : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]))) i)) = φ X := by
      intro g
      have e1 : ∀ (A : Matrix ι ι ℤ_[p]) (w : ι → ℤ_[p]),
          (fun i => PadicInt.toZMod ((A *ᵥ w) i)) =
            A.map PadicInt.toZMod *ᵥ fun i => PadicInt.toZMod (w i) :=
        fun A w => funext fun i => RingHom.map_mulVec _ A w i
      have e2 := hφeq _ (H.inv_mem g.2) X
      rw [inv_inv] at e2
      rw [e1, hΦ0r, e2, Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    funext i
    have hs : PadicInt.toZMod ((c • ∑ g : H, ((g : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) *ᵥ
        Φ0 ((((g : (Matrix ι ι ℤ_[p])ˣ)⁻¹ : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) * X *
          ((g : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]))) i) =
        PadicInt.toZMod c * ∑ g : H, PadicInt.toZMod
          ((((g : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) *ᵥ
            Φ0 ((((g : (Matrix ι ι ℤ_[p])ˣ)⁻¹ : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) * X *
              ((g : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]))) i) := by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_mul, map_sum]
    rw [hs, Finset.sum_congr rfl fun g _ => congrFun (step g) i, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← map_natCast (PadicInt.toZMod (p := p)),
      ← map_mul, hc, map_one, one_mul]

theorem equivariantLiftByAveraging_holds : EquivariantLiftByAveraging := by
  intro p _ ι _ _ Γ _ ρ P T hfin hcop hstab φ hφT hφeq
  obtain ⟨Φ0, hΦ0T, hΦ0r⟩ := exists_linear_lift_of_toZMod T φ hφT
  have himg : Units.val '' ((P.map ρ.toHomUnits : Subgroup (Matrix ι ι ℤ_[p])ˣ) :
      Set (Matrix ι ι ℤ_[p])ˣ) = ρ '' (P : Set Γ) := by
    rw [Subgroup.coe_map, Set.image_image]
    rfl
  have hHfin : ((P.map ρ.toHomUnits : Subgroup (Matrix ι ι ℤ_[p])ˣ) :
      Set (Matrix ι ι ℤ_[p])ˣ).Finite :=
    Set.Finite.of_finite_image (by rw [himg]; exact hfin) Units.val_injective.injOn
  have : Finite (P.map ρ.toHomUnits) := hHfin.to_subtype
  let _ : Fintype (P.map ρ.toHomUnits) := Fintype.ofFinite _
  have hcard : Fintype.card (P.map ρ.toHomUnits) = Nat.card (ρ '' (P : Set Γ)) := by
    rw [← himg, Nat.card_image_of_injective Units.val_injective, ← Nat.card_eq_fintype_card]
    rfl
  have hN : IsUnit ((Fintype.card (P.map ρ.toHomUnits) : ℕ) : ℤ_[p]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast,
      ZMod.natCast_eq_zero_iff, hcard]
    exact ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hcop.symm)
  have hval : ∀ σ : Γ, ((ρ.toHomUnits σ : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) = ρ σ :=
    fun σ => rfl
  have hinv : ∀ σ : Γ, (((ρ.toHomUnits σ)⁻¹ : (Matrix ι ι ℤ_[p])ˣ) : Matrix ι ι ℤ_[p]) =
      ρ σ⁻¹ := fun σ => by rw [← map_inv]; rfl
  obtain ⟨Φ, hΦT, hΦe, hΦr⟩ := exists_equivariant_linear_lift_by_averaging (P.map ρ.toHomUnits) (↑hN.unit⁻¹ : ℤ_[p])
    (IsUnit.val_inv_mul hN) T
    (fun g hg v hv => by
      obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hg
      rw [hval]; exact hstab σ hσ v hv)
    φ
    (fun g hg X => by
      obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hg
      rw [hval, hinv]; exact hφeq σ hσ X)
    Φ0 hΦ0T hΦ0r
  refine ⟨Φ, hΦT, fun σ hσ X => ?_, hΦr⟩
  have := hΦe (ρ.toHomUnits σ) (Subgroup.mem_map_of_mem _ hσ) X
  rwa [hval, hinv] at this

end Y
end PadicSections
