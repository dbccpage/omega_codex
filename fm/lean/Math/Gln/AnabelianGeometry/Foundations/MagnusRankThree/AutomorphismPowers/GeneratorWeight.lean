import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AutomorphismPowers.RaisesFiltrations

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.SurfaceWordRingMaps PadicSections.MagnusFiltration.SurfaceMagnusMaps PadicSections.MagnusFiltration.LetterRaisingWeights PadicSections.MagnusFiltration.CharacteristicSteps

section
variable (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {F : Type} [Group F]
  [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) (n : ℕ)
  (ρ : F →* (SurfaceWordRing p g w n)ˣ) (hρ : Good p g w x n ρ) (φ : MulAut F)

include hF hρ in
theorem theta_generator_sub_mem_ideal
    (hstep : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + 1)) (i : SL g) :
    theta p hw x hF n ρ hρ φ (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) -
      SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) ∈ J p g w n (w + 1) := by
  rw [theta_X, cc]
  have hx : x i ∈ SurfaceMagnusStep p g w x w := by rw [SurfaceStepProperties.top_step p hw x hF w le_rfl]; trivial
  have h := sub_one_mem_weightIdeal_of_mem_surfaceMagnusStep p hw x hF n ρ hρ (w + 1) _ (hstep w le_rfl (x i) hx)
  have e : ((ρ (φ (x i)) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 - SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) =
      ((ρ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) *
        (((ρ ((x i)⁻¹ * φ (x i)) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) := by
    rw [map_mul, map_inv, Units.val_mul, mul_sub, ← mul_assoc, Units.mul_inv, one_mul, mul_one,
      hρ.2 i]
    abel
  rw [e]; exact mul_left_mem _ h

include hw in
theorem one_sub_le_sub_mul : ∀ l, 1 - l ≤ w - w * l := by
  intro l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simpa using hw
  · have : 1 - l = 0 := by omega
    rw [this]; exact Nat.zero_le _

include hw in
theorem two_sub_le_succ_sub_mul : ∀ l, (1 + 1) - l ≤ (w + 1) - w * l := by
  intro l
  rcases l with _ | _ | l
  · simp; omega
  · rw [Nat.mul_one]; omega
  · have : 1 + 1 - (l + 1 + 1) = 0 := by omega
    rw [this]; exact Nat.zero_le _

include hF hρ in
theorem inducedAddEnd_sub_one_mem_J_succ
    (hstep : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + 1))
    (d : ℕ) (u : SurfaceWordRing p g w n) (hu : u ∈ J p g w n d) :
    (InducedAddEnd p hw x hF n ρ hρ φ - 1) u ∈ J p g w n (d + 1) := by
  rw [addMonoidEnd_sub_apply, AddMonoid.End.one_apply, inducedAddEnd_apply]
  exact shift _ 1 (fun i => by rw [theta_X]; exact cc_mem p x hF n ρ hρ φ i)
    (theta_generator_sub_mem_ideal p hw x hF n ρ hρ φ hstep) d u hu

include hF hρ in
theorem inducedAddEnd_sub_one_mem_lengthFiltration
    (hstep : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + 1))
    (d : ℕ) (u : SurfaceWordRing p g w n) (hu : u ∈ SurfaceLengthFiltration p g w n d) :
    (InducedAddEnd p hw x hF n ρ hρ φ - 1) u ∈ SurfaceLengthFiltration p g w n (d + 1) := by
  rw [addMonoidEnd_sub_apply, AddMonoid.End.one_apply, inducedAddEnd_apply]
  exact map_sub_self_mem_lengthFiltration _ 1
    (fun i => by rw [theta_X]; exact mem_lengthFiltration_of_mem_weightIdeal (one_sub_le_sub_mul hw) (cc_mem p x hF n ρ hρ φ i))
    (fun i => mem_lengthFiltration_of_mem_weightIdeal (two_sub_le_succ_sub_mul hw) (theta_generator_sub_mem_ideal p hw x hF n ρ hρ φ hstep i)) d u hu

include hw hF hρ in
theorem pow_prime_pow_move_sub_one_mem (hφ : Continuous φ)
    (hstep : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + 1))
    (g0 : F) (k : ℕ) :
    ((ρ (g0⁻¹ * (φ ^ p ^ k) g0) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n (w + k + 1) ∧
    ((ρ (g0⁻¹ * (φ ^ p ^ k) g0) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈
      SurfaceLengthFiltration p g w n (k + 2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ : ∃ y, y = ((ρ g0 : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 := ⟨_, rfl⟩
  have hyJ : y ∈ J p g w n w := by rw [hy]; exact img p x hF n ρ hρ g0
  have hyV : y ∈ SurfaceLengthFiltration p g w n 1 := mem_lengthFiltration_of_mem_weightIdeal (one_sub_le_sub_mul hw) hyJ
  have hZJ := pow_prime_pow_sub_one_mem_filtration p hp (fun d => J p g w n d) (fun a b hab z hz => anti hab hz)
    (fun d z hz => by rw [nsmul_eq_mul, Nat.add_comm]; exact mul_mem (p_mem p g w n) hz)
    (InducedAddEnd p hw x hF n ρ hρ φ) (inducedAddEnd_sub_one_mem_J_succ p hw x hF n ρ hρ φ hstep) k w y hyJ
  have hZV := pow_prime_pow_sub_one_mem_filtration p hp (fun d => SurfaceLengthFiltration p g w n d)
    (fun a b hab z hz => lengthFiltration_antitone hab hz) (fun d z hz => nsmul_mem_lengthFiltration_succ hz)
    (InducedAddEnd p hw x hF n ρ hρ φ) (inducedAddEnd_sub_one_mem_lengthFiltration p hw x hF n ρ hρ φ hstep) k 1 y hyV
  have hE : (InducedAddEnd p hw x hF n ρ hρ φ ^ p ^ k) y =
      ((ρ ((φ ^ p ^ k) g0) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 := by
    rw [map_pow_apply_eq_inducedAddEnd_pow p hw x hF n ρ hρ φ hφ, hy, map_sub, inducedAddEnd_pow_apply_one]
  have key : ((ρ (g0⁻¹ * (φ ^ p ^ k) g0) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 =
      (((ρ g0)⁻¹ : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) * ((InducedAddEnd p hw x hF n ρ hρ φ ^ p ^ k - 1) y) := by
    rw [addMonoidEnd_sub_apply, AddMonoid.End.one_apply, hE, hy, sub_sub_sub_cancel_right, mul_sub,
      Units.inv_mul, map_mul, map_inv, Units.val_mul]
  rw [key]
  refine ⟨mul_left_mem _ hZJ, mul_mem_lengthFiltration_left _ ?_⟩
  simpa [Nat.add_comm, Nat.add_left_comm] using hZV

end

end MagnusRankThree
end PadicSections
