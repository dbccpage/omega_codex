import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FiniteOrderGL2.CentralizerFiniteness

namespace PadicSections
namespace G
open Matrix

variable {K : Type} [Field K]

theorem inv_mul_comm_of_conj_eq_conj {H : Type} [Group H] (a b c : H) (h : a * c * a⁻¹ = b * c * b⁻¹) :
    a⁻¹ * b * c = c * (a⁻¹ * b) := by
  calc a⁻¹ * b * c = a⁻¹ * (b * c * b⁻¹) * b := by group
    _ = a⁻¹ * (a * c * a⁻¹) * b := by rw [h]
    _ = c * (a⁻¹ * b) := by group

theorem finite_inertia_image_of_tame_relation [IsAlgClosed K] [CharZero K] {G : Type} [Group G]
    (V : G →* Matrix.GeneralLinearGroup (Fin 2) K) (I P : Subgroup G)
    (hPn : ∀ g ∈ I, ∀ π ∈ P, g * π * g⁻¹ ∈ P) (hfin : (V '' (P : Set G)).Finite)
    (hns : ∃ π ∈ P, ∀ c : K, (V π : Matrix (Fin 2) (Fin 2) K) ≠ c • 1)
    (ph : G) (Q : ℕ) (hQ : 2 ≤ Q)
    (hrel : ∀ g ∈ I, ∃ π ∈ P, ph * g * ph⁻¹ = g ^ Q * π) :
    (V '' (I : Set G)).Finite := by
  classical
  set W := P.map V with hW
  have : Finite W := by
    have : (W : Set (Matrix.GeneralLinearGroup (Fin 2) K)) = V '' (P : Set G) := by
      rw [hW, Subgroup.coe_map]
    exact (this ▸ hfin).to_subtype
  set N := Nat.card W with hNdef
  have hN : 0 < N := Nat.card_pos
  have hVN : ∀ π ∈ P, V π ^ N = 1 := by
    intro π hπ
    have := pow_card_eq_one' (G := W) (x := ⟨V π, Subgroup.mem_map_of_mem V hπ⟩)
    exact congrArg Subtype.val this
  obtain ⟨π0, hπ0, hx⟩ := hns
  have hxN : (V π0 : Matrix (Fin 2) (Fin 2) K) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, hVN π0 hπ0]; rfl
  let I' : Set G := {g | g ∈ I ∧ ∀ π ∈ P, V g * V π = V π * V g}
  have hI' : (V '' I').Finite := by
    refine (finite_centralizer_conj_eq_pow_mul (V π0 : Matrix (Fin 2) (Fin 2) K) hx N hN hxN N Q hN hQ).subset ?_
    rintro _ ⟨g, ⟨hgI, hgc⟩, rfl⟩
    refine ⟨congrArg Units.val (hgc π0 hπ0), ?_⟩
    obtain ⟨π, hπ, hrl⟩ := hrel g hgI
    refine ⟨V ph, V π, (hgc π hπ).symm, hVN π hπ, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hrl, map_mul, map_pow]
  let Φ : I → (W → W) := fun g y => ⟨V g * y * (V g)⁻¹, by
    obtain ⟨π, hπ, hy⟩ := Subgroup.mem_map.1 y.2
    rw [← hy, ← map_inv, ← map_mul, ← map_mul]
    exact Subgroup.mem_map_of_mem V (hPn g g.2 π hπ)⟩
  have : Nonempty I := ⟨1⟩
  let rep : (W → W) → I := Function.invFun Φ
  refine ((Set.toFinite (Set.range Φ)).biUnion fun φ _ =>
    hI'.image (fun u => V (rep φ) * u)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  set g0 : I := ⟨g, hg⟩
  have hr : Φ (rep (Φ g0)) = Φ g0 := Function.invFun_eq ⟨g0, rfl⟩
  set r := rep (Φ g0)
  refine Set.mem_biUnion (x := Φ g0) ⟨g0, rfl⟩
    ⟨V ((r : G)⁻¹ * g), ⟨(r : G)⁻¹ * g, ⟨I.mul_mem (I.inv_mem r.2) hg, ?_⟩, rfl⟩, ?_⟩
  · intro π hπ
    have := congrArg Subtype.val (congrFun hr ⟨V π, Subgroup.mem_map_of_mem V hπ⟩)
    simp only [Φ] at this
    rw [map_mul, map_inv]
    exact inv_mul_comm_of_conj_eq_conj _ _ _ this
  · show V r * V ((r : G)⁻¹ * g) = V g
    rw [map_mul, map_inv, mul_inv_cancel_left]

end G
end PadicSections
