import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupSymbols
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.LinearCoefficients

namespace PadicSections
namespace MagnusFiltration

open TrivSqZeroExt

theorem monoidHom_ext_of_isOpen_ker {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {ι : Type} (x : ι → F) (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F))
    {M : Type} [Group M] (φ₁ φ₂ : F →* M) (h₁ : IsOpen (φ₁.ker : Set F))
    (h₂ : IsOpen (φ₂.ker : Set F)) (hx : ∀ i, φ₁ (x i) = φ₂ (x i)) : φ₁ = φ₂ := by
  have hK : φ₁.ker ⊓ φ₂.ker ≤ φ₁.eqLocus φ₂ := by
    intro k hk
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hk
    show φ₁ k = φ₂ k
    rw [hk.1, hk.2]
  have hO : IsOpen ((φ₁.eqLocus φ₂ : Subgroup F) : Set F) :=
    Subgroup.isOpen_mono hK (by rw [Subgroup.coe_inf]; exact h₁.inter h₂)
  have hC := Subgroup.isClosed_of_isOpen _ hO
  have hle : Subgroup.closure (Set.range x) ≤ φ₁.eqLocus φ₂ := by
    rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hx i
  ext f
  have hf : f ∈ closure ((Subgroup.closure (Set.range x) : Subgroup F) : Set F) := hd f
  have := closure_minimal (SetLike.coe_subset_coe.2 hle) hC hf
  exact this

theorem mkRingHom_eq_of_truncRel_succ (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) (a b : FreeAlgebra ℤ X)
    (h : TruncRel p wt (n + 1) a b) :
    RingQuot.mkRingHom (TruncRel p wt n) a = RingQuot.mkRingHom (TruncRel p wt n) b := by
  apply RingQuot.mkRingHom_rel
  obtain ⟨hb, k, l, hkl, ha⟩ := h
  exact ⟨hb, k, l, by omega, ha⟩

noncomputable def TruncLevelProjection (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) :
    Trunc p wt (n + 1) →+* Trunc p wt n :=
  RingQuot.lift ⟨RingQuot.mkRingHom (TruncRel p wt n), fun a b h => mkRingHom_eq_of_truncRel_succ p wt n a b h⟩

theorem truncLevelProjection_mk (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) (P : FreeAlgebra ℤ X) :
    TruncLevelProjection p wt n (RingQuot.mkRingHom _ P) = RingQuot.mkRingHom (TruncRel p wt n) P :=
  RingQuot.lift_mkRingHom_apply _ _ _

theorem isMag_comp_levelProjection (p : ℕ) {X : Type} (wt : X → ℕ) {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (x : X → F) (n : ℕ) (φ : F →* (Trunc p wt (n + 1))ˣ)
    (hφ : IsMagnusMap p wt x (n + 1) φ) :
    IsMagnusMap p wt x n ((Units.map (TruncLevelProjection p wt n).toMonoidHom).comp φ) := by
  refine ⟨Subgroup.isOpen_mono (fun k hk => ?_) hφ.1, fun i => ?_⟩
  · rw [MonoidHom.mem_ker] at hk ⊢
    rw [MonoidHom.comp_apply, hk, map_one]
  · rw [MonoidHom.comp_apply, Units.coe_map, hφ.2 i]
    simp [Trunc.X, truncLevelProjection_mk]

theorem pow_sub_weight_dvd_coef (hT : TruncatedEqIffDvd) (p : ℕ) [Fact p.Prime] {X : Type} (wt : X → ℕ) {F : Type}
    [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x : X → F) (N : ℕ)
    (φ : F →* (Trunc p wt (N + 1))ˣ) (hφ : IsMagnusMap p wt x (N + 1) φ) (f : F)
    (hf : f ∈ Step p wt x N) (P : FreeAlgebra ℤ X)
    (hP : RingQuot.mkRingHom (TruncRel p wt (N + 1)) P = ((φ f : (Trunc p wt (N + 1))ˣ) : Trunc p wt (N + 1)) - 1) :
    ∀ w, (p : ℤ) ^ (N - freeMonoidWordWeight wt w) ∣ coef P w := by
  have hm := isMag_comp_levelProjection p wt x N φ hφ
  have h1 : (Units.map (TruncLevelProjection p wt N).toMonoidHom).comp φ f = 1 := by
    unfold Step at hf
    rw [Subgroup.mem_iInf] at hf
    have h' := hf ((Units.map (TruncLevelProjection p wt N).toMonoidHom).comp φ)
    rw [Subgroup.mem_iInf] at h'
    have h'' := h' hm.1
    rw [Subgroup.mem_iInf] at h''
    exact h'' hm.2
  have h2 : RingQuot.mkRingHom (TruncRel p wt N) P = RingQuot.mkRingHom (TruncRel p wt N) 0 := by
    rw [map_zero, ← truncLevelProjection_mk, hP, map_sub, map_one, sub_eq_zero]
    have h3 := congrArg (fun u : (Trunc p wt N)ˣ => (u : Trunc p wt N)) h1
    simpa using h3
  intro w
  have := (hT p X wt N P 0).1 h2 w
  simpa using this

end MagnusFiltration
end PadicSections
