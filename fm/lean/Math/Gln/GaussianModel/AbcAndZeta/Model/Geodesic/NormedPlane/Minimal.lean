import Gln.ForMathlib.Convex.SecondOrder
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.NormedPlane.Existence

open Filter Topology

namespace Tensor

variable {O : Type} [NormedDomain O]

noncomputable instance : Preorder (Functional O Plane) := .lift (⇑)

instance : ClosedIicTopology (Functional O Plane) where
  isClosed_Iic f := (isClosed_Iic (a := ⇑f)).preimage continuous_induced_dom

namespace GeodesicFunctional

open Functional

variable (F : GeodesicFunctional O)

def IsMinimal : Prop := Minimal (·.dist = F.dist) F.toFunctional

theorem exists_isMinimal : ∃ G : GeodesicFunctional O, G.norm = F.norm ∧ G.IsMinimal := by
  have closed : IsClosed {g : Functional O Plane | g.dist = F.dist} :=
    isClosed_eq (by fun_prop) continuous_const
  have compact := isCompact_of_dist_le closed 0 fun p => ⟨_, fun _ eq => (congrFun₂ eq 0 p).le⟩
  obtain ⟨g, -, same : g.dist = F.dist, minimal⟩ := compact.exists_le_minimal (x := F.1) rfl
  exact ⟨F.ofDistEq g same, Seminorm.ext (congrFun₂ same 0), rfl,
    fun _ eq => minimal (eq.trans same)⟩

theorem rpow_le_comap_smul {V} (y : V → Plane) (a) {t : ℝ} (ht : 1 ≤ t) :
    F.comap y a ^ t ≤ F.comap (t • y) a := by
  have pos := one_pos.trans_le ht
  have rest : 0 ≤ 1 - t⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ht)
  have free : F.comap 0 a ≤ 1 := by simpa using! F.le_of_rel (a.push_const_rel_scalar_one 0)
  rw [← Real.le_rpow_inv_iff_of_pos (nonneg ..) (nonneg ..) pos]
  calc _ ≤ F.comap 0 a ^ (1 - t⁻¹) * F.comap (t • y) a ^ t⁻¹ := by
        simpa [pos.ne'] using F.comap_le_rpow_mul_rpow a 0 (t • y) rest
          (inv_pos.2 pos).le (by simp)
    _ ≤ _ := mul_le_of_le_one_left (by bound) (Real.rpow_le_one (nonneg ..) free rest)

variable {F} in
theorem IsMinimal.isHomogeneous (minimal : F.IsMinimal) : F.IsHomogeneous := by
  refine ⟨fun y a t pos => ?_⟩
  wlog large : 1 ≤ t generalizing y t
  · have back : F.comap (t⁻¹ • t • y) a = F.comap (t • y) a ^ t⁻¹ :=
      this (t • y) _ (inv_pos.2 pos) ((one_le_inv₀ pos).2 (by linarith))
    rw [inv_smul_smul₀ pos.ne'] at back
    rw [back, Real.rpow_inv_rpow (nonneg ..) pos.ne']
  let g := (F.comap (t⁻¹ • ·)).scale pos
  have same : g.dist = F.dist := funext₂ fun p q => by
    simp [g, F.dist_eq_norm_sub, ← smul_sub, map_smul_eq_mul, abs_of_pos pos, pos.ne']
  have below : g ≤ F.toFunctional := fun b =>
    calc F.comap (t⁻¹ • ·) b ^ t ≤ F.comap (t • (t⁻¹ • ·)) b := F.rpow_le_comap_smul _ b large
      _ = F b := by simp [Pi.smul_def, pos.ne']
  refine le_antisymm ?_ (F.rpow_le_comap_smul y a large)
  calc F.comap (t • y) a ≤ g.comap (t • y) a := minimal.le_of_le same below _
    _ = F.comap ((t⁻¹ • ·) ∘ (t • y)) a ^ t := by rw [← F.comap_comap]; rfl
    _ = F.comap y a ^ t := by simp [Function.comp_def, pos.ne']

end GeodesicFunctional

theorem HasNonTreeFunctional.exists_isCurved_isMinimal (h : HasNonTreeFunctional O) :
    ∃ F : GeodesicFunctional O, F.IsCurved ∧ F.IsMinimal := by
  obtain ⟨G, normed⟩ := h.exists_norm_pos
  obtain ⟨A, κ, injective, expansion⟩ := G.norm.exists_frame_isLittleO_sq normed
  have pos : 0 < κ := GeodesicFunctional.HasCurvature.pos (F := G.comapLinear A)
    (by simpa only [GeodesicFunctional.HasCurvature, G.norm_comapLinear])
    (by simpa using normed _ (injective (1, 0) (by simp)))
  let B : Plane →ₗ[ℝ] Plane := .prodMap ((√κ)⁻¹ • .id) .id
  obtain ⟨F, same, minimal⟩ := (G.comapLinear (A ∘ₗ B)).exists_isMinimal
  have norm_eq (p) : F.norm p = G.norm (A (B p)) := by rw [same, G.norm_comapLinear, A.comp_apply]
  have definite (p) (ne : p ≠ 0) : 0 < F.norm p := (normed _ (injective (B p)
    (by simpa [B, Prod.ext_iff, pos.le, pos.ne'] using ne))).trans_eq (norm_eq p).symm
  have slow : Tendsto ((√κ)⁻¹ * ·) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨F, ⟨definite, ?_⟩, minimal⟩
  simpa [GeodesicFunctional.HasCurvature, norm_eq, B, Function.comp_def, mul_pow, pos.le, pos.ne',
    Asymptotics.isLittleO_const_mul_right_iff] using expansion.comp_tendsto slow

end Tensor
