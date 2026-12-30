import Gln.AnabelianGeometry.CoveringTowers.Crowell.Fibre
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transport
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))
local notation "ι" => Iwasawa.map p (ContinuousMonoidHom.inv (Layer (Extension.kernel Φ)))

variable {M : Model Φ} (B : M.Pairing ρ) (x y : Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module)

namespace Hermitian

theorem inv_inv (a : Λ) : ι (ι a) = a := by
  have : (ContinuousMonoidHom.inv (Layer Φ.kernel)).comp (.inv _) = .id _ :=
    ContinuousMonoidHom.ext _root_.inv_inv
  rw [Iwasawa.map_map, this, Iwasawa.map_id, AlgHom.id_apply]

theorem smul_right (a : Λ) (v w : M.complex.module) : B.form v (a • w) = ι a * B.form v w := by
  rw [B.skew, B.smul_left, map_mul, B.skew w v, mul_neg]

def dual (w : M.complex.module) : Module.Dual Λ M.complex.module :=
  ⟨B.form.flip w, fun a v => B.smul_left a v w⟩

theorem dual_apply (v w : M.complex.module) : dual B w v = B.form v w := rfl

theorem ext_right {w w' : M.complex.module} (h : ∀ v, B.form v w = B.form v w') : w = w' :=
  (B.perfect (dual B w')).unique h fun _ => rfl

theorem exists_adjoint : ∃ t : Module.End Λ M.complex.module →+ Module.End Λ M.complex.module,
    ∀ x v w, B.form v (t x w) = B.form (x v) w := by
  have H (x : Module.End Λ M.complex.module) (w) : ∃ z, ∀ v, B.form v z = B.form (x v) w :=
    (B.perfect (dual B w ∘ₗ x)).exists
  choose t ht using H
  refine ⟨.mk' (fun x => ⟨⟨t x, fun _ _ => ext_right B ?_⟩, fun _ _ => ext_right B ?_⟩)
    fun _ _ => LinearMap.ext fun _ => ext_right B ?_, fun x v w => ht x w v⟩ <;> simp [ht, smul_right]

theorem trace_one : M.complex.trace 1 = (2 * g - 2 : ℕ) := by
  obtain ⟨F⟩ := M.complex.nonempty_fibre_of_injective (IsFractionRing.injective Λ (FractionRing Λ))
  refine IsFractionRing.injective Λ (FractionRing Λ) ?_
  rw [← F.trace_matrix, map_one, Matrix.trace_one, Fintype.card_fin, M.rank_eq, map_natCast]

theorem isUnit_natCast (h : Setting ρ Φ) {n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 * g - 2) : IsUnit (n : Λ) := by
  have hp := h.prime
  have : IsUnit (n : ℤ_[p]) := PadicInt.isUnit_iff.2 <| PadicInt.norm_natCast_eq_one_iff.2 <|
    Nat.coprime_of_lt_prime h₀.ne' (by omega) Fact.out
  simpa using this.map (algebraMap ℤ_[p] Λ)

theorem isUnit_two (h : Setting ρ Φ) : IsUnit (2 : Λ) := by
  simpa using isUnit_natCast h two_pos (by have := h.genus; omega)

theorem isUnit_rank (h : Setting ρ Φ) : IsUnit ((2 * g - 2 : ℕ) : Λ) :=
  isUnit_natCast h (by have := h.genus; omega) le_rfl

theorem map_inverse (f : Λ →ₐ[ℤ_[p]] Λ) {a : Λ} (ha : IsUnit a) (hf : f a = a) :
    f (Ring.inverse a) = Ring.inverse a :=
  ha.mul_left_cancel (by nth_rw 1 [← hf]; rw [← map_mul, Ring.mul_inverse_cancel _ ha, map_one])

end Hermitian

open Hermitian

def hermitianAdjoint : Module.End Λ M.complex.module →+ Module.End Λ M.complex.module :=
  (exists_adjoint B).choose

theorem form_hermitianAdjoint (v w : M.complex.module) : B.form v (hermitianAdjoint B x w) = B.form (x v) w :=
  (exists_adjoint B).choose_spec x v w

variable {x y} in
theorem hermitianAdjoint_eq (h : ∀ v w, B.form (x v) w = B.form v (y w)) : hermitianAdjoint B x = y :=
  LinearMap.ext fun w => ext_right B fun v => by rw [form_hermitianAdjoint, h]

theorem hermitianAdjoint_one : hermitianAdjoint B 1 = 1 := hermitianAdjoint_eq B fun _ _ => rfl

theorem hermitianAdjoint_smul (a : Λ) : hermitianAdjoint B (a • x) = ι a • hermitianAdjoint B x :=
  hermitianAdjoint_eq B fun v w => by
    simp only [LinearMap.smul_apply, B.smul_left, smul_right, Hermitian.inv_inv, form_hermitianAdjoint]

theorem hermitianAdjoint_hermitianAdjoint : hermitianAdjoint B (hermitianAdjoint B x) = x :=
  hermitianAdjoint_eq B fun v w => by rw [B.skew, form_hermitianAdjoint, ← B.skew]

theorem hermitianAdjoint_conj (e : Φ.group) :
    hermitianAdjoint B (M.conj e x) = M.conj e (hermitianAdjoint B x) :=
  hermitianAdjoint_eq B <| (M.action.rep.apply_bijective e).2.forall₂.2 fun v w => by
    simp only [M.conj_apply_rep, B.equivariant, form_hermitianAdjoint]

theorem trace_hermitianAdjoint : M.complex.trace (hermitianAdjoint B x) = ι (M.complex.trace x) := by
  have H (l : Module.Dual Λ M.complex.module) (v : M.complex.module) :
      M.complex.trace (hermitianAdjoint B (l.smulRight v)) = ι (M.complex.trace (l.smulRight v)) := by
    obtain ⟨w, hw, -⟩ := B.perfect l
    rw [hermitianAdjoint_eq B (y := (-dual B v).smulRight w) fun u z => ?_]
    · simp only [Crowell.trace_smulRight, LinearMap.neg_apply, dual_apply, ← hw, B.skew v w, neg_neg]
    · simp only [LinearMap.smulRight_apply, LinearMap.neg_apply, dual_apply, B.smul_left, smul_right, hw,
        map_neg, B.skew z v, mul_comm]
  obtain ⟨s, hs, ⟨D⟩⟩ := M.complex.exists_frame_ne_zero
  have hx : s • x = ∑ i, (LinearMap.proj i ∘ₗ D.toFree ∘ₗ x).smulRight (D.ofFree fun j => if i = j then 1 else 0) :=
    LinearMap.ext fun v => by
      rw [LinearMap.smul_apply, ← D.ofFree_toFree, LinearMap.pi_apply_eq_sum_univ, LinearMap.sum_apply]
      rfl
  have : M.complex.trace (hermitianAdjoint B (s • x)) = ι (M.complex.trace (s • x)) := by
    simp only [hx, map_sum, H]
  rw [hermitianAdjoint_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul] at this
  exact mul_left_cancel₀ (fun h => hs (by rw [← Hermitian.inv_inv s, h, map_zero])) this

def lieProjection : Module.End Λ M.complex.module →+ Module.End Λ M.complex.module :=
  .mk' (fun x => Ring.inverse (2 : Λ) • (x - hermitianAdjoint B x -
    (Ring.inverse ((2 * g - 2 : ℕ) : Λ) * M.complex.trace (x - hermitianAdjoint B x)) • 1)) fun x y => by
      simp only [map_add, map_sub]
      module

theorem lieProjection_apply : lieProjection B x = Ring.inverse (2 : Λ) • (x - hermitianAdjoint B x -
    (Ring.inverse ((2 * g - 2 : ℕ) : Λ) * M.complex.trace (x - hermitianAdjoint B x)) • 1) := rfl

theorem trace_conj_eq (e : Φ.group) :
    M.complex.trace (M.conj e x) = Iwasawa.map p (layerAction Φ e) (M.complex.trace x) :=
  (M.action.isSemilinear e).trace_eq (M.action.base_bijective e) (M.action.rep.apply_bijective e)
    fun v => (M.conj_apply_rep e x v).symm

theorem det_magnus {c : torelli Φ} (hc : c.1 ∈ derived (torelli Φ) 1) : M.complex.det (M.magnus c) = 1 := by
  obtain ⟨s, hs, ⟨D⟩⟩ := M.complex.exists_frame_ne_zero
  have : Continuous fun c => M.complex.det (M.magnus c) := by
    refine ((continuous_const_mul _).isClosedEmbedding
      (mul_right_injective₀ (pow_ne_zero (M.complex.rank - 2) hs))).continuous_iff.2 ?_
    simp only [Function.comp_def, D.pow_mul_det, D.toMatrix_eq]
    exact Continuous.matrix_det <| continuous_matrix fun i k => (continuous_apply i).comp <|
      (IsModuleTopology.continuous_of_linearMap D.toFree).comp (M.continuous_magnus _)
  exact derived_one_le_ker ⟨M.complex.det.comp M.magnus, this⟩ ⊤ ((mem_derived_top_iff (isClosed_torelli Φ)).2 hc)

variable (h : Setting ρ Φ)
include h

theorem form_magnus (c : torelli Φ) (v w : M.complex.module) :
    B.form (M.magnus c v) (M.magnus c w) = B.form v w := by
  have i : Fin g := ⟨0, by have := h.genus; omega⟩
  have : ρ.multiplier (Φ.proj c) = 1 := by
    simpa [(mem_torelli_iff_hom_eq_one h.liesOver).1 c.2, Matrix.J] using
      congr_fun₂ (ρ.similitude (Φ.proj c)).symm (.inr i) (.inl i)
  rw [M.magnus_apply, M.magnus_apply, B.equivariant, this, mem_torelli.1 c.2, Iwasawa.map_id, one_smul,
    AlgHom.id_apply]

include B in
theorem trace_magnus_inv (c : torelli Φ) :
    M.complex.trace (M.magnus c⁻¹) = ι (M.complex.trace (M.magnus c)) := by
  rw [← trace_hermitianAdjoint B, hermitianAdjoint_eq B (y := M.magnus c⁻¹) fun v w => ?_]
  rw [← form_magnus B h c v, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem trace_lieProjection : M.complex.trace (lieProjection B x) = 0 := by
  rw [lieProjection_apply, map_smul, map_sub, map_smul, Hermitian.trace_one, smul_eq_mul, smul_eq_mul,
    mul_right_comm, Ring.inverse_mul_cancel _ (isUnit_rank h), one_mul, sub_self, mul_zero]

theorem lieProjection_smul_one (a : Λ) : lieProjection B (a • 1) = 0 := by
  rw [lieProjection_apply, hermitianAdjoint_smul, hermitianAdjoint_one, ← sub_smul, map_smul,
    Hermitian.trace_one, smul_eq_mul, mul_left_comm, Ring.inverse_mul_cancel _ (isUnit_rank h), mul_one,
    sub_self, smul_zero]

theorem conj_lieProjection (e : Φ.group) : M.conj e (lieProjection B x) = lieProjection B (M.conj e x) := by
  simp only [lieProjection_apply, M.conj_smul, map_sub, map_mul, map_one, hermitianAdjoint_conj, trace_conj_eq,
    map_inverse _ (isUnit_rank h) (map_natCast _ _), map_inverse _ (isUnit_two h) (map_ofNat _ _)]

theorem hermitianAdjoint_lieProjection : hermitianAdjoint B (lieProjection B x) = -lieProjection B x := by
  simp only [lieProjection_apply, hermitianAdjoint_smul, map_sub, map_mul, hermitianAdjoint_one,
    hermitianAdjoint_hermitianAdjoint, trace_hermitianAdjoint, Hermitian.inv_inv,
    map_inverse _ (isUnit_rank h) (map_natCast _ _), map_inverse _ (isUnit_two h) (map_ofNat _ _)]
  module

theorem lieProjection_smul_lieProjection (a : Λ) :
    lieProjection B (a • lieProjection B x) = (Ring.inverse 2 * (a + ι a)) • lieProjection B x := by
  rw [lieProjection_apply]
  simp only [hermitianAdjoint_smul, hermitianAdjoint_lieProjection B x h, map_sub, map_smul, map_neg,
    trace_lieProjection B x h]
  module

theorem lieProjection_two_mul_smul (a : Λ) :
    lieProjection B ((2 * a) • lieProjection B x) = (a + ι a) • lieProjection B x := by
  rw [lieProjection_smul_lieProjection B x h, map_mul, map_ofNat, ← mul_add,
    Ring.inverse_mul_cancel_left _ _ (isUnit_two h)]

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
