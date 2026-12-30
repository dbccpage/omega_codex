import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Lifting
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Matlis

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Model

open Characters DualModule Function IsLocalRing Topology

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} (M : Model Φ)

theorem exists_adjoint (f : M.complex.module →+ M.complex.module) (hf : Continuous f) :
    ∃ F : Module.End (ZMod p) (DualModule Φ), ∀ s v, M.duality (F s) v = M.duality s (f v) := by
  choose F hF using fun s => M.exists_duality_eq ((M.duality s).comp f) ((M.continuous_duality s).comp hf)
  exact ⟨(AddMonoidHom.mk' F fun s t => M.duality_ext (by simp [hF])).toZModLinearMap p,
    fun s => DFunLike.congr_fun (hF s)⟩

theorem exists_transpose : ∃ t : Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module →+
    Module.End (ZMod p) (DualModule Φ), ∀ f s v, M.duality (t f s) v = M.duality s (f v) := by
  choose t ht using fun f : Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module =>
    M.exists_adjoint f.toAddMonoidHom (Crowell.isSemilinear_linearMap f).continuous
  exact ⟨.mk' t fun f f' => LinearMap.ext fun s => M.duality_ext (by simp [ht]), ht⟩

def transpose :
    Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module →+ Module.End (ZMod p) (DualModule Φ) :=
  M.exists_transpose.choose

variable (a : Iwasawa p (Layer Φ.kernel)) (f f' : Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module)
  (s : DualModule Φ)

@[simp]
theorem duality_transpose (v : M.complex.module) : M.duality (M.transpose f s) v = M.duality s (f v) :=
  M.exists_transpose.choose_spec f s v

@[simp]
theorem transpose_one : M.transpose 1 = 1 :=
  LinearMap.ext fun s => M.duality_ext (by simp)

theorem transpose_mul : M.transpose (f * f') = M.transpose f' * M.transpose f :=
  LinearMap.ext fun s => M.duality_ext (by simp)

theorem transpose_smul_apply : M.transpose (a • f) s = a • M.transpose f s :=
  M.duality_ext (by simp [duality_smul])

theorem transpose_apply_smul : M.transpose f (a • s) = a • M.transpose f s :=
  M.duality_ext (by simp [duality_smul])

variable {f f'}

theorem transpose_eq_act {e : Φ.group} (h : ∀ v, ∃ w : M.complex.module, M.action.rep e v = f v + p • w) :
    M.transpose f = act e⁻¹ :=
  LinearMap.ext fun s => M.duality_ext fun v => by
    obtain ⟨w, hw⟩ := h v
    rw [duality_transpose, ← duality_rep, hw, map_add, duality_p_smul, add_zero]

theorem transpose_eq_zero_iff : M.transpose f = 0 ↔
    ∃ f' : Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module, f = p • f' := by
  refine ⟨fun h => ?_, ?_⟩
  · choose w hw using fun v => (M.forall_duality_eq_zero_iff (v := f v)).1 fun s => by
      simp [← duality_transpose, h]
    have hp {u v : M.complex.module} (h : p • u = p • v) : u = v :=
      smul_right_injective _ (Nat.cast_ne_zero (R := ℤ_[p]).2 (NeZero.ne p))
        (by simpa only [Nat.cast_smul_eq_nsmul] using h)
    exact ⟨⟨⟨w, fun u v => hp (by simp [← hw])⟩, fun a v => hp (by simp [smul_comm p a, ← hw])⟩,
      LinearMap.ext hw⟩
  · rintro ⟨f, rfl⟩
    refine LinearMap.ext fun s => ?_
    rw [← Nat.cast_smul_eq_nsmul (Iwasawa p (Layer Φ.kernel)), transpose_smul_apply, p_smul]
    rfl

theorem exists_transpose_eq {F : Module.End (ZMod p) (DualModule Φ)} (h : ∀ x, Commute F (translation Φ x)) :
    ∃ f, M.transpose f = F := by
  choose w hw using fun v => M.exists_duality_apply_eq ⟨⟨fun s => M.duality (F s) v, by simp⟩, by simp⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk] at hw
  let q := (M.coorthogonal ⊤).mkQ
  have hq {u v} : q u = q v ↔ ∀ s, M.duality s u = M.duality s v := by
    simp [q, Submodule.Quotient.eq, mem_coorthogonal, sub_eq_zero]
  obtain ⟨f, hf⟩ := Lifting.exists_end M.complex (q := q) (Submodule.mkQ_surjective _)
    (fun v => by simpa [M.forall_duality_eq_zero_iff] using hq (u := v) (v := 0))
    ⟨⟨fun v => q (w v), fun u v => (hq.2 (by simp [hw])).trans (map_add q _ _)⟩, fun a v =>
      (hq.2 (by simp [hw, ← duality_smul, commute_translation_iff.1 h])).trans (map_smul q a (w v))⟩
  exact ⟨f, LinearMap.ext fun s => M.duality_ext fun v => by rw [duality_transpose, hq.1 (hf v), hw]⟩

theorem exists_finset_transpose_eq (n : ℕ) : ∃ S : Finset (DualModule Φ),
    ∀ F : Module.End (ZMod p) (DualModule Φ), (∀ x, Commute F (translation Φ x)) → (∀ s ∈ S, F s = 0) →
      ∃ f ∈ maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n • (⊤ : Submodule (Iwasawa p (Layer Φ.kernel))
        (Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module)), M.transpose f = F := by
  let _ : TopologicalSpace (DualModule Φ) := ⊥
  have : DiscreteTopology (DualModule Φ) := ⟨rfl⟩
  obtain ⟨k, q, hq⟩ := Module.Finite.exists_fin' (Iwasawa p (Layer Φ.kernel))
    (Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module)
  let U := ((maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n • (⊤ : Submodule (Iwasawa p (Layer Φ.kernel))
    _)).toAddSubgroup.map M.transpose).comap (M.transpose.comp q.toAddMonoidHom)
  have hU : IsOpen (U : Set (Fin k → Iwasawa p (Layer Φ.kernel))) := U.isOpen_of_mem_nhds (g := 0) <| by
    filter_upwards [set_pi_mem_nhds Set.finite_univ fun _ _ =>
      (Iwasawa.isOpen_maximalIdeal_pow p _ n).mem_nhds (Submodule.zero_mem _)] with c hc
    refine ⟨q c, (Submodule.mem_toAddSubgroup _).2 ?_, rfl⟩
    rw [q.pi_apply_eq_sum_univ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hc i trivial) Submodule.mem_top
  have hc (s) : Continuous fun c => M.transpose (q c) s := by
    rw [funext q.pi_apply_eq_sum_univ]
    simp only [map_sum, LinearMap.sum_apply, transpose_smul_apply]
    exact continuous_finsetSum _ fun i _ => (isLocallyConstant_smul _).continuous.comp (continuous_apply i)
  obtain ⟨S, hS⟩ := hU.isClosed_compl.isCompact.elim_finite_subcover (fun s => {c | M.transpose (q c) s ≠ 0})
    (fun s => isOpen_ne_fun (hc s) continuous_const) fun c hc => Set.mem_iUnion.2 <| not_forall.1 fun h =>
      hc ⟨0, AddSubgroup.zero_mem _, (map_zero _).trans (LinearMap.ext fun s => (h s).symm)⟩
  refine ⟨S, fun F hF h => ?_⟩
  obtain ⟨c, rfl⟩ := hq.exists.1 (M.exists_transpose_eq hF)
  by_contra hc
  obtain ⟨s, hs, h'⟩ := Set.mem_iUnion₂.1 (hS (a := c) hc)
  exact h' (h s hs)

end MainClauses.AnabelianReciprocity.Tower.Exact.Model
