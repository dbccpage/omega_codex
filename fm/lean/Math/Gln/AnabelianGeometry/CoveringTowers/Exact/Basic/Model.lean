import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Coordinates
import Gln.AnabelianGeometry.CoveringTowers.Surface.Alexander

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Tower.Profinite Function

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

theorem exists_action_of_isAlexanderMap {K : Crowell p (Layer Φ.kernel)}
    {q : derived Φ.kernel 1 →ₜ* Multiplicative K.module} (h : K.IsAlexanderMap (Layer.mk Φ.kernel) q) :
    ∃ A : K.Action (layerAction Φ), (∀ e x, (q (MulAut.conjNormal e x)).toAdd = A.rep e (q x).toAdd) ∧
      ∀ (x : Φ.kernel) v, A.rep x v = Iwasawa.of p (Layer.mk _ x) • v := by
  obtain ⟨A, hin, hA⟩ := h.exists_action (.id _) surjective_id (fun _ => Iff.rfl) fun _ => rfl
  let i : Φ.group →* Subgroup.normalizer (Φ.kernel : Set Φ.group) :=
    (MonoidHom.id _).codRestrict _ fun _ => Φ.kernel.normalizer_eq_top.ge trivial
  exact ⟨⟨A.rep.comp i, fun e => A.semilinear (i e),
    fun v => (A.continuous v).comp (continuous_id.subtype_mk _)⟩, fun e x => hA e (i e).2 x _ rfl, hin⟩

variable (Φ) in
theorem nonempty_model (hg : 2 ≤ g) : Nonempty (Model Φ) := by
  obtain ⟨K, q, hK, h⟩ := SurfaceGroup.exists_isAlexanderMap hg Φ.embedding Φ.range_embedding
    (((MonoidHom.ker_eq_bot_iff _).2 Φ.embedding_injective).trans_le bot_le) (Layer.mk _)
    (Layer.mk_surjective _) fun _ => Layer.mk_eq_one_iff
  obtain ⟨A, hA, hin⟩ := exists_action_of_isAlexanderMap h
  exact ⟨K, hK, A, q, h.surjective, h.eq_one_iff, hA, hin⟩

namespace Model

variable (M : Model Φ)

include M in
theorem two_le : 2 ≤ g := by have := M.rank_eq; have := M.complex.four_le; omega

theorem exists_hom_eq (v : M.complex.module) : ∃ x, (M.hom x).toAdd = v := M.surjective (.ofAdd v)

theorem isAlexanderMap : M.complex.IsAlexanderMap (Layer.mk Φ.kernel) M.hom :=
  ⟨Layer.mk_surjective _, fun _ => Layer.mk_eq_one_iff, M.surjective, M.hom_eq_one, fun w x x' h => by
    rw [show x' = MulAut.conjNormal w.1 x from Subtype.ext h, M.hom_conj, M.inner]⟩

def magnus : torelli Φ →* Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module where
  toFun c := ⟨(M.action.rep c).toAddHom, fun a v => by
    simpa [mem_torelli.1 c.2] using M.action.semilinear c a v⟩
  map_one' := LinearMap.ext (LinearMap.congr_fun (map_one M.action.rep) :)
  map_mul' c d := LinearMap.ext (LinearMap.congr_fun (map_mul M.action.rep c.1 d.1) :)

theorem magnus_apply (c : torelli Φ) (v : M.complex.module) : M.magnus c v = M.action.rep c v := rfl

theorem continuous_magnus (v : M.complex.module) : Continuous fun c => M.magnus c v :=
  (M.action.continuous v).comp continuous_subtype_val

theorem magnus_kernel (x : Φ.kernel) : M.magnus ⟨x, kernel_le_torelli Φ x.2⟩ =
    algebraMap (Iwasawa p (Layer Φ.kernel)) _ (Iwasawa.of p (Layer.mk _ x)) :=
  LinearMap.ext (M.inner x)

def conj (e : Φ.group) : Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module →+*
    Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module where
  toFun f :=
    { toFun v := M.action.rep e (f (M.action.rep e⁻¹ v))
      map_add' _ _ := by simp only [map_add]
      map_smul' a v := by
        rw [M.action.semilinear, f.map_smul, M.action.semilinear, Iwasawa.map_map, ← layerAction_mul]
        simp }
  map_one' := LinearMap.ext (M.action.rep.self_inv_apply e)
  map_mul' f f' := LinearMap.ext fun v => by simp
  map_zero' := LinearMap.ext fun _ => map_zero (M.action.rep e)
  map_add' _ _ := LinearMap.ext fun _ => map_add (M.action.rep e) _ _

section Conj

variable (e e' : Φ.group) (f : Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module)

theorem conj_apply (v : M.complex.module) : M.conj e f v = M.action.rep e (f (M.action.rep e⁻¹ v)) := rfl

@[simp]
theorem conj_apply_rep (v : M.complex.module) : M.conj e f (M.action.rep e v) = M.action.rep e (f v) := by
  simp [conj_apply]

@[simp]
theorem conj_one_apply : M.conj 1 f = f := LinearMap.ext fun v => by simp [conj_apply]

theorem conj_conj : M.conj e (M.conj e' f) = M.conj (e * e') f := LinearMap.ext fun v => by simp [conj_apply]

theorem conj_smul (a : Iwasawa p (Layer Φ.kernel)) :
    M.conj e (a • f) = Iwasawa.map p (layerAction Φ e) a • M.conj e f :=
  LinearMap.ext fun _ => M.action.semilinear e a _

theorem conj_magnus (c : torelli Φ) : M.conj e (M.magnus c) = M.magnus (MulAut.conjNormal e c) :=
  LinearMap.ext fun v => by simp [conj_apply, magnus_apply]

theorem conj_torelli (c : torelli Φ) : M.conj c f = M.magnus c * f * M.magnus c⁻¹ := rfl

end Conj

def bracket (x y : Φ.kernel) : M.complex.module := (M.hom ⟨_, commutator_mem_derived x.2 y.2⟩).toAdd

end Model

end MainClauses.AnabelianReciprocity.Tower.Exact
