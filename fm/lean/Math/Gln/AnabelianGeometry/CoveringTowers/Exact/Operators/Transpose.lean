import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Translation
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Iwasawa Topology

variable {p : ℕ} [Fact p.Prime]

section Integral

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  (f : LocallyConstant T (ZMod p))

theorem exists_integralMod : ∃ F : Iwasawa p T →+ ZMod p, Continuous F ∧ ∀ x, F (of p x) = f x := by
  let F := integral p (f.map fun a => (a.val : ℤ_[p])).toContinuousMap
  have h : Continuous (PadicInt.toZMod (p := p)) := by
    refine continuous_of_continuousAt_zero _ ?_
    rw [ContinuousAt, nhds_discrete (ZMod p), Filter.tendsto_pure, map_zero]
    filter_upwards [Metric.ball_mem_nhds 0 one_pos] with a ha
    obtain ⟨b, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd a).1 (by simpa using ha)
    simp
  exact ⟨.mk' (fun a => (F a).toZMod) (by simp), h.comp F.continuous, fun x =>
    (congrArg PadicInt.toZMod (integral_of _ x)).trans
      ((map_natCast PadicInt.toZMod _).trans (ZMod.natCast_zmod_val (f x)))⟩

def integralMod : LocallyConstant T (ZMod p) →ₗ[ZMod p] Iwasawa p T →+ ZMod p :=
  have h (f : LocallyConstant T (ZMod p)) := (exists_integralMod f).choose_spec
  AddMonoidHom.toZModLinearMap p <| .mk' (fun f => (exists_integralMod f).choose) fun f f' =>
    hom_ext (h _).1 ((h f).1.add (h f').1) fun x =>
      ((h _).2 x).trans (congrArg₂ (· + ·) ((h f).2 x) ((h f').2 x)).symm

@[fun_prop]
theorem continuous_integralMod : Continuous (integralMod f) := (exists_integralMod f).choose_spec.1

@[simp]
theorem integralMod_of (x : T) : integralMod f (of p x) = f x := (exists_integralMod f).choose_spec.2 x

@[simp]
theorem integralMod_natCast_mul (n : ℕ) (a : Iwasawa p T) :
    integralMod f (n * a) = n * integralMod f a := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem integralMod_regular (x : T) (a : Iwasawa p T) :
    integralMod (regular (ZMod p) x f) a = integralMod f (of p x⁻¹ * a) := by
  induction a using Iwasawa.induction_on with
  | closed =>
    exact isClosed_eq (continuous_integralMod _) ((continuous_integralMod f).comp (continuous_const_mul _))
  | of y => rw [← map_mul, integralMod_of, integralMod_of, regular_apply]
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]

end Integral

variable {g : ℕ} {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} (M : Model Φ)
  (l : Module.Dual (Iwasawa p (Layer Φ.kernel)) M.complex.module)

def transposeForm : LocallyConstant (Layer Φ.kernel) (ZMod p) →ₗ[ZMod p] DualModule Φ where
  toFun f := .mk (fun z => integralMod f (l (M.hom z).toAdd))
    ((continuous_integralMod f).comp ((IsModuleTopology.continuous_of_linearMap l).comp
      (continuous_toAdd.comp M.hom.continuous))) (by simp)
  map_add' _ _ := Characters.ext fun _ => by simp
  map_smul' _ _ := Characters.ext fun _ => by simp

@[simp]
theorem transposeForm_apply (f : LocallyConstant (Layer Φ.kernel) (ZMod p)) (z : derived Φ.kernel 1) :
    transposeForm M l f z = integralMod f (l (M.hom z).toAdd) := rfl

theorem intertwines_transposeForm : Intertwines (regular (ZMod p)) (translation Φ) (transposeForm M l) := by
  intro x f
  obtain ⟨x, rfl⟩ := Layer.mk_surjective _ x
  ext z
  rw [translation_mk, Characters.act_apply, transposeForm_apply, transposeForm_apply, M.hom_conj,
    ← Subgroup.coe_inv, M.inner, map_smul, integralMod_regular, map_inv (Layer.mk _), smul_eq_mul]

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
