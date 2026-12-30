import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Basic

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.SymmetricFunctions

namespace CorrespondenceTransport
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {v : Pl K} {v' : Pl K'} {n m m' : ℕ} {e : kv v ≃+* kv v'}

variable (e) in
structure Match : Prop where
  q : q v = q v'
  norm x : ‖e x‖ = ‖x‖
  psi x : RankinSelbergDefinitions.psi (RankinSelbergDefinitions.ev v' (e x)) = RankinSelbergDefinitions.psi (RankinSelbergDefinitions.ev v x)
theorem Match.symm (h : Match e) : Match e.symm := ⟨h.q.symm, fun x => by rw [← h.norm, e.apply_symm_apply], fun x => by rw [← h.psi, e.apply_symm_apply]⟩
theorem Match.continuous (h : Match e) : Continuous e := (AddMonoidHomClass.isometry_of_norm e h.norm).continuous

variable (e)
def unit : (kv v)ˣ →* (kv v')ˣ := Units.map e
def gl : GLv v n →* GLv v' n := GeneralLinearGroup.map e.toRingHom
theorem gl_val (g : GLv v n) : (gl e g).val = g.val.map e := rfl
theorem gl_symm (g : GLv v' n) : gl e (gl e.symm g) = g := Units.ext (Matrix.ext fun _ _ => e.apply_symm_apply _)
theorem gl_surjective : Function.Surjective (gl (n := n) e) := fun g => ⟨_, gl_symm e g⟩
theorem det_gl (g : GLv v n) : (gl e g).val.det = e g.val.det := (e.toRingHom.map_det g.val).symm
theorem gl_diagPow (ϖ : (kv v)ˣ) (l : Fin n → ℤ) : gl e (diagPow ϖ l) = diagPow (unit e ϖ) l := Units.ext ((diagonal_map e.map_zero).trans (by simp only [diagPow, dg, ← map_zpow]; rfl))
theorem gl_dia_eq_dia_unit (z : (kv v)ˣ) : gl e (blockScalarDiagonal n z : GLv v n) = blockScalarDiagonal n (unit e z) := Units.ext ((diagonal_map e.map_zero).trans (by simp [blockScalarDiagonal, unit]))
theorem gl_neg_one : gl e (-1 : GLv v n) = -1 := Units.ext (by simp [gl_val, Matrix.map_neg])
theorem uni_gl {u : GLv v n} (h : Uni u) : Uni (gl e u) := fun a b c => (congrArg e (h a b c)).trans (by split_ifs <;> simp)
theorem sup_gl (u : GLv v n) : sup 0 (gl e u) = e (sup 0 u) := by simp [sup, gl_val, apply_ite e]
theorem blocks_gl {h : m + m' = n} {g a b} : Blocks h g a b → Blocks h (gl e g) (gl e a) (gl e b) := fun ⟨x, c⟩ =>
  ⟨x.map e, (congrArg (·.map e) c).trans (by simp [fromBlocks_map, gl_val])⟩

variable {e} (h : Match e)
include h
theorem Match.continuous_gl : Continuous (gl (n := n) e) := Continuous.units_map _ (continuous_id.matrix_map h.continuous)
theorem Match.unif {ϖ} (a : Unif v ϖ) : Unif v' (unit e ϖ) := by
  obtain ⟨ϖ', b⟩ := exists_unif v'
  have : ‖(unit e ϖ).val‖ = ‖ϖ'.val‖ := (h.norm _).trans (by rw [Pairs.norm_unif a, Pairs.norm_unif b, h.q])
  exact (le_antisymm (Valued.toNormedField.norm_le_iff.1 this.le) (Valued.toNormedField.norm_le_iff.1 this.ge)).trans b
theorem Match.norm_det (g : GLv v n) : ‖(gl e g).val.det‖ = ‖g.val.det‖ := by rw [det_gl, h.norm]

def Match.pull (π : Irr v' n) : Irr v n where
  V := π.V
  ρ := π.ρ.comp (gl e)
  adm := ⟨π.smooth.comp _ h.continuous_gl, fun U => have := π.adm.2 (U.comap (gl e.symm) h.symm.continuous_gl)
    Submodule.finiteDimensional_of_le (Submodule.span_mono (t := {x | ∀ g ∈ U.comap (gl e.symm) h.symm.continuous_gl, π.ρ g x = x}) fun x a g b => gl_symm e g ▸ a _ b)⟩
  pos := π.pos
  irr := isIrreducible_iff.2 ⟨inferInstance, fun S a => have ⟨_, b, c⟩ := sub_ne_bot.1 a
    Subrepresentation.toSubmodule_injective (π.submodule_eq_top c fun g => gl_symm e g ▸ S.apply_mem_toSubmodule _ b)⟩

variable {π π' : Irr v' n}
theorem Match.tempered (a : π.Tempered) : (h.pull π).Tempered := by
  rintro ϖ u _ ⟨x, l, s, rfl⟩ σ z
  have s' : SmoothVector π.ρ.dual l := by
    simpa only [gl_symm, SmoothVector] using show IsOpen {g | π.ρ.dual (gl e (gl e.symm g)) l = l} from s.preimage h.symm.continuous_gl
  obtain ⟨C, b⟩ := a _ (h.unif u) _ ⟨x, l, s', rfl⟩ σ z
  exact ⟨C, fun k c => by have := b k c; rwa [← gl_diagPow, ← h.q] at this⟩
theorem Match.twist {s : ℂ} (a : π.Twist π' (absPow s)) : (h.pull π).Twist (h.pull π') (absPow s) := a.imp fun f b g x =>
  (b (gl e g) x).trans (by simp only [absPow, GeneralLinearGroup.val_det_apply, h.norm_det]; rfl)
theorem Match.embeds {c : m + m' = n} {τ τ'} (a : π.Embeds c τ τ') : (h.pull π).Embeds c (h.pull τ) (h.pull τ') := a.imp fun _ b => ⟨b.1, fun g x y z k =>
  (b.2 _ _ _ z (blocks_gl e k)).trans (by simp only [levi, h.norm_det]; rfl)⟩
theorem Match.iso {σ : Irr v n} (a : π.Along e.symm σ) : (h.pull π).Iso σ := Irr.iso_iff.2 (a.imp fun f b g x => (b (gl e g) x).symm.trans (congrArg (σ.ρ · (f x)) (gl_symm e.symm g)))
theorem Match.model {ψ : AddChar (kv v) ℂ} {ψ' : AddChar (kv v') ℂ} (a : ∀ x, ψ' (e x) = ψ x) (π : Irr v' n) :
    Pairs.whittakerModel (h.pull π).ρ ψ = (· ∘ gl e) '' Pairs.whittakerModel π.ρ ψ' := by
  ext W
  constructor
  · rintro ⟨Λ, x, b, rfl⟩
    exact ⟨_, ⟨Λ, x, fun u y c => by rw [← gl_symm e u, sup_gl, a]; exact b _ y (uni_gl _ c), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨Λ, x, b, rfl⟩, rfl⟩
    exact ⟨Λ, x, fun u y c => by rw [← a, ← sup_gl]; exact b _ y (uni_gl _ c), rfl⟩
end CorrespondenceTransport

end GeneralLinearForms.LocalBijection
