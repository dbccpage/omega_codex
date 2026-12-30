import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.CanonicalSections
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Main

noncomputable section
namespace ArthurParameters.Ambient.Setup.Base

open RamanujanBound.Tube (Test Locally)
open RamanujanBound Legs Legs.Gauge
open TopologicalSpace Gauge TrivSqZeroExt Matrix
variable {𝔖 : Setup} {𝔅 : 𝔖.Base} {S T : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] [CommRing T] [Algebra 𝔖.k T]
  [Algebra.FiniteType 𝔖.k T] {U V : Opens 𝔅.Z} {x : 𝔖.Display S} {f g : 𝔅.O U}

attribute [-simp] Fintype.sum_sum_type

variable (𝔖 S) in
abbrev Jet : Type := TrivSqZeroExt S (𝔖.Dir → S)

instance : Algebra.FiniteType 𝔖.k (Jet 𝔖 S) :=
  have : Module.Finite S (Jet 𝔖 S) := inferInstanceAs (Module.Finite S (S × (𝔖.Dir → S)))
  .trans (S := S) inferInstance inferInstance

def dir (i : 𝔖.Dir) : Jet 𝔖 S := inr (Pi.single i 1)

omit [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] in
theorem nil_dir (i : 𝔖.Dir) : IsNilpotent (dir i : Jet 𝔖 S) := ⟨2, by simp [sq, dir]⟩

def jet (x : 𝔖.Display S) (o : 𝔅.Over U x) : 𝔅.O U →ₐ[𝔖.k] Jet 𝔖 S := val _ ((o.map (inlAlgHom 𝔖.k S _)).shift dir nil_dir)

def grad (x : 𝔖.Display S) (o : 𝔅.Over U x) : 𝔅.O U →ₗ[𝔖.k] 𝔖.Dir → S := (sndHom S _).restrictScalars _ ∘ₗ (jet x o).toLinearMap

variable (o : 𝔅.Over U x)

theorem map_jet (b : Jet 𝔖 S →ₐ[𝔖.k] T) {a v} (e : b.comp (inlAlgHom 𝔖.k S _) = a) (e' : ∀ i, b (dir i) = v i) (n) (f : 𝔅.O U) :
    b (jet x o f) = val _ ((o.map a).shift v n) f := by
  rw [jet, ← val_map]; simp only [Display.map_shift, Display.map_map, e, e']

theorem fst_jet (f : 𝔅.O U) : (jet x o f).fst = val x o f :=
  (map_jet o (fstHom 𝔖.k S _) (a := .id _ _) (v := 0) rfl (fun _ => rfl) (by simp) f).trans (by simp [Display.shift_eq_self])

theorem val_shift (a : S →ₐ[𝔖.k] T) {v : 𝔖.Dir → T} (sq : ∀ i j, v i * v j = 0) (n) (f : 𝔅.O U) :
    val ((x.map a).shift v n) ((o.map a).shift v n) f = a (val x o f) + ∑ i, a (grad x o f i) * v i := by
  let b : Jet 𝔖 S →ₐ[𝔖.k] T :=
    { toFun z := a z.fst + ∑ i, a (z.snd i) * v i
      map_zero' := by simp
      map_one' := by simp
      map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]; ring
      map_mul' z w := by
        have : (∑ i, a (z.snd i) * v i) * ∑ i, a (w.snd i) * v i = 0 := by simp [Finset.sum_mul_sum, mul_mul_mul_comm _ (v _), sq]
        simp [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; linear_combination -this
      commutes' := by simp [algebraMap_eq_inl'] }
  rw [← map_jet o b (by ext; simp [b]) (by simp [b, dir, Pi.single_apply]), ← fst_jet]; rfl

theorem grad_mul (f g : 𝔅.O U) : grad x o (f * g) = val x o f • grad x o g + val x o g • grad x o f := by simp [grad, fst_jet]

theorem grad_map (a : S →ₐ[𝔖.k] T) (f : 𝔅.O U) (i) : grad (x.map a) (o.map a) f i = a (grad x o f i) := by
  change (jet _ _ f).snd i = _
  simp only [jet, Display.map_map]
  rw [val_shift o _ fun _ _ => inr_mul_inr ..]; simp [dir, snd_sum, Pi.single_apply]

theorem grad_sl {γ} (m : γ ∈ 𝔅.Γ) : grad (γ • x) (o.sl m) = grad x o := by
  simp only [grad, jet, Display.map_sl, Display.shift_sl]; rw [val_sl _ m]

theorem grad_smul (m : f ∈ 𝔅.deg U 0) (h : 𝔖.Gauge S) : grad (h • x) (o.smul h) f ᵥ* tangent h = grad x o f := by
  let a := inlAlgHom 𝔖.k S (𝔖.Dir → S)
  have e : tangent (Gauge.map a h) *ᵥ dir = fun i => inr (tangent h i) := by
    ext <;> simp [tangent_map, mulVec, dotProduct, dir, a, fst_sum, snd_sum, Pi.single_apply]
  obtain ⟨g, k⟩ := (x.map a).shift_smul (Gauge.map a h) (v := dir) (fun _ _ => inr_mul_inr ..) nil_dir (by simp [e])
  have := val_smul ((o.map a).shift dir nil_dir) m g
  simp only [← k, e, ← Display.map_smul, zpow_zero, Units.val_one, one_mul] at this
  rw [val_shift (o.smul h) _ fun _ _ => inr_mul_inr ..] at this
  refine .trans ?_ (congrArg snd this)
  ext; simp [a, snd_sum, vecMul, dotProduct]

@[simp] theorem grad_res (o : 𝔅.Over V x) (l : V ≤ U) (f : 𝔅.O U) : grad x o (res l f) = grad x (o.mono l) f := by simp [grad, jet]

def gradDet (x : 𝔖.Display S) (o : 𝔅.Over U x) : 𝔅.deg U 0 [⋀^Fin 𝔖.d]→ₗ[𝔖.k] S :=
  .compLinearMap ⟨(detRowAlternating (R := S)).toMultilinearMap.restrictScalars _, detRowAlternating.map_eq_zero_of_eq'⟩
    (LinearMap.funLeft _ S 𝔖.number.symm ∘ₗ grad x o ∘ₗ Submodule.subtype _)

theorem gradDet_apply (y) : gradDet x o y = det (.of fun j i => grad x o (y j) (𝔖.number.symm i)) := rfl

theorem exists_jac (y : Fin 𝔖.d → 𝔅.deg U 0) : ∃ f ∈ 𝔅.deg U 1, ∀ (S : Test 𝔖.k) (x : 𝔖.Display S) o, val x o f = gradDet x o y := by
  refine exists_val (φ := fun P => gradDet P.x P.above y) ?_
  rintro S T x z o _ a h γ m rfl
  dsimp only
  have : a (gradDet x o y) = gradDet _ ((o.map a).smul h) y * (tangent h).det := by
    rw [gradDet_apply, gradDet_apply, a.map_det, ← det_submatrix_equiv_self 𝔖.number.symm, ← det_mul]
    congr 1; ext j i
    exact ((grad_map o a ..).symm.trans (congrFun (grad_smul _ (y j).2 h).symm _)).trans (𝔖.number.symm.sum_comp _).symm
  rw [this, zpow_one, mul_comm, mul_assoc, det_tangent_mul_char, mul_one, gradDet_apply, grad_sl _ m]; rfl

variable (U) in
def jac : 𝔅.deg U 0 [⋀^Fin 𝔖.d]→ₗ[𝔖.k] 𝔅.O U := by
  choose r _ e using exists_jac (U := U)
  exact ⟨⟨r, fun _ _ _ _ => ext_val (by simp [e]), fun _ _ _ _ => ext_val (by simp [e])⟩,
    fun y _ _ h n => ext_val (by simp [e, AlternatingMap.map_eq_zero_of_eq _ y h n])⟩

theorem jac_mem (y) : jac U y ∈ 𝔅.deg U 1 := (exists_jac y).choose_spec.1
theorem val_jac (y) : val x o (jac U y) = det (.of fun j i => grad x o (y j) (𝔖.number.symm i)) := (exists_jac y).choose_spec.2 (.of S) x o

attribute [irreducible] jac grad

theorem jac_leibniz (y) (i) (f g : 𝔅.deg U 0) :
    jac U (Function.update y i (f * g)) = f * jac U (Function.update y i g) + g * jac U (Function.update y i f) := by
  refine ext_val fun S x o => ?_
  have e (f : 𝔅.deg U 0) : val x o (jac U (Function.update y i f)) =
      det (updateRow (.of fun j i => grad x o (y j) (𝔖.number.symm i)) i (grad x o f ∘ 𝔖.number.symm)) := by
    rw [val_jac]; congr 1; ext j; by_cases h : j = i <;> simp [h]
  simp only [map_add, map_mul, e, ← det_updateRow_smul, ← det_updateRow_add]
  exact congr(det (updateRow _ i ($(grad_mul o f g) ∘ _)))

def res₀ (l : V ≤ U) : 𝔅.deg U 0 →ₐ[𝔖.k] 𝔅.deg V 0 :=
  ((res l).comp (SetLike.GradeZero.subalgebra (𝔅.deg U)).val).codRestrict (SetLike.GradeZero.subalgebra (𝔅.deg V)) fun f => res_mem l f.2

@[simp] theorem coe_res₀ (l : V ≤ U) (f) : (res₀ l f).1 = res l f := rfl

theorem res_jac (l : V ≤ U) (y) : res l (jac U y) = jac V fun i => res₀ l (y i) := ext_val (by simp [val_jac])

end ArthurParameters.Ambient.Setup.Base
