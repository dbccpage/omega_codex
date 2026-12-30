import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LinkedSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualNumberSmoothLocus
open ArtinSoluble ArtinSoluble.CA IsLocalRing TrivSqZeroExt ArtinAllFields.EF
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {R B : Type} [CommRing R] [Algebra O R] [CommRing B] [Algebra O B]

abbrev Dual (B : Type) [CommRing B] : Type := TrivSqZeroExt B B

theorem dual_unit (x : Dual B) : IsUnit x ↔ IsUnit x.fst := isUnit_iff_isUnit_fst

instance dual_local [IsLocalRing B] : IsLocalRing (Dual B) :=
  .of_nonunits_add fun {a b} ha hb => by
    simp only [mem_nonunits_iff, dual_unit, fst_add] at ha hb ⊢
    exact nonunits_add ha hb

instance dual_fst_local : IsLocalHom (fstHom O B B).toRingHom := ⟨fun _ h => (dual_unit _).2 h⟩

instance dual_isCompleteNoetherianLocal [IsCNL B] : IsCNL (Dual B) := by
  refine isCNL_of_finite_of_isLocalRing (inlHom B B) ?_
  let e : (B × B) ≃ₗ[B] Dual B :=
    { toFun x := inl x.1 + inr x.2, invFun x := (x.fst, x.snd),
      map_add' x y := by ext <;> simp, map_smul' r x := by ext <;> simp,
      left_inv x := by ext <;> simp, right_inv x := by ext <;> simp }
  have : Module.Finite B (Dual B) := .equiv e
  exact RingHom.finite_algebraMap.2 this

def dualHom (f : R →ₐ[O] B) {s : Set R} {d : R →ₗ[O] B} (h : d ∈ Tan f s) : R →ₐ[O] Dual B where
  toFun a := inl (f a) + inr (d a)
  map_one' := by
    have e : d 1 = 0 := by simpa using h.1 1 1
    ext <;> simp [e]
  map_mul' a b := by
    ext <;> simp [h.1 a b]
    ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' r := by
    have e : d 1 = 0 := by simpa using h.1 1 1
    have e' : d (algebraMap O R r) = 0 := by rw [Algebra.algebraMap_eq_smul_one, map_smul, e, smul_zero]
    ext <;> simp [e', algebraMap_eq_inl']

variable {f : R →ₐ[O] B} {s : Set R} {d : R →ₗ[O] B} (h : d ∈ Tan f s)

@[simp] theorem fst_dualHom (a : R) : (dualHom f h a).fst = f a := by simp [dualHom]
@[simp] theorem snd_dualHom (a : R) : (dualHom f h a).snd = d a := by simp [dualHom]

theorem dualHom_zero {a : R} (hf : f a = 0) (hd : d a = 0) : dualHom f h a = 0 := by ext <;> simp [hf, hd]

theorem isLocalHom_dual [IsLocalRing R] (H : R →ₐ[O] Dual B) [hf : IsLocalHom f] (e : ∀ a, (H a).fst = f a) : IsLocalHom H :=
  ⟨fun a u => hf.map_nonunit a (e a ▸ (dual_unit _).1 u)⟩

theorem snd_mem_tan (H : R →ₐ[O] Dual B) (e : ∀ a, (H a).fst = f a) (hs : ∀ a ∈ s, H a = 0) :
    ((sndHom B B).restrictScalars O).comp H.toLinearMap ∈ Tan f s := by
  refine ⟨fun a b => ?_, fun a m => ?_⟩
  · show (H (a * b)).snd = f a * (H b).snd + f b * (H a).snd
    rw [map_mul, snd_mul, e, e]
    simp
    ring
  · show (H a).snd = 0
    rw [hs a m, snd_zero]

end ArtinAllFieldsProofs.DualNumberSmoothLocus
