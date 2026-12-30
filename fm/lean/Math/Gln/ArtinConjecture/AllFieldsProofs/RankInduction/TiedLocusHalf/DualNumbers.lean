import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LinkedSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualNumberChain
open ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing
variable {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B] {L : Type} [CommRing L] [Algebra O L]

abbrev TangentDualNumbers (B : Type) : Type := DualNumber B

theorem isUnit_tangentDualNumbers_iff {x : TangentDualNumbers B} : IsUnit x ↔ IsUnit x.fst := TrivSqZeroExt.isUnit_iff_isUnit_fst

theorem isCompleteNoetherianLocal_dualNumber [IsCNL B] : IsCNL (TangentDualNumbers B) := by
  have hfin : Module.Finite B (TangentDualNumbers B) := inferInstanceAs (Module.Finite B (B × B))
  have : IsLocalRing (TangentDualNumbers B) := by
    refine .of_nonunits_add fun x y a b => ?_
    rw [mem_nonunits_iff, isUnit_tangentDualNumbers_iff] at a b ⊢
    rw [TrivSqZeroExt.fst_add]
    exact IsLocalRing.nonunits_add a b
  exact isCNL_of_finite_of_isLocalRing (algebraMap B (TangentDualNumbers B)) (RingHom.finite_algebraMap.2 hfin)

theorem isLocalHom_algebraMap_tangentDualNumbers [IsLocalHom (algebraMap O B)] : IsLocalHom (algebraMap O (TangentDualNumbers B)) :=
  ⟨fun c h => IsLocalHom.map_nonunit (f := algebraMap O B) c (isUnit_tangentDualNumbers_iff.1 h)⟩

variable (O B) in
def du0 : B →ₐ[O] TangentDualNumbers B := TrivSqZeroExt.inlAlgHom O B B
variable (O B) in
def duFst : TangentDualNumbers B →ₐ[O] B := TrivSqZeroExt.fstHom O B B

@[simp] theorem duFst_apply (x : TangentDualNumbers B) : duFst O B x = x.fst := rfl
@[simp] theorem fst_dualInclusion (x : B) : (du0 O B x).fst = x := rfl
@[simp] theorem snd_dualInclusion (x : B) : (du0 O B x).snd = 0 := rfl

def pair (f : L →ₐ[O] B) {s : Set L} {d : L →ₗ[O] B} (h : d ∈ Tan f s) : L →ₐ[O] TangentDualNumbers B :=
  .ofLinearMap
    { toFun := fun x => TrivSqZeroExt.inl (f x) + TrivSqZeroExt.inr (d x)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
    (by
      have e : d 1 = 0 := by have := h.1 1 1; simpa using this
      ext <;> simp [e])
    (fun x y => by ext <;> simp [h.1, mul_comm])

variable (f : L →ₐ[O] B) {s : Set L} {d : L →ₗ[O] B} (h : d ∈ Tan f s)

@[simp] theorem pair_fst (x : L) : (pair f h x).fst = f x := by simp [pair]
@[simp] theorem pair_snd (x : L) : (pair f h x).snd = d x := by simp [pair]
theorem fst_pair : (duFst O B).comp (pair f h) = f := AlgHom.ext fun x => pair_fst f h x
theorem pair_zero {x : L} (a : f x = 0) (b : d x = 0) : pair f h x = 0 := by ext <;> simp [a, b]
theorem isLocalHom_pair [IsLocalHom f] : IsLocalHom (pair f h) :=
  ⟨fun x u => IsLocalHom.map_nonunit (f := f) x (pair_fst f h x ▸ isUnit_tangentDualNumbers_iff.1 u)⟩

def der (Φ : L →ₐ[O] TangentDualNumbers B) : L →ₗ[O] B where
  toFun x := (Φ x).snd
  map_add' x y := by simp
  map_smul' c x := by simp
@[simp] theorem der_apply (Φ : L →ₐ[O] TangentDualNumbers B) (x : L) : der Φ x = (Φ x).snd := rfl
theorem der_mem (Φ : L →ₐ[O] TangentDualNumbers B) (e : ∀ x, (Φ x).fst = f x) (z : ∀ x ∈ s, Φ x = 0) : der Φ ∈ Tan f s :=
  ⟨fun x y => by simp [e, mul_comm], fun x m => by simp [z x m]⟩

def scale (u : B) : TangentDualNumbers B →ₐ[O] TangentDualNumbers B :=
  .ofLinearMap
    { toFun := fun x => TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (u * x.snd)
      map_add' := fun x y => by ext <;> simp [mul_add]
      map_smul' := fun c x => by ext <;> simp }
    (by ext <;> simp) (fun x y => by ext <;> simp <;> ring)
@[simp] theorem scale_fst (u : B) (x : TangentDualNumbers B) : (scale (O := O) u x).fst = x.fst := by simp [scale]
@[simp] theorem scale_snd (u : B) (x : TangentDualNumbers B) : (scale (O := O) u x).snd = u * x.snd := by simp [scale]
theorem scale_scale (u u' : B) : (scale (O := O) u).comp (scale u') = scale (u * u') :=
  AlgHom.ext fun x => by ext <;> simp [mul_assoc]
theorem isLocalHom_scale (u : B) : IsLocalHom (scale (O := O) u) :=
  ⟨fun x h => isUnit_tangentDualNumbers_iff.2 (by simpa using isUnit_tangentDualNumbers_iff.1 h)⟩

theorem isLocalHom_dualInclusion : IsLocalHom (du0 O B) := ⟨fun x h => by simpa using isUnit_tangentDualNumbers_iff.1 h⟩

theorem kills_span {g : Set L} (a : ∀ x ∈ g, f x = 0) (b : ∀ x ∈ g, d x = 0) :
    Ideal.span g ≤ RingHom.ker (pair f h) := Ideal.span_le.2 fun x m => pair_zero f h (a x m) (b x m)

theorem map_inverse {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') [IsLocalHom g] (x : R) :
    g (Ring.inverse x) = Ring.inverse (g x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit, show g ↑u = ↑(Units.map (g : R →* R') u) from rfl, Ring.inverse_unit]; rfl
  · rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ (fun h => hx (IsLocalHom.map_nonunit x h)), map_zero]

end ArtinAllFieldsProofs.DualNumberChain
