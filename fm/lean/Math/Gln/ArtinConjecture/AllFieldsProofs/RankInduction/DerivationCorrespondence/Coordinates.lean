import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DerivationTangentSolutions
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA TrivSqZeroExt IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

theorem coord_val_of (f : ElementCoordinate n → R) (a : ElementCoordinate n) : a.val (ElementCoordinate.of f) = f a := by
  cases a <;> simp [ElementCoordinate.val, ElementCoordinate.of]

theorem coord_val_map (φ : R →+* R') (g : El n R) (a : ElementCoordinate n) : a.val (g.map φ) = φ (a.val g) := by
  cases a <;> simp [ElementCoordinate.val, El.map, Matrix.one_apply, apply_ite φ]

theorem loc_co_of (f : LCo F n → R) (a : LCo F n) : (Loc.of f).co a = f a := by
  rcases a with (_ | _) | _ | _ <;> simp [Loc.co, Par.co, Loc.of, Par.of, coord_val_of]

theorem sol_co_of (f : SCo F n → R) (a : SCo F n) : (Sol.of f).co a = f a := by
  rcases a with _ | _ | _ | _ <;> simp [Sol.co, Sol.of, coord_val_of, loc_co_of]

theorem loc_co_map (φ : R →+* R') (P : Loc F n R) (a : LCo F n) : (P.map φ).co a = φ (P.co a) := by
  rcases a with (_ | _) | _ | _ <;> simp [Loc.co, Par.co, coord_val_map]

theorem sol_co_map (φ : R →+* R') (P : Sol F n R) (a : SCo F n) : (P.map φ).co a = φ (P.co a) := by
  rcases a with _ | _ | _ | _ <;> simp [Sol.co, coord_val_map, loc_co_map]

section linear
variable (d d' : R →+ R')

theorem coord_val_congr_of_map_eq (h1 : d 1 = d' 1) (g : El n R) (h : g.map d = g.map d') (a : ElementCoordinate n) :
    d (a.val g) = d' (a.val g) := by
  cases a with
  | y i k =>
    have := congrArg (fun x : El n R' => x.y i k) h
    simp [El.map] at this
    simp [ElementCoordinate.val, Matrix.one_apply, this, apply_ite d, apply_ite d', h1]
  | e j =>
    have := congrArg (fun x : El n R' => x.e j) h
    simpa [ElementCoordinate.val, El.map] using this

theorem loc_congr (h1 : d 1 = d' 1) (P : Loc F n R) (h : P.map d = P.map d') (a : LCo F n) :
    d (P.co a) = d' (P.co a) := by
  cases a with
  | par a =>
    cases a with
    | w => exact congrArg (fun Q : Loc F n R' => Q.w) h
    | δ v g i =>
      have := congrArg (fun Q : Loc F n R' => Q.δ v g i) h
      simp at this
      simp [Loc.co, Par.co, this, h1]
  | t j => exact congrArg (fun Q : Loc F n R' => Q.t j) h
  | c v g a => exact coord_val_congr_of_map_eq d d' h1 _ (congrArg (fun Q : Loc F n R' => Q.c v g) h) a

theorem sol_congr (h1 : d 1 = d' 1) (P : Sol F n R) (h : P.map d = P.map d') (a : SCo F n) :
    d (P.co a) = d' (P.co a) := by
  cases a with
  | loc a => exact loc_congr d d' h1 _ (congrArg (fun Q : Sol F n R' => Q.toLoc) h) a
  | x g a => exact coord_val_congr_of_map_eq d d' h1 _ (congrArg (fun Q : Sol F n R' => Q.x g) h) a
  | η v i => exact congrArg (fun Q : Sol F n R' => Q.η v i) h
  | j v a => exact coord_val_congr_of_map_eq d d' h1 _ (congrArg (fun Q : Sol F n R' => Q.j v) h) a

end linear

variable {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B]

theorem isUnit_dual_iff {x : DualNumber B} : IsUnit x ↔ IsUnit x.fst :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst

theorem isCNL_dualNumber₂ [IsCNL B] : IsCNL (DualNumber B) := by
  have : IsLocalRing (DualNumber B) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst with h | h
    · exact .inl (isUnit_dual_iff.2 h)
    · exact .inr (isUnit_dual_iff.2 (by simpa using h))
  refine isCNL_of_finite_of_isLocalRing (algebraMap B (DualNumber B)) ?_
  rw [RingHom.finite_algebraMap]
  exact Module.Finite.equiv (M := B × B)
    { toFun := fun x => inl x.1 + inr x.2
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp
      invFun := fun x => (x.fst, x.snd)
      left_inv := fun x => by simp
      right_inv := fun x => by ext <;> simp }

theorem isLocalHom_algebraMap_dual [IsLocalHom (algebraMap O B)] : IsLocalHom (algebraMap O (DualNumber B)) :=
  ⟨fun a h => by simpa [TrivSqZeroExt.algebraMap_eq_inl'] using isUnit_dual_iff.1 h⟩

theorem isLocalHom_algebraMap_of_ser [IsCNL O] {σ : Type} (f : Ser O σ →ₐ[O] B) [IsLocalHom f] :
    IsLocalHom (algebraMap O B) := by
  have := (inferInstance : AnalyticLocalRing O (Ser O σ)).loc
  exact ⟨fun a h => IsLocalHom.map_nonunit (f := algebraMap O (Ser O σ)) a <|
    IsLocalHom.map_nonunit (f := f) _ <| by rw [f.commutes]; exact h⟩

def dualHom {A : Type} [CommRing A] [Algebra O A] (f : A →ₐ[O] B) (d : A →ₗ[O] B)
    (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) : A →ₐ[O] DualNumber B where
  toFun a := inl (f a) + inr (d a)
  map_one' := by
    have h := hd 1 1
    simp at h
    ext <;> simp [h]
  map_mul' a b := by ext <;> simp [hd, mul_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' r := by
    have h := hd 1 1
    simp at h
    have : algebraMap O A r = r • (1 : A) := by simp [Algebra.smul_def]
    ext
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
    · rw [this]; simp [TrivSqZeroExt.algebraMap_eq_inl', h]

theorem dualHom_apply {A : Type} [CommRing A] [Algebra O A] (f : A →ₐ[O] B) (d : A →ₗ[O] B)
    (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) (a : A) : dualHom f d hd a = inl (f a) + inr (d a) := rfl

end ArtinAllFieldsProofs.DerivationTangentSolutions
