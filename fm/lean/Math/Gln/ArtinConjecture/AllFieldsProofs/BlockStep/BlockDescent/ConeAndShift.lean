import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.CohomologyModuloIdeal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A]

theorem comm_ap {Y Y' : Cx A} (f : Y ⟶ Y') (a b : ℤ) (x : Y.X a) : (Y'.d a b).hom ((f.f a).hom x) = (f.f b).hom ((Y.d a b).hom x) :=
  ArtinAllFields.EF.Op.BlockPoles.comm_apply f a b x

theorem d_d_apply_eq_zero (Y : Cx A) (a b c : ℤ) (x : Y.X a) : (Y.d b c).hom ((Y.d a b).hom x) = 0 := ArtinAllFields.EF.Op.BlockPoles.d_d_apply_eq_zero₂ Y a b c x

section Shift
variable (B : Cx A)

abbrev ShiftedTerm (n : ℤ) : Type := ∀ m : {m : ℤ // m = n + 1}, B.X m

def shD (n n' : ℤ) : ShiftedTerm B n →ₗ[A] ShiftedTerm B n' where
  toFun c m := -(B.d (n + 1) m.1).hom (c ⟨n + 1, rfl⟩)
  map_add' c c' := by funext m; simp; abel
  map_smul' a c := by funext m; simp

theorem shiftDifferential_apply (n n' : ℤ) (c : ShiftedTerm B n) (m : {m : ℤ // m = n' + 1}) : shD B n n' c m = -(B.d (n + 1) m.1).hom (c ⟨n + 1, rfl⟩) := rfl

def sh : Cx A where
  X n := ModuleCat.of A (ShiftedTerm B n)
  d n n' := if n' = n + 1 then ModuleCat.ofHom (shD B n n') else 0
  shape n n' h := if_neg (by simpa [eq_comm] using h)
  d_comp_d' n n' n'' h h' := by
    simp only [ComplexShape.up_Rel] at h h'
    subst h h'
    rw [if_pos rfl, if_pos rfl]
    refine ModuleCat.hom_ext (LinearMap.ext fun c => funext fun m => ?_)
    show -(B.d (n + 1 + 1) m.1).hom (-(B.d (n + 1) (n + 1 + 1)).hom (c ⟨n + 1, rfl⟩)) = 0
    rw [map_neg, d_d_apply_eq_zero, neg_zero, neg_zero]

theorem sh_d (n : ℤ) (c : ShiftedTerm B n) (m : {m : ℤ // m = n + 1 + 1}) :
    ((sh B).d n (n + 1)).hom c m = -(B.d (n + 1) m.1).hom (c ⟨n + 1, rfl⟩) := by
  rw [show (sh B).d n (n + 1) = ModuleCat.ofHom (shD B n (n + 1)) from if_pos rfl]; rfl

theorem sh_d' (n : ℤ) : (sh B).d n (n + 1) = ModuleCat.ofHom (shD B n (n + 1)) := if_pos rfl

variable {B} {B' : Cx A}
def shL (f : B ⟶ B') (n : ℤ) : ShiftedTerm B n →ₗ[A] ShiftedTerm B' n where
  toFun c m := (f.f m.1).hom (c m)
  map_add' c c' := by funext m; simp
  map_smul' a c := by funext m; simp

theorem shiftMap_apply (f : B ⟶ B') (n : ℤ) (c : ShiftedTerm B n) (m : {m : ℤ // m = n + 1}) : shL f n c m = (f.f m.1).hom (c m) := rfl

def shMap (f : B ⟶ B') : sh B ⟶ sh B' where
  f n := ModuleCat.ofHom (shL f n)
  comm' n n' h := by
    simp only [ComplexShape.up_Rel] at h; subst h
    rw [sh_d', sh_d']
    refine ModuleCat.hom_ext (LinearMap.ext fun c => funext fun m => ?_)
    show -(B'.d (n + 1) m.1).hom ((f.f (n + 1)).hom (c ⟨n + 1, rfl⟩)) = (f.f m.1).hom (-(B.d (n + 1) m.1).hom (c ⟨n + 1, rfl⟩))
    rw [map_neg, comm_ap]
end Shift

section Cone
variable {B W : Cx A} (i : B ⟶ W)

abbrev ConeTerm₂ (B W : Cx A) (n : ℤ) : Type := ShiftedTerm B n × W.X n

def mappingConeDifferential (n n' : ℤ) (h : n' = n + 1) : ConeTerm₂ B W n →ₗ[A] ConeTerm₂ B W n' where
  toFun c := (fun m => -(B.d (n + 1) m.1).hom (c.1 ⟨n + 1, rfl⟩), (W.d n n').hom c.2 + (i.f n').hom (c.1 ⟨n', h⟩))
  map_add' c c' := Prod.ext (funext fun m => by simp; abel) (by simp; abel)
  map_smul' a c := Prod.ext (funext fun m => by simp) (by simp)

theorem mappingConeDifferential_apply (n n' : ℤ) (h : n' = n + 1) (c : ConeTerm₂ B W n) : mappingConeDifferential i n n' h c =
    (fun (m : {m : ℤ // m = n' + 1}) => -(B.d (n + 1) m.1).hom (c.1 ⟨n + 1, rfl⟩), (W.d n n').hom c.2 + (i.f n').hom (c.1 ⟨n', h⟩)) := rfl

def cone : Cx A where
  X n := ModuleCat.of A (ConeTerm₂ B W n)
  d n n' := if h : n' = n + 1 then ModuleCat.ofHom (mappingConeDifferential i n n' h) else 0
  shape n n' h := dif_neg (by simpa [eq_comm] using h)
  d_comp_d' n n' n'' h h' := by
    simp only [ComplexShape.up_Rel] at h h'
    subst h h'
    rw [dif_pos rfl, dif_pos rfl]
    refine ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · show -(B.d (n + 1 + 1) m.1).hom (-(B.d (n + 1) (n + 1 + 1)).hom (c.1 ⟨n + 1, rfl⟩)) = 0
      rw [map_neg, d_d_apply_eq_zero, neg_zero, neg_zero]
    · show (W.d (n + 1) (n + 1 + 1)).hom ((W.d n (n + 1)).hom c.2 + (i.f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩)) +
        (i.f (n + 1 + 1)).hom (-(B.d (n + 1) (n + 1 + 1)).hom (c.1 ⟨n + 1, rfl⟩)) = 0
      rw [map_add, d_d_apply_eq_zero, comm_ap, map_neg]; abel

theorem cone_d' (n : ℤ) : (cone i).d n (n + 1) = ModuleCat.ofHom (mappingConeDifferential i n (n + 1) rfl) := dif_pos rfl

end Cone

section ConeMaps
variable {B W X B' W' : Cx A} (i : B ⟶ W)

def ι : W ⟶ cone i where
  f n := ModuleCat.ofHom (LinearMap.inr A (ShiftedTerm B n) (W.X n))
  comm' n n' h := by
    simp only [ComplexShape.up_Rel] at h; subst h
    rw [cone_d']
    refine ModuleCat.hom_ext (LinearMap.ext fun w => Prod.ext (funext fun m => ?_) ?_)
    · show -(B.d (n + 1) m.1).hom ((0 : ShiftedTerm B n) ⟨n + 1, rfl⟩) = (0 : ShiftedTerm B (n + 1)) m
      simp
    · show (W.d n (n + 1)).hom w + (i.f (n + 1)).hom ((0 : ShiftedTerm B n) ⟨n + 1, rfl⟩) = (W.d n (n + 1)).hom w
      simp

@[simp] theorem ι_f (n : ℤ) (w : W.X n) : ((ι i).f n).hom w = ((0 : ShiftedTerm B n), w) := rfl

def κ (p : W ⟶ X) (h : i ≫ p = 0) : cone i ⟶ X where
  f n := ModuleCat.ofHom ((p.f n).hom ∘ₗ LinearMap.snd A (ShiftedTerm B n) (W.X n))
  comm' n n' e := by
    simp only [ComplexShape.up_Rel] at e; subst e
    rw [cone_d']
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    show (X.d n (n + 1)).hom ((p.f n).hom c.2) = (p.f (n + 1)).hom ((W.d n (n + 1)).hom c.2 + (i.f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩))
    have k : (p.f (n + 1)).hom ((i.f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩)) = 0 := by
      have := congr((($h).f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩)); simpa using this
    rw [map_add, k, add_zero, comm_ap]

@[simp] theorem κ_f (p : W ⟶ X) (h : i ≫ p = 0) (n : ℤ) (c : ConeTerm₂ B W n) : ((κ i p h).f n).hom c = (p.f n).hom c.2 := rfl

def pr : cone i ⟶ sh B where
  f n := ModuleCat.ofHom (LinearMap.fst A (ShiftedTerm B n) (W.X n))
  comm' n n' e := by
    simp only [ComplexShape.up_Rel] at e; subst e
    rw [cone_d', sh_d']
    rfl

@[simp] theorem coneProj_f_apply (n : ℤ) (c : ConeTerm₂ B W n) : ((pr i).f n).hom c = c.1 := rfl

theorem ι_pr : ι i ≫ pr i = 0 := by ext n w : 3; rfl

variable {i} {i' : B' ⟶ W'}
def coneMap (bm : B ⟶ B') (wm : W ⟶ W') (hc : i ≫ wm = bm ≫ i') : cone i ⟶ cone i' where
  f n := ModuleCat.ofHom ((shL bm n).prodMap (wm.f n).hom)
  comm' n n' e := by
    simp only [ComplexShape.up_Rel] at e; subst e
    rw [cone_d', cone_d']
    refine ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext (funext fun m => ?_) ?_)
    · show -(B'.d (n + 1) m.1).hom ((bm.f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩)) = (bm.f m.1).hom (-(B.d (n + 1) m.1).hom (c.1 ⟨n + 1, rfl⟩))
      rw [map_neg, comm_ap]
    · show (W'.d n (n + 1)).hom ((wm.f n).hom c.2) + (i'.f (n + 1)).hom ((bm.f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩)) =
        (wm.f (n + 1)).hom ((W.d n (n + 1)).hom c.2 + (i.f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩))
      have := congr((($hc).f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩))
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at this
      rw [map_add, this, comm_ap]

@[simp] theorem coneMap_f (bm : B ⟶ B') (wm : W ⟶ W') (hc : i ≫ wm = bm ≫ i') (n : ℤ) (c : ConeTerm₂ B W n) :
    ((coneMap bm wm hc).f n).hom c = (fun m => (bm.f m.1).hom (c.1 m), (wm.f n).hom c.2) := rfl

@[simp] theorem shMap_f (bm : B ⟶ B') (n : ℤ) (c : ShiftedTerm B n) : ((shMap bm).f n).hom c = fun m => (bm.f m.1).hom (c m) := rfl
end ConeMaps

end ArtinAllFieldsProofs.KoszulConeDescent
