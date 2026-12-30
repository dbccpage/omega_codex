import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupHypotheses
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

section Gen
variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R)

theorem opow_zero_succ (i : ℕ) : opow t (0 : Mat n R) (i + 1) = 0 := by
  rw [opow_succ, orderMul_zero]

theorem unipotentInv_one_eq : uinv t (1 : Mat n R) = 1 := by
  simp only [uinv, orderPolyShift, sub_self]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · rintro ⟨i, hi⟩ _ h
    cases i with
    | zero => exact absurd rfl h
    | succ i => simp [opow_zero_succ]
  · simp

theorem uconj_one (g : El n R) : unipotentConj t 1 g = g := by
  have h : (⟨1, 0⟩ : El n R) = 1 := rfl
  simp only [unipotentConj, unipotentInv_one_eq, h, one_groupMul, groupMul_one]

end Gen

section SolMap
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

theorem ECo.val_map {Fn : Type} [FunLike Fn R R'] [RingHomClass Fn R R'] (g : El n R) (f : Fn) (a : ElementCoordinate n) :
    a.val (g.map f) = f (a.val g) := by
  cases a <;> simp [ElementCoordinate.val, Matrix.sub_apply, Matrix.one_apply, apply_ite f]

theorem Sol.co_map {Fn : Type} [FunLike Fn R R'] [RingHomClass Fn R R'] (P : Sol F n R) (f : Fn) (a : SCo F n) :
    (P.map f).co a = f (P.co a) := by
  rcases a with ⟨⟨_ | ⟨v, g, i⟩⟩ | j | ⟨v, g, a⟩⟩ | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩ <;>
    simp [Sol.co, Loc.co, Par.co, Sol.map, Loc.map, Par.map, ECo.val_map]

theorem ECo.of_map {Fn : Type} [FunLike Fn R R'] [RingHomClass Fn R R'] (c : ElementCoordinate n → R) (f : Fn) :
    (ElementCoordinate.of c).map f = ElementCoordinate.of (f ∘ c) := by
  ext i k <;> simp [ElementCoordinate.of, Matrix.one_apply, apply_ite f]

theorem Sol.of_map {Fn : Type} [FunLike Fn R R'] [RingHomClass Fn R R'] (c : SCo F n → R) (f : Fn) :
    (Sol.of c).map f = Sol.of (f ∘ c) := by
  simp only [Sol.of, Sol.map, Loc.map, Par.map, Loc.of, Par.of, ECo.of_map, map_add, map_one]
  rfl

end SolMap

section Frame
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

theorem TwoFlagElement.map_mk0 (f : R →+* R') (y : Mat n R) : El.map f (⟨y, 0⟩ : El n R) = ⟨y.map f, 0⟩ :=
  El.ext rfl (funext fun _ => by simp)

theorem frameSol_map₀ (G : WildPrime D.K → Mat n R) (P : Sol D.K n R) (f : R →+* R') :
    (frameSol G P).map f = frameSol (fun v => (G v).map f) (P.map f) := by
  simp only [frameSol, Sol.map, Loc.map, map_uconj, map_groupMul, TwoFlagElement.map_mk0]

theorem frameSol_map {Fn : Type} [FunLike Fn R R'] [RingHomClass Fn R R'] (G : WildPrime D.K → Mat n R) (P : Sol D.K n R)
    (f : Fn) : (frameSol G P).map f = frameSol (fun v => (G v).map f) (P.map f) :=
  frameSol_map₀ G P (f : R →+* R')

theorem frameSol_one (P : Sol D.K n R) : frameSol (fun _ => (1 : Mat n R)) P = P := by
  have h : (⟨1, 0⟩ : El n R) = 1 := rfl
  simp only [frameSol, uconj_one, h, groupMul_one]

theorem frameMat_map {Fn : Type} [FunLike Fn R R'] [RingHomClass Fn R R'] (k : ℕ) (μ : R) (v : WildPrime D.K) (f : Fn) :
    (frameMat k μ v).map f = frameMat k (f μ) v := by
  ext i l
  simp only [frameMat, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> simp_all [Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, apply_ite f]

theorem frameMat_zero (k : ℕ) (v : WildPrime D.K) : frameMat k (0 : R) v = 1 := by
  ext i l
  simp only [frameMat, zero_smul]
  split_ifs <;> simp

end Frame

section Ser
variable {O σ : Type} [CommRing O]

theorem incl_X (i : σ) : incl O σ (Ser.X O i) = Ser.X O (some i) := by
  apply val_injective
  rw [val_incl, val_X, val_X]
  simp

theorem restr_X_some (i : σ) : restr O σ (Ser.X O (some i)) = Ser.X O i := by
  rw [← incl_X, restr_incl]

def restrA : Ser O (Option σ) →ₐ[O] Ser O σ where
  toRingHom := restr O σ
  commutes' c := by
    show restr O σ (algebraMap O _ c) = _
    rw [← (incl O σ).commutes c, restr_incl]

@[simp] theorem restrA_apply (r : Ser O (Option σ)) : restrA r = restr O σ r := rfl

end Ser
end ArtinAllFieldsProofs.TwoFlagLocus.B
