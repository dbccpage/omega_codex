import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains
open CategoryTheory CategoryTheory.Limits ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule

theorem homologyMap_eq_zero_of_nullAt {R : Type} [CommRing R] {Y : ArtinAllFields.OperatorCalculus.Cx R} (u : Y ⟶ Y) (k : ℤ)
    (h : NullAt u k) : HomologicalComplex.homologyMap u k = 0 := by
  obtain ⟨h₁, h₂, hu⟩ := h
  have hc : HomologicalComplex.cyclesMap u k = (Y.iCycles k ≫ h₁) ≫ Y.toCycles (k - 1) k := by
    rw [← cancel_mono (Y.iCycles k)]
    simp [hu, Preadditive.comp_add]
  rw [← cancel_epi (Y.homologyπ k), HomologicalComplex.homologyπ_naturality, hc, Category.assoc,
    HomologicalComplex.toCycles_comp_homologyπ]
  simp

section patch
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {A : Type} [CommRing A] (x : Sh.StageRingProduct R →+* A)

def coeffEnd {A₀ A₁ : Type} [CommRing A₀] [CommRing A₁] {φ : A₀ →+* A₁} (C : ArtinAllFields.OperatorCalculus.Coeff φ) (Y : ArtinAllFields.OperatorCalculus.Cx A₀) :
    End Y →+* End (C.cx.obj Y) where
  toFun f := C.cx.map f
  map_one' := C.cx.map_id Y
  map_mul' f g := by simp [End.mul_def]
  map_zero' := C.cx.map_zero _ _
  map_add' f g := C.cx.map_add

def patchEndRingHom (Y : ∀ i : Sh.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) : (∀ i, End (Y i)) →+* End ((Sh.patchingFunctor x).obj Y) :=
  (coeffEnd (ArtinAllFields.OperatorCalculus.tens x) (ArtinAllFields.OperatorCalculus.pi Y)).comp (ArtinAllFields.OperatorCalculus.piEnd Y)

theorem patchEndRingHom_apply (Y : ∀ i : Sh.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (u : ∀ i, End (Y i)) :
    patchEndRingHom x Y u = (Sh.patchingFunctor x).map (u : Y ⟶ Y) := rfl

theorem patchEndRingHom_smul_one (Y : ∀ i : Sh.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (c : Sh.StageRingProduct R) :
    patchEndRingHom x Y (fun i => c i • (1 : End (Y i))) = x c • (1 : End ((Sh.patchingFunctor x).obj Y)) := by
  have hpi : ArtinAllFields.OperatorCalculus.piMap (fun i => c i • (1 : End (Y i))) = c • 𝟙 (ArtinAllFields.OperatorCalculus.pi Y) := by
    ext n y
    funext i
    rfl
  change (ArtinAllFields.OperatorCalculus.tens x).cx.map (ArtinAllFields.OperatorCalculus.piMap (fun i => c i • (1 : End (Y i)))) = x c • 𝟙 _
  rw [hpi]
  ext n : 1
  change (ArtinAllFields.OperatorCalculus.tens x).F.map (c • 𝟙 ((ArtinAllFields.OperatorCalculus.pi Y).X n)) = x c • 𝟙 ((ArtinAllFields.OperatorCalculus.tens x).F.obj ((ArtinAllFields.OperatorCalculus.pi Y).X n))
  rw [(ArtinAllFields.OperatorCalculus.tens x).smul, CategoryTheory.Functor.map_id]

theorem nullAt_patchEndRingHom (Y : ∀ i : Sh.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (u : ∀ i, End (Y i)) (k : ℤ)
    (h : ∀ i, NullAt (u i : Y i ⟶ Y i) k) : NullAt (patchEndRingHom x Y u : (Sh.patchingFunctor x).obj Y ⟶ _) k := by
  choose h₁ h₂ hh using h
  refine ⟨(ArtinAllFields.OperatorCalculus.tens x).F.map (ArtinAllFields.OperatorCalculus.piMod.map h₁), (ArtinAllFields.OperatorCalculus.tens x).F.map (ArtinAllFields.OperatorCalculus.piMod.map h₂), ?_⟩
  have e : ArtinAllFields.OperatorCalculus.piMod.map (fun i => (u i).f k) =
      ArtinAllFields.OperatorCalculus.piMod.map (fun i => (Y i).d k (k + 1)) ≫ ArtinAllFields.OperatorCalculus.piMod.map h₂ +
      ArtinAllFields.OperatorCalculus.piMod.map h₁ ≫ ArtinAllFields.OperatorCalculus.piMod.map (fun i => (Y i).d (k - 1) k) := by
    ext y
    funext i
    exact congrArg (fun f => f.hom (y i)) (hh i)
  change (ArtinAllFields.OperatorCalculus.tens x).F.map (ArtinAllFields.OperatorCalculus.piMod.map fun i => (u i).f k) = _
  rw [e, Functor.map_add, Functor.map_comp, Functor.map_comp]
  rfl

theorem lift_toAlg_patchEndRingHom {B I : Type} [CommRing B] [∀ j, Algebra B (R j)] [Algebra B A]
    (hx : ∀ r : B, x (fun i => algebraMap B (R i.1) r) = algebraMap B A r)
    (Y : ∀ i : Sh.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (a : ∀ i, I → End (Y i)) (T : FreeAlgebra B I) :
    FreeAlgebra.lift A (fun t => patchEndRingHom x Y (fun i => a i t)) (toAlg B A I T) =
      patchEndRingHom x Y (fun i => FreeAlgebra.lift (R i.1) (a i) (toAlg B (R i.1) I T)) := by
  induction T using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply B A (FreeAlgebra A I), AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one (algebraMap B A r), ← hx, ← patchEndRingHom_smul_one]
    congr 1
    funext i
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply B (R i.1) (FreeAlgebra (R i.1) I), AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one (algebraMap B (R i.1) r)]
  | grade1 t =>
    simp only [toAlg, FreeAlgebra.lift_ι_apply]
  | mul s t hs ht =>
    rw [map_mul, map_mul, hs, ht, ← map_mul]
    congr 1
    funext i
    rw [map_mul, map_mul]
    rfl
  | add s t hs ht =>
    rw [map_add, map_add, hs, ht, ← map_add]
    congr 1
    funext i
    rw [map_add, map_add]
    rfl

theorem patched_kill {F : Type} [Field F] [CharZero F] (y : Sh.StageRingProduct R →+* F) {B I : Type} [CommRing B]
    [∀ j, Algebra B (R j)] [Algebra B F] (hy : ∀ r : B, y (fun i => algebraMap B (R i.1) r) = algebraMap B F r)
    (Y : ∀ i : Sh.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (a : ∀ i, I → End (Y i)) (T : FreeAlgebra B I) (q m : ℕ) (hq : q ≠ 0)
    (k : ℤ) (hN : ∀ i, NullAt (FreeAlgebra.lift (R i.1) (a i) (toAlg B (R i.1) I ((q : B) ^ m • T)) : Y i ⟶ Y i) k) :
    HomologicalComplex.homologyMap
      (FreeAlgebra.lift F (fun t => patchEndRingHom y Y (fun i => a i t)) (toAlg B F I T) : (Sh.patchingFunctor y).obj Y ⟶ _) k = 0 := by
  have hnull := nullAt_patchEndRingHom y Y _ k hN
  rw [← lift_toAlg_patchEndRingHom y hy Y a] at hnull
  have h0 := homologyMap_eq_zero_of_nullAt _ k hnull
  rw [map_smul, ← algebraMap_smul F, map_smul] at h0
  have hc : algebraMap B F ((q : B) ^ m) ≠ 0 := by
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hq)
  generalize algebraMap B F ((q : B) ^ m) = c at h0 hc
  generalize FreeAlgebra.lift F (fun t => patchEndRingHom y Y (fun i => a i t)) (toAlg B F I T) = u at h0 ⊢
  have e : u = algebraMap F (End ((Sh.patchingFunctor y).obj Y)) c⁻¹ * (c • u) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [e, End.mul_def, HomologicalComplex.homologyMap_comp, h0, zero_comp]
end patch

set_option maxHeartbeats 2000000 in
theorem heckeW_latTw {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K) (S : D.K.Lev) {E : ArtinSoluble.L.PField p}
    (B : Dom E) (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)) (Ws : ∀ j, Rep.{0} (Sh.TruncatedStageRing B.R j) J)
    (xP : Sh.StageRingProduct (Sh.TruncatedStageRing B.R) →+* PadicAlgCl p) (t : FixedTameHeckeIndex S) :
    heckeW 𝔫 S xP (LatTw 𝔫 B J Ws) t = (patchEndRingHom xP (fun i => wildLevelComplex 𝔫 (Sh.TruncatedStageRing B.R i.1) J (Ws i.1))
      (fun i => stageHecke 𝔫 S (Sh.TruncatedStageRing B.R i.1) J (Ws i.1) t) : _) := by
  rfl

theorem s2Patch_holds : S2Patch := by
  intro p _ D 𝔫 S E B b xP hx J Ws T m k hN
  let _ : Algebra B.R (PadicAlgCl p) := b.f.toAlgebra
  have hk := patched_kill xP (fun r => hx r) (fun i => wildLevelComplex 𝔫 (Sh.TruncatedStageRing B.R i.1) J (Ws i.1))
    (fun i => stageHecke 𝔫 S (Sh.TruncatedStageRing B.R i.1) J (Ws i.1)) T p m (Fact.out : p.Prime).ne_zero k (fun i => hN i.1)
  rw [funext (heckeW_latTw 𝔫 S B J Ws xP)]
  exact hk

end ThetaMeasures.EfAuto.CharacteristicZeroChains
