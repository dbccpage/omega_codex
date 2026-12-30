import Mathlib.CategoryTheory.Shift.Localization
import Mathlib.CategoryTheory.Localization.Bifunctor
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.Statements
section
open CategoryTheory Category
noncomputable section
namespace EtaleDuality.B.LocalizedBifunctorShift
universe v₁ v₂ u₁ u₂
structure ShiftedBifunctorLift (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D] [HasShift C ℤ] [HasShift D ℤ] where
  Q : C ⥤ D
  W : MorphismProperty C
  loc : Q.IsLocalization W
  cid : W.ContainsIdentities
  qc : Q.CommShift ℤ
  T : C ⥤ C ⥤ C
  E : D ⥤ D ⥤ D
  θ : ∀ K L, (E.obj (Q.obj K)).obj (Q.obj L) ≅ Q.obj ((T.obj K).obj L)
  θ₁ : ∀ {K K'} (a : K ⟶ K') L, (E.map (Q.map a)).app _ ≫ (θ K' L).hom = (θ K L).hom ≫ Q.map ((T.map a).app L)
  θ₂ : ∀ K {L L'} (b : L ⟶ L'), (E.obj _).map (Q.map b) ≫ (θ K L').hom = (θ K L).hom ≫ Q.map ((T.obj K).map b)
  cs : ∀ L, (T.flip.obj L).CommShift ℤ
  cn : ∀ {L L'} (b : L ⟶ L'), letI := cs L; letI := cs L'; NatTrans.CommShift (T.flip.map b) ℤ
attribute [instance] ShiftedBifunctorLift.loc ShiftedBifunctorLift.cid ShiftedBifunctorLift.qc ShiftedBifunctorLift.cs ShiftedBifunctorLift.cn
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] [HasShift C ℤ] [HasShift D ℤ] (s : ShiftedBifunctorLift C D)
namespace ShiftedBifunctorLift
abbrev lhs (n : ℤ) : C ⥤ C ⥤ D := shiftFunctor C n ⋙ s.T ⋙ (Functor.whiskeringRight C C D).obj s.Q
abbrev rhs (n : ℤ) : C ⥤ C ⥤ D := s.T ⋙ (Functor.whiskeringRight C C D).obj (s.Q ⋙ shiftFunctor D n)
abbrev lhs' (n : ℤ) : D ⥤ D ⥤ D := shiftFunctor D n ⋙ s.E
abbrev rhs' (n : ℤ) : D ⥤ D ⥤ D := s.E ⋙ (Functor.whiskeringRight D D D).obj (shiftFunctor D n)

def ΦC (n : ℤ) : s.lhs n ≅ s.rhs n :=
  NatIso.ofComponents (fun K => NatIso.ofComponents
    (fun L => s.Q.mapIso (((s.T.flip.obj L).commShiftIso n).app K) ≪≫ (s.Q.commShiftIso n).app ((s.T.obj K).obj L))
    (fun {L L'} b => by
      have h := congr_app (NatTrans.shift_comm (s.T.flip.map b) n) K
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
      have h2 := (s.Q.commShiftIso n).hom.naturality ((s.T.obj K).map b)
      dsimp at h h2 ⊢
      rw [← Functor.map_comp_assoc, ← h, Functor.map_comp_assoc, h2, assoc]))
    (fun {K K'} a => by
      ext L
      have h := Functor.commShiftIso_hom_naturality (s.T.flip.obj L) a n
      have h2 := (s.Q.commShiftIso n).hom.naturality ((s.T.map a).app L)
      dsimp at h h2 ⊢
      rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, h2, assoc])

def liftingIsoShiftFirst (n : ℤ) : (((Functor.whiskeringLeft₂ D).obj s.Q).obj s.Q).obj (s.lhs' n) ≅ s.lhs n :=
  NatIso.ofComponents (fun K => NatIso.ofComponents
    (fun L => (s.E.mapIso ((s.Q.commShiftIso n).symm.app K)).app (s.Q.obj L) ≪≫ s.θ (K⟦n⟧) L)
    (fun {L L'} b => by
      have h := s.θ₂ (K⟦n⟧) b
      dsimp at h ⊢
      rw [assoc, ← h, NatTrans.naturality_assoc]))
    (fun {K K'} a => by
      ext L
      have h := s.θ₁ (a⟦n⟧') L
      have h2 := (s.Q.commShiftIso n).inv.naturality a
      dsimp at h h2 ⊢
      rw [assoc, ← h, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp, h2])
def liftingIsoShiftAfter (n : ℤ) : (((Functor.whiskeringLeft₂ D).obj s.Q).obj s.Q).obj (s.rhs' n) ≅ s.rhs n :=
  NatIso.ofComponents (fun K => NatIso.ofComponents
    (fun L => (shiftFunctor D n).mapIso (s.θ K L))
    (fun {L L'} b => by
      have h := s.θ₂ K b
      dsimp at h ⊢
      rw [← Functor.map_comp, ← Functor.map_comp, h]))
    (fun {K K'} a => by
      ext L
      have h := s.θ₁ a L
      dsimp at h ⊢
      rw [← Functor.map_comp, ← Functor.map_comp, h])
instance liftL (n : ℤ) : Localization.Lifting₂ s.Q s.Q s.W s.W (s.lhs n) (s.lhs' n) := ⟨s.liftingIsoShiftFirst n⟩
instance liftR (n : ℤ) : Localization.Lifting₂ s.Q s.Q s.W s.W (s.rhs n) (s.rhs' n) := ⟨s.liftingIsoShiftAfter n⟩

def Φ (n : ℤ) : s.lhs' n ≅ s.rhs' n :=
  Localization.lift₂NatIso s.Q s.Q s.W s.W (s.lhs n) (s.rhs n) _ _ (s.ΦC n)

theorem bifunctorShiftIso_app_localization (n : ℤ) (K L : C) : ((s.Φ n).hom.app (s.Q.obj K)).app (s.Q.obj L) ≫ (s.θ K L).hom⟦n⟧' =
    (s.E.map ((s.Q.commShiftIso n).inv.app K)).app (s.Q.obj L) ≫ (s.θ (K⟦n⟧) L).hom ≫
      s.Q.map (((s.T.flip.obj L).commShiftIso n).hom.app K) ≫ (s.Q.commShiftIso n).hom.app ((s.T.obj K).obj L) := by
  have h2 : ((s.liftingIsoShiftAfter n).inv.app K).app L ≫ ((s.liftingIsoShiftAfter n).hom.app K).app L = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, Iso.inv_hom_id]; rfl
  show ((Localization.lift₂NatTrans s.Q s.Q s.W s.W (s.lhs n) (s.rhs n) (s.lhs' n) (s.rhs' n) (s.ΦC n).hom).app _).app _ ≫
    ((s.liftingIsoShiftAfter n).hom.app K).app L = _
  rw [Localization.lift₂NatTrans_app_app]
  simp only [assoc]
  change _ ≫ _ ≫ ((s.liftingIsoShiftAfter n).inv.app K).app L ≫ _ = _
  rw [h2, comp_id]
  simp [liftingIsoShiftFirst, ΦC, Localization.Lifting₂.iso]

def fΦ (n : ℤ) (L : D) : shiftFunctor D n ⋙ s.E.flip.obj L ≅ s.E.flip.obj L ⋙ shiftFunctor D n :=
  NatIso.ofComponents (fun K => ((s.Φ n).app K).app L)
    (fun a => congr_app ((s.Φ n).hom.naturality a) L)

theorem fΦ_nat (n : ℤ) {L L' : D} (b : L ⟶ L') (K : D) :
    (s.E.flip.map b).app (K⟦n⟧) ≫ (s.fΦ n L').hom.app K = (s.fΦ n L).hom.app K ≫ ((s.E.flip.map b).app K)⟦n⟧' :=
  ((s.Φ n).hom.app K).naturality b

def iso₀ (L : C) : s.Q ⋙ s.E.flip.obj (s.Q.obj L) ≅ s.T.flip.obj L ⋙ s.Q :=
  NatIso.ofComponents (fun K => s.θ K L) (fun a => s.θ₁ a L)
instance lift₀ (L : C) : Localization.Lifting s.Q s.W (s.T.flip.obj L ⋙ s.Q) (s.E.flip.obj (s.Q.obj L)) := ⟨s.iso₀ L⟩
abbrev cs₀ (L : C) : (s.E.flip.obj (s.Q.obj L)).CommShift ℤ :=
  Functor.commShiftOfLocalization s.Q s.W ℤ (s.T.flip.obj L ⋙ s.Q) (s.E.flip.obj (s.Q.obj L))

theorem fΦ_Q (n : ℤ) (L : C) : s.fΦ n (s.Q.obj L) = (s.cs₀ L).commShiftIso n := by
  let _ := s.cs₀ L
  ext1
  apply Localization.natTrans_ext s.Q s.W
  intro K
  have h := s.bifunctorShiftIso_app_localization n K L
  rw [Functor.commShiftOfLocalization_iso_hom_app, Functor.commShiftIso_comp_hom_app]
  show ((s.Φ n).hom.app _).app _ = (s.E.map _).app _ ≫ (s.θ _ L).hom ≫ (s.Q.map _ ≫ _) ≫ (s.θ K L).inv⟦n⟧'
  rw [← cancel_mono ((s.θ K L).hom⟦n⟧'), h]
  simp only [assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, comp_id]
  rfl

instance : s.Q.EssSurj := Localization.essSurj s.Q s.W
abbrev flipObjCommShift (L : D) : (s.E.flip.obj L).CommShift ℤ :=
  letI := s.cs₀ (s.Q.objPreimage L)
  Functor.CommShift.ofIso (s.E.flip.mapIso (s.Q.objObjPreimageIso L)) ℤ

theorem fΦ_eq (n : ℤ) (L : D) : s.fΦ n L = (s.flipObjCommShift L).commShiftIso n := by
  let _ := s.cs₀ (s.Q.objPreimage L)
  ext K
  rw [Functor.CommShift.ofIso_commShiftIso_hom_app, ← s.fΦ_Q, Functor.mapIso_inv, Functor.mapIso_hom,
    ← s.fΦ_nat n (s.Q.objObjPreimageIso L).hom K, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
  simp

@[instance_reducible] def cs' (L : D) : (s.E.flip.obj L).CommShift ℤ where
  commShiftIso n := s.fΦ n L
  commShiftIso_zero := by
    let _ := s.flipObjCommShift L
    rw [s.fΦ_eq]; exact Functor.CommShift.commShiftIso_zero _ _
  commShiftIso_add a b := by
    let _ := s.flipObjCommShift L
    rw [s.fΦ_eq (a + b), s.fΦ_eq a, s.fΦ_eq b]; exact Functor.CommShift.commShiftIso_add _ _ _

theorem cs'_iso (n : ℤ) (L : D) : (letI := s.cs' L; (s.E.flip.obj L).commShiftIso n) = s.fΦ n L := rfl

theorem cn' {L L' : D} (b : L ⟶ L') : letI := s.cs' L; letI := s.cs' L'; NatTrans.CommShift (s.E.flip.map b) ℤ := by
  let _ := s.cs' L; let _ := s.cs' L'
  refine ⟨fun n => ?_⟩
  ext K
  exact (s.fΦ_nat n b K).symm

theorem bifunctorShiftIso_naturality_left (n : ℤ) (L : D) {K K' : D} (a : K ⟶ K') :
    (s.E.map (a⟦n⟧')).app L ≫ (s.fΦ n L).hom.app K' = (s.fΦ n L).hom.app K ≫ ((s.E.map a).app L)⟦n⟧' :=
  (s.fΦ n L).hom.naturality a

theorem ext₂ {Z : Type*} [Category* Z] {F G : D ⥤ D ⥤ Z}
    (φ ψ : ∀ K L, (F.obj K).obj L ⟶ (G.obj K).obj L)
    (hp₁ : ∀ {K K'} (a : K ⟶ K') L, (F.map a).app L ≫ φ K' L = φ K L ≫ (G.map a).app L)
    (hp₂ : ∀ K {L L'} (b : L ⟶ L'), (F.obj K).map b ≫ φ K L' = φ K L ≫ (G.obj K).map b)
    (hq₁ : ∀ {K K'} (a : K ⟶ K') L, (F.map a).app L ≫ ψ K' L = ψ K L ≫ (G.map a).app L)
    (hq₂ : ∀ K {L L'} (b : L ⟶ L'), (F.obj K).map b ≫ ψ K L' = ψ K L ≫ (G.obj K).map b)
    (h : ∀ K L : C, φ (s.Q.obj K) (s.Q.obj L) = ψ (s.Q.obj K) (s.Q.obj L)) (K L : D) : φ K L = ψ K L := by
  let τ : F ⟶ G := NatTrans.mk (fun K => NatTrans.mk (fun L => φ K L) (fun _ _ b => hp₂ K b))
    (fun _ _ a => by ext L; exact hp₁ a L)
  let τb : F ⟶ G := NatTrans.mk (fun K => NatTrans.mk (fun L => ψ K L) (fun _ _ b => hq₂ K b))
    (fun _ _ a => by ext L; exact hq₁ a L)
  have e : τ = τb := Localization.natTrans₂_ext s.Q s.Q s.W s.W (fun K L => h K L)
  exact congr_app (congr_app e K) L

theorem ρ_abs (O : C) (ρ : ∀ K, (s.T.obj K).obj O ≅ K) (ρ' : ∀ K, (s.E.obj K).obj (s.Q.obj O) ≅ K)
    (hn : ∀ {A B} (g : A ⟶ B), (s.E.map g).app _ ≫ (ρ' B).hom = (ρ' A).hom ≫ g)
    (hρ : ∀ K, (ρ' (s.Q.obj K)).hom = (s.θ K O).hom ≫ s.Q.map (ρ K).hom)
    (hc : ∀ K (n : ℤ), ((s.T.flip.obj O).commShiftIso n).hom.app K ≫ (ρ K).hom⟦n⟧' = (ρ (K⟦n⟧)).hom) (K : D) (n : ℤ) :
    (s.fΦ n (s.Q.obj O)).hom.app K ≫ (ρ' K).hom⟦n⟧' = (ρ' (K⟦n⟧)).hom := by
  let ρN : s.E.flip.obj (s.Q.obj O) ⟶ 𝟭 D := { app := fun K => (ρ' K).hom, naturality := fun _ _ g => hn g }
  have e : (s.fΦ n (s.Q.obj O)).hom ≫ Functor.whiskerRight ρN (shiftFunctor D n) =
      Functor.whiskerLeft (shiftFunctor D n) ρN ≫ (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv := by
    apply Localization.natTrans_ext s.Q s.W
    intro K
    have h := s.bifunctorShiftIso_app_localization n K O
    have q := (s.Q.commShiftIso n).hom.naturality (ρ K).hom
    have m := hn ((s.Q.commShiftIso n).inv.app K)
    have c := congrArg s.Q.map (hc K n)
    dsimp at h q m c ⊢
    simp only [ρN, hρ, comp_id, Functor.map_comp] at *
    show ((s.Φ n).hom.app _).app _ ≫ _ ≫ _ = _
    rw [reassoc_of% h, ← q, reassoc_of% c, reassoc_of% m, Iso.inv_hom_id_app]
    exact comp_id _
  simpa [ρN] using congr_app e K

end ShiftedBifunctorLift
end EtaleDuality.B.LocalizedBifunctorShift
end
end
section
open CategoryTheory Category
noncomputable section
namespace EtaleDuality.B.LocalizedBifunctorMonoidal
open LocalizedBifunctorShift
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C₁ : Type u₁} {D₁ : Type u₂} {C₂ : Type u₃} {D₂ : Type u₄} [Category.{v₁} C₁] [Category.{v₂} D₁]
  [Category.{v₃} C₂] [Category.{v₄} D₂] [HasShift C₁ ℤ] [HasShift D₁ ℤ] [HasShift C₂ ℤ] [HasShift D₂ ℤ]
structure PullbackLiftComparison (s : ShiftedBifunctorLift C₁ D₁) (t : ShiftedBifunctorLift C₂ D₂) where
  P : C₁ ⥤ C₂
  P' : D₁ ⥤ D₂
  [pc : P.CommShift ℤ]
  [pd : P'.CommShift ℤ]
  g : s.Q ⋙ P' ≅ P ⋙ t.Q
  gc : NatTrans.CommShift g.hom ℤ
  μ : ∀ K L, P.obj ((s.T.obj K).obj L) ≅ (t.T.obj (P.obj K)).obj (P.obj L)
  μ' : ∀ K L, P'.obj ((s.E.obj K).obj L) ≅ (t.E.obj (P'.obj K)).obj (P'.obj L)
  n₁ : ∀ {K K'} (a : K ⟶ K') L, P'.map ((s.E.map a).app L) ≫ (μ' K' L).hom = (μ' K L).hom ≫ (t.E.map (P'.map a)).app _
  n₂ : ∀ K {L L'} (b : L ⟶ L'), P'.map ((s.E.obj K).map b) ≫ (μ' K L').hom = (μ' K L).hom ≫ (t.E.obj _).map (P'.map b)
  hμ : ∀ K L, (μ' (s.Q.obj K) (s.Q.obj L)).hom ≫ (t.E.map (g.hom.app K)).app _ ≫ (t.E.obj _).map (g.hom.app L) ≫
    (t.θ (P.obj K) (P.obj L)).hom = P'.map (s.θ K L).hom ≫ g.hom.app _ ≫ t.Q.map (μ K L).hom
  hc : ∀ K L (n : ℤ), P.map (((s.T.flip.obj L).commShiftIso n).hom.app K) ≫ (P.commShiftIso n).hom.app _ ≫ (μ K L).hom⟦n⟧' =
    (μ (K⟦n⟧) L).hom ≫ (t.T.map ((P.commShiftIso n).hom.app K)).app _ ≫ ((t.T.flip.obj (P.obj L)).commShiftIso n).hom.app _
attribute [instance] PullbackLiftComparison.pc PullbackLiftComparison.pd PullbackLiftComparison.gc
variable {s : ShiftedBifunctorLift C₁ D₁} {t : ShiftedBifunctorLift C₂ D₂} (m : PullbackLiftComparison s t)
namespace PullbackLiftComparison
variable (n : ℤ) (K L : C₁)

theorem g_sh (K : C₁) : m.P'.map ((s.Q.commShiftIso n).hom.app K) ≫ (m.P'.commShiftIso n).hom.app _ ≫ (m.g.hom.app K)⟦n⟧' =
    m.g.hom.app (K⟦n⟧) ≫ t.Q.map ((m.P.commShiftIso n).hom.app K) ≫ (t.Q.commShiftIso n).hom.app _ := by
  have h := congr_app (NatTrans.shift_comm m.g.hom n) K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app, assoc] at h
  exact h

abbrev J : (t.E.obj (m.P'.obj (s.Q.obj K))).obj (m.P'.obj (s.Q.obj L)) ≅ t.Q.obj ((t.T.obj (m.P.obj K)).obj (m.P.obj L)) :=
  (t.E.mapIso (m.g.app K)).app _ ≪≫ (t.E.obj _).mapIso (m.g.app L) ≪≫ t.θ (m.P.obj K) (m.P.obj L)

theorem left₁ : m.P'.map ((s.fΦ n (s.Q.obj L)).hom.app (s.Q.obj K)) ≫ (m.P'.commShiftIso n).hom.app _ ≫
      (m.μ' (s.Q.obj K) (s.Q.obj L)).hom⟦n⟧' ≫ (m.J K L).hom⟦n⟧' =
    m.P'.map ((s.E.map ((s.Q.commShiftIso n).inv.app K)).app (s.Q.obj L)) ≫ m.P'.map (s.θ (K⟦n⟧) L).hom ≫
      m.g.hom.app _ ≫ t.Q.map (m.μ (K⟦n⟧) L).hom ≫ t.Q.map ((t.T.map ((m.P.commShiftIso n).hom.app K)).app _) ≫
      t.Q.map (((t.T.flip.obj (m.P.obj L)).commShiftIso n).hom.app _) ≫ (t.Q.commShiftIso n).hom.app _ := by
  have A := congrArg (fun x => x⟦n⟧') (m.hμ K L)
  have B := (m.P'.commShiftIso n).hom.naturality (s.θ K L).hom
  have Cc := congrArg m.P'.map (s.bifunctorShiftIso_app_localization n K L)
  have G := m.g_sh n ((s.T.obj K).obj L)
  have Dd := (t.Q.commShiftIso n).hom.naturality (m.μ K L).hom
  have Ee := m.g.hom.naturality (((s.T.flip.obj L).commShiftIso n).hom.app K)
  have H := congrArg t.Q.map (m.hc K L n)
  simp only [Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom] at A Cc H G ⊢
  dsimp at A B Cc G Dd Ee H ⊢
  have r : (s.fΦ n (s.Q.obj L)).hom.app (s.Q.obj K) = ((s.Φ n).hom.app _).app _ := rfl
  rw [A, ← reassoc_of% B, r, reassoc_of% Cc, reassoc_of% G, ← Dd, reassoc_of% Ee, reassoc_of% H]

theorem x_eq : m.P'.map ((s.Q.commShiftIso n).inv.app K) ≫ m.g.hom.app (K⟦n⟧) ≫ t.Q.map ((m.P.commShiftIso n).hom.app K) =
    (m.P'.commShiftIso n).hom.app _ ≫ (m.g.hom.app K)⟦n⟧' ≫ (t.Q.commShiftIso n).inv.app _ := by
  have G := m.g_sh n K
  rw [← cancel_mono ((t.Q.commShiftIso n).hom.app (m.P.obj K))]
  simp only [assoc, Iso.inv_hom_id_app]
  dsimp at G ⊢
  rw [comp_id, ← G, ← Functor.map_comp_assoc]
  erw [Iso.inv_hom_id_app]
  simp

theorem left₂ : m.P'.map ((s.E.map ((s.Q.commShiftIso n).inv.app K)).app (s.Q.obj L)) ≫ m.P'.map (s.θ (K⟦n⟧) L).hom ≫
      m.g.hom.app _ ≫ t.Q.map (m.μ (K⟦n⟧) L).hom ≫ t.Q.map ((t.T.map ((m.P.commShiftIso n).hom.app K)).app _) ≫
      t.Q.map (((t.T.flip.obj (m.P.obj L)).commShiftIso n).hom.app _) ≫ (t.Q.commShiftIso n).hom.app _ =
    (m.μ' ((s.Q.obj K)⟦n⟧) (s.Q.obj L)).hom ≫
      (t.E.map (m.P'.map ((s.Q.commShiftIso n).inv.app K) ≫ m.g.hom.app (K⟦n⟧) ≫ t.Q.map ((m.P.commShiftIso n).hom.app K))).app _ ≫
      (t.E.obj _).map (m.g.hom.app L) ≫ (t.θ _ _).hom ≫
      t.Q.map (((t.T.flip.obj (m.P.obj L)).commShiftIso n).hom.app _) ≫ (t.Q.commShiftIso n).hom.app _ := by
  have M := m.hμ (K⟦n⟧) L
  have N := m.n₁ ((s.Q.commShiftIso n).inv.app K) (s.Q.obj L)
  have Th := t.θ₁ ((m.P.commShiftIso n).hom.app K) (m.P.obj L)
  dsimp at M N Th ⊢
  have I := (t.E.map (t.Q.map ((m.P.commShiftIso n).hom.app K))).naturality (m.g.hom.app L)
  dsimp at I
  rw [← reassoc_of% M, reassoc_of% N, ← reassoc_of% Th, reassoc_of% I]
  simp only [Functor.map_comp, NatTrans.comp_app, assoc]

theorem right₁ : (m.μ' ((s.Q.obj K)⟦n⟧) (s.Q.obj L)).hom ≫ (t.E.map ((m.P'.commShiftIso n).hom.app _)).app _ ≫
      (t.fΦ n (m.P'.obj (s.Q.obj L))).hom.app _ ≫ (m.J K L).hom⟦n⟧' =
    (m.μ' ((s.Q.obj K)⟦n⟧) (s.Q.obj L)).hom ≫
      (t.E.map ((m.P'.commShiftIso n).hom.app _ ≫ (m.g.hom.app K)⟦n⟧' ≫ (t.Q.commShiftIso n).inv.app _)).app _ ≫
      (t.E.obj _).map (m.g.hom.app L) ≫ (t.θ _ _).hom ≫
      t.Q.map (((t.T.flip.obj (m.P.obj L)).commShiftIso n).hom.app _) ≫ (t.Q.commShiftIso n).hom.app _ := by
  have A := t.bifunctorShiftIso_naturality_left n (m.P'.obj (s.Q.obj L)) (m.g.hom.app K)
  have B := t.fΦ_nat n (m.g.hom.app L) (t.Q.obj (m.P.obj K))
  have Cc := t.bifunctorShiftIso_app_localization n (m.P.obj K) (m.P.obj L)
  simp only [Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, assoc, NatTrans.comp_app]
  dsimp at A B Cc ⊢
  have I := (t.E.map ((t.Q.commShiftIso n).inv.app (m.P.obj K))).naturality (m.g.hom.app L)
  have r : (t.fΦ n (t.Q.obj (m.P.obj L))).hom.app (t.Q.obj (m.P.obj K)) = ((t.Φ n).hom.app _).app _ := rfl
  dsimp at I
  rw [← reassoc_of% A, ← reassoc_of% B, r, Cc, reassoc_of% I]

theorem cs_μ (K L : D₁) : m.P'.map ((s.fΦ n L).hom.app K) ≫ (m.P'.commShiftIso n).hom.app _ ≫ (m.μ' K L).hom⟦n⟧' =
    (m.μ' (K⟦n⟧) L).hom ≫ (t.E.map ((m.P'.commShiftIso n).hom.app K)).app _ ≫ (t.fΦ n (m.P'.obj L)).hom.app _ := by
  refine s.ext₂ (F := shiftFunctor D₁ n ⋙ s.E ⋙ (Functor.whiskeringRight _ _ _).obj m.P')
    (G := m.P' ⋙ t.E ⋙ (Functor.whiskeringLeft _ _ _).obj m.P' ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor D₂ n))
    (fun K L => m.P'.map ((s.fΦ n L).hom.app K) ≫ (m.P'.commShiftIso n).hom.app _ ≫ (m.μ' K L).hom⟦n⟧')
    (fun K L => (m.μ' (K⟦n⟧) L).hom ≫ (t.E.map ((m.P'.commShiftIso n).hom.app K)).app _ ≫ (t.fΦ n (m.P'.obj L)).hom.app _)
    ?_ ?_ ?_ ?_ ?_ K L
  · intro K K' a L
    have Pn := (m.P'.commShiftIso n).hom.naturality ((s.E.map a).app L)
    have N := congrArg (fun x => x⟦n⟧') (m.n₁ a L)
    simp only [Functor.map_comp] at N
    dsimp at Pn N ⊢
    rw [← Functor.map_comp_assoc]
    erw [s.bifunctorShiftIso_naturality_left n L a]
    rw [Functor.map_comp_assoc, reassoc_of% Pn, N]
    simp only [assoc]
  · intro K L L' b
    have Pn := (m.P'.commShiftIso n).hom.naturality (((s.E.obj K).map b))
    have N := congrArg (fun x => x⟦n⟧') (m.n₂ K b)
    have F := s.fΦ_nat n b K
    simp only [Functor.map_comp] at N
    dsimp at Pn N F ⊢
    rw [← Functor.map_comp_assoc, F, Functor.map_comp_assoc, reassoc_of% Pn, N]
    simp only [assoc]
  · intro K K' a L
    have N := m.n₁ (a⟦n⟧') L
    have Pn := (m.P'.commShiftIso n).hom.naturality a
    have F := t.bifunctorShiftIso_naturality_left n (m.P'.obj L) (m.P'.map a)
    dsimp at Pn N F ⊢
    rw [reassoc_of% N, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Pn, Functor.map_comp, NatTrans.comp_app_assoc, F]
    simp only [assoc]
  · intro K L L' b
    have N := m.n₂ (K⟦n⟧) b
    have F := t.fΦ_nat n (m.P'.map b) (m.P'.obj K)
    have I := (t.E.map ((m.P'.commShiftIso n).hom.app K)).naturality (m.P'.map b)
    dsimp at N F I ⊢
    rw [reassoc_of% N, reassoc_of% I, F]
    simp only [assoc]
  · intro K L
    rw [← cancel_mono ((m.J K L).hom⟦n⟧')]
    simp only [assoc]
    rw [left₁, left₂, right₁, x_eq]
    rfl

end PullbackLiftComparison
end EtaleDuality.B.LocalizedBifunctorMonoidal
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleDuality.B
namespace EpiOfLifting
variable {C : Type*} [Category* C] [Abelian C]

theorem epi_of_lift {Y Z : CochainComplex C ℤ} (ρ : Y ⟶ Z)
    (h : ∀ W : CochainComplex C ℤ, Nonempty (Homotopy (𝟙 W) 0) → ∀ g : W ⟶ Z, ∃ l, l ≫ ρ = g) : Epi ρ := by
  let K := Z⟦(-1 : ℤ)⟧
  let m : CochainComplex.mappingCone (𝟙 K) ⟶ K⟦(1 : ℤ)⟧ := (CochainComplex.mappingCone.triangle (𝟙 K)).mor₃
  have hf : ∀ n, Epi (m.f n) := fun n => by
    have e := CochainComplex.mappingCone.inl_v_triangle_mor₃_f (𝟙 K) (n + 1) n (by omega)
    have s : IsSplitEpi (m.f n) :=
      ⟨⟨⟨-(K.shiftFunctorObjXIso 1 n (n + 1) (by omega)).hom ≫
        (CochainComplex.mappingCone.inl (𝟙 K)).v (n + 1) n (by omega), by
          erw [Preadditive.neg_comp, Category.assoc, e]
          simp only [Iso.hom_inv_id, Preadditive.comp_neg, neg_neg]⟩⟩⟩
    exact s.epi
  have : Epi m := HomologicalComplex.epi_of_epi_f _ hf
  let i : K⟦(1 : ℤ)⟧ ≅ Z := (shiftFunctorCompIsoId (CochainComplex C ℤ) (-1 : ℤ) 1 (by simp)).app Z
  obtain ⟨l, hl⟩ := h _ ⟨CochainComplex.mappingCone.homotopyToZeroOfId K⟩ (m ≫ i.hom)
  refine ⟨fun g₁ g₂ w => ?_⟩
  have h1 : m ≫ (i.hom ≫ g₁) = m ≫ (i.hom ≫ g₂) := by
    rw [← Category.assoc, ← Category.assoc, ← hl, Category.assoc, Category.assoc, w]
  have h2 := (cancel_epi m).1 h1
  simpa using congrArg (fun t => i.inv ≫ t) h2

end EpiOfLifting
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DerivedTensorUnitor
open QuasiIsoLocalizationExt
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

abbrev whiskerLocalization (X : SmallScheme₂) := (Functor.whiskeringRight (Ch Λ X) (Ch Λ X) (D Λ X)).obj (SheafDerivedLocalization Λ X)

def isoE (X : SmallScheme₂) : (((Functor.whiskeringLeft₂ (D Λ X)).obj (SheafDerivedLocalization Λ X)).obj (SheafDerivedLocalization Λ X)).obj (e.E X) ≅ T X ⋙ whiskerLocalization X :=
  NatIso.ofComponents (fun K => NatIso.ofComponents (fun L => e.θ K L) (fun b => e.θ₂ K b))
    (fun a => by ext L; exact e.θ₁ a L)
instance liftE (X : SmallScheme₂) : Localization.Lifting₂ (SheafDerivedLocalization Λ X) (SheafDerivedLocalization Λ X) (SheafQuasiIso X) (SheafQuasiIso X) (T X ⋙ whiskerLocalization X) (e.E X) := ⟨isoE e X⟩
def flipLiftingIso (X : SmallScheme₂) : (((Functor.whiskeringLeft₂ (D Λ X)).obj (SheafDerivedLocalization Λ X)).obj (SheafDerivedLocalization Λ X)).obj (e.E X).flip ≅
    (T X).flip ⋙ whiskerLocalization X :=
  NatIso.ofComponents (fun K => NatIso.ofComponents (fun L => e.θ L K) (fun b => e.θ₁ b K))
    (fun a => by ext L; exact e.θ₂ L a)
instance lifting_flip (X : SmallScheme₂) : Localization.Lifting₂ (SheafDerivedLocalization Λ X) (SheafDerivedLocalization Λ X) (SheafQuasiIso X) (SheafQuasiIso X) ((T X).flip ⋙ whiskerLocalization X) (e.E X).flip :=
  ⟨flipLiftingIso e X⟩

theorem β_nat₁ {X : SmallScheme₂} {K K' : Ch Λ X} (a : K ⟶ K') (L : Ch Λ X) :
    ((T X).map a).app L ≫ c.β K' L = c.β K L ≫ ((T X).obj L).map a := by
  simpa using c.β_nat a (𝟙 L)
theorem β_nat₂ {X : SmallScheme₂} (K : Ch Λ X) {L L' : Ch Λ X} (b : L ⟶ L') :
    ((T X).obj K).map b ≫ c.β K L' = c.β K L ≫ ((T X).map b).app K := by
  simpa using c.β_nat (𝟙 K) b

def βC (X : SmallScheme₂) : T X ⋙ whiskerLocalization X ⟶ (T X).flip ⋙ whiskerLocalization X :=
  NatTrans.mk (fun K => NatTrans.mk (fun L => (SheafDerivedLocalization Λ X).map (c.β K L))
    (fun _ _ b => by simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map,
      Functor.flip_obj_obj, ← Functor.map_comp, β_nat₂ c]; rfl))
    (fun _ _ a => by ext L; simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map,
      Functor.flip_obj_obj, NatTrans.comp_app, Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
      Functor.flip_map_app, ← Functor.map_comp, β_nat₁ c])

def βD (X : SmallScheme₂) : e.E X ⟶ (e.E X).flip :=
  Localization.lift₂NatTrans (SheafDerivedLocalization Λ X) (SheafDerivedLocalization Λ X) (SheafQuasiIso X) (SheafQuasiIso X) (T X ⋙ whiskerLocalization X) ((T X).flip ⋙ whiskerLocalization X) (e.E X) (e.E X).flip
    (βC c X)

theorem βD_app {X : SmallScheme₂} (K L : Ch Λ X) : (((βD e c X).app ((SheafDerivedLocalization Λ X).obj K)).app ((SheafDerivedLocalization Λ X).obj L)) =
    (e.θ K L).hom ≫ (SheafDerivedLocalization Λ X).map (c.β K L) ≫ (e.θ L K).inv := by
  rw [βD, Localization.lift₂NatTrans_app_app]; rfl


def liftingIsoTensorUnit (X : SmallScheme₂) : SheafDerivedLocalization Λ X ⋙ (e.E X).flip.obj (done Λ X) ≅ (T X).flip.obj ((psC Λ).o X) ⋙ SheafDerivedLocalization Λ X :=
  NatIso.ofComponents (fun K => e.θ K ((psC Λ).o X)) (fun a => e.θ₁ a _)
instance liftR (X : SmallScheme₂) : Localization.Lifting (SheafDerivedLocalization Λ X) (SheafQuasiIso X) ((T X).flip.obj ((psC Λ).o X) ⋙ SheafDerivedLocalization Λ X)
    ((e.E X).flip.obj (done Λ X)) := ⟨liftingIsoTensorUnit e X⟩
def ρC (X : SmallScheme₂) : (T X).flip.obj ((psC Λ).o X) ≅ 𝟭 _ := NatIso.ofComponents (fun K => c.ρ K) (fun a => c.ρ_nat a)
def ρD (X : SmallScheme₂) : (e.E X).flip.obj (done Λ X) ≅ 𝟭 _ :=
  Localization.liftNatIso (SheafDerivedLocalization Λ X) (SheafQuasiIso X) ((T X).flip.obj ((psC Λ).o X) ⋙ SheafDerivedLocalization Λ X) (SheafDerivedLocalization Λ X) _ (𝟭 _)
    (Functor.isoWhiskerRight (ρC c X) (SheafDerivedLocalization Λ X) ≪≫ Functor.leftUnitor _)

theorem ρD_app {X : SmallScheme₂} (K : Ch Λ X) : (ρD e c X).hom.app ((SheafDerivedLocalization Λ X).obj K) =
    (e.θ K ((psC Λ).o X)).hom ≫ (SheafDerivedLocalization Λ X).map (c.ρ K).hom := by
  simp only [ρD, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  simp [liftingIsoTensorUnit, ρC, Localization.Lifting.iso]

end DerivedTensorUnitor
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DerivedTensorLifting
section generic
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

variable (C) in
abbrev CochainQuasiIso : MorphismProperty (CochainComplex C ℤ) := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
variable (C) in
abbrev DerivedLocalization : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q

lemma additive_of_Q {E : Type*} [Category* E] [Preadditive E] (G : DerivedCategory C ⥤ E)
    (h : ((DerivedLocalization C) ⋙ G).Additive) : G.Additive := by
  have e : (DerivedLocalization C) ⋙ G ≅ HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ (DerivedCategory.Qh ⋙ G) :=
    Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso C).symm G ≪≫ Functor.associator _ _ _
  have h1 : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ (DerivedCategory.Qh ⋙ G)).Additive :=
    Functor.additive_of_iso e
  have h2 : (DerivedCategory.Qh ⋙ G).Additive :=
    Functor.additive_of_full_essSurj_comp (HomotopyCategory.quotient C (ComplexShape.up ℤ)) _
  exact (Localization.functor_additive_iff DerivedCategory.Qh
    (HomotopyCategory.subcategoryAcyclic C).trW G).2 h2

lemma linear_of_Q (R : Type*) [Ring R] [Linear R C] {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (G : DerivedCategory C ⥤ E) (h : ((DerivedLocalization C) ⋙ G).Linear R) : G.Linear R := by
  let : Localization.Lifting (DerivedLocalization C) (CochainQuasiIso C) ((DerivedLocalization C) ⋙ G) G := ⟨Iso.refl _⟩
  exact (Localization.functor_linear_iff (DerivedLocalization C) (CochainQuasiIso C) R ((DerivedLocalization C) ⋙ G) G).1 h

variable (T : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ)

abbrev DerivedValuedBifunctor : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ DerivedCategory C :=
  T ⋙ (Functor.whiskeringRight _ _ _).obj (DerivedLocalization C)

variable {T}

lemma inverted (h₁ : ∀ {K K' : CochainComplex C ℤ} (f : K ⟶ K') (L : CochainComplex C ℤ), QuasiIso f →
      QuasiIso ((T.map f).app L))
    (h₂ : ∀ (K : CochainComplex C ℤ) {L L' : CochainComplex C ℤ} (g : L ⟶ L'), QuasiIso g →
      QuasiIso ((T.obj K).map g)) :
    MorphismProperty.IsInvertedBy₂ (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T) := by
  rintro ⟨K, L⟩ ⟨K', L'⟩ ⟨f, g⟩ ⟨hf, hg⟩
  have a : QuasiIso f := hf
  have b : QuasiIso g := hg
  have a' := h₁ f L a
  have b' := h₂ K' g b
  have i1 : IsIso ((DerivedLocalization C).map ((T.map f).app L)) := inferInstance
  have i2 : IsIso ((DerivedLocalization C).map ((T.obj K').map g)) := inferInstance
  exact (inferInstance : IsIso ((DerivedLocalization C).map ((T.map f).app L) ≫ (DerivedLocalization C).map ((T.obj K').map g)))

abbrev lft (hF : MorphismProperty.IsInvertedBy₂ (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T)) :
    DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C :=
  Localization.lift₂ (DerivedValuedBifunctor T) hF (DerivedLocalization C) (DerivedLocalization C)

abbrev liftComparisonNatIso (hF : MorphismProperty.IsInvertedBy₂ (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T)) :=
  Localization.Lifting₂.iso (DerivedLocalization C) (DerivedLocalization C) (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T) (lft hF)

def th (hF : MorphismProperty.IsInvertedBy₂ (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T)) (K L : CochainComplex C ℤ) :
    ((lft hF).obj ((DerivedLocalization C).obj K)).obj ((DerivedLocalization C).obj L) ≅ (DerivedLocalization C).obj ((T.obj K).obj L) :=
  ((liftComparisonNatIso hF).app K).app L

lemma th₁ (hF : MorphismProperty.IsInvertedBy₂ (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T)) {K K' : CochainComplex C ℤ} (a : K ⟶ K')
    (L : CochainComplex C ℤ) :
    ((lft hF).map ((DerivedLocalization C).map a)).app _ ≫ (th hF K' L).hom = (th hF K L).hom ≫ (DerivedLocalization C).map ((T.map a).app L) :=
  NatTrans.congr_app ((liftComparisonNatIso hF).hom.naturality a) L

lemma th₂ (hF : MorphismProperty.IsInvertedBy₂ (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T)) (K : CochainComplex C ℤ)
    {L L' : CochainComplex C ℤ} (b : L ⟶ L') :
    ((lft hF).obj _).map ((DerivedLocalization C).map b) ≫ (th hF K L').hom = (th hF K L).hom ≫ (DerivedLocalization C).map ((T.obj K).map b) :=
  ((liftComparisonNatIso hF).hom.app K).naturality b

def isoSnd (hF : MorphismProperty.IsInvertedBy₂ (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T)) (K : CochainComplex C ℤ) :
    (DerivedLocalization C) ⋙ (lft hF).obj ((DerivedLocalization C).obj K) ≅ T.obj K ⋙ (DerivedLocalization C) :=
  (liftComparisonNatIso hF).app K

def isoFst (hF : MorphismProperty.IsInvertedBy₂ (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T)) (L : CochainComplex C ℤ) :
    (DerivedLocalization C) ⋙ (lft hF).flip.obj ((DerivedLocalization C).obj L) ≅ T.flip.obj L ⋙ (DerivedLocalization C) :=
  NatIso.ofComponents (fun K => th hF K L) (fun a => th₁ hF a L)

theorem additive_and_linear_lft (R : Type*) [Ring R] [Linear R C] (hF : MorphismProperty.IsInvertedBy₂ (CochainQuasiIso C) (CochainQuasiIso C) (DerivedValuedBifunctor T))
    (a₁ : ∀ L, (T.flip.obj L).Additive) (a₂ : ∀ K, (T.obj K).Additive)
    (l₁ : ∀ L, (T.flip.obj L).Linear R) (l₂ : ∀ K, (T.obj K).Linear R) :
    (∀ A, ((lft hF).flip.obj A).Additive) ∧ (∀ A, ((lft hF).obj A).Additive) ∧
    (∀ A, ((lft hF).flip.obj A).Linear R) ∧ (∀ A, ((lft hF).obj A).Linear R) := by
  have hs := Localization.essSurj (DerivedLocalization C) (CochainQuasiIso C)
  have e₂ : ∀ A, ∃ K, Nonempty ((lft hF).obj ((DerivedLocalization C).obj K) ≅ (lft hF).obj A) := fun A =>
    ⟨(DerivedLocalization C).objPreimage A, ⟨(lft hF).mapIso ((DerivedLocalization C).objObjPreimageIso A)⟩⟩
  have e₁ : ∀ A, ∃ L, Nonempty ((lft hF).flip.obj ((DerivedLocalization C).obj L) ≅ (lft hF).flip.obj A) := fun A =>
    ⟨(DerivedLocalization C).objPreimage A, ⟨(lft hF).flip.mapIso ((DerivedLocalization C).objObjPreimageIso A)⟩⟩
  refine ⟨fun A => ?_, fun A => ?_, fun A => ?_, fun A => ?_⟩
  · obtain ⟨L, ⟨e⟩⟩ := e₁ A
    have := a₁ L
    have : ((lft hF).flip.obj ((DerivedLocalization C).obj L)).Additive :=
      additive_of_Q _ (Functor.additive_of_iso (isoFst hF L).symm)
    exact Functor.additive_of_iso e
  · obtain ⟨K, ⟨e⟩⟩ := e₂ A
    have := a₂ K
    have : ((lft hF).obj ((DerivedLocalization C).obj K)).Additive :=
      additive_of_Q _ (Functor.additive_of_iso (isoSnd hF K).symm)
    exact Functor.additive_of_iso e
  · obtain ⟨L, ⟨e⟩⟩ := e₁ A
    have := l₁ L
    have : ((lft hF).flip.obj ((DerivedLocalization C).obj L)).Linear R :=
      linear_of_Q R _ (Functor.linear_of_iso _ (isoFst hF L).symm)
    exact Functor.linear_of_iso _ e
  · obtain ⟨K, ⟨e⟩⟩ := e₂ A
    have := l₂ K
    have : ((lft hF).obj ((DerivedLocalization C).obj K)).Linear R :=
      linear_of_Q R _ (Functor.linear_of_iso _ (isoSnd hF K).symm)
    exact Functor.linear_of_iso _ e

lemma additive_total {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B] (E : A ⥤ A ⥤ B)
    (h : ∀ X, (E.flip.obj X).Additive) : E.Additive where
  map_add {X Y f g} := by
    ext Z
    exact (h Z).map_add

end generic
end DerivedTensorLifting

open DerivedTensorLifting in
theorem derivedTensorLiftExists_holds (Λ : Type) [Field Λ] : DerivedTensorLiftExists Λ := by
  intro T c q
  have hF : ∀ X, MorphismProperty.IsInvertedBy₂ (CochainQuasiIso (Sh Λ X)) (CochainQuasiIso (Sh Λ X)) (DerivedValuedBifunctor (T X)) := fun X =>
    inverted (fun f L h => q.1 X f L h) (fun K _ _ g h => q.2 X K g h)
  have hb := fun X => additive_and_linear_lft Λ (hF X) (c.bil.a₁ X) (c.bil.a₂ X) (c.bil.l₁ X) (c.bil.l₂ X)
  exact ⟨{ E := fun X => lft (hF X)
           θ := fun {X} K L => th (hF X) K L
           θ₁ := fun {X} _ _ a L => th₁ (hF X) a L
           θ₂ := fun {X} K _ _ b => th₂ (hF X) K b },
    { a₀ := fun X => additive_total _ (hb X).1
      a₁ := fun X => (hb X).1
      a₂ := fun X => (hb X).2.1
      l₁ := fun X => (hb X).2.2.1
      l₂ := fun X => (hb X).2.2.2 }⟩
end EtaleDuality.B
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleDuality.B.DiagramFunctorBounds
section cof
variable {C A : Type*} [Category* C] [Category* A] {ι : Type}
def discreteDiagramFunctor (G : ι → C ⥤ A) : C ⥤ (Discrete ι ⥤ A) where
  obj c := Discrete.functor fun i => (G i).obj c
  map f := Discrete.natTrans fun i => (G i.as).map f
  map_id c := by ext ⟨i⟩; simp
  map_comp f g := by ext ⟨i⟩; simp
def diagramEvalIso (G : ι → C ⥤ A) (k : Discrete ι) : discreteDiagramFunctor G ⋙ (evaluation _ _).obj k ≅ G k.as :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp [discreteDiagramFunctor])
def isoColim [HasColimitsOfShape (Discrete ι) A] (G : ι → C ⥤ A) (F : C ⥤ A) (e : ∀ i, G i ⟶ F)
    (hc : ∀ c, IsColimit (Cofan.mk (F.obj c) fun i => (e i).app c)) : discreteDiagramFunctor G ⋙ colim ≅ F :=
  NatIso.ofComponents (fun c => (colimit.isColimit ((discreteDiagramFunctor G).obj c)).coconePointUniqueUpToIso (hc c)) (by
    intro c c' f
    apply colimit.hom_ext
    rintro ⟨i⟩
    have a (c : C) (i : ι) : colimit.ι ((discreteDiagramFunctor G).obj c) ⟨i⟩ ≫
        ((colimit.isColimit ((discreteDiagramFunctor G).obj c)).coconePointUniqueUpToIso (hc c)).hom = (e i).app c :=
      (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (hc c) ⟨i⟩
    simp only [Functor.comp_map, colim_map]
    rw [ι_colimMap_assoc, reassoc_of% (a c i), a c' i]
    exact (e i).naturality f)
theorem presCol [HasColimitsOfShape (Discrete ι) A] (G : ι → C ⥤ A) (F : C ⥤ A) (e : ∀ i, G i ⟶ F)
    (hc : ∀ c, IsColimit (Cofan.mk (F.obj c) fun i => (e i).app c)) (J : Type) [SmallCategory J]
    (hG : ∀ i, PreservesColimitsOfShape J (G i)) : PreservesColimitsOfShape J F := by
  have : PreservesColimitsOfShape J (discreteDiagramFunctor G) := preservesColimitsOfShape_of_evaluation _ _ fun k => by
    have := hG k.as
    exact preservesColimitsOfShape_of_natIso (diagramEvalIso G k).symm
  exact preservesColimitsOfShape_of_natIso (isoColim G F e hc)
theorem presFin [Abelian A] [IsGrothendieckAbelian.{0} A] (G : ι → C ⥤ A) (F : C ⥤ A) (e : ∀ i, G i ⟶ F)
    (hc : ∀ c, IsColimit (Cofan.mk (F.obj c) fun i => (e i).app c)) (J : Type) [SmallCategory J] [FinCategory J]
    (hG : ∀ i, PreservesLimitsOfShape J (G i)) : PreservesLimitsOfShape J F := by
  have : PreservesLimitsOfShape J (discreteDiagramFunctor G) := preservesLimitsOfShape_of_evaluation _ _ fun k => by
    have := hG k.as
    exact preservesLimitsOfShape_of_natIso (diagramEvalIso G k).symm
  have : PreservesFiniteLimits (colim : (Discrete ι ⥤ A) ⥤ A) := HasExactColimitsOfShape.preservesFiniteLimits
  exact preservesLimitsOfShape_of_natIso (isoColim G F e hc)
end cof
section tc
variable {A : Type*} [Category* A] [Abelian A] [IsGrothendieckAbelian.{0} A] (T : A ⥤ A ⥤ A) [T.Additive]
  [∀ K, (T.obj K).Additive] [∀ K L : CochainComplex A ℤ, HomologicalComplex.HasMapBifunctor K L T (ComplexShape.up ℤ)]
abbrev fib (n : ℤ) : Type := ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}
variable {T} in
def isCol (K L : CochainComplex A ℤ) (n : ℤ) : IsColimit (Cofan.mk ((HomologicalComplex.mapBifunctor K L T (.up ℤ)).X n)
    fun i : fib n => HomologicalComplex.ιMapBifunctor K L T (.up ℤ) i.1.1 i.1.2 n i.2) :=
  (((T.mapBifunctorHomologicalComplex _ _).obj K).obj L).toGradedObject.isColimitCofanMapObj _ n
variable {T} in
theorem ι₁ {K K' : CochainComplex A ℤ} (f : K ⟶ K') (L : CochainComplex A ℤ) (n a b : ℤ) (h) :
    HomologicalComplex.ιMapBifunctor K L T (.up ℤ) a b n h ≫ ((T.map₂CochainComplex.map f).app L).f n =
      (T.map (f.f a)).app (L.X b) ≫ HomologicalComplex.ιMapBifunctor K' L T (.up ℤ) a b n h :=
  (HomologicalComplex.ι_mapBifunctorMap f (𝟙 L) T (.up ℤ) a b n h).trans (by simp)
variable {T} in
theorem ι₂ (K : CochainComplex A ℤ) {L L' : CochainComplex A ℤ} (f : L ⟶ L') (n a b : ℤ) (h) :
    HomologicalComplex.ιMapBifunctor K L T (.up ℤ) a b n h ≫ ((T.map₂CochainComplex.obj K).map f).f n =
      (T.obj (K.X a)).map (f.f b) ≫ HomologicalComplex.ιMapBifunctor K L' T (.up ℤ) a b n h :=
  (HomologicalComplex.ι_mapBifunctorMap (𝟙 K) f T (.up ℤ) a b n h).trans (by simp)
def e₁ (L : CochainComplex A ℤ) (n : ℤ) (i : fib n) :
    HomologicalComplex.eval A _ i.1.1 ⋙ T.flip.obj (L.X i.1.2) ⟶ T.map₂CochainComplex.flip.obj L ⋙ HomologicalComplex.eval A _ n where
  app K := HomologicalComplex.ιMapBifunctor K L T (.up ℤ) i.1.1 i.1.2 n i.2
  naturality _ _ f := (ι₁ f L n i.1.1 i.1.2 i.2).symm
def e₂ (K : CochainComplex A ℤ) (n : ℤ) (i : fib n) :
    HomologicalComplex.eval A _ i.1.2 ⋙ T.obj (K.X i.1.1) ⟶ T.map₂CochainComplex.obj K ⋙ HomologicalComplex.eval A _ n where
  app L := HomologicalComplex.ιMapBifunctor K L T (.up ℤ) i.1.1 i.1.2 n i.2
  naturality _ _ f := (ι₂ K f n i.1.1 i.1.2 i.2).symm
set_option backward.isDefEq.respectTransparency false in
theorem add₀ : (T.map₂CochainComplex).Additive := ⟨fun {_ _ f g} => by
  apply NatTrans.ext; funext L
  apply HomologicalComplex.hom_ext; intro n
  apply HomologicalComplex.mapBifunctor.hom_ext; intro a b h
  simp only [NatTrans.app_add, HomologicalComplex.add_f_apply, Preadditive.comp_add, ι₁, Functor.map_add,
    Preadditive.add_comp]⟩
theorem add₁ (L : CochainComplex A ℤ) : (T.map₂CochainComplex.flip.obj L).Additive := by
  have := add₀ T
  exact ⟨fun {_ _ f g} => by
    simp only [Functor.flip_obj_map, Functor.map_add, NatTrans.app_add]⟩
set_option backward.isDefEq.respectTransparency false in
theorem add₂ (K : CochainComplex A ℤ) : (T.map₂CochainComplex.obj K).Additive := ⟨fun {_ _ f g} => by
  apply HomologicalComplex.hom_ext; intro n
  apply HomologicalComplex.mapBifunctor.hom_ext; intro a b h
  simp only [HomologicalComplex.add_f_apply, Preadditive.comp_add, ι₂, Functor.map_add, Preadditive.add_comp]⟩
set_option backward.isDefEq.respectTransparency false in
theorem lin₁ {Λ : Type} [CommRing Λ] [Linear Λ A] (hl : ∀ B, (T.flip.obj B).Linear Λ) (L : CochainComplex A ℤ) :
    (T.map₂CochainComplex.flip.obj L).Linear Λ := ⟨fun {_ _} f r => by
  apply HomologicalComplex.hom_ext; intro n
  apply HomologicalComplex.mapBifunctor.hom_ext; intro a b h
  have := hl (L.X b)
  have e : (T.map (r • f.f a)).app (L.X b) = r • (T.map (f.f a)).app (L.X b) := Functor.map_smul (T.flip.obj (L.X b)) r (f.f a)
  simp only [Functor.flip_obj_map, HomologicalComplex.smul_f_apply, Linear.comp_smul, ι₁, e, Linear.smul_comp]⟩
set_option backward.isDefEq.respectTransparency false in
theorem lin₂ {Λ : Type} [CommRing Λ] [Linear Λ A] (hl : ∀ B, (T.obj B).Linear Λ) (K : CochainComplex A ℤ) :
    (T.map₂CochainComplex.obj K).Linear Λ := ⟨fun {_ _} f r => by
  apply HomologicalComplex.hom_ext; intro n
  apply HomologicalComplex.mapBifunctor.hom_ext; intro a b h
  have := hl (K.X a)
  simp only [HomologicalComplex.smul_f_apply, Linear.comp_smul, ι₂, Functor.map_smul, Linear.smul_comp]⟩
theorem fin₁ (hf : ∀ B, PreservesFiniteLimits (T.flip.obj B)) (L : CochainComplex A ℤ) :
    PreservesFiniteLimits (T.map₂CochainComplex.flip.obj L) :=
  ⟨fun J _ _ => HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n =>
    presFin _ _ (e₁ T L n) (fun K => isCol K L n) J fun i => by
      have := hf (L.X i.1.2)
      infer_instance⟩
theorem fin₂ (hf : ∀ B, PreservesFiniteLimits (T.obj B)) (K : CochainComplex A ℤ) :
    PreservesFiniteLimits (T.map₂CochainComplex.obj K) :=
  ⟨fun J _ _ => HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n =>
    presFin _ _ (e₂ T K n) (fun L => isCol K L n) J fun i => by
      have := hf (K.X i.1.1)
      infer_instance⟩
theorem col₁ (hf : ∀ B, PreservesColimitsOfSize.{0, 0} (T.flip.obj B)) (L : CochainComplex A ℤ) :
    PreservesColimitsOfSize.{0, 0} (T.map₂CochainComplex.flip.obj L) :=
  ⟨fun {J} _ => HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
    presCol _ _ (e₁ T L n) (fun K => isCol K L n) J fun i => by
      have := hf (L.X i.1.2)
      infer_instance⟩
theorem col₂ (hf : ∀ B, PreservesColimitsOfSize.{0, 0} (T.obj B)) (K : CochainComplex A ℤ) :
    PreservesColimitsOfSize.{0, 0} (T.map₂CochainComplex.obj K) :=
  ⟨fun {J} _ => HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
    presCol _ _ (e₂ T K n) (fun L => isCol K L n) J fun i => by
      have := hf (K.X i.1.1)
      infer_instance⟩
theorem hty {K K' : CochainComplex A ℤ} (f g : K ⟶ K') (L : CochainComplex A ℤ) (h : Nonempty (Homotopy f g)) :
    Nonempty (Homotopy ((T.map₂CochainComplex.map f).app L) ((T.map₂CochainComplex.map g).app L)) :=
  h.map fun H => HomologicalComplex.mapBifunctorMapHomotopy₁ H (𝟙 L) T (.up ℤ)
theorem isZ {K L : CochainComplex A ℤ} {n : ℤ} (h : ∀ p q : ℤ, p + q = n → IsZero (K.X p) ∨ IsZero (L.X q)) :
    IsZero (((T.map₂CochainComplex.obj K).obj L).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  apply IsZero.eq_of_src
  rcases h p q hpq with hp | hq
  · exact (T.map_isZero hp).obj _
  · exact (T.obj _).map_isZero hq
theorem le (K L : CochainComplex A ℤ) (a b : ℤ) (hK : K.IsStrictlyLE a) (hL : L.IsStrictlyLE b) :
    ((T.map₂CochainComplex.obj K).obj L).IsStrictlyLE (a + b) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  refine isZ T fun p q h => ?_
  by_cases hp : a < p
  · exact Or.inl (K.isZero_of_isStrictlyLE a p hp)
  · exact Or.inr (L.isZero_of_isStrictlyLE b q (by omega))
theorem ge (K L : CochainComplex A ℤ) (a b : ℤ) (hK : K.IsStrictlyGE a) (hL : L.IsStrictlyGE b) :
    ((T.map₂CochainComplex.obj K).obj L).IsStrictlyGE (a + b) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  refine isZ T fun p q h => ?_
  by_cases hp : p < a
  · exact Or.inl (K.isZero_of_isStrictlyGE a p hp)
  · exact Or.inr (L.isZero_of_isStrictlyGE b q (by omega))
end tc
end EtaleDuality.B.DiagramFunctorBounds
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleDuality.B.ComplexTensorExact
open DiagramFunctorBounds
variable {Λ : Type} [CommRing Λ] (s : BilinearSheafBifunctors Λ) [HasTC s]
theorem bil : Bil Λ s.BilinearTotalComplex :=
  ⟨fun X => add₀ (s.T X), fun X L => add₁ (s.T X) L, fun X K => add₂ (s.T X) K,
    fun X L => lin₁ (s.T X) (s.bil.l₁ X) L, fun X K => lin₂ (s.T X) (s.bil.l₂ X) K⟩
theorem exa (e : IsExactCocontinuousBifunctor s.T) : IsExactCocontinuousBifunctor s.BilinearTotalComplex :=
  ⟨fun X L => fin₁ (s.T X) (e.f₁ X) L, fun X K => fin₂ (s.T X) (e.f₂ X) K,
    fun X L => col₁ (s.T X) (e.c₁ X) L, fun X K => col₂ (s.T X) (e.c₂ X) K⟩
theorem cx (e : IsExactCocontinuousBifunctor s.T) : ComplexBifunctorProperties s.BilinearTotalComplex where
  bil := bil s
  exa := exa s e
  hty X _ _ f g L H := hty (s.T X) f g L H
  le X K L a b := le (s.T X) K L a b
  ge X K L a b := ge (s.T X) K L a b
end EtaleDuality.B.ComplexTensorExact
namespace EtaleDuality.B
theorem totalComplexBifunctorProperties_holds (Λ : Type) [Field Λ] (_hS1 : SheafTensorBilinearExact₂ Λ) : TotalComplexBifunctorProperties Λ := fun h _ => ComplexTensorExact.cx (bs Λ h) h.2
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace PointwiseBaseChangeIso
open JointProductFamily SheafBaseChangeCounit StalkJointProduct
variable {Λ : Type} [Field Λ] {X Y T : SmallScheme₂} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem comp_eq (t : TS (psS Λ) (sT Λ)) (ν : X ⟶ Y) {s : Sp Ω ⟶ Y} (z : Sp Ω ⟶ X) (h : z ≫ ν = s)
    {B' : Sh Λ X} {B : Sh Λ Y} (c : (pb Λ ν).obj B ⟶ B') (M : Sh Λ Y) :
    ((pbComp Λ z ν s h).inv.app _ ≫ (pb Λ z).map ((t.μ ν M B).hom ≫ ((sT Λ X).obj ((pb Λ ν).obj M)).map c)) ≫
      (t.μ z ((pb Λ ν).obj M) B').hom ≫ ((sT Λ _).map ((pbComp Λ z ν s h).hom.app M)).app _ =
    (t.μ s M B).hom ≫ ((sT Λ _).obj ((pb Λ s).obj M)).map ((pbComp Λ z ν s h).inv.app B ≫ (pb Λ z).map c) := by
  have h1 : (pbComp Λ z ν s h).hom.app (((sT Λ Y).obj M).obj B) ≫ (t.μ s M B).hom =
      (pb Λ z).map (t.μ ν M B).hom ≫ (t.μ z _ _).hom ≫ ((sT Λ _).map ((pbComp Λ z ν s h).hom.app M)).app _ ≫
        ((sT Λ _).obj _).map ((pbComp Λ z ν s h).hom.app B) := t.μ_cmp z ν s h M B
  have h2 : (pb Λ z).map (((sT Λ X).obj ((pb Λ ν).obj M)).map c) ≫ (t.μ z ((pb Λ ν).obj M) B').hom =
      (t.μ z ((pb Λ ν).obj M) ((pb Λ ν).obj B)).hom ≫ ((sT Λ _).obj _).map ((pb Λ z).map c) :=
    t.μ_nat₂ z ((pb Λ ν).obj M) c
  have h3 := ((sT Λ _).map ((pbComp Λ z ν s h).hom.app M)).naturality ((pb Λ z).map c)
  have h5 := (Iso.eq_inv_comp ((pbComp Λ z ν s h).app (((sT Λ Y).obj M).obj B))).2 h1
  have h6 : ((sT Λ _).obj ((pb Λ s).obj M)).map ((pbComp Λ z ν s h).hom.app B) ≫
      ((sT Λ _).obj ((pb Λ s).obj M)).map ((pbComp Λ z ν s h).inv.app B) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app]; exact CategoryTheory.Functor.map_id _ _
  rw [Functor.map_comp, Functor.map_comp, h5]
  simp only [Category.assoc, Iso.app_inv]
  rw [reassoc_of% h2, reassoc_of% h6]
  exact congrArg (fun k => _ ≫ _ ≫ _ ≫ k) h3
theorem pt_iso (t : TS (psS Λ) (sT Λ)) (ν : X ⟶ Y) [IsFinite ν] {B' : Sh Λ X} {B : Sh Λ Y}
    (c : (pb Λ ν).obj B ⟶ B') (hc : Univ (pb Λ ν) c) (M : Sh Λ Y) (s : Sp Ω ⟶ Y)
    (A : ((sT Λ Y).obj M).obj B ⟶ (push Λ ν).obj (((sT Λ X).obj ((pb Λ ν).obj M)).obj B'))
    (hA : (pb Λ ν).map A ≫ (etalePullbackPushAdj Λ ν).counit.app _ = (t.μ ν M B).hom ≫ ((sT Λ X).obj ((pb Λ ν).obj M)).map c) :
    IsIso ((pb Λ s).map A) := by
  have sq := IsPullback.of_hasPullback ν s
  obtain ⟨hf, h1⟩ := stalk_pushforward_prod_points ν sq c hc
  obtain ⟨-, h2⟩ := stalk_pushforward_prod_points ν sq _ (counit_univ ν (((sT Λ X).obj ((pb Λ ν).obj M)).obj B'))
  have : PreservesFiniteLimits ((sT Λ (Sp Ω)).obj ((pb Λ s).obj M)) := (SheafTensorBilinearExact.exa_sT_holds Λ).f₂ _ _
  have h3 := (h1.map ((sT Λ (Sp Ω)).obj ((pb Λ s).obj M))).pre (t.μ s M B).hom
  let v : ∀ x : {x : Sp Ω ⟶ pullback ν s // x ≫ pullback.snd ν s = 𝟙 _}, _ ≅ _ := fun x =>
    t.μ (x.1 ≫ pullback.fst ν s) ((pb Λ ν).obj M) B' ≪≫
      ((sT Λ _).mapIso ((pbComp Λ (x.1 ≫ pullback.fst ν s) ν s (hx sq x)).app M)).app _
  have : ∀ x, IsIso (v x).hom := fun x => Iso.isIso_hom _
  have h4 : IsProductFamily fun x : {x : Sp Ω ⟶ pullback ν s // x ≫ pullback.snd ν s = 𝟙 _} =>
      (pbComp Λ (x.1 ≫ pullback.fst ν s) ν s (hx sq x)).inv.app _ ≫ (pb Λ (x.1 ≫ pullback.fst ν s)).map
        ((t.μ ν M B).hom ≫ ((sT Λ X).obj ((pb Λ ν).obj M)).map c) := by
    refine IsProductFamily.of_postcomp_isIso (fun x => (v x).hom) ?_
    have e : (fun x : {x : Sp Ω ⟶ pullback ν s // x ≫ pullback.snd ν s = 𝟙 _} =>
        ((pbComp Λ (x.1 ≫ pullback.fst ν s) ν s (hx sq x)).inv.app _ ≫ (pb Λ (x.1 ≫ pullback.fst ν s)).map
        ((t.μ ν M B).hom ≫ ((sT Λ X).obj ((pb Λ ν).obj M)).map c)) ≫ (v x).hom) =
        fun x => (t.μ s M B).hom ≫ ((sT Λ (Sp Ω)).obj ((pb Λ s).obj M)).map (ee sq c x) :=
      funext fun x => comp_eq t ν _ (hx sq x) c M
    rw [e]; exact h3
  refine h2.isIso h4 _ fun x => ?_
  have N := (pbComp Λ (x.1 ≫ pullback.fst ν s) ν s (hx sq x)).inv.naturality A
  simp only [ee]
  erw [reassoc_of% N]
  rw [← Functor.map_comp, hA]
end PointwiseBaseChangeIso
theorem sheafTensorFiniteProjectionFormula_holds (Λ : Type) [Field Λ] : SheafTensorFiniteProjectionFormula Λ := fun t X Y ν _ B' B c hc M => by
  let p := (t.μ ν M B).hom ≫ ((sT Λ X).obj ((pb Λ ν).obj M)).map c
  let A := (etalePullbackPushAdj Λ ν).homEquiv _ _ p
  have hA : (pb Λ ν).map A ≫ (etalePullbackPushAdj Λ ν).counit.app _ = p := by
    simp [A, Adjunction.homEquiv_unit]
  have hi : IsIso A := by
    refine isIso_of_stalks_3a Λ (fun y : Y => (geomPointOver y).x) (geomPointOver_cov Y) A fun y => ?_
    have i := stalkPullbackIso₂ (Λ := Λ) (geomPointOver y).x (𝟙 _)
    rw [Category.id_comp] at i
    have := PointwiseBaseChangeIso.pt_iso t ν c hc M (geomPointOver y).x A hA
    exact (NatIso.isIso_map_iff i A).1 (Functor.map_isIso (stalk Λ (𝟙 _)) ((pb Λ (geomPointOver y).x).map A))
  have := univ_iso_comp (pb Λ ν) (asIso A) (SheafBaseChangeCounit.counit_univ ν (((sT Λ X).obj ((pb Λ ν).obj M)).obj B'))
  rw [asIso_hom, hA] at this
  exact this
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DerivedPullbackLifting
open QuasiIsoLocalizationExt
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)
variable {X Y : SmallScheme₂} (f : X ⟶ Y)
abbrev fac : SheafDerivedLocalization Λ Y ⋙ derivedEtalePullback Λ f ≅ cpb Λ f ⋙ SheafDerivedLocalization Λ X := (pb Λ f).mapDerivedCategoryFactors
abbrev F₁' : D Λ Y ⥤ D Λ Y ⥤ D Λ X := e.E Y ⋙ (Functor.whiskeringRight _ _ _).obj (derivedEtalePullback Λ f)
abbrev F₁ (T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X) : Ch Λ Y ⥤ Ch Λ Y ⥤ D Λ X := T Y ⋙ (Functor.whiskeringRight _ _ _).obj (cpb Λ f ⋙ SheafDerivedLocalization Λ X)
abbrev F₂' : D Λ Y ⥤ D Λ Y ⥤ D Λ X := derivedEtalePullback Λ f ⋙ e.E X ⋙ (Functor.whiskeringLeft _ _ _).obj (derivedEtalePullback Λ f)
abbrev F₂ (T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X) : Ch Λ Y ⥤ Ch Λ Y ⥤ D Λ X :=
  cpb Λ f ⋙ T X ⋙ (Functor.whiskeringLeft _ _ _).obj (cpb Λ f) ⋙ (Functor.whiskeringRight _ _ _).obj (SheafDerivedLocalization Λ X)

def iso₁ : (((Functor.whiskeringLeft₂ (D Λ X)).obj (SheafDerivedLocalization Λ Y)).obj (SheafDerivedLocalization Λ Y)).obj (F₁' e f) ≅ F₁ (T := T) f :=
  NatIso.ofComponents (fun K => NatIso.ofComponents
    (fun L => (derivedEtalePullback Λ f).mapIso (e.θ K L) ≪≫ (fac f).app (((T Y).obj K).obj L))
    (fun b => by
      dsimp
      rw [← Functor.map_comp_assoc, e.θ₂, Functor.map_comp_assoc]
      erw [(fac f).hom.naturality]; rw [Category.assoc]; rfl))
    (fun a => by
      ext L; dsimp
      rw [← Functor.map_comp_assoc, e.θ₁, Functor.map_comp_assoc]
      erw [(fac f).hom.naturality]; rw [Category.assoc]; rfl)
instance lift₁ : Localization.Lifting₂ (SheafDerivedLocalization Λ Y) (SheafDerivedLocalization Λ Y) (SheafQuasiIso Y) (SheafQuasiIso Y) (F₁ (T := T) f) (F₁' e f) := ⟨iso₁ e f⟩


def iso₂ : (((Functor.whiskeringLeft₂ (D Λ X)).obj (SheafDerivedLocalization Λ Y)).obj (SheafDerivedLocalization Λ Y)).obj (F₂' e f) ≅ F₂ (T := T) f :=
  NatIso.ofComponents (fun K => NatIso.ofComponents
    (fun L => ((e.E X).mapIso ((fac f).app K)).app _ ≪≫ ((e.E X).obj _).mapIso ((fac f).app L) ≪≫
      e.θ ((cpb Λ f).obj K) ((cpb Λ f).obj L))
    (fun b => by
      dsimp
      rw [NatTrans.naturality_assoc, ← Functor.map_comp_assoc]
      erw [(fac f).hom.naturality]
      rw [Functor.map_comp_assoc, Category.assoc, Category.assoc]
      exact congrArg (fun t => _ ≫ _ ≫ t) (e.θ₂ _ _)))
    (fun a => by
      ext L; dsimp
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp]
      erw [(fac f).hom.naturality]
      rw [Functor.map_comp, NatTrans.comp_app_assoc, ← NatTrans.naturality_assoc, Category.assoc, Category.assoc]
      exact congrArg (fun t => _ ≫ _ ≫ t) (e.θ₁ _ _))
instance lift₂ : Localization.Lifting₂ (SheafDerivedLocalization Λ Y) (SheafDerivedLocalization Λ Y) (SheafQuasiIso Y) (SheafQuasiIso Y) (F₂ (T := T) f) (F₂' e f) := ⟨iso₂ e f⟩

end DerivedPullbackLifting
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DerivedPullbackTensorator
open QuasiIsoLocalizationExt DerivedPullbackLifting
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)
variable {X Y : SmallScheme₂} (f : X ⟶ Y)
def μC : F₁ (T := T) f ≅ F₂ (T := T) f :=
  NatIso.ofComponents (fun K => NatIso.ofComponents (fun L => (SheafDerivedLocalization Λ X).mapIso (c.μ f K L))
    (fun b => by dsimp; rw [← Functor.map_comp, ← Functor.map_comp, c.μ_nat₂]))
    (fun a => by ext L; dsimp; rw [← Functor.map_comp, ← Functor.map_comp, c.μ_nat₁])
def μD : F₁' e f ≅ F₂' e f :=
  Localization.lift₂NatIso (SheafDerivedLocalization Λ Y) (SheafDerivedLocalization Λ Y) (SheafQuasiIso Y) (SheafQuasiIso Y) (F₁ (T := T) f) (F₂ (T := T) f) _ _ (μC c f)

theorem μD_app (K L : Ch Λ Y) : (((μD e c f).app ((SheafDerivedLocalization Λ Y).obj K)).app ((SheafDerivedLocalization Λ Y).obj L)).hom ≫
    ((iso₂ e f).hom.app K).app L = ((iso₁ e f).hom.app K).app L ≫ (SheafDerivedLocalization Λ X).map (c.μ f K L).hom := by
  have h2 : ((iso₂ e f).inv.app K).app L ≫ ((iso₂ e f).hom.app K).app L = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, Iso.inv_hom_id]; rfl
  show ((Localization.lift₂NatTrans (SheafDerivedLocalization Λ Y) (SheafDerivedLocalization Λ Y) (SheafQuasiIso Y) (SheafQuasiIso Y) (F₁ (T := T) f) (F₂ (T := T) f) (F₁' e f)
    (F₂' e f) (μC c f).hom).app _).app _ ≫ _ = _
  rw [Localization.lift₂NatTrans_app_app]
  simp only [Category.assoc]
  change _ ≫ _ ≫ ((iso₂ e f).inv.app K).app L ≫ _ = _
  rw [h2, Category.comp_id]; rfl

end DerivedPullbackTensorator
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DerivedBraidingSymmetric
open QuasiIsoLocalizationExt DerivedTensorUnitor DerivedPullbackLifting DerivedPullbackTensorator
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

theorem muD {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : Ch Λ Y) :
    (((μD e c f).app ((SheafDerivedLocalization Λ Y).obj K)).app ((SheafDerivedLocalization Λ Y).obj L)).hom ≫
      ((e.E X).map ((pb Λ f).mapDerivedCategoryFactors.hom.app K)).app _ ≫
      ((e.E X).obj _).map ((pb Λ f).mapDerivedCategoryFactors.hom.app L) ≫ (e.θ ((cpb Λ f).obj K) ((cpb Λ f).obj L)).hom =
    (derivedEtalePullback Λ f).map (e.θ K L).hom ≫ (pb Λ f).mapDerivedCategoryFactors.hom.app _ ≫ (SheafDerivedLocalization Λ X).map (c.μ f K L).hom := by
  have h := μD_app e c f K L
  simp only [iso₁, iso₂, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Category.assoc] at h
  exact h

theorem βD_βD (X : SmallScheme₂) (K L : D Λ X) : ((βD e c X).app K).app L ≫ ((βD e c X).app L).app K = 𝟙 _ := by
  have n1 : ∀ {K K' : D Λ X} (a : K ⟶ K') L, ((e.E X).map a).app L ≫ ((βD e c X).app K').app L =
      ((βD e c X).app K).app L ≫ ((e.E X).obj L).map a := fun a L => congr_app ((βD e c X).naturality a) L
  have n2 : ∀ (K : D Λ X) {L L' : D Λ X} (b : L ⟶ L'), ((e.E X).obj K).map b ≫ ((βD e c X).app K).app L' =
      ((βD e c X).app K).app L ≫ ((e.E X).map b).app K := fun K _ _ b => ((βD e c X).app K).naturality b
  refine ext₂ (F := e.E X) (G := e.E X) (fun K L => ((βD e c X).app K).app L ≫ ((βD e c X).app L).app K)
    (fun K L => 𝟙 _) ?_ ?_ ?_ ?_ ?_ K L
  · intro K K' a L; rw [← Category.assoc, n1, Category.assoc, n2, Category.assoc]
  · intro K L L' b; rw [← Category.assoc, n2, Category.assoc, n1, Category.assoc]
  · intro K K' a L; simp
  · intro K L L' b; simp
  · intro K L
    simp only [βD_app, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc, c.β_β, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]

end DerivedBraidingSymmetric
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace TensoratorBraidingCompat
open QuasiIsoLocalizationExt DerivedTensorUnitor DerivedPullbackLifting DerivedPullbackTensorator DerivedBraidingSymmetric
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

theorem derivedBraiding_naturality_left {X : SmallScheme₂} {K K' : D Λ X} (a : K ⟶ K') (L : D Λ X) : ((e.E X).map a).app L ≫ ((βD e c X).app K').app L =
    ((βD e c X).app K).app L ≫ ((e.E X).obj L).map a := congr_app ((βD e c X).naturality a) L
theorem derivedBraiding_naturality_right {X : SmallScheme₂} (K : D Λ X) {L L' : D Λ X} (b : L ⟶ L') : ((e.E X).obj K).map b ≫ ((βD e c X).app K).app L' =
    ((βD e c X).app K).app L ≫ ((e.E X).map b).app K := ((βD e c X).app K).naturality b

theorem βnat {X : SmallScheme₂} {K K' L L' : D Λ X} (a : K ⟶ K') (b : L ⟶ L') :
    ((e.E X).map a).app L ≫ ((e.E X).obj K').map b ≫ ((βD e c X).app K').app L' =
      ((βD e c X).app K).app L ≫ ((e.E X).map b).app K ≫ ((e.E X).obj L').map a := by
  rw [derivedBraiding_naturality_right e c, ← Category.assoc, derivedBraiding_naturality_left e c, Category.assoc, NatTrans.naturality]

theorem βtr {X : SmallScheme₂} {A B : D Λ X} {K' L' : Ch Λ X} (a : A ⟶ (SheafDerivedLocalization Λ X).obj K') (b : B ⟶ (SheafDerivedLocalization Λ X).obj L') :
    ((βD e c X).app A).app B ≫ ((e.E X).map b).app A ≫ ((e.E X).obj _).map a ≫ (e.θ L' K').hom =
      ((e.E X).map a).app B ≫ ((e.E X).obj _).map b ≫ (e.θ K' L').hom ≫ (SheafDerivedLocalization Λ X).map (c.β K' L') := by
  rw [← Category.assoc (((βD e c X).app A).app B), ← derivedBraiding_naturality_right e c, Category.assoc, ← Category.assoc (((βD e c X).app A).app _),
    ← derivedBraiding_naturality_left e c, βD_app]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, NatTrans.naturality]; simp only [Category.assoc]

theorem μβQ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : Ch Λ Y) :
    (derivedEtalePullback Λ f).map (((βD e c Y).app ((SheafDerivedLocalization Λ Y).obj K)).app ((SheafDerivedLocalization Λ Y).obj L)) ≫
      (((μD e c f).app ((SheafDerivedLocalization Λ Y).obj L)).app ((SheafDerivedLocalization Λ Y).obj K)).hom =
    (((μD e c f).app ((SheafDerivedLocalization Λ Y).obj K)).app ((SheafDerivedLocalization Λ Y).obj L)).hom ≫ ((βD e c X).app _).app _ := by
  let J := ((e.E X).mapIso ((fac f).app L)).app _ ≪≫ ((e.E X).obj _).mapIso ((fac f).app K) ≪≫
    e.θ ((cpb Λ f).obj L) ((cpb Λ f).obj K)
  rw [← cancel_mono J.hom]
  simp only [J, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc, Functor.comp_obj]
  have m1 := muD e c f K L
  have m2 := muD e c f L K
  simp only [Iso.app_hom, Functor.comp_obj] at m1 m2
  have nf := (fac f).hom.naturality (c.β K L)
  simp only [Functor.comp_map] at nf
  erw [m2, βtr e c, reassoc_of% m1]
  rw [βD_app]
  simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
  rw [reassoc_of% nf, ← Functor.map_comp, ← Functor.map_comp, c.μ_β]

theorem muNat1 {X Y : SmallScheme₂} (f : X ⟶ Y) {K K' : D Λ Y} (a : K ⟶ K') (L : D Λ Y) :
    (derivedEtalePullback Λ f).map (((e.E Y).map a).app L) ≫ (((μD e c f).app K').app L).hom =
      (((μD e c f).app K).app L).hom ≫ ((e.E X).map ((derivedEtalePullback Λ f).map a)).app ((derivedEtalePullback Λ f).obj L) :=
  congr_app ((μD e c f).hom.naturality a) L
theorem muNat2 {X Y : SmallScheme₂} (f : X ⟶ Y) (K : D Λ Y) {L L' : D Λ Y} (b : L ⟶ L') :
    (derivedEtalePullback Λ f).map (((e.E Y).obj K).map b) ≫ (((μD e c f).app K).app L').hom =
      (((μD e c f).app K).app L).hom ≫ ((e.E X).obj ((derivedEtalePullback Λ f).obj K)).map ((derivedEtalePullback Λ f).map b) :=
  ((μD e c f).hom.app K).naturality b

theorem μβ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : D Λ Y) :
    (derivedEtalePullback Λ f).map (((βD e c Y).app K).app L) ≫ (((μD e c f).app L).app K).hom =
    (((μD e c f).app K).app L).hom ≫ ((βD e c X).app _).app _ := by
  refine ext₂ (F := F₁' e f) (G := (F₂' e f).flip)
    (fun K L => (derivedEtalePullback Λ f).map (((βD e c Y).app K).app L) ≫ (((μD e c f).app L).app K).hom)
    (fun K L => (((μD e c f).app K).app L).hom ≫ ((βD e c X).app _).app _) ?_ ?_ ?_ ?_ (μβQ e c f) K L
  · intro K K' a L
    show (derivedEtalePullback Λ f).map (((e.E Y).map a).app L) ≫ (derivedEtalePullback Λ f).map (((βD e c Y).app K').app L) ≫
      (((μD e c f).app L).app K').hom = ((derivedEtalePullback Λ f).map (((βD e c Y).app K).app L) ≫ (((μD e c f).app L).app K).hom) ≫
      ((e.E X).obj ((derivedEtalePullback Λ f).obj L)).map ((derivedEtalePullback Λ f).map a)
    rw [← Functor.map_comp_assoc, derivedBraiding_naturality_left e c, Functor.map_comp_assoc, muNat2, Category.assoc]
  · intro K L L' b
    show (derivedEtalePullback Λ f).map (((e.E Y).obj K).map b) ≫ (derivedEtalePullback Λ f).map (((βD e c Y).app K).app L') ≫
      (((μD e c f).app L').app K).hom = ((derivedEtalePullback Λ f).map (((βD e c Y).app K).app L) ≫ (((μD e c f).app L).app K).hom) ≫
      ((e.E X).map ((derivedEtalePullback Λ f).map b)).app ((derivedEtalePullback Λ f).obj K)
    rw [← Functor.map_comp_assoc, derivedBraiding_naturality_right e c, Functor.map_comp_assoc, muNat1, Category.assoc]
  · intro K K' a L
    show (derivedEtalePullback Λ f).map (((e.E Y).map a).app L) ≫ (((μD e c f).app K').app L).hom ≫ ((βD e c X).app _).app _ =
      ((((μD e c f).app K).app L).hom ≫ ((βD e c X).app _).app _) ≫ ((e.E X).obj ((derivedEtalePullback Λ f).obj L)).map ((derivedEtalePullback Λ f).map a)
    rw [reassoc_of% muNat1 e c, derivedBraiding_naturality_left e c, Category.assoc]
  · intro K L L' b
    show (derivedEtalePullback Λ f).map (((e.E Y).obj K).map b) ≫ (((μD e c f).app K).app L').hom ≫ ((βD e c X).app _).app _ =
      ((((μD e c f).app K).app L).hom ≫ ((βD e c X).app _).app _) ≫ ((e.E X).map ((derivedEtalePullback Λ f).map b)).app ((derivedEtalePullback Λ f).obj K)
    rw [reassoc_of% muNat2 e c, derivedBraiding_naturality_right e c, Category.assoc]

end TensoratorBraidingCompat
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EtaleDuality.B
namespace TensoratorUnitorOnComplexes
open QuasiIsoLocalizationExt DerivedTensorUnitor DerivedPullbackLifting DerivedPullbackTensorator DerivedBraidingSymmetric TensoratorBraidingCompat
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

theorem unitIso_hom_eq_localization {X Y : SmallScheme₂} (f : X ⟶ Y) :
    (uIso Λ f).hom = (fac f).hom.app ((psC Λ).o Y) ≫ (SheafDerivedLocalization Λ X).map ((psC Λ).u f).hom := by
  have h := (pb Λ f).mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app (one Λ Y)
  have h3 := (Iso.inv_comp_eq ((fac f).app ((psC Λ).o Y))).1 h
  have h2 : (fac f).hom.app ((psC Λ).o Y) ≫ (SheafDerivedLocalization Λ X).map ((psC Λ).u f).hom =
      ((pb Λ f).mapDerivedCategorySingleFunctor 0).hom.app (one Λ Y) ≫ (singleTerm₂ Λ X).map ((constantSheafPullbackIso Λ f).hom.app _) := by
    rw [h3]
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp]
    exact (Category.assoc _ _ _).symm
  exact h2.symm

theorem uMap {X Y : SmallScheme₂} (f : X ⟶ Y) (A : D Λ X) : ((e.E X).obj A).map (uIso Λ f).hom =
    ((e.E X).obj A).map ((fac f).hom.app ((psC Λ).o Y)) ≫ ((e.E X).obj A).map ((SheafDerivedLocalization Λ X).map ((psC Λ).u f).hom) := by
  rw [← Functor.map_comp]; exact congrArg _ (unitIso_hom_eq_localization f)

theorem rhoNat {X : SmallScheme₂} {A B : D Λ X} (g : A ⟶ B) :
    ((e.E X).map g).app (done Λ X) ≫ (ρD e c X).hom.app B = (ρD e c X).hom.app A ≫ g :=
  (ρD e c X).hom.naturality g

theorem μρQ {X Y : SmallScheme₂} (f : X ⟶ Y) (K : Ch Λ Y) :
    (((μD e c f).app ((SheafDerivedLocalization Λ Y).obj K)).app (done Λ Y)).hom ≫
      ((e.E X).obj ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj K))).map (uIso Λ f).hom ≫
      (ρD e c X).hom.app ((derivedEtalePullback Λ f).obj ((SheafDerivedLocalization Λ Y).obj K)) = (derivedEtalePullback Λ f).map ((ρD e c Y).hom.app ((SheafDerivedLocalization Λ Y).obj K)) := by
  rw [← cancel_mono ((fac f).hom.app K)]
  simp only [Category.assoc]
  rw [← rhoNat e c, NatTrans.naturality_assoc, uMap, Category.assoc, ρD_app]
  simp only [Functor.comp_obj]
  rw [ρD_app e c ((cpb Λ f).obj K), reassoc_of% (e.θ₂ ((cpb Λ f).obj K) (((psC Λ).u f).hom))]
  have m := muD e c f K ((psC Λ).o Y)
  have nf := (fac f).hom.naturality (c.ρ K).hom
  simp only [Functor.comp_map] at nf
  erw [reassoc_of% m]
  rw [Functor.map_comp, Category.assoc, nf, ← Functor.map_comp, ← Functor.map_comp, c.μ_ρ]

end TensoratorUnitorOnComplexes
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace TensoratorUnitorCompat
open QuasiIsoLocalizationExt DerivedTensorUnitor DerivedPullbackLifting DerivedPullbackTensorator DerivedBraidingSymmetric TensoratorBraidingCompat TensoratorUnitorOnComplexes
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

theorem μρ {X Y : SmallScheme₂} (f : X ⟶ Y) (K : D Λ Y) :
    (((μD e c f).app K).app (done Λ Y)).hom ≫ ((e.E X).obj ((derivedEtalePullback Λ f).obj K)).map (uIso Λ f).hom ≫
      (ρD e c X).hom.app ((derivedEtalePullback Λ f).obj K) = (derivedEtalePullback Λ f).map ((ρD e c Y).hom.app K) := by
  refine ext₁ (F := (e.E Y).flip.obj (done Λ Y) ⋙ derivedEtalePullback Λ f) (G := derivedEtalePullback Λ f)
    (fun K => (((μD e c f).app K).app (done Λ Y)).hom ≫ ((e.E X).obj ((derivedEtalePullback Λ f).obj K)).map (uIso Λ f).hom ≫
      (ρD e c X).hom.app ((derivedEtalePullback Λ f).obj K)) (fun K => (derivedEtalePullback Λ f).map ((ρD e c Y).hom.app K)) ?_ ?_ (μρQ e c f) K
  · intro K K' a
    show (derivedEtalePullback Λ f).map (((e.E Y).map a).app (done Λ Y)) ≫ _ = _ ≫ (derivedEtalePullback Λ f).map a
    rw [reassoc_of% muNat1 e c, ← NatTrans.naturality_assoc, rhoNat e c]; simp only [Category.assoc]
  · intro K K' a
    show (derivedEtalePullback Λ f).map (((e.E Y).map a).app (done Λ Y)) ≫ _ = _ ≫ (derivedEtalePullback Λ f).map a
    rw [← Functor.map_comp, ← Functor.map_comp, rhoNat e c]

end TensoratorUnitorCompat
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EtaleDuality.B
namespace TensoratorIdentityCompat
open QuasiIsoLocalizationExt DerivedTensorUnitor DerivedPullbackLifting DerivedPullbackTensorator DerivedBraidingSymmetric TensoratorBraidingCompat
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

theorem derivedPullbackId_app_Q (X : SmallScheme₂) (K : Ch Λ X) : (derivedPullbackIdIso Λ X).hom.app ((SheafDerivedLocalization Λ X).obj K) =
    (fac (𝟙 X)).hom.app K ≫ (SheafDerivedLocalization Λ X).map (((psC Λ).identityIso X).hom.app K) := by
  have h1 := congr_app (whiskerLeft_derivedNatTrans (etalePullbackIdIso Λ X).hom) K
  have h2 := congr_app (whiskerLeft_derivedId (A := Sh Λ X)) K
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app] at h1 h2
  show (dNat (etalePullbackIdIso Λ X).hom).app _ ≫ (dId _).hom.app _ = _
  rw [h1, h2]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp]
  simp [mid]
  rfl

theorem tensorator_id_localization (X : SmallScheme₂) (K L : Ch Λ X) : (((μD e c (𝟙 X)).app ((SheafDerivedLocalization Λ X).obj K)).app ((SheafDerivedLocalization Λ X).obj L)).hom ≫
    ((e.E X).map ((derivedPullbackIdIso Λ X).hom.app ((SheafDerivedLocalization Λ X).obj K))).app _ ≫
      ((e.E X).obj _).map ((derivedPullbackIdIso Λ X).hom.app ((SheafDerivedLocalization Λ X).obj L)) =
    (derivedPullbackIdIso Λ X).hom.app (((e.E X).obj ((SheafDerivedLocalization Λ X).obj K)).obj ((SheafDerivedLocalization Λ X).obj L)) := by
  rw [← cancel_mono (e.θ K L).hom]
  have nd := (derivedPullbackIdIso Λ X).hom.naturality (e.θ K L).hom
  simp only [Functor.id_map] at nd
  rw [← nd, derivedPullbackId_app_Q, derivedPullbackId_app_Q, derivedPullbackId_app_Q]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, Functor.id_obj]
  rw [← NatTrans.naturality_assoc, e.θ₂]
  simp only [Functor.comp_obj]
  rw [reassoc_of% (e.θ₁ _ _)]
  have m := muD e c (𝟙 X) K L
  erw [reassoc_of% m]
  rw [← Functor.map_comp, ← Functor.map_comp]
  erw [c.μ_id]

theorem μid (X : SmallScheme₂) (K L : D Λ X) : (((μD e c (𝟙 X)).app K).app L).hom ≫
    ((e.E X).map ((derivedPullbackIdIso Λ X).hom.app K)).app _ ≫ ((e.E X).obj _).map ((derivedPullbackIdIso Λ X).hom.app L) =
    (derivedPullbackIdIso Λ X).hom.app (((e.E X).obj K).obj L) := by
  refine ext₂ (F := F₁' e (𝟙 X)) (G := e.E X)
    (fun K L => (((μD e c (𝟙 X)).app K).app L).hom ≫
      ((e.E X).map ((derivedPullbackIdIso Λ X).hom.app K)).app _ ≫ ((e.E X).obj _).map ((derivedPullbackIdIso Λ X).hom.app L))
    (fun K L => (derivedPullbackIdIso Λ X).hom.app (((e.E X).obj K).obj L)) ?_ ?_ ?_ ?_ (tensorator_id_localization e c X) K L
  · intro K K' a L
    show (derivedEtalePullback Λ (𝟙 X)).map (((e.E X).map a).app L) ≫ _ = _ ≫ ((e.E X).map a).app L
    have nd := (derivedPullbackIdIso Λ X).hom.naturality a
    simp only [Functor.id_map] at nd
    rw [reassoc_of% muNat1 e c, ← NatTrans.comp_app_assoc, ← Functor.map_comp, nd, Functor.map_comp,
      NatTrans.comp_app_assoc]
    simp only [Functor.id_obj]
    rw [← ((e.E X).map a).naturality]
    simp only [Category.assoc]
  · intro K L L' b
    show (derivedEtalePullback Λ (𝟙 X)).map (((e.E X).obj K).map b) ≫ _ = _ ≫ ((e.E X).obj K).map b
    have nd := (derivedPullbackIdIso Λ X).hom.naturality b
    simp only [Functor.id_map] at nd
    rw [reassoc_of% muNat2 e c, NatTrans.naturality_assoc, ← Functor.map_comp, nd, Functor.map_comp]
    simp only [Category.assoc, Functor.id_obj]
  · intro K K' a L
    exact (derivedPullbackIdIso Λ X).hom.naturality (((e.E X).map a).app L)
  · intro K L L' b
    exact (derivedPullbackIdIso Λ X).hom.naturality (((e.E X).obj K).map b)

end TensoratorIdentityCompat
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EtaleDuality.B
namespace TensoratorCompOnComplexes
open QuasiIsoLocalizationExt DerivedTensorUnitor DerivedPullbackLifting DerivedPullbackTensorator DerivedBraidingSymmetric TensoratorBraidingCompat
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

theorem pullbackComp_localization {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (K : Ch Λ Z) :
    (derivedPullbackCompIso Λ f g fg h).hom.app ((SheafDerivedLocalization Λ Z).obj K) =
      (derivedEtalePullback Λ f).map ((fac g).hom.app K) ≫ (fac f).hom.app ((cpb Λ g).obj K) ≫
        (SheafDerivedLocalization Λ X).map (((psC Λ).cmp f g fg h).hom.app K) ≫ (fac fg).inv.app K :=
  dCompNat3f (pb Λ g) (pb Λ f) (pbComp Λ f g fg h) K

theorem muNat1' {X Y : SmallScheme₂} (f : X ⟶ Y) {K K' : D Λ Y} (a : K ⟶ K') (L : D Λ Y) :
    (derivedEtalePullback Λ f).map (((e.E Y).map a).app L) ≫ ((μD e c f).hom.app K').app L =
      ((μD e c f).hom.app K).app L ≫ ((e.E X).map ((derivedEtalePullback Λ f).map a)).app ((derivedEtalePullback Λ f).obj L) :=
  congr_app ((μD e c f).hom.naturality a) L
theorem muNat2' {X Y : SmallScheme₂} (f : X ⟶ Y) (K : D Λ Y) {L L' : D Λ Y} (b : L ⟶ L') :
    (derivedEtalePullback Λ f).map (((e.E Y).obj K).map b) ≫ ((μD e c f).hom.app K).app L' =
      ((μD e c f).hom.app K).app L ≫ ((e.E X).obj ((derivedEtalePullback Λ f).obj K)).map ((derivedEtalePullback Λ f).map b) :=
  ((μD e c f).hom.app K).naturality b

theorem trans3 {X : SmallScheme₂} {A B A' B' : D Λ X} {K' L' K'' L'' : Ch Λ X} (p : A ⟶ A') (q : B ⟶ B')
    (a : A' ⟶ (SheafDerivedLocalization Λ X).obj K') (b : B' ⟶ (SheafDerivedLocalization Λ X).obj L') (x : K' ⟶ K'') (y : L' ⟶ L'') :
    ((e.E X).map (p ≫ a ≫ (SheafDerivedLocalization Λ X).map x)).app B ≫ ((e.E X).obj _).map (q ≫ b ≫ (SheafDerivedLocalization Λ X).map y) ≫ (e.θ K'' L'').hom =
    ((e.E X).map p).app B ≫ ((e.E X).obj _).map q ≫ ((e.E X).map a).app B' ≫ ((e.E X).obj _).map b ≫
      (e.θ K' L').hom ≫ (SheafDerivedLocalization Λ X).map (((T X).map x).app L') ≫ (SheafDerivedLocalization Λ X).map (((T X).obj K'').map y) := by
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← ((e.E X).map ((SheafDerivedLocalization Λ X).map x)).naturality_assoc q, ← ((e.E X).map a).naturality_assoc q,
    ← ((e.E X).map ((SheafDerivedLocalization Λ X).map x)).naturality_assoc b, e.θ₂, reassoc_of% (e.θ₁ x L')]

theorem tensorator_comp_localization {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (K L : Ch Λ Z) :
    (derivedPullbackCompIso Λ f g fg h).hom.app (((e.E Z).obj ((SheafDerivedLocalization Λ Z).obj K)).obj ((SheafDerivedLocalization Λ Z).obj L)) ≫
      (((μD e c fg).app ((SheafDerivedLocalization Λ Z).obj K)).app ((SheafDerivedLocalization Λ Z).obj L)).hom =
    (derivedEtalePullback Λ f).map (((μD e c g).app ((SheafDerivedLocalization Λ Z).obj K)).app ((SheafDerivedLocalization Λ Z).obj L)).hom ≫ (((μD e c f).app _).app _).hom ≫
      ((e.E X).map ((derivedPullbackCompIso Λ f g fg h).hom.app ((SheafDerivedLocalization Λ Z).obj K))).app _ ≫
      ((e.E X).obj _).map ((derivedPullbackCompIso Λ f g fg h).hom.app ((SheafDerivedLocalization Λ Z).obj L)) := by
  let J := ((e.E X).mapIso ((fac fg).app K)).app _ ≪≫ ((e.E X).obj _).mapIso ((fac fg).app L) ≪≫
    e.θ ((cpb Λ fg).obj K) ((cpb Λ fg).obj L)
  rw [← cancel_mono J.hom]
  simp only [J, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  have mfg := muD e c fg K L
  have mg := muD e c g K L
  have mf := muD e c f ((cpb Λ g).obj K) ((cpb Λ g).obj L)
  simp only [Iso.app_hom] at mfg mg mf
  have hK : ∀ W, ((e.E X).map ((derivedPullbackCompIso Λ f g fg h).hom.app ((SheafDerivedLocalization Λ Z).obj K))).app W ≫
      ((e.E X).map ((fac fg).hom.app K)).app W = ((e.E X).map ((derivedEtalePullback Λ f).map ((fac g).hom.app K) ≫
        (fac f).hom.app ((cpb Λ g).obj K) ≫ (SheafDerivedLocalization Λ X).map (((psC Λ).cmp f g fg h).hom.app K))).app W := by
    intro W; rw [← NatTrans.comp_app, ← Functor.map_comp, pullbackComp_localization]; simp
  have hL : ∀ V, ((e.E X).obj V).map ((derivedPullbackCompIso Λ f g fg h).hom.app ((SheafDerivedLocalization Λ Z).obj L)) ≫
      ((e.E X).obj V).map ((fac fg).hom.app L) = ((e.E X).obj V).map ((derivedEtalePullback Λ f).map ((fac g).hom.app L) ≫
        (fac f).hom.app ((cpb Λ g).obj L) ≫ (SheafDerivedLocalization Λ X).map (((psC Λ).cmp f g fg h).hom.app L)) := by
    intro V; rw [← Functor.map_comp, pullbackComp_localization]; simp
  erw [mfg]
  simp only [Functor.comp_obj] at mf ⊢
  erw [NatTrans.naturality_assoc ((e.E X).map ((fac fg).hom.app K))]
  rw [reassoc_of% hK]
  simp only [Functor.comp_obj]
  rw [reassoc_of% hL, trans3,
    ← reassoc_of% muNat1' e c f, ← reassoc_of% muNat2' e c f]
  erw [reassoc_of% mf]
  have nd := (derivedPullbackCompIso Λ f g fg h).hom.naturality (e.θ K L).hom
  simp only [Functor.comp_map] at nd
  rw [← reassoc_of% nd, pullbackComp_localization]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have mg2 := congrArg (derivedEtalePullback Λ f).map mg
  simp only [Functor.map_comp] at mg2
  erw [reassoc_of% mg2]
  have nf := (fac f).hom.naturality (c.μ g K L).hom
  simp only [Functor.comp_map] at nf
  rw [reassoc_of% nf]
  simp only [← Functor.map_comp]
  erw [c.μ_cmp f g fg h K L]

end TensoratorCompOnComplexes
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EtaleDuality.B
namespace TensoratorCompCompat
open QuasiIsoLocalizationExt DerivedTensorUnitor DerivedPullbackLifting DerivedPullbackTensorator DerivedBraidingSymmetric TensoratorBraidingCompat TensoratorCompOnComplexes
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

theorem μcmp {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (K L : D Λ Z) :
    (derivedPullbackCompIso Λ f g fg h).hom.app (((e.E Z).obj K).obj L) ≫ (((μD e c fg).app K).app L).hom =
      (derivedEtalePullback Λ f).map (((μD e c g).app K).app L).hom ≫ (((μD e c f).app _).app _).hom ≫
        ((e.E X).map ((derivedPullbackCompIso Λ f g fg h).hom.app K)).app _ ≫ ((e.E X).obj _).map ((derivedPullbackCompIso Λ f g fg h).hom.app L) := by
  simp only [Iso.app_hom]
  refine ext₂ (F := e.E Z ⋙ (Functor.whiskeringRight _ _ _).obj (derivedEtalePullback Λ g ⋙ derivedEtalePullback Λ f)) (G := F₂' e fg)
    (fun K L => (derivedPullbackCompIso Λ f g fg h).hom.app (((e.E Z).obj K).obj L) ≫ ((μD e c fg).hom.app K).app L)
    (fun K L => (derivedEtalePullback Λ f).map (((μD e c g).hom.app K).app L) ≫ ((μD e c f).hom.app _).app _ ≫
        ((e.E X).map ((derivedPullbackCompIso Λ f g fg h).hom.app K)).app _ ≫ ((e.E X).obj _).map ((derivedPullbackCompIso Λ f g fg h).hom.app L))
    ?_ ?_ ?_ ?_ ?_ K L
  · intro K K' a L
    show (derivedEtalePullback Λ g ⋙ derivedEtalePullback Λ f).map (((e.E Z).map a).app L) ≫ _ = _ ≫ ((e.E X).map ((derivedEtalePullback Λ fg).map a)).app ((derivedEtalePullback Λ fg).obj L)
    rw [NatTrans.naturality_assoc, muNat1' e c fg, Category.assoc]
  · intro K L L' b
    show (derivedEtalePullback Λ g ⋙ derivedEtalePullback Λ f).map (((e.E Z).obj K).map b) ≫ _ = _ ≫ ((e.E X).obj ((derivedEtalePullback Λ fg).obj K)).map ((derivedEtalePullback Λ fg).map b)
    rw [NatTrans.naturality_assoc, muNat2' e c fg, Category.assoc]
  · intro K K' a L
    show (derivedEtalePullback Λ f).map ((derivedEtalePullback Λ g).map (((e.E Z).map a).app L)) ≫ _ = _ ≫ ((e.E X).map ((derivedEtalePullback Λ fg).map a)).app ((derivedEtalePullback Λ fg).obj L)
    have nd := (derivedPullbackCompIso Λ f g fg h).hom.naturality a
    simp only [Functor.comp_map] at nd
    rw [← Functor.map_comp_assoc, muNat1' e c g, Functor.map_comp_assoc, reassoc_of% muNat1' e c f,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, nd, Functor.map_comp, NatTrans.comp_app_assoc,
      ← ((e.E X).map ((derivedEtalePullback Λ fg).map a)).naturality]
    simp only [Category.assoc]
  · intro K L L' b
    show (derivedEtalePullback Λ f).map ((derivedEtalePullback Λ g).map (((e.E Z).obj K).map b)) ≫ _ = _ ≫ ((e.E X).obj ((derivedEtalePullback Λ fg).obj K)).map ((derivedEtalePullback Λ fg).map b)
    have nd := (derivedPullbackCompIso Λ f g fg h).hom.naturality b
    simp only [Functor.comp_map] at nd
    rw [← Functor.map_comp_assoc, muNat2' e c g, Functor.map_comp_assoc, reassoc_of% muNat2' e c f,
      NatTrans.naturality_assoc, ← Functor.map_comp, nd, Functor.map_comp]
    simp only [Category.assoc]
  · intro K L
    have := tensorator_comp_localization e c f g fg h K L
    simpa only [Iso.app_hom] using this

end TensoratorCompCompat
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DerivedTensorSystem
open QuasiIsoLocalizationExt DerivedTensorUnitor DerivedPullbackLifting DerivedPullbackTensorator DerivedBraidingSymmetric TensoratorBraidingCompat TensoratorUnitorOnComplexes TensoratorUnitorCompat TensoratorIdentityCompat TensoratorCompCompat
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

def dTS : TS (psD Λ) e.E where
  β K L := ((βD e c _).app K).app L
  β_nat a b := βnat e c a b
  β_β K L := βD_βD e c _ K L
  ρ K := (ρD e c _).app K
  ρ_nat a := rhoNat e c a
  μ f K L := ((μD e c f).app K).app L
  μ_nat₁ f _ _ a L := muNat1 e c f a L
  μ_nat₂ f K _ _ b := muNat2 e c f K b
  μ_β f K L := μβ e c f K L
  μ_ρ f K := μρ e c f K
  μ_cmp f g fg h K L := μcmp e c f g fg h K L
  μ_id K L := μid e c _ K L

theorem derivedTensor_tensorator_compatible : MuD c e (dTS e c) := fun f K L => muD e c f K L

end DerivedTensorSystem
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DerivedTensorShift
open QuasiIsoLocalizationExt DerivedTensorUnitor DerivedPullbackLifting DerivedPullbackTensorator DerivedBraidingSymmetric TensoratorBraidingCompat TensoratorUnitorOnComplexes DerivedTensorSystem LocalizedBifunctorShift LocalizedBifunctorMonoidal
variable {Λ : Type} [CommRing Λ] {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (e : DerivedBifunctorLift T) (c : TS (psC Λ) T)

abbrev ls (tc : TensorShiftSystem (pcC (Λ := Λ)) c) (X : SmallScheme₂) : ShiftedBifunctorLift (Ch Λ X) (D Λ X) where
  Q := SheafDerivedLocalization Λ X
  W := SheafQuasiIso X
  loc := inferInstance
  cid := inferInstance
  qc := inferInstance
  T := T X
  E := e.E X
  θ := e.θ
  θ₁ := e.θ₁
  θ₂ := e.θ₂
  cs L := tc.cs L
  cn b := tc.cs_nat b

abbrev lm (tc : TensorShiftSystem (pcC (Λ := Λ)) c) {X Y : SmallScheme₂} (f : X ⟶ Y) : PullbackLiftComparison (ls e c tc Y) (ls e c tc X) where
  P := cpb Λ f
  P' := derivedEtalePullback Λ f
  g := fac f
  gc := inferInstance
  μ := c.μ f
  μ' K L := ((μD e c f).app K).app L
  n₁ a L := muNat1 e c f a L
  n₂ K _ _ b := muNat2 e c f K b
  hμ K L := muD e c f K L
  hc K L n := tc.cs_μ f K L n

theorem derivedSystem_shift_compatible (tc : TensorShiftSystem (pcC (Λ := Λ)) c) : Nonempty (TensorShiftSystem (pcD (Λ := Λ)) (dTS e c)) :=
  ⟨{ cs := fun {X} L => (ls e c tc X).cs' L
     cs_nat := fun {X} _ _ b => (ls e c tc X).cn' b
     cs_ρ := fun {X} K n => (ls e c tc X).ρ_abs ((psC Λ).o X) c.ρ (fun K => (ρD e c X).app K)
       (fun g => rhoNat e c g) (fun K => ρD_app e c K) tc.cs_ρ K n
     cs_μ := fun f K L n => PullbackLiftComparison.cs_μ (lm e c tc f) n K L }⟩

end DerivedTensorShift
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
theorem derivedTensorStructureExists_holds (Λ : Type) [Field Λ] : DerivedTensorStructureExists Λ := by
  intro T c tc _ _ e
  exact ⟨DerivedTensorSystem.dTS e c, DerivedTensorSystem.derivedTensor_tensorator_compatible e c, DerivedTensorShift.derivedSystem_shift_compatible e c tc⟩
end EtaleDuality.B
end
end
