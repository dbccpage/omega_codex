import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

def BlowupOfNoetherianIsNoetherian : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), IsBlowup π Z → AlgebraicGeometry.IsNoetherian X'

structure AmbientStage {S : Scheme.{u}} (s : BlowupData S) (n : ℕ) : Type (u + 1) where
  amb : Scheme.{u}
  emb : s.obj n ⟶ amb
  emb_isClosedImmersion : AlgebraicGeometry.IsClosedImmersion emb
  seqField1 : n ≤ s.length → AlgebraicGeometry.IsNoetherian amb

private theorem isClosedImmersion_isoZero_comp_aux {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (s : BlowupData S) :
    AlgebraicGeometry.IsClosedImmersion (s.isoZero.hom ≫ ι) := by
  have : AlgebraicGeometry.IsClosedImmersion s.isoZero.hom := inferInstance
  infer_instance

private theorem isNoetherian_blowup_aux (hno : BlowupOfNoetherianIsNoetherian.{u})
    {A : Scheme.{u}} (hA : AlgebraicGeometry.IsNoetherian A) (Z : A.IdealSheafData) :
    AlgebraicGeometry.IsNoetherian (blowup Z) := by
  have := hA
  exact hno A (blowup Z) (blowup.proj Z) Z (blowup.isBlowup_proj Z)

private theorem comap_imageIdeal {S' A : Scheme.{u}} (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) :
    (imageIdeal σ J).comap σ = J := by
  have h : imageIdeal σ J = J.map σ := rfl
  rw [h]
  exact comap_pushforward_of_isClosedImmersion σ J

private theorem support_comap_subset {S' A : Scheme.{u}} (σ : S' ⟶ A) (Z : A.IdealSheafData) :
    σ.base ⁻¹' (Z.support : Set ↥A) ⊆ ((Z.comap σ).support : Set ↥S') := by
  simp [Scheme.IdealSheafData.support_comap]

private theorem exists_step_aux (hres : BlowupRestrictsToClosedSubscheme.{u})
    {S' A : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian A] (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) {S'' : Scheme.{u}}
    (f : S'' ⟶ S') (hf : IsBlowup f J)
    (hc : ∀ T ∈ irreducibleComponents ↥S', ¬ T ⊆ (J.support : Set ↥S')) :
    ∃ τ : S'' ⟶ blowup (imageIdeal σ J),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ blowup.proj (imageIdeal σ J) = f ≫ σ ∧
      τ.ker = strictTransform (blowup.proj (imageIdeal σ J)) (imageIdeal σ J) σ.ker := by
  have hπ : IsBlowup (blowup.proj (imageIdeal σ J)) (imageIdeal σ J) :=
    blowup.isBlowup_proj _
  have hcomap : (imageIdeal σ J).comap σ = J := comap_imageIdeal σ J
  have hsupp : ∀ T ∈ irreducibleComponents ↥S',
      ¬ (σ.base '' T) ⊆ ((imageIdeal σ J).support : Set ↥A) := by
    intro T hT hsub
    refine hc T hT ?_
    have h2 := (Set.image_subset_iff.mp hsub).trans (support_comap_subset σ (imageIdeal σ J))
    rwa [hcomap] at h2
  obtain ⟨ψ, hψ1, hψ2⟩ := hres A (blowup (imageIdeal σ J)) S' σ
    (blowup.proj (imageIdeal σ J)) (imageIdeal σ J) hπ hsupp
  rw [hcomap] at hψ2
  have hab : hψ2.lift f hf.1 ≫ ψ = f := hψ2.lift_comp f hf.1
  have hba : hf.lift ψ hψ2.1 ≫ f = ψ := hf.lift_comp ψ hψ2.1
  have hid1 : hψ2.lift f hf.1 ≫ hf.lift ψ hψ2.1 = 𝟙 S'' := by
    refine hf.lift_ext hf.1 ?_ (Category.id_comp f)
    rw [Category.assoc, hba, hab]
  have hid2 : hf.lift ψ hψ2.1 ≫ hψ2.lift f hf.1 = 𝟙 _ := by
    refine hψ2.lift_ext hψ2.1 ?_ (Category.id_comp ψ)
    rw [Category.assoc, hab, hba]
  have : IsIso (hψ2.lift f hf.1) := ⟨⟨hf.lift ψ hψ2.1, hid1, hid2⟩⟩
  refine ⟨hψ2.lift f hf.1 ≫
      (strictTransform (blowup.proj (imageIdeal σ J)) (imageIdeal σ J) σ.ker).subschemeι,
    inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hψ1, ← Category.assoc, hab]
  · rw [Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_subschemeι _

private theorem exists_ambientStepHom (hres : BlowupRestrictsToClosedSubscheme.{u})
    (_hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ∃ τ : s.obj (n + 1) ⟶ blowup (imageIdeal σ (s.center n)),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ blowup.proj (imageIdeal σ (s.center n)) = s.map n ≫ σ ∧
      τ.ker = strictTransform (blowup.proj (imageIdeal σ (s.center n)))
          (imageIdeal σ (s.center n)) σ.ker := by
  have := hσ
  have := hA
  have : AlgebraicGeometry.IsLocallyNoetherian A := inferInstance
  exact exists_step_aux hres σ (s.center n) (s.map n) (s.isBlowup n hn) hc

private def ambientStepHom (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    s.obj (n + 1) ⟶ blowup (imageIdeal σ (s.center n)) :=
  (exists_ambientStepHom hres hno s n hn A σ hσ hA hc).choose

private theorem isClosedImmersion_ambientStepHom (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    AlgebraicGeometry.IsClosedImmersion (ambientStepHom hres hno s n hn A σ hσ hA hc) :=
  (exists_ambientStepHom hres hno s n hn A σ hσ hA hc).choose_spec.1

private theorem ambientStepHom_comp (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ambientStepHom hres hno s n hn A σ hσ hA hc ≫ blowup.proj (imageIdeal σ (s.center n)) =
      s.map n ≫ σ :=
  (exists_ambientStepHom hres hno s n hn A σ hσ hA hc).choose_spec.2.1

private theorem ker_ambientStepHom (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    (ambientStepHom hres hno s n hn A σ hσ hA hc).ker =
      strictTransform (blowup.proj (imageIdeal σ (s.center n)))
        (imageIdeal σ (s.center n)) σ.ker :=
  (exists_ambientStepHom hres hno s n hn A σ hσ hA hc).choose_spec.2.2

private def ambientStageZero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) : AmbientStage s 0 where
  amb := X
  emb := s.isoZero.hom ≫ ι
  emb_isClosedImmersion := isClosedImmersion_isoZero_comp_aux ι s
  seqField1 := fun _ => inferInstance

private def ambientStageStep (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : AmbientStage s n) :
    Σ t : AmbientStage s (n + 1), (t.amb ⟶ st.amb) :=
  if h : n < s.length then
    ⟨{ amb := blowup (imageIdeal st.emb (s.center n))
       emb := ambientStepHom hres hno s n h st.amb st.emb st.emb_isClosedImmersion
         (st.seqField1 (Nat.le_of_lt h)) (descentField1 n h)
       emb_isClosedImmersion := isClosedImmersion_ambientStepHom hres hno s n h st.amb st.emb
         st.emb_isClosedImmersion (st.seqField1 (Nat.le_of_lt h)) (descentField1 n h)
       seqField1 := fun _ =>
         isNoetherian_blowup_aux hno (st.seqField1 (Nat.le_of_lt h))
           (imageIdeal st.emb (s.center n)) },
     blowup.proj (imageIdeal st.emb (s.center n))⟩
  else
    ⟨{ amb := s.obj (n + 1)
       emb := 𝟙 (s.obj (n + 1))
       emb_isClosedImmersion := inferInstance
       seqField1 := fun hle => absurd (Nat.lt_of_succ_le hle) h },
     s.map n ≫ st.emb⟩

private theorem ambientStageStep_isBlowup (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : AmbientStage s n) (h : n < s.length) :
    IsBlowup (ambientStageStep hres hno s descentField1 n st).2 (imageIdeal st.emb (s.center n)) := by
  unfold ambientStageStep
  rw [dif_pos h]
  exact blowup.isBlowup_proj _

private theorem ambientStageStep_emb_comp (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : AmbientStage s n) :
    (ambientStageStep hres hno s descentField1 n st).1.emb ≫ (ambientStageStep hres hno s descentField1 n st).2 =
      s.map n ≫ st.emb := by
  unfold ambientStageStep
  by_cases h : n < s.length
  · rw [dif_pos h]
    exact ambientStepHom_comp hres hno s n h st.amb st.emb st.emb_isClosedImmersion
      (st.seqField1 (Nat.le_of_lt h)) (descentField1 n h)
  · rw [dif_neg h]
    exact Category.id_comp _

private theorem ambientStageStep_ker (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : AmbientStage s n) (h : n < s.length) :
    (ambientStageStep hres hno s descentField1 n st).1.emb.ker =
      strictTransform (ambientStageStep hres hno s descentField1 n st).2
        (imageIdeal st.emb (s.center n)) st.emb.ker := by
  unfold ambientStageStep
  rw [dif_pos h]
  exact ker_ambientStepHom hres hno s n h st.amb st.emb st.emb_isClosedImmersion
    (st.seqField1 (Nat.le_of_lt h)) (descentField1 n h)

private def ambientStage {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ∀ n : ℕ, AmbientStage s n := fun n =>
  Nat.rec (motive := fun n => AmbientStage s n) (ambientStageZero ι s)
    (fun m st => (ambientStageStep hres hno s descentField1 m st).1) n

private def ambientStageMap {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (ambientStage ι s hres hno descentField1 (n + 1)).amb ⟶ (ambientStage ι s hres hno descentField1 n).amb :=
  (ambientStageStep hres hno s descentField1 n (ambientStage ι s hres hno descentField1 n)).2

private theorem isBlowup_ambientStageMap {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    IsBlowup (ambientStageMap ι s hres hno descentField1 n)
      (imageIdeal (ambientStage ι s hres hno descentField1 n).emb (s.center n)) :=
  ambientStageStep_isBlowup hres hno s descentField1 n (ambientStage ι s hres hno descentField1 n) hn

def ambientTower {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) : BlowupData X where
  length := s.length
  obj := fun n => (ambientStage ι s hres hno descentField1 n).amb
  map := fun n => ambientStageMap ι s hres hno descentField1 n
  isoZero := Iso.refl X
  center := fun n => imageIdeal (ambientStage ι s hres hno descentField1 n).emb (s.center n)
  isBlowup := fun n hn => isBlowup_ambientStageMap ι s hres hno descentField1 n hn

def ambientEmb {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    s.obj n ⟶ (ambientTower ι s hres hno descentField1).obj n :=
  (ambientStage ι s hres hno descentField1 n).emb

@[simp]
theorem ambientTower_length {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (ambientTower ι s hres hno descentField1).length = s.length := rfl

theorem ambientTower_obj_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (ambientTower ι s hres hno descentField1).obj 0 = X := rfl

theorem ambientTower_isoZero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (ambientTower ι s hres hno descentField1).isoZero = Iso.refl X := rfl

@[simp]
theorem ambientTower_center {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (ambientTower ι s hres hno descentField1).center n =
      imageIdeal (ambientEmb ι s hres hno descentField1 n) (s.center n) := rfl

theorem isNoetherian_ambientTower_obj {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((ambientTower ι s hres hno descentField1).obj n) :=
  (ambientStage ι s hres hno descentField1 n).seqField1 hn

theorem isClosedImmersion_ambientEmb {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (ambientEmb ι s hres hno descentField1 n) :=
  (ambientStage ι s hres hno descentField1 n).emb_isClosedImmersion

theorem ambientEmb_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ambientEmb ι s hres hno descentField1 0 = s.isoZero.hom ≫ ι := rfl

theorem ambientEmb_comp_map {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    ambientEmb ι s hres hno descentField1 (n + 1) ≫ (ambientTower ι s hres hno descentField1).map n =
      s.map n ≫ ambientEmb ι s hres hno descentField1 n :=
  ambientStageStep_emb_comp hres hno s descentField1 n (ambientStage ι s hres hno descentField1 n)

theorem ker_ambientEmb_succ {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    (ambientEmb ι s hres hno descentField1 (n + 1)).ker =
      strictTransform ((ambientTower ι s hres hno descentField1).map n)
        ((ambientTower ι s hres hno descentField1).center n)
        (ambientEmb ι s hres hno descentField1 n).ker :=
  ambientStageStep_ker hres hno s descentField1 n (ambientStage ι s hres hno descentField1 n) hn

theorem isPushforwardSeq_ambientTower {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    IsPushforwardSeq ι s.toSeq (ambientTower ι s hres hno descentField1).toSeq := by
  refine ⟨rfl, ⟨fun i _ => ambientEmb ι s hres hno descentField1 i,
    fun i _ => isClosedImmersion_ambientEmb ι s hres hno descentField1 i, ?_, ?_, ?_, ?_⟩⟩
  · show (s.isoZero.hom ≫ ι) ≫ 𝟙 X = s.isoZero.hom ≫ ι
    exact Category.comp_id _
  · intro i hi
    show ambientEmb ι s hres hno descentField1 (i + 1) ≫
        (ambientTower ι s hres hno descentField1).toSeq.blowupMap i =
      s.toSeq.blowupMap i ≫ ambientEmb ι s hres hno descentField1 i
    rw [BlowupData.toSeq_blowupMap, BlowupData.toSeq_blowupMap]
    exact ambientEmb_comp_map ι s hres hno descentField1 i
  · intro i _
    rfl
  · intro i hi
    show (ambientEmb ι s hres hno descentField1 (i + 1)).ker =
      strictTransform ((ambientTower ι s hres hno descentField1).toSeq.blowupMap i)
        ((ambientTower ι s hres hno descentField1).toSeq.center i)
        (ambientEmb ι s hres hno descentField1 i).ker
    rw [BlowupData.toSeq_blowupMap]
    exact ker_ambientEmb_succ ι s hres hno descentField1 i hi

end Hironaka
