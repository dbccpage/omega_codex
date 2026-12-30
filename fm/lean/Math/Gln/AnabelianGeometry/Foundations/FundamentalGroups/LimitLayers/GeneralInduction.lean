import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.BaseCase

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]


def LimitLayerGermsBaseGeneral : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → LimitLayerImage (l := l) S Sf pl As J P 0 = LayerBoundedGerms (A := A) (l := l) S P 0

def LimitLayerGermsSuccGeneral : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → ∀ j : ℕ, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j →
        LimitLayerImage (l := l) S Sf pl As J P (j + 1) = LayerBoundedGerms (A := A) (l := l) S P (j + 1)

def LimitLayerDegreeOfGermsGeneral : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → ∀ j : ℕ, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j →
        LimitLayerDegreeEq (A := A) (l := l) S Sf pl As P j

def LimitLayerGenusOfGermsGeneral : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → ∀ j : ℕ, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j →
        LimitLayerGenusEq (A := A) (l := l) S Sf pl As P j

def KummerRootLimitTransferGeneral : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → ∀ j : ℕ, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j →
      ∀ (y : As) (yi : ∀ i, A i), J y = mk U yi →
        (∃ h : y ^ l ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
          (⟨y ^ l, h⟩ : twT (UP U k) Sf As l _) ∈
            FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) →
        (y ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) ↔
          ∀ᶠ i in (U : Filter ℕ), yi i ∈ twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))

theorem limitLayerGermsGeneral_induction (hB : LimitLayerGermsBaseGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hS : LimitLayerGermsSuccGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hD : LimitLayerDegreeOfGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hG : LimitLayerGenusOfGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J hJ s P hP j
  have hL : ∀ j, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j := by
    intro j
    induction j with
    | zero => exact hB hyp J hJ s P hP
    | succ j ih => exact hS hyp J hJ s P hP j ih
  obtain ⟨d, hd1, hd2⟩ := hD hyp J hJ s P hP j (hL j)
  obtain ⟨gM, hg1, hg2⟩ := hG hyp J hJ s P hP j (hL j)
  exact ⟨hL j, d, hd1, hd2, gM, hg1, hg2⟩
theorem limitLayerGermsBaseGeneral_holds : LimitLayerGermsBaseGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J hJ s P _hP
  have hR : Set.range iota = BoundedDegreeClasses (k := k) U := hyp.2.2.2.2.2.2.2.2.1
  ext x
  constructor
  · rintro ⟨y, ⟨h, hy⟩, rfl⟩
    rw [frattiniLayerField_zero] at hy
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hy
    have hy' : y = algebraMap Sf As z := (congrArg Subtype.val hz).symm
    subst hy'
    rw [hJ z]
    have hz' : iota z ∈ BoundedDegreeClasses (k := k) U := hR ▸ ⟨z, rfl⟩
    obtain ⟨f, hf, N, hN⟩ := hz'
    refine ⟨fun i => algebraMap (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (f i),
      Filter.Eventually.of_forall fun i => ?_, ⟨N, ?_⟩, ?_⟩
    · rw [frattiniLayerField_zero]; exact IntermediateField.algebraMap_mem _ _
    · filter_upwards [hN] with i hi
      rw [mdeg_zero_algebraMap_eq_fdeg]; exact hi
    · rw [← hf]; rfl
  · rintro ⟨yi, hmem, ⟨N, hN⟩, rfl⟩
    classical
    let f : ∀ i, L i := fun i =>
      if h : yi i ∈ (⊥ : IntermediateField (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))))
      then (IntermediateField.mem_bot.mp h).choose else 0
    have hf : ∀ᶠ i in (U : Filter ℕ),
        algebraMap (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (f i) = yi i := by
      filter_upwards [hmem] with i hi
      rw [frattiniLayerField_zero] at hi
      simp only [f, dif_pos hi]
      exact (IntermediateField.mem_bot.mp hi).choose_spec
    have hLs : mk U f ∈ BoundedDegreeClasses (k := k) U := ⟨f, rfl, N, by
      filter_upwards [hf, hN] with i h1 h2
      rw [← h1, mdeg_zero_algebraMap_eq_fdeg] at h2; exact h2⟩
    rw [← hR] at hLs
    obtain ⟨z, hz⟩ := hLs
    refine ⟨algebraMap Sf As z, ⟨IntermediateField.algebraMap_mem _ z, ?_⟩, ?_⟩
    · rw [frattiniLayerField_zero]; exact IntermediateField.mem_bot.mpr ⟨z, rfl⟩
    · rw [hJ z, hz, algebraMap_ultraproduct_mk]
      apply Ideal.Quotient.eq.mpr
      show ∀ᶠ i in (U : Filter ℕ), _ = _
      filter_upwards [hf] with i hi
      rw [Pi.sub_apply, ← hi]
      exact sub_self _

end UltralimitFunctionField
end G
end PadicSections
