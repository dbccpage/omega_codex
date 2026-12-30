import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.Germs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.Roots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.GeneralStatement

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

theorem ncard_labelledPlaces_le {K F : Type} [Field K] [Field F] [Algebra K F] {n s : ℕ} (S : Fin n → HPlace K F)
    (P : Fin s → HPlace K F) : (FrattiniFrame.labelledPlaces S P).ncard ≤ n + s := by
  have h : ∀ {r : ℕ} (f : Fin r → HPlace K F), (Set.range f).ncard ≤ r := by
    intro r f
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  unfold FrattiniFrame.labelledPlaces
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (h S) (h P))

theorem natCast_ne_zero_ringUltraproduct (hlk : ∀ i, (l : k i) ≠ 0) : (l : UP U k) ≠ 0 := by
  intro h0
  have h1 : mk U (fun i => (l : k i)) = mk U (0 : ∀ i, k i) := by
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ 0
    rw [map_zero, ← h0]
    exact map_natCast (Ideal.Quotient.mk (eventuallyZeroIdeal U k)) l
  obtain ⟨i, hi⟩ := (ae_of_mk h1).exists
  exact hlk i hi

theorem layerInduction_step_general (hPA : UltralimitFunFieldAE (k := k) (L := L) U g)
    (hLim : LimitIsFunFieldGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hK1 : TowerGaloisKummerGenerated) (hK2 : UniformLayerBounds) (hDeg : RootDegreeBoundInLayer)
    (hK3 : KummerRootLimitTransferGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hK5 : LayerGeneratorsGermForm (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitLayerGermsSuccGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J hJ s P hP j hLR
  obtain ⟨hStd, -, -, hCI, hl, hlk, hA, -, -, -, -, -, hAsC, hAsAlg⟩ := id hyp
  obtain ⟨hKK, hSfF⟩ := hLim hPA hyp
  have hK1L := (hK1 (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) hKK hSfF hAsC hAsAlg hl
    (natCast_ne_zero_ringUltraproduct hlk) (labels_finite _ _)).2 j
  obtain ⟨N, hN⟩ := hK2 g l (n + s) j hl
  have hNi := fun i => hN (k i) (L i) (A i) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (hStd i).1 (hStd i).2.1
    (hStd i).2.2 (hCI i) (hA i).1 (hA i).2 (hlk i) (labels_finite _ _) (ncard_labelledPlaces_le _ _)
  obtain ⟨N2, hN2⟩ := hK2 g l (n + s) (j + 1) hl
  have hN2i := fun i => hN2 (k i) (L i) (A i) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (hStd i).1 (hStd i).2.1
    (hStd i).2.2 (hCI i) (hA i).1 (hA i).2 (hlk i) (labels_finite _ _) (ncard_labelledPlaces_le _ _)
  let ys := fun i => (hNi i).2.2.2.choose
  have hys := fun i => (hNi i).2.2.2.choose_spec
  have hysM : ∀ i t, ys i t ∈ FrattiniLayerField (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
    intro i t
    rw [(hys i).2]
    exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨t, rfl⟩)
  have hR := hK5 hyp s P hP j N ys (Filter.Eventually.of_forall hysM)
    ⟨N, Filter.Eventually.of_forall fun i t => ((hys i).1 t).2.2⟩ (Filter.Eventually.of_forall fun i => (hys i).2)
  have hfin : ∃ N' : ℕ, ∀ᶠ i in (U : Filter ℕ),
      FiniteDimensional (L i) (FrattiniLayerField (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ∧
      Module.finrank (L i) (FrattiniLayerField (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ≤ N' :=
    ⟨N2, Filter.Eventually.of_forall fun i => ⟨(hN2i i).1, (hN2i i).2.1⟩⟩
  rw [hR]
  apply Set.Subset.antisymm
  · rw [limitLayerImage_class_eq]
    rintro _ ⟨_, ⟨y, hyM, rfl⟩, rfl⟩
    let Cl := Subfield.closure (LayerBoundedGerms (A := A) (l := l) S P j ∪
      Set.range fun t => mk U (fun i => ((ys i t : twT (k i) (L i) (A i) l _) : A i)))
    let T := twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))
    let I : IntermediateField Sf T :=
      { Subfield.comap (J.comp (algebraMap T As)) Cl with
        algebraMap_mem' := fun x => by
          show J (algebraMap Sf As x) ∈ Cl
          apply Subfield.subset_closure
          left
          rw [← hLR]
          exact ⟨algebraMap Sf As x, ⟨IntermediateField.algebraMap_mem _ x,
            IntermediateField.algebraMap_mem _ x⟩, rfl⟩ }
    rw [hK1L] at hyM
    have hle : IntermediateField.adjoin Sf {y | y ^ l ∈ FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))} ≤ I := by
      rw [IntermediateField.adjoin_le_iff]
      intro y' hy'
      show J (y' : As) ∈ Cl
      have := layer_induction_root S nu ze Sf iota pl As hyp hK1 hDeg hK3 J hJ P hP j hLR hfin y' hy'
      rw [hR] at this
      exact this
    exact hle hyM
  · have hsub : (Subfield.closure (LayerBoundedGerms (A := A) (l := l) S P j ∪
        Set.range fun t => mk U (fun i => ((ys i t : twT (k i) (L i) (A i) l _) : A i))) : Set (UP U A)) ⊆
        (Subfield.map J ((FrattiniLayerField (UP U k) Sf As l (j + 1) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))).map
          (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))).val).toSubfield : Set (UP U A)) := by
      apply Subfield.closure_le.mpr
      rintro x (hx | ⟨t, rfl⟩)
      · rw [← hLR, limitLayerImage_class_eq] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, IntermediateField.map_mono _ (frattiniLayerField_le_succ _ _ _ l j _) hy, rfl⟩
      · have := layer_induction_germ S nu ze Sf iota pl As hyp hK3 J hJ P hP j hLR hK1L (fun i => ys i t)
          (Filter.Eventually.of_forall fun i => ((hys i).1 t).1)
          ⟨N, Filter.Eventually.of_forall fun i => ((hys i).1 t).2.1⟩
        rw [limitLayerImage_class_eq] at this
        exact this
    rw [limitLayerImage_class_eq]
    exact hsub

end UltralimitFunctionField
end G
end PadicSections
