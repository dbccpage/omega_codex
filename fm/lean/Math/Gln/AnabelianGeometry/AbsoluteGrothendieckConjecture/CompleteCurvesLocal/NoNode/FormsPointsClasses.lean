import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) : T.IsDifferentialFormOf V w (characterForm T.toPre0 V w) := by
  have := e3_fd hGal T.toPre0 hV
  have he : ∃ g, T.IsDifferentialFormOf V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [characterForm, dif_pos he]; exact he.choose_spec

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {g : T.KK} (hg : T.IsDifferentialFormOf V w g) :
    characterForm T.toPre0 V w = g := by
  have := e3_fd hGal T.toPre0 hV
  exact ((hOm X A T V hV).1 w hw).1.unique (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T hV hw) hg

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ SurfaceWeightOneHoms A V) : w ∈ SurfaceWeightOneHoms A V' ∧ characterForm T.toPre0 V' w = characterForm T.toPre0 V w := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om hGal hOm T hV' h.1 h.2⟩

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.ratioField_eq_adjoin (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.KY V = IntermediateField.adjoin (Qb p) (e3_S T.toPre0 V) := by
  unfold Pre0.KY
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [characterFormRatio, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om hGal hOm T hV hw hg, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T hV hw⟩, _, ⟨w', hw', AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T hV hw'⟩, rfl⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) (e : T.E)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) (hV' : IsOpen (conjKernelSubgroup (e : ArithSemidirectProduct A) V : Set X.F)) :
    characterForm T.toPre0 (conjKernelSubgroup (e : ArithSemidirectProduct A) V) (e3_tr (e : ArithSemidirectProduct A) w) =
      T.act e (characterForm T.toPre0 V w) * Dx (T.act e T.x) := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T hV hw)).2.2.2.2 e (conjKernelSubgroup (e : ArithSemidirectProduct A) V)
    (e3_tr (e : ArithSemidirectProduct A) w) Dx hDx (fun v v' hv => e3_tr_cond (e : ArithSemidirectProduct A) V w v v' hv)
  exact AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om hGal hOm T hV' h.1 h.2

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_zero_iff (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T T' : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameRatioCurve T'.toPre0 W) {u : X.F → ℂ_[p]} (hu : u ∈ SurfaceWeightOneHoms A W) :
    characterForm T.toPre0 W u = 0 ↔ characterForm T'.toPre0 W u = 0 := by
  have h := hS 1 ![u] ![characterForm T.toPre0 W u] ![characterForm T'.toPre0 W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T hW hu, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_rel (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T T' : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0 W)
    (P : MvPolynomial (e3_I T.toPre0) (Qb p)) :
    aeval (e3_ι T.toPre0 T.toPre0) P = 0 ↔ aeval (e3_ι T.toPre0 T'.toPre0) P = 0 := by
  obtain ⟨n, f, _, P0, rfl⟩ := exists_fin_rename P
  rw [aeval_rename, aeval_rename]
  set N : Subgroup X.F := ⨅ j, (f j).1.1 with hNdef
  have hN : IsOpen (N : Set X.F) := by
    rw [hNdef, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => (f j).2.1
  obtain ⟨W, hW, hWN, hS⟩ := hgood N hN
  have hWj : ∀ j, W ≤ (f j).1.1 := fun j => le_trans hWN (iInf_le _ j)
  set u : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.1
  set u' : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.2
  have hu : ∀ j, u j ∈ SurfaceWeightOneHoms A W := fun j => (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ SurfaceWeightOneHoms A W := fun j => (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => characterForm T.toPre0 W (u j)
  set b : Fin n → T.KK := fun j => characterForm T.toPre0 W (u' j)
  set a' : Fin n → T'.KK := fun j => characterForm T'.toPre0 W (u j)
  set b' : Fin n → T'.KK := fun j => characterForm T'.toPre0 W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show characterForm T.toPre0 W (u' j) ≠ 0
    rw [(AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_zero_iff hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι T.toPre0 T.toPre0 ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι, characterFormRatio, a, b, u, u']
    rw [(AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι T.toPre0 T'.toPre0 ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι, characterFormRatio, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ SurfaceWeightOneHoms A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ SurfaceWeightOneHoms A (f j).1.1 := (f j).2.2.2.1
    rw [(AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res hGal hOm T' (f j).2.1 hW (hWj j) h1).2, (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res hGal hOm T' (f j).2.1 hW (hWj j) h2).2]
  rw [e1, e2]
  set Q := homogenizeRatios P0 P0.totalDegree
  have k1 : aeval (fun j => a j / b j) P0 = 0 ↔ aeval (Sum.elim a b) Q = 0 := by
    rw [homogenizeRatios_eval P0 a b hb, mul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)
  have k2 : aeval (fun j => a' j / b' j) P0 = 0 ↔ aeval (Sum.elim a' b') Q = 0 := by
    rw [homogenizeRatios_eval P0 a' b' hb', mul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb' j)
  rw [k1, k2]
  have hQ : (rename (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)) Q).IsHomogeneous (n * P0.totalDegree) :=
    (homogenizeRatios_hom P0).rename_isHomogeneous
  have key := hS (n + n) (fun i => Sum.elim u u' (finSumFinEquiv.symm i))
    (fun i => Sum.elim a b (finSumFinEquiv.symm i)) (fun i => Sum.elim a' b' (finSumFinEquiv.symm i))
    (fun i => by
      rcases finSumFinEquiv.symm i with j | j
      · exact ⟨hu j, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T hW (hu j), AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T hW (hu' j), AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm hGal hOm T' hW (hu' j)⟩)
    _ _ hQ
  rw [aeval_rename, aeval_rename] at key
  have c1 : ((fun i => Sum.elim a b (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a b := by funext i; simp
  have c2 : ((fun i => Sum.elim a' b' (finSumFinEquiv.symm i)) ∘ (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))) =
      Sum.elim a' b' := by funext i; simp
  rw [c1, c2] at key
  exact key

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_S_le (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S T.toPre0 V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : characterForm T.toPre0 V w' = 0
  · rw [characterFormRatio, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_top (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι T.toPre0 T.toPre0)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.ratioField_eq_adjoin hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_S_le hGal hOm T hV)) hz

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_theta (hGal : GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (T T' : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0 W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ SurfaceWeightOneHoms A V, ∀ u' ∈ SurfaceWeightOneHoms A V,
        θ (characterFormRatio T.toPre0 V u u') = characterFormRatio T'.toPre0 V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι T.toPre0 T.toPre0) (e3_ι T.toPre0 T'.toPre0)
    (fun P => (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_rel hGal hOm T T' hgood P).1) (fun P => (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_rel hGal hOm T T' hgood P).2)
    (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_top hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : characterForm T.toPre0 V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res hGal hOm T hV hW hWV hu'
    have r2 := AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res hGal hOm T' hV hW hWV hu'
    have h' : characterForm T'.toPre0 V u' = 0 := by
      rw [← r2.2]; exact (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_zero_iff hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [characterFormRatio, characterFormRatio, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.isOpen_conj_and_conj_form_mem (hConj : AbsoluteGrothendieck.ClosedSurfaceTowers.N.ConjugationStatement p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) (f : ArithSemidirectProduct A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) :
    IsOpen (conjKernelSubgroup f V : Set X.F) ∧ e3_tr f w ∈ SurfaceWeightOneHoms A (conjKernelSubgroup f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (conjKernelSubgroup f V) w (e3_tr f w) hV (fun v v' hv => e3_tr_cond f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}
theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.act_formRatio (hGal : CrossedProductTowers.GaloisTheoryStatement p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacter p) (hConj : AbsoluteGrothendieck.ClosedSurfaceTowers.N.ConjugationStatement p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretower A) (e : T.E)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) (hw' : w' ∈ SurfaceWeightOneHoms A V) :
    T.act e (characterFormRatio T.toPre0 V w w') =
      characterFormRatio T.toPre0 (conjKernelSubgroup (e : ArithSemidirectProduct A) V) (e3_tr (e : ArithSemidirectProduct A) w) (e3_tr (e : ArithSemidirectProduct A) w') := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd hGal T.toPre0 htop
  obtain ⟨Dx, hDx, -⟩ := (hOm X A T ⊤ htop).2
  obtain ⟨hV', hwt'⟩ := AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.isOpen_conj_and_conj_form_mem hConj T (e : ArithSemidirectProduct A) hV hw'
  symm
  rw [characterFormRatio, characterFormRatio, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj hGal hOm T e Dx hDx hV hw hV', AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj hGal hOm T e Dx hDx hV hw' hV']
  by_cases hb : characterForm T.toPre0 V w' = 0
  · rw [hb, div_zero, map_zero, zero_mul, div_zero]
  · have hc : Dx (T.act e T.x) ≠ 0 := by
      intro hc
      apply hb
      have k := AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj hGal hOm T e⁻¹ Dx hDx hV' hwt' (by
        rw [InvMemClass.coe_inv, conjKernelSubgroup_inv_conjKernelSubgroup]; exact hV)
      rw [InvMemClass.coe_inv, conjKernelSubgroup_inv_conjKernelSubgroup, e3_tr_inv, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj hGal hOm T e Dx hDx hV hw' hV', hc,
        mul_zero, map_zero, zero_mul] at k
      exact k
    rw [mul_div_mul_right _ _ hc, map_div₀]

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
end
