import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.FormsPointsClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) : T.IsDifferentialFormOf V w (characterFormAtEveryPrime T.toPre0AtEveryPrime V w) := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have he : ∃ g, T.IsDifferentialFormOf V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [characterFormAtEveryPrime, dif_pos he]; exact he.choose_spec

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) {g : T.KK} (hg : T.IsDifferentialFormOf V w g) :
    characterFormAtEveryPrime T.toPre0AtEveryPrime V w = g := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  exact ((hOm X A T V hV).1 w hw).1.unique (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T hV hw) hg

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) : w ∈ SurfaceWeightOneHomsAtEveryPrime A V' ∧ characterFormAtEveryPrime T.toPre0AtEveryPrime V' w = characterFormAtEveryPrime T.toPre0AtEveryPrime V w := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om_atEveryPrime hGal hOm T hV' h.1 h.2⟩

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.ratioField_eq_adjoin_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.KY V = IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime V) := by
  unfold Pre0AtEveryPrime.KY
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [characterFormRatioAtEveryPrime, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om_atEveryPrime hGal hOm T hV hw hg, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om_atEveryPrime hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T hV hw⟩, _, ⟨w', hw', AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T hV hw'⟩, rfl⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) (e : T.E)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) (hV' : IsOpen (conjKernelSubgroupAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V : Set X.F)) :
    characterFormAtEveryPrime T.toPre0AtEveryPrime (conjKernelSubgroupAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V) (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w) =
      T.act e (characterFormAtEveryPrime T.toPre0AtEveryPrime V w) * Dx (T.act e T.x) := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T hV hw)).2.2.2.2 e (conjKernelSubgroupAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V)
    (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w) Dx hDx (fun v v' hv => e3_tr_cond_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V w v v' hv)
  exact AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_eq_of_om_atEveryPrime hGal hOm T hV' h.1 h.2

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_zero_iff_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T T' : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) (hS : T.SameRatioCurve T'.toPre0AtEveryPrime W) {u : X.F → ℂ_[p]} (hu : u ∈ SurfaceWeightOneHomsAtEveryPrime A W) :
    characterFormAtEveryPrime T.toPre0AtEveryPrime W u = 0 ↔ characterFormAtEveryPrime T'.toPre0AtEveryPrime W u = 0 := by
  have h := hS 1 ![u] ![characterFormAtEveryPrime T.toPre0AtEveryPrime W u] ![characterFormAtEveryPrime T'.toPre0AtEveryPrime W u]
    (fun j => by
      fin_cases j
      exact ⟨hu, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T hW hu, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T' hW hu⟩) 1 (MvPolynomial.X 0) (isHomogeneous_X _ _)
  simpa using h

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_rel_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T T' : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0AtEveryPrime W)
    (P : MvPolynomial (e3_I_atEveryPrime T.toPre0AtEveryPrime) (Qb p)) :
    aeval (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime) P = 0 ↔ aeval (e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime) P = 0 := by
  obtain ⟨n, f, _, P0, rfl⟩ := exists_fin_rename P
  rw [aeval_rename, aeval_rename]
  set N : Subgroup X.F := ⨅ j, (f j).1.1 with hNdef
  have hN : IsOpen (N : Set X.F) := by
    rw [hNdef, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => (f j).2.1
  obtain ⟨W, hW, hWN, hS⟩ := hgood N hN
  have hWj : ∀ j, W ≤ (f j).1.1 := fun j => le_trans hWN (iInf_le _ j)
  set u : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.1
  set u' : Fin n → X.F → ℂ_[p] := fun j => (f j).1.2.2
  have hu : ∀ j, u j ∈ SurfaceWeightOneHomsAtEveryPrime A W := fun j => (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).1
  have hu' : ∀ j, u' j ∈ SurfaceWeightOneHomsAtEveryPrime A W := fun j => (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).1
  set a : Fin n → T.KK := fun j => characterFormAtEveryPrime T.toPre0AtEveryPrime W (u j)
  set b : Fin n → T.KK := fun j => characterFormAtEveryPrime T.toPre0AtEveryPrime W (u' j)
  set a' : Fin n → T'.KK := fun j => characterFormAtEveryPrime T'.toPre0AtEveryPrime W (u j)
  set b' : Fin n → T'.KK := fun j => characterFormAtEveryPrime T'.toPre0AtEveryPrime W (u' j)
  have hb : ∀ j, b j ≠ 0 := fun j => by
    show characterFormAtEveryPrime T.toPre0AtEveryPrime W (u' j) ≠ 0
    rw [(AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]; exact (f j).2.2.2.2
  have hb' : ∀ j, b' j ≠ 0 := fun j => fun h => hb j ((AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_zero_iff_atEveryPrime hGal hOm T T' hW hS (hu' j)).2 h)
  have e1 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime ∘ f = fun j => a j / b j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, characterFormRatioAtEveryPrime, a, b, u, u']
    rw [(AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.1).2,
      (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime hGal hOm T (f j).2.1 hW (hWj j) (f j).2.2.2.1).2]
  have e2 : e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime ∘ f = fun j => a' j / b' j := by
    funext j
    simp only [Function.comp_apply, e3_ι_atEveryPrime, characterFormRatioAtEveryPrime, a', b', u, u']
    have h1 : (f j).1.2.1 ∈ SurfaceWeightOneHomsAtEveryPrime A (f j).1.1 := (f j).2.2.1
    have h2 : (f j).1.2.2 ∈ SurfaceWeightOneHomsAtEveryPrime A (f j).1.1 := (f j).2.2.2.1
    rw [(AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime hGal hOm T' (f j).2.1 hW (hWj j) h1).2, (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime hGal hOm T' (f j).2.1 hW (hWj j) h2).2]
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
      · exact ⟨hu j, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T hW (hu j), AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T' hW (hu j)⟩
      · exact ⟨hu' j, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T hW (hu' j), AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.om_classForm_atEveryPrime hGal hOm T' hW (hu' j)⟩)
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
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_S_le_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) :
    e3_S_atEveryPrime T.toPre0AtEveryPrime V ⊆ IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) := by
  rintro _ ⟨w, hw, w', hw', rfl⟩
  by_cases h : characterFormAtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [characterFormRatioAtEveryPrime, h, div_zero]; exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨(V, w, w'), hV, hw, hw', h⟩, rfl⟩

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_top_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) (hT : T.Tower) :
    IntermediateField.adjoin (Qb p) (Set.range (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨V, hV, hz⟩ := hT z
  rw [AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.ratioField_eq_adjoin_atEveryPrime hGal hOm T hV] at hz
  exact (IntermediateField.adjoin_le_iff.2 (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_S_le_atEveryPrime hGal hOm T hV)) hz

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_theta_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (T T' : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) (hT : T.Tower)
    (hgood : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameRatioCurve T'.toPre0AtEveryPrime W) :
    ∃ θ : T.KK →+* T'.KK, (∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧
      ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ SurfaceWeightOneHomsAtEveryPrime A V, ∀ u' ∈ SurfaceWeightOneHomsAtEveryPrime A V,
        θ (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime V u u') = characterFormRatioAtEveryPrime T'.toPre0AtEveryPrime V u u' := by
  obtain ⟨θ, h1, h2⟩ := e3_gl (K := Qb p) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T.toPre0AtEveryPrime) (e3_ι_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime)
    (fun P => (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_rel_atEveryPrime hGal hOm T T' hgood P).1) (fun P => (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_rel_atEveryPrime hGal hOm T T' hgood P).2)
    (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_top_atEveryPrime hGal hOm T hT)
  refine ⟨θ, h1, fun V hV u hu u' hu' => ?_⟩
  by_cases h : characterFormAtEveryPrime T.toPre0AtEveryPrime V u' = 0
  · obtain ⟨W, hW, hWV, hS⟩ := hgood V hV
    have r1 := AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime hGal hOm T hV hW hWV hu'
    have r2 := AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_res_atEveryPrime hGal hOm T' hV hW hWV hu'
    have h' : characterFormAtEveryPrime T'.toPre0AtEveryPrime V u' = 0 := by
      rw [← r2.2]; exact (AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.e3_zero_iff_atEveryPrime hGal hOm T T' hW hS r1.1).1 (by rw [r1.2]; exact h)
    rw [characterFormRatioAtEveryPrime, characterFormRatioAtEveryPrime, h, h', div_zero, div_zero, map_zero]
  · exact h2 ⟨(V, u, u'), hV, hu, hu', h⟩

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.isOpen_conj_and_conj_form_mem_atEveryPrime (hConj : AbsoluteGrothendieck.ClosedSurfaceTowers.N.ConjugationStatementAtEveryPrime p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) :
    IsOpen (conjKernelSubgroupAtEveryPrime f V : Set X.F) ∧ e3_tr_atEveryPrime f w ∈ SurfaceWeightOneHomsAtEveryPrime A (conjKernelSubgroupAtEveryPrime f V) := by
  obtain ⟨T', φ, -, -, -, -, hφOm, -, -⟩ := hConj X A T f
  have h := hφOm V (conjKernelSubgroupAtEveryPrime f V) w (e3_tr_atEveryPrime f w) hV (fun v v' hv => e3_tr_cond_atEveryPrime f V w v v' hv)
  exact ⟨h.1, h.2.1.2 hw⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.act_formRatio_atEveryPrime (hGal : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (hOm : AbsoluteGrothendieck.ClosedSurfaceTowers.N.DifferentialOfCharacterAtEveryPrime p) (hConj : AbsoluteGrothendieck.ClosedSurfaceTowers.N.ConjugationStatementAtEveryPrime p) (T : AbsoluteGrothendieck.ClosedSurfaceTowers.N.FinitelyRamifiedPretowerAtEveryPrime A) (e : T.E)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) (hw' : w' ∈ SurfaceWeightOneHomsAtEveryPrime A V) :
    T.act e (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime V w w') =
      characterFormRatioAtEveryPrime T.toPre0AtEveryPrime (conjKernelSubgroupAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V) (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w) (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w') := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime htop
  obtain ⟨Dx, hDx, -⟩ := (hOm X A T ⊤ htop).2
  obtain ⟨hV', hwt'⟩ := AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.isOpen_conj_and_conj_form_mem_atEveryPrime hConj T (e : ArithSemidirectProductAtEveryPrime A) hV hw'
  symm
  rw [characterFormRatioAtEveryPrime, characterFormRatioAtEveryPrime, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj_atEveryPrime hGal hOm T e Dx hDx hV hw hV', AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj_atEveryPrime hGal hOm T e Dx hDx hV hw' hV']
  by_cases hb : characterFormAtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [hb, div_zero, map_zero, zero_mul, div_zero]
  · have hc : Dx (T.act e T.x) ≠ 0 := by
      intro hc
      apply hb
      have k := AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj_atEveryPrime hGal hOm T e⁻¹ Dx hDx hV' hwt' (by
        rw [InvMemClass.coe_inv, conjKernelSubgroup_inv_conjKernelSubgroup_atEveryPrime]; exact hV)
      rw [InvMemClass.coe_inv, conjKernelSubgroup_inv_conjKernelSubgroup_atEveryPrime, e3_tr_inv_atEveryPrime, AbsoluteGrothendieck.ClosedSurfaceTowers.N.R.classForm_conj_atEveryPrime hGal hOm T e Dx hDx hV hw' hV', hc,
        mul_zero, map_zero, zero_mul] at k
      exact k
    rw [mul_div_mul_right _ _ hc, map_div₀]

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3

end
