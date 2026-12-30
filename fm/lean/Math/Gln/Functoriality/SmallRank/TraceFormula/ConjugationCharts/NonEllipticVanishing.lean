import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.EllipticCharts
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
section
open scoped Topology ENNReal TensorProduct
open MeasureTheory Filter Polynomial Set
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula.ConjugationCharts
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.NonellipticVanishing
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def IsConjugationInvariant₂ {G : Type} [Group G] (C : Set G) : Prop := ∀ x g, x⁻¹ * g * x ∈ C ↔ g ∈ C
theorem sep_open (hn : 0 < n) : IsOpen {g : GLv (Fin n) v | g.val.charpoly.Separable} := by
  have e : {g : GLv (Fin n) v | g.val.charpoly.Separable} = Units.val ⁻¹'
      {y : Matrix (Fin n) (Fin n) (Fv F v) | resultant y.charpoly (derivative y.charpoly) n (n - 1) ≠ 0} := by
    ext g
    have hd : g.val.charpoly.natDegree = n := by simp
    have := sep_res (Matrix.charpoly_monic g.val) (by rw [hd]; exact hn)
    rw [hd] at this
    exact this
  rw [e]
  exact (isOpen_ne.preimage res_cont).preimage Units.continuous_val
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)]
theorem nbhd (qm : QuotientIntegralExistence) (cov : AddHaarDetScaling (Fv F v)) (hn : 0 < n) (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
    (g : GLv (Fin n) v) (hq : g.val.charpoly.Separable) :
    ∃ B : Set (GLv (Fin n) v), g ∈ B ∧ IsOpen B ∧ IsConjugationInvariant₂ B ∧ B ⊆ {g | g.val.charpoly.Separable} ∧
      ∀ Cs : Set (GLv (Fin n) v), MeasurableSet Cs → IsConjugationInvariant₂ Cs → ∀ f : GLv (Fin n) v → ℂ, Measurable f → Integrable f μ →
        (∀ g ∈ B ∩ Cs, ∀ ν : Measure (Subgroup.centralizer {g}), ν.IsHaarMeasure →
          TwistedOrbitalIntegral₂ (Subgroup.centralizer {g}).subtype ν μ id g f = 0) → ∫ x in B ∩ Cs, f x ∂μ = 0 := by
  classical
  have hW : IsMeasurableZpowersDomain (SupercuspidalOrbitalVanishing.z0 v n) (GLUniformizerDomain v n) :=
    ⟨(SupercuspidalOrbitalVanishing.wd hn).cl.isOpen.measurableSet, (SupercuspidalOrbitalVanishing.wd hn).cen, (SupercuspidalOrbitalVanishing.wd hn).uq⟩
  set q := g.val.charpoly
  have hqm : q.Monic := Matrix.charpoly_monic _
  have hqd : q.natDegree = n := by simp [q]
  obtain ⟨ψG⟩ : Nonempty ((AlgebraicClosure (Fv F v)) ⊗[(Fv F v)] Matrix (Fin n) (Fin n) (Fv F v) ≃ₐ[(AlgebraicClosure (Fv F v))] Matrix (Fin n) (Fin n) (AlgebraicClosure (Fv F v))) := split_mat
  have hpG : DefiniteUnitaryGroup.IsPrd n (Fv F v) g.val q := reducedCharpoly_matrix g
  have h0G := aeval_eq_zero_of_reducedCharpoly hn ψG hpG
  have mG := minpoly_eq hn ψG hpG hq hqd
  let pb := AdjoinRoot.powerBasis' hqm
  have : Module.Finite (Fv F v) (AdjoinRoot q) := pb.finite
  set jG := adjoinRootLiftAeval q g.val h0G
  have ijG := lift_inj mG h0G
  have hy (l : AdjoinRoot q) : ∃ P : (Fv F v)[X], l = aeval (AdjoinRoot.root q) P := by
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective l; exact ⟨P, (AdjoinRoot.aeval_eq P).symm⟩
  have hL : Module.finrank (Fv F v) (AdjoinRoot q) = n := by rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hqd]
  have hAG : Module.finrank (Fv F v) (Matrix (Fin n) (Fin n) (Fv F v)) = n ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have ejG : jG (AdjoinRoot.root q) = g.val := jL_adjoinRoot_root h0G
  have hpG' : DefiniteUnitaryGroup.IsPrd n (Fv F v) (jG (AdjoinRoot.root q)) q := by rw [ejG]; exact hpG
  obtain ⟨πG, hAlgG, hrG⟩ := alg_data hn ψG jG ijG _ hy hL hAG hpG' hq
  have hχ : (Algebra.lmul (Fv F v) (AdjoinRoot q) (AdjoinRoot.root q)).charpoly.Separable := by rw [chi_root hqm]; exact hq
  obtain ⟨rL, CL, hCL, hUM, hrL⟩ := ex_rn pb.basis.equivFun.toLinearMap pb.basis.equivFun.injective
  let P : ℝ → Prop := fun r => (SymplecticTransfer.qv v ^ (n ^ 2))⁻¹ < r ∧ r ≤ 1
  have hPG (x : GLv (Fin n) v) : x ∈ GLUniformizerDomain v n ↔ P ‖Algebra.norm (Fv F v) x.val‖ := by
    show x ∈ UniformizerFundamentalDomain v _ ↔ _; rw [mem_uniformizerFundamentalDomain_iff, hAG]
  have uG : IsUnit (jG (AdjoinRoot.root q)) := by rw [ejG]; exact g.isUnit
  obtain ⟨s₀, hs₀, -, all⟩ := side qm cov μ rL hUM hCL _ hrL jG (AdjoinRoot.root q) πG hAlgG hrG uG hχ hW P hPG
  obtain ⟨hG, -, cG, vG⟩ := all (AdjoinRoot.root q) (by rw [sub_self, map_zero]; exact hs₀)
  have eG : hG.unit = g := Units.ext (by rw [IsUnit.unit_spec, ejG])
  obtain ⟨s, ⟨hch, hv⟩, hs0⟩ := ((cG _ (by rw [eG]; exact (sep_open hn).mem_nhds hq)).and vG).and
    self_mem_nhdsWithin |>.exists
  have hs0' : (0 : ℝ) < s := hs0
  have iS : ∀ x g, x⁻¹ * g * x ∈ {g : GLv (Fin n) v | g.val.charpoly.Separable} ↔ g ∈ {g : GLv (Fin n) v | g.val.charpoly.Separable} :=
    fun x g => by simp only [mem_ofPred_eq, SupercuspidalOrbitalVanishing.charpoly_conj_localGL]
  obtain ⟨hsub, hop⟩ := chart_sub hch subset_rfl iS
  refine ⟨ConjugatesOfBall jG rL (AdjoinRoot.root q) s, ⟨AdjoinRoot.root q, by rw [sub_self, map_zero]; exact hs0'.le, by rw [ejG]⟩,
    hop, sr_conj _ _ _ _, hsub, fun Cs mC iC f hm hi h0 => ?_⟩
  refine hv Cs mC iC f hm hi fun l hl g' hg' hC ν hν => h0 g' ⟨⟨l, hl, by rw [hg']⟩, hC⟩ ν hν
end SimpleTraceFormula.NonellipticVanishing
namespace SimpleTraceFormula
open SimpleTraceFormula.NonellipticVanishing in
theorem nonellipticIntegralVanishing_holds : NonellipticIntegralVanishing := by
  intro qm cov F _ _ v n hn _ _ μ _ f hL hV
  classical
  have hc : Continuous f := hL.1.continuous
  have hm : Measurable f := hc.measurable
  have hi : Integrable f μ := hc.integrable_of_hasCompactSupport hL.2
  let Sp : Set (GLv (Fin n) v) := {g | g.val.charpoly.Separable}
  let Cs : Set (GLv (Fin n) v) := {g | g.val.charpoly.Separable ∧ ¬ Ell g}
  have mC : MeasurableSet Cs := (sep_open hn).measurableSet.inter (SupercuspidalOrbitalVanishing.ell_open hn).measurableSet.compl
  have iC : IsConjugationInvariant₂ Cs := fun x g => by
    have : Ell (x⁻¹ * g * x) ↔ Ell g := by
      show Irreducible _ ↔ Irreducible _
      rw [SupercuspidalOrbitalVanishing.charpoly_conj_localGL]
    simp only [Cs, mem_ofPred_eq, SupercuspidalOrbitalVanishing.charpoly_conj_localGL, this]
  have nb (g : Sp) := nbhd qm (cov F v) hn μ g.1 g.2
  choose B h1 h2 h3 h4 h5 using nb
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable B h2
  let P : Set (GLv (Fin n) v) → Set Unit → Prop := fun a a' => a' = ∅ ∧ MeasurableSet a ∧ IsConjugationInvariant₂ a ∧
    ∀ C, MeasurableSet C → IsConjugationInvariant₂ C → ∫ x in a ∩ C, f x ∂μ = 0
  have e : ⋃ i ∈ T, (B i ∩ Cs) = Cs := by
    rw [← iUnion₂_inter, hU]
    refine inter_eq_right.2 fun g hg => mem_iUnion.2 ⟨⟨g, hg.1⟩, h1 _⟩
  have := ConjugationCharts.un (μ' := (0 : Measure Unit)) (f' := 0) hi (integrable_zero _ _ _) P
    (fun a a' b b' ⟨ha, ma, ia, va⟩ ⟨hb, mb, ib, vb⟩ => ⟨by rw [ha, empty_inter], ma.inter mb,
      fun x g => and_congr (ia x g) (ib x g), fun C mC' iC' => by
        rw [inter_assoc]; exact va _ (mb.inter mC') fun x g => and_congr (ib x g) (iC' x g)⟩)
    (fun a a' ⟨ha, ma, _, va⟩ => ⟨ma, by rw [ha]; exact MeasurableSet.empty, by
      have := va univ MeasurableSet.univ fun _ _ => Iff.rfl
      rw [inter_univ] at this
      rw [this, ha]; simp⟩)
    hT (fun i => B i ∩ Cs) (fun _ => ∅) (fun i _ => ⟨rfl, (h2 i).measurableSet.inter mC,
      fun x g => and_congr (h3 i x g) (iC x g), fun C mC' iC' => by
        rw [inter_assoc]
        exact h5 i _ (mC.inter mC') (fun x g => and_congr (iC x g) (iC' x g)) f hm hi
          fun g hg ν hν => hV g hg.2.1.1 hg.2.1.2 ν hν⟩)
  rw [e] at this
  simpa using this
end SimpleTraceFormula
end
end
section
open scoped Topology ENNReal TensorProduct
open MeasureTheory Filter Polynomial Set
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
theorem clozel_harris_taylor : ConjugationProperFinitePlace → DivisionAlgebraUnitsProperties → EllipticElementsEmbed → QuotientIntegralExistence → MatchingFunctionsIntegralEq := by
  intro hPRP hDIV hEMB qm
  intro F _ _ v n D _ _ _ _ _ hn hdiv descentField1 hfin _ _ μ _ _ _ μ' _
  obtain ⟨hreg, ellO, ellSep, -, wgC, wgU⟩ := hPRP F v n hn
  obtain ⟨-, -, -, -, -, cW, oW, uW, -, -, isOpen_elliptic, -, mIff, mProps, ellEx, -⟩ := hDIV F v n D hn hdiv descentField1 hfin
  have emb := hEMB F v n D hn hdiv descentField1 hfin
  have ψD : Nonempty (AlgebraicClosure (Fv F v) ⊗[Fv F v] D ≃ₐ[AlgebraicClosure (Fv F v)]
      Matrix (Fin n) (Fin n) (AlgebraicClosure (Fv F v))) := by
    haveI : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by rw [hfin]; positivity)
    letI : DivisionRing D := DivisionRing.ofIsUnitOrEqZero fun a => (em (a = 0)).elim Or.inr fun h => Or.inl (hdiv a h)
    obtain ⟨ψ⟩ := DefiniteUnitaryGroup.nonempty_baseChange_algEquiv_matrix (E := Fv F v) (B := D) (n := n) (by convert hfin) (AlgebraicClosure (Fv F v))
    exact ⟨ψ⟩
  have one : (1 : Dˣ) ∈ UniformizerFundamentalDomain v D := by
    show (SymplecticTransfer.qv v ^ Module.finrank (Fv F v) D)⁻¹ < ‖Algebra.norm (Fv F v) ((1 : Dˣ) : D)‖ ∧ _
    rw [Units.val_one, map_one, norm_one, hfin]
    refine ⟨inv_lt_one_of_one_lt₀ (one_lt_pow₀ (SymplecticTransfer.one_lt_residueCard₇ v) (by positivity)), le_rfl⟩
  have fx : ConjugationCharts.DivisionAlgebraChartHypotheses v n D :=
    { hn := hn, fin := hfin, psi := ψD
      wG := ⟨SupercuspidalOrbitalVanishing.z0 v n, wgC.2.measurableSet, fun x => by
        simpa using SupercuspidalOrbitalVanishing.z0_comm (v := v) (n := n) 1 x, wgU⟩
      wD := ⟨Units.map (algebraMap (Fv F v) D).toMonoidHom (SymplecticTransfer.unif v), oW.measurableSet,
        fun x => Units.ext (Algebra.commutes _ _), uW⟩
      cD := cW, wDo := oW, oneD := one, ellO := ellO, isOpen_elliptic := isOpen_elliptic, ellSep := ellSep, matchIff := mIff
      matchConj := fun g g' g'' h h' => (mProps g g' h).2.2.2.2 g'' h'
      isConj_of_charpoly_eq := fun g g' hs he => (hreg g hs).2.2.2 g' he
      matchEll := fun g g' h => (mProps g g' h).1, ellEx := ellEx }
  refine ⟨fun g g' hm V hV V' hV' => ConjugationCharts.c1 qm (localAddHaarDetScaling_holds F v) fx μ μ' g g' hm V hV V' hV',
    fun f f' hf hf' hMt => ?_⟩
  exact ConjugationCharts.c2 qm (localAddHaarDetScaling_holds F v) orbitalIntegralLocallyConstant_holds fx emb μ μ' f f' hf hf' hMt.2 (nonregularNull_holds F v n hn μ)
    (nonellipticDivisionNull_holds hDIV F v n D hn hdiv descentField1 hfin μ') (nonellipticIntegralVanishing_holds qm localAddHaarDetScaling_holds F v n hn μ f hf hMt.1)
end SimpleTraceFormula
end
end
