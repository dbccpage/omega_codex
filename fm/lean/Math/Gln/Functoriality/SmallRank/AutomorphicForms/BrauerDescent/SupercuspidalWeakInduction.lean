import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.InducedSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LFactorPolynomial
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.WeakInductionSupercuspidal
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem of_supp {x : Pt} {φ y : Cl x} (h : 0 < dm φ) (e : supp φ = {y}) : Cu φ := by
  obtain ⟨M, a, b⟩ := LocalHarmonicAnalysis.LinkedSegments.cs h
  have e2 : (M : Multiset (Cl x)) = {y} := (b.sq.supp_eq_of_subquotient_supercuspidal a).symm.trans e
  have e3 : M = [y] := by
    have : (M : Multiset (Cl x)) = ([y] : List (Cl x)) := e2
    have p := Multiset.coe_eq_coe.1 this
    exact List.perm_singleton.1 p
  subst e3
  have cy : Cu y := a y (by simp)
  have : φ = y := (LocalHarmonicAnalysis.LinkedSegments.self_aux cy.pos).2 φ b.sq
  exact this ▸ cy

variable {K : Fld} [NumberField K] {n : ℕ}
theorem supercuspidal_localComponentClass (π : Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal) {w : AutomorphicTensorProduct.Pl K} (e : P.under (𝓞 K) = w.asIdeal)
    (c : Cu (clP π P hP)) : Cu (localComponentClass π w) := by
  obtain rfl : (pt K P hP).v = w := IsDedekindDomain.HeightOneSpectrum.ext e
  exact c

theorem conj_of {L E : Fld} [NumberField L] [NumberField E] (h : L ≤ E) {P : Ideal Zb} (hP : P.IsMaximal) (y : Pt)
    (hy : y.k = E) (e : y.P.under (𝓞 L) = (pt L P hP).v.asIdeal) : ∃ g ∈ Gal L, y.P = g • P := by
  subst hy
  have := WeilDeligneTheory.weil.mv (pt L P hP) y h e
  exact ⟨_, this.1, this.2⟩
end DworkFamily.WeakInductionSupercuspidal
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open DworkFamily.WeakInductionSupercuspidal

theorem splitInductionSupercuspidal_of_inputs (x2 : _root_.TotallyRealFunctoriality.X2) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (RT : LocalLanglandsCorrespondence.ReciprocityTransport) : DworkFamily.BrauerGaloisStep.SplitInductionSupercuspidal := by
  intro L E _ _ cL cE h b A P hP ub uA W hyp a ha hr
  have gl : BaseChangeAndInduction.Glob := I.glob
  have H : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨Z, I, LocalLanglandsCorrespondence.galA, LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA⟩
  obtain ⟨v, hv⟩ : ∃ v : AutomorphicTensorProduct.Pl L, v = (pt L P hP).v := ⟨_, rfl⟩
  have uB : AutomorphicTensorProduct.Unit ({b} : Isob E) := fun π m => by rw [Multiset.mem_singleton.1 m]; exact ub
  have iw : _root_.TotallyRealFunctoriality.IsWeilInduction h {b} A := ((x2 L E h (Or.inr cL) (Or.inr cE)) A {b} uA uB).2 W
  have sp : SplitIn h v := (BaseChangeAndInduction.Q.splitIn_iff h v).2 fun P' m o => by
    obtain ⟨g, hg, e⟩ := conj_of (L := L) (E := L) le_rfl hP (pt L P' m) rfl (by rw [← hv]; exact o)
    have e' : P' = g • P := e
    rw [e']
    exact (hyp g hg).1
  have ex1 : ∀ w, ∃ q : Cl (ptV E w) → Cl (ptV L v), w ∈ ov h v →
      ∃ e, IsSplitCompletionIso (incl h) v w e ∧ q = pull e.toRingHom := fun w => by
    by_cases m : w ∈ ov h v
    · obtain ⟨-, e, he⟩ := _root_.TotallyRealFunctoriality.CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn sp (BaseChangeAndInduction.mem_placesOver₆.1 m)
      exact ⟨_, fun _ => ⟨e, he, rfl⟩⟩
    · exact ⟨fun _ => ch 1, fun m' => absurd m' m⟩
  choose q hq using ex1
  have S : isobaricSupport A v = ∑ w ∈ ov h v, (isobaricSupport {b} w).map (q w) := CMBaseChange.support_eq_sum_of_degree_one H RT q hq (iw v)
  have D : ∀ y ∈ isobaricSupport A v, dm y = b.rk := fun y hy => by
    rw [S] at hy
    obtain ⟨w, m, hy⟩ := Multiset.mem_sum.1 hy
    obtain ⟨e, he, hw⟩ := hq w m
    have o : (ptV E w).P.under (𝓞 L) = (pt L P hP).v.asIdeal := by
      rw [← hv]; exact (AutomorphicRepresentationsGL.CM.over_iff h v w (ptV E w).ov).1 (LocalLanglandsCorrespondence.CharacterInduction.ovF.2 m)
    obtain ⟨g, hg, eg⟩ := conj_of h hP (ptV E w) rfl o
    obtain ⟨hP', c⟩ := (hyp g hg).2
    have cw : Cu (localComponentClass b.f w) := supercuspidal_localComponentClass b.f hP' (by rw [← eg]; exact (ptV E w).ov) c
    have s1 : isobaricSupport {b} w = {localComponentClass b.f w} := by
      simp only [isobaricSupport, Multiset.singleton_bind]
      exact cw.supp
    rw [s1, Multiset.map_singleton, Multiset.mem_singleton] at hy
    have fd1 := (_root_.TotallyRealFunctoriality.CompletelySplitPlaces₂.residueDegree_eq_one_and_exists_iso_of_splitIn sp (BaseChangeAndInduction.mem_placesOver₆.1 m)).1
    rw [hy, hw, BaseChangeAndInduction.rank_pull_class (BaseChangeAndInduction.splE_incl he fd1)]
    exact (gl E b.rk b.f w b.2).2.2.2.1
  have dA : dm (localComponentClass a.f v) = a.rk := (gl L a.rk a.f v a.2).2.2.2.1
  have pos : 0 < dm (localComponentClass a.f v) := by rw [dA]; exact a.2
  have sup := (LocalHarmonicAnalysis.LinkedSegments.ex_supp pos).2
  have mem : ∀ y ∈ supp (localComponentClass a.f v), dm y = b.rk := fun y hy => D y (Multiset.mem_bind.2 ⟨a, ha, hy⟩)
  have e2 : ((supp (localComponentClass a.f v)).map dm).sum = Multiset.card (supp (localComponentClass a.f v)) * b.rk := by
    rw [Multiset.map_congr rfl mem, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
  have e3 : Multiset.card (supp (localComponentClass a.f v)) * b.rk = 1 * b.rk := by
    rw [← e2, ← sup, dA, one_mul]; exact hr
  have c1 : Multiset.card (supp (localComponentClass a.f v)) = 1 := Nat.eq_of_mul_eq_mul_right b.2 e3
  obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 c1
  subst hv
  exact ⟨hP, of_supp pos hy⟩
end DworkFamily.BrauerGaloisStep
end
end
