import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.BaseCase
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.Main

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrH

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT Classical

theorem dat_ex (R : Type) [CommRing R] (p f κ : ℕ) (hp : p.Prime) (hf : 1 ≤ f) (hp0 : (p : R) ^ κ = 0)
    (Y : Finset R) (hY : ∀ a ∈ Y, a ^ (p ^ f) = a ∧ IsUnit a) (Q : ℕ) (hQ : Q = p ^ f) :
    ∃ D : PsiSemilinearData.Dat (A0 R Y) Q, (∀ r, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r)) ∧
      D.si (yA R Y) = yA R Y ^ Q ∧ D.y = yA R Y := by
  subst hQ
  obtain ⟨si, hsy, hsc, hbij⟩ := PadicSections.G.FrobeniusDecompositionBase.dec0_holds R p f κ hp hf hp0 Y hY
  exact ⟨⟨si, _, hbij⟩, hsc, hsy, rfl⟩

set_option maxHeartbeats 1000000 in
theorem trpts_of (hMu0 : GeoOfTrT.TruncatedWittTeichmullerFacts) (hMu : GeoOfTrT.TruncatedWittRootsOfUnity) (hBlk : GeoOfTrT.WordBlockMatrixExpansion)
    (hBase : GeoOfTrT.Base) (hFib : GeoOfTrT.FibPts) : GeoOfTrS.TrPts := by
  intro p _ k K _ _ _ _ _ hK y Fs th Fb hb om ha q _ hq I _ h hh hP hPs hf κ hκ w hκw
  have hp : p.Prime := Fact.out
  have hn : 1 ≤ w.length := le_trans hκ hκw
  have hFs0 : (0 : k) ∉ Fs := hb.2.1
  obtain ⟨f0, hf01, hf0⟩ : ∃ f0 : ℕ, 1 ≤ f0 ∧ q = p ^ f0 := by
    haveI := Fintype.ofFinite k
    obtain ⟨n, -, hn⟩ := FiniteField.card k p
    exact ⟨n, n.2, by rw [hq, Nat.card_eq_fintype_card, hn]⟩
  have hqf : q ^ w.length = p ^ (f0 * w.length) :=
    (congrArg (· ^ w.length) hf0).trans (pow_mul p f0 w.length).symm
  have hf1 : 1 ≤ f0 * w.length := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨hp0, hY0⟩ := hMu0 p k om q hq κ Fs hFs0
  obtain ⟨hp2, hY2, hYmu, hcard, hroot, hdiff, hsum, ev, hev⟩ :=
    hMu p k om ha q hq w.length κ (f0 * w.length) Fs hn hκ hqf hFs0
  obtain ⟨D0, hc0, hy0, hyy0⟩ := dat_ex (WittLevelRing om q κ) p f0 κ hp hf01 hp0 (TeichmullerLiftedPoints om q κ Fs)
    (fun a ha => ⟨by rw [← hf0]; exact (hY0 a ha).1, (hY0 a ha).2⟩) q hf0
  haveI : NeZero (p ^ (f0 * w.length)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨D2, hc2, hy2, hyy2⟩ := dat_ex (WittLevelRing om (q ^ (2 * w.length)) κ) p (f0 * w.length) κ hp hf1 hp2
    (TeichmullerLiftedPoints om (q ^ (2 * w.length)) κ Fs) hY2 _ rfl
  obtain ⟨M, hM, N1, hN1⟩ := hBlk p k K hK y Fs th Fb hb om ha q hq I h hh hP hPs hf κ hκ w hκw
    D0 hc0 hy0 hyy0
  have hTr := fun l : Fin Fb.natDegree => PadicSections.G.PsiOperatorTraceMain.psiOperatorTrace_holds (WittLevelRing om (q ^ (2 * w.length)) κ) p
    (f0 * w.length) κ hp hf1 hp2 (TeichmullerLiftedPoints om (q ^ (2 * w.length)) κ Fs) (mu om q w.length κ) hYmu hcard
    hroot hdiff hsum D2 hy2 hc2 hyy2 ev hev (i0 om q (2 * w.length) κ Fs (M l l))
  choose Nl hNl using hTr
  refine ⟨max N1 (Finset.univ.sup Nl), fun N hN hst tt htt => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hNl' : ∀ l, Nl l ≤ N := fun l =>
    le_trans (le_trans (Finset.le_sup (Finset.mem_univ l)) (le_max_right _ _)) hN
  obtain ⟨φ, hφ, hφs, htr⟩ := hN1 N hN1'
  have hT := htr hst
  choose φ' hφ' hφs' hbase using fun l => hBase p k om ha q hq w.length κ (f0 * w.length) Fs hn hκ hqf
    hFs0 D0 hc0 hy0 hyy0 D2 hc2 hy2 hyy2 (M l l) N (φ l) (hφ l) (hφs l)
  have hA0 := fun l => hNl l N (hNl' l) (φ' l) (hφ' l) (hφs' l)
  have hiR : iR om q (2 * w.length) κ (Ideal.Quotient.mk _ tt) =
      Ideal.Quotient.mk _ (incl om q (2 * w.length) tt) := rfl
  have hs : (Ideal.Quotient.mk _ (((q ^ w.length - 1 : ℕ) : ConstructionWittRing om (q ^ (2 * w.length))) *
        incl om q (2 * w.length) tt) : WittLevelRing om (q ^ (2 * w.length)) κ) =
      ∑ z ∈ mu om q w.length κ \ TeichmullerLiftedPoints om (q ^ (2 * w.length)) κ Fs,
        ev z (i0 om q (2 * w.length) κ Fs (∑ l, M l l)) := by
    rw [map_mul, map_natCast, ← hiR, htt, hT, map_sum, Finset.mul_sum, hqf]
    rw [Finset.sum_congr rfl fun l _ => by rw [hbase l, hA0 l], Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_sum, map_sum]
  have H := hFib p k K hK y Fs th Fb hb om ha q hq I h hh hP hPs hf κ hκ w hκw (f0 * w.length) hqf M hM
    ev hev _ hs
  have hsc : ((((q ^ w.length - 1 : ℕ) : ConstructionWittRing om (q ^ (2 * w.length))) *
      incl om q (2 * w.length) tt : ConstructionWittRing om (q ^ (2 * w.length))) : PadicAlgCl p) =
      ((q ^ w.length - 1 : ℕ) : PadicAlgCl p) * (tt : PadicAlgCl p) := by
    simp [incl]
  rw [hsc] at H
  exact H

end GeoOfTrH
end G
end PadicSections
