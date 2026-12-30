import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DworkTrace.BlockTrace
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Congruence
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Monic
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.Main
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.BlockTrace
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.LinearMap
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PoleFiltration
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.PolynomialDegree
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.FrobeniusLiftPower

noncomputable section

namespace PadicSections
namespace G
namespace BlkA6

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT Classical

theorem dworkTrace_main_of_teichmuller_properties (h1 : TeichmullerLiftProperties.WRes) (h5 : TeichmullerLiftProperties.DerUnit) : WordBlockMatrixExpansion := by
  intro p _ k K _ _ _ _ _ hK y Fs th Fb hMD om ha q _ hq I _ h hh hP hPs hf κ hκ w hw D0 hc hy hD
  obtain ⟨π, hπ1, hπ2⟩ := h1 p k om ha q hq
  obtain ⟨f, hf1, hpf⟩ : ∃ f, 1 ≤ f ∧ q = p ^ f := by
    have := Fintype.ofFinite k
    obtain ⟨n, _, hn⟩ := FiniteField.card k p
    exact ⟨n, n.pos, by rw [hq, Nat.card_eq_fintype_card, hn]⟩
  have hpk : (p : WittLevelRing om q κ) ^ κ = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om q) ^ κ})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hY : ∀ a ∈ TeichmullerLiftedPoints om q κ Fs, a ^ (p ^ f) = a ∧ IsUnit a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hb0 : b ≠ 0 := fun h => hMD.2.1 (h ▸ hb)
    refine ⟨?_, (TeichmullerLiftPowers.isUnit_tk om q hq b hb0).map _⟩
    rw [← hpf, ← map_pow, TeichmullerLiftPowers.tk_pow_card_eq_self om q hq]
  have hcR : ∀ c : WittLevelRing om q κ, ∃ b, c ^ q - c = (p : WittLevelRing om q κ) * b := by
    intro c
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨v, hv⟩ := hπ2 (w ^ q - w) (by
      rw [map_sub, map_pow]
      have h := TeichmullerLiftPowers.pow_natCard_eq_self (π w)
      rw [← hq] at h
      rw [h, sub_self])
    exact ⟨Ideal.Quotient.mk _ v, by rw [← map_pow, ← map_sub, hv, map_mul, map_natCast]⟩
  subst hpf
  have hcong := FactsSiCong.sicong_holds (WittLevelRing om (p ^ f) κ) p (p ^ f) Fact.out ⟨f, hf1, rfl⟩ hcR _
    D0.si hy hc
  have hnil : IsNilpotent (p : A0k om (p ^ f) κ Fs) :=
    ⟨κ, by rw [← map_natCast (algebraMap (WittLevelRing om (p ^ f) κ) (A0k om (p ^ f) κ Fs)), ← map_pow,
      hpk, map_zero]⟩
  have hmon := TeichmullerLiftMonic.teichmullerLift_monic p k om (p ^ f) Fs Fb κ hMD.2.2.2.1
  have hu := h5 p k K hK y Fs th Fb hMD om _ hq π hπ1 hπ2 κ
  have hDA := PadicSections.G.FrobeniusDecompositionMain.frobeniusDecomposition_holds (A0k om (p ^ f) κ Fs) p f Fact.out hf1 hnil D0 hcong
  have hDB := hDA (LevelPolynomialLift om (p ^ f) κ Fs Fb) hmon
  have hDC := hDB hu
  obtain ⟨si', hs1, hs2, -, hs4⟩ := hDC
  have hpkA : (p : LevelAdjoinRootRing om (p ^ f) κ Fs Fb) ^ κ = 0 := GeoOfAxSiHb.liftAlgebra_prime_pow_eq_zero om _ κ Fs Fb
  have hsi : (LevelFrobeniusLiftData om hf κ).si = si' := BlkA3.si_eq_of_root_congr_pow om hf κ D0 hc hy hpkA hu si' hs1 hs2
  by_cases hnt : Nontrivial (A0k om (p ^ f) κ Fs)
  swap
  · have := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton (LevelAdjoinRootRing om (p ^ f) κ Fs Fb) := ⟨fun a b => by
      rw [← mul_one a, ← mul_one b, ← map_one (AdjoinRoot.of (LevelPolynomialLift om (p ^ f) κ Fs Fb)),
        Subsingleton.elim (1 : A0k om (p ^ f) κ Fs) 0, map_zero, mul_zero, mul_zero]⟩
    refine ⟨fun _ _ => 0, fun l => Subsingleton.elim _ _, 0, fun N _ =>
      ⟨fun _ => 0, fun l c => Subsingleton.elim _ _, fun l c _ => by simp, fun hst => ?_⟩⟩
    simp only [BlkA4.tr_sub, Finset.sum_const_zero]
    exact BlkA4.tr_sub (R := WittLevelRing om (p ^ f) κ) (M := LevelAdjoinRootRing om (p ^ f) κ Fs Fb) (LevelAlgebraFiltration om (p ^ f) κ Fs Fb N) _ hst
  · have hdeg := LiftedPolynomialMonicDegree.natDegree_Fk_of_monic om (p ^ f) κ Fs Fb hMD.2.2.2.1
    subst hsi
    have hl0 := (hs4 w.length).1
    have hsp0 := (hs4 w.length).2
    have hl := hl0.comp (finCongr hdeg.symm) (finCongr hdeg.symm).injective
    have hsp : Submodule.span (A0k om (p ^ f) κ Fs) (Set.range ((fun l : Fin (LevelPolynomialLift om (p ^ f) κ Fs Fb).natDegree =>
        (LevelFrobeniusLiftData om hf κ).si^[w.length] (AdjoinRoot.root (LevelPolynomialLift om (p ^ f) κ Fs Fb) ^ (l : ℕ))) ∘ finCongr hdeg.symm)) = ⊤ := by
      rw [EquivLike.range_comp]
      exact hsp0
    have hQ2 : 2 ≤ p ^ f := (Nat.Prime.two_le Fact.out).trans (Nat.le_self_pow (by omega) p)
    have hCC := PadicSections.G.FrobeniusContractionMain.contra0_holds (WittLevelRing om (p ^ f) κ) p f κ Fact.out hf1 hpk
      (TeichmullerLiftedPoints om (p ^ f) κ Fs) hY D0 hy hc hD
    obtain ⟨Cc, hC⟩ := hCC
    exact BlkA5.main om hP hf κ w D0 hc hy hD hQ2 (hκ.trans hw) hmon hdeg hl hsp
      (fun i => GeoOfAxSiHb.frobeniusLiftPower_holds p k om (p ^ f) hq Fs Fb hf κ (hP i)) Cc hC

end BlkA6
end G
end PadicSections
