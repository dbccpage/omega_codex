import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.GluingStatements
import Gln.AnabelianGeometry.Foundations.Curves.GenericPlaceEvaluation.GaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.GenericPlaceEvaluation.FrobeniusEmbedding
import Gln.AnabelianGeometry.Foundations.Curves.GenericPlaceEvaluation.ValueRatio
import Gln.AnabelianGeometry.Foundations.Curves.GenericPlaceEvaluation.DivisorClassDivisible
import Gln.AnabelianGeometry.Foundations.Curves.GenericPlaceEvaluation.TorsionRepresentatives
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.BaseExtension

noncomputable section

namespace PadicSections
namespace G
namespace GenericPointOverClosure

open PadicSections.B PadicSections.V FrobeniusTraceConstantExtension

theorem evK {k K Om F : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field Om]
    [Algebra K Om] [Field F] [Algebra Om F] [Algebra K F] (hL : IsFunField k K)
    (eta : HPlace Om F) (cP : HPlace k K → HPlace Om F) (P0 : HPlace k K)
    (hc : (cP P0).1.comap (algebraMap K F) = P0.1)
    (heta : ∀ a : K, eta.1.valuation (algebraMap K F a - algebraMap Om F (algebraMap K Om a)) < 1)
    (hev : ∀ (f : K) (D : HDiv k K) (z : k), IsValueOnDivisor f D z →
      IsValueOnDivisor (algebraMap K F f) (conDiv cP D) (algebraMap K Om (algebraMap k K z)))
    (a : K) (ha : UnitAt2 eta (cP P0) (algebraMap K F a)) :
    ∃ c : k, c ≠ 0 ∧ TwoPlaceValueQuotient.ev eta (cP P0) (algebraMap K F a) =
      algebraMap K Om (algebraMap k K c) * algebraMap K Om a := by
  classical
  have hmem : ∀ y : K, y ∈ P0.1 ↔ algebraMap K F y ∈ (cP P0).1 := fun y => by rw [← hc]; rfl
  have hlt : ∀ y : K, P0.1.valuation y < 1 ↔ (cP P0).1.valuation (algebraMap K F y) < 1 := by
    intro y
    rw [TwoPlaceValueQuotient.lt_one_iff, TwoPlaceValueQuotient.lt_one_iff, ← map_inv₀, ← hmem,
      map_eq_zero_iff _ (algebraMap K F).injective]
  have hle : P0.1.valuation a ≤ 1 :=
    (P0.1.valuation_le_one_iff _).2 ((hmem a).2 (((cP P0).1.valuation_le_one_iff _).1 ha.2.le))
  have hv : P0.1.valuation a = 1 := le_antisymm hle (not_lt.1 (fun h => by
    have h2 := (hlt a).1 h
    rw [ha.2] at h2
    exact lt_irrefl _ h2))
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv
    exact zero_ne_one hv
  have hdegK : P0.deg = 1 := (CBaseT_base k K hL).2.2.2.2.2.1 P0
  have hz := isValue_unitValueAtPlace P0 hdegK hv
  have hz0 := unitValueAtPlace_ne_zero P0 a
  have hEv : IsValueOnDivisor a (Finsupp.single P0 1) (UnitValueAtPlace P0 a) := by
    refine ⟨fun _ => UnitValueAtPlace P0 a, fun V hV => ?_, ?_⟩
    · have hV' : V = P0 := by
        rw [Finsupp.support_single_ne_zero _ one_ne_zero] at hV
        simpa using hV
      subst hV'
      exact ⟨hz, hz0⟩
    · rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
  have hcd : conDiv cP (Finsupp.single P0 1) = Finsupp.single (cP P0) 1 := by
    simp [conDiv]
  have h2 := hev a _ _ hEv
  rw [hcd] at h2
  obtain ⟨cc, hcc, hzz⟩ := h2
  rw [Finsupp.prod_single_index (zpow_zero _), zpow_one] at hzz
  have hvc : UnitValueAtPlace (cP P0) (algebraMap K F a) = algebraMap K Om (algebraMap k K (UnitValueAtPlace P0 a)) := by
    rw [hzz]
    have hm : cP P0 ∈ (Finsupp.single (cP P0) (1 : ℤ)).support := by
      rw [Finsupp.support_single_ne_zero _ one_ne_zero]; exact Finset.mem_singleton_self _
    exact unitValueAtPlace_eq_of_value (hcc _ hm).1 (hcc _ hm).2
  have hve : UnitValueAtPlace eta (algebraMap K F a) = algebraMap K Om a :=
    unitValueAtPlace_eq_of_value (heta a) ((map_ne_zero _).2 ha0)
  refine ⟨(UnitValueAtPlace P0 a)⁻¹, inv_ne_zero hz0, ?_⟩
  unfold TwoPlaceValueQuotient.ev
  rw [hve, hvc, map_inv₀, map_inv₀, div_eq_mul_inv, mul_comm]

end GenericPointOverClosure

namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V UnramifiedGaloisCover

theorem e_of_con2 (hCon : ConstantPlacesFixed) : DivisorExistence := by
  classical
  intro k K _ _ _ _ hL Q s hTF l c hl hc hlk Om _ _ _ _ _
  haveI : IsAlgClosed Om := IsAlgClosure.isAlgClosed K
  haveI : Algebra.IsAlgebraic K Om := IsAlgClosure.isAlgebraic
  obtain ⟨⟨d, hd1, hQ⟩, hsk, hfin⟩ := hTF
  have hp : (ringChar k).Prime := by
    rcases CharP.char_is_prime_or_zero k (ringChar k) with h | h
    · exact h
    · exfalso
      have hQ0 : Q = 0 := by rw [hQ, h, zero_pow (by omega)]
      have h0 := hsk 0
      simp only [map_zero, hQ0, pow_zero] at h0
      exact zero_ne_one h0
  haveI : Fact (ringChar k).Prime := ⟨hp⟩
  haveI : CharP k (ringChar k) := ringChar.charP k
  haveI : CharP Om (ringChar k) := charP_of_injective_algebraMap (algebraMap k Om).injective _
  haveI : ExpChar Om (ringChar k) := ExpChar.prime hp
  have hsk' : ∀ a : k, s.σ (algebraMap k K a) = algebraMap k K a ^ (ringChar k ^ d) := by
    intro a; rw [hsk, hQ]
  have hxik := FrobeniusTwistEmbedding.xiR_algebraMap (Om := Om) s (ringChar k) d hsk'
  have hAlg := FrobeniusTwistEmbedding.xiR_isAlgebraic (Om := Om) s (ringChar k) d
  obtain ⟨F, iF, iOF, iKF, hB⟩ := constantFieldExtension_exists k K Om inferInstance hL inferInstance inferInstance
  obtain ⟨hcP, eta, heta⟩ := constant_and_generic_places_exist k K Om F hB
  choose cP hcP' using hcP
  obtain ⟨xP, hxP⟩ := FrobeniusTwistEmbedding.exists_place_valuation_sub_embedding_lt_one hB (FrobeniusTwistEmbedding.xiR s (ringChar k) d) hxik hAlg
  have hSet : SetDat k K Om F s Q (ClosureActionOnFunctionField.act hB) eta xP cP := by
    refine ⟨hB, fun σ a => ClosureActionOnFunctionField.baseChangeRingAut_algebraMap_base hB σ a, fun σ x => ClosureActionOnFunctionField.baseChangeRingAut_algebraMap_const hB σ x,
      fun σ τ z => ClosureActionOnFunctionField.act_mul hB σ τ z, heta, fun a => ?_, hcP'⟩
    have h1 := hxP a
    rwa [FrobeniusTwistEmbedding.xiR_apply, ← map_pow, ← hQ] at h1
  obtain ⟨hFun, -, hpushc, hpushe, -, hne_c, -, hevK, -, -⟩ :=
    hCon k K hL Q s ⟨⟨d, hd1, hQ⟩, hsk, hfin⟩ Om F (ClosureActionOnFunctionField.act hB) eta xP cP hSet
  have hdeg : ∀ V : HPlace Om F, V.deg = 1 := (CBaseT_base Om F hFun).2.2.2.2.2.1
  haveI : Infinite (HPlace k K) := (CBaseT_base k K hL).2.2.2.2.1
  obtain ⟨P0⟩ : Nonempty (HPlace k K) := inferInstance
  obtain ⟨P1, hP1⟩ := Infinite.exists_notMem_finset ({P0} : Finset (HPlace k K))
  have hP10 : P1 ≠ P0 := by simpa using hP1
  obtain ⟨E0, hE0⟩ := GenericDivisorDivisibility.div_xi hB _ hxik hAlg P1 xP (cP P1) hxP (hcP' P1) l c hl hlk
  obtain ⟨hm, Em, hm0, hmE, hoff⟩ := PadicSections.K.moving_lemma_curve Om F hFun E0 {eta, cP P0}
  have hgP : Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c : ℕ) • (E0 + Em) ∈
      Prin Om F := by
    have e : Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c : ℕ) • (E0 + Em) =
        (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - (l ^ c : ℕ) • E0) - (l ^ c : ℕ) • Em := by
      rw [smul_add]; abel
    rw [e]
    exact sub_mem hE0 (nsmul_mem (show Em ∈ Prin Om F from ⟨hm, hm0, hmE⟩) _)
  obtain ⟨g, hg0, hg⟩ := hgP
  obtain ⟨Tl, tl, hTl, hTl0, htl0⟩ := TorsionClassRepresentatives.exists_torsion_divisor_representatives hL (l ^ c) P0
  refine ⟨F, iF, iOF, iKF, ClosureActionOnFunctionField.act hB, eta, xP, cP, TwoPlaceValueQuotient.ev eta (cP P0), P0, P1, g, E0 + Em,
    Tl, tl, hSet, hP10.symm, fun f hf => ⟨TwoPlaceValueQuotient.ev_ne _ _ f,
      TwoPlaceValueQuotient.ev_ev eta (cP P0) (hne_c P0).1 (hdeg _) (hdeg _) hf⟩,
    fun f f' hf hf' => TwoPlaceValueQuotient.ev_mul _ _ (hdeg _) (hdeg _) hf hf',
    fun σ f hf => TwoPlaceValueQuotient.ev_act eta (cP P0) (hdeg _) (hdeg _) (ClosureActionOnFunctionField.act hB σ) σ.toRingHom
      (fun x => ClosureActionOnFunctionField.baseChangeRingAut_algebraMap_const hB σ x) (hpushe σ).1 (hpushc σ P0) hf,
    fun a ha => GenericPointOverClosure.evK hL eta cP P0 (hcP' P0) heta hevK a ha,
    hg0, hg, hoff eta (by simp), hoff (cP P0) (by simp), hTl, hTl0, htl0⟩

end FrobeniusTraceConstantExtension
end G
end PadicSections
