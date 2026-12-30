import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.CoefficientLevel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.Monotone

noncomputable section

namespace PadicSections
namespace G

open HE

theorem frobeniusValueComparison_of_parts (hB : KummerVanishingTrivialPart) (hE : FrobeniiEqualDegree) (hF : PartnerRaisesConstants) : FrobeniusValueComparison := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htk e1 MD hC hN1 hN2 hCo hN4 hK3
    s ta W s' ta' W' hs hW hs' hW' m' hm P Q hPQ hP0 hQ0 hh hz c c' hc hc'
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have : CharP (RatFuncZModClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective p
  have hO : OmAx l D := hR.2.1
  obtain ⟨m'', hm'', hco⟩ := FrobeniusValueDerivation.coeff_level l D hO m' P Q
  have hmm : m ≤ m'' := hm.trans hm''
  have hh0 : P.eval t / Q.eval t ≠ 0 := div_ne_zero hP0 hQ0
  obtain ⟨b, f, N, hb, hf, hQb, hlf, hfN, hcop, ph, hph, ph', hph', hFr, hFr',
    ⟨y, hy, hyW⟩, ⟨y', hy', hyW'⟩⟩ :=
    hE p l hl hpl ka K hK D hR io ch hKo m t ht htk e1 MD hC hN1 hN2 hCo hN4 hK3
      s ta W s' ta' W' hs hW hs' hW' m'' hmm
  have hyc := hF p l hl hpl ka K hK D hR io ch hKo m t ht htk e1 MD hC hN1 hN2 hCo hN4 hK3
    m'' b hmm ph y hy s N hFr
  have hyc' := hF p l hl hpl ka K hK D hR io ch hKo m t ht htk e1 MD hC hN1 hN2 hCo hN4 hK3
    m'' b hmm ph' y' hy' s' N hFr'
  have hyU := (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m'' b ph y hy).2
  have hyU' := (LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m'' b ph' y' hy').2
  have hLf : ∀ x ∈ D.Omm m'', x ∈ LevelCompositumField l D m'' b := fun x hx => (le_sup_left : D.Omm m'' ≤ _) hx
  have hPk : ∀ n, P.coeff n ∈ LevelConstants p l D m'' b := fun n => ⟨hLf _ (hco n).1, (hPQ n).1⟩
  have hQk : ∀ n, Q.coeff n ∈ LevelConstants p l D m'' b := fun n => ⟨hLf _ (hco n).2, (hPQ n).2⟩
  set F := (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) with hFdef
  have hyF : ∀ x ∈ LevelConstantsFixingSubgroup p l D e1 m'' b, x F = F := by
    intro x hx
    rw [hFdef, map_div₀, LevelConstantsFixedEval.fix_eval p l D e1 m'' b x hx P hPk,
      LevelConstantsFixedEval.fix_eval p l D e1 m'' b x hx Q hQk]
  have hp := (Fact.out : p.Prime)
  have hpf : 2 ≤ p ^ f := le_trans hp.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf)
  have hN1' : 1 ≤ N := hFr.1
  have hdvd : p ^ f - 1 ∣ p ^ N - 1 := by
    obtain ⟨k, hk⟩ := hfN
    have := Nat.sub_dvd_pow_sub_pow (p ^ f) 1 k
    rwa [one_pow, ← pow_mul, ← hk] at this
  set M := (p ^ N - 1) / (p ^ f - 1) with hMdef
  have hM : p ^ N - 1 = (p ^ f - 1) * M := (Nat.mul_div_cancel' hdvd).symm
  have hMcop : Nat.Coprime M l := by
    have := GeomSumConstantValues.geom_coprime l (p ^ f) (N / f) hl hpf hlf hcop
    rwa [← pow_mul, Nat.mul_div_cancel' hfN] at this
  have hval : ∀ (W0 : ValuationSubring (RatFuncZModClosure p)) (c0 : RatFuncZModClosure p) (y0 : RatFuncZModGaloisGroup p) (g0 : GK K),
      (g0, y0) ∈ PartnerPairLimitSetOfLevel p l D e1 t m'' b → CKeeps y0 W0 → y0 ∈ LevelConstantsFixingSubgroup p l D e1 m'' b →
      (∀ c ∈ kSet (K := RatFunc (ZMod p)) p, y0 c = c ^ (p ^ N)) →
      CValAt p D e1 W0 P Q c0 →
      ∃ z ∈ algebraicConstants p D, e1 z = c0 ^ M ∧ ch m'' b (P.eval t / Q.eval t) g0 = io z := by
    intro W0 c0 y0 g0 hg0 hk0 hu0 hc0y hv0
    obtain ⟨hc0k, hc00, hc0v⟩ := hv0
    have hQ1 : 0 < Qb l D b - 1 := by rw [hQb]; omega
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq F hQ1
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hw
      rw [← hFdef, ← hw, zero_sub, Valuation.map_neg] at hc0v
      obtain ⟨kc, hkc, hckc⟩ := hc0k
      rw [GeomSumConstantValues.val_const_one p W0 c0 hc00 kc hkc hckc] at hc0v
      exact lt_irrefl _ hc0v
    obtain ⟨z, hzk, hz1, hz2⟩ := hC.2.2.2.2.2.2.2 m'' b hmm hb g0 y0 hg0 P Q
      (fun n => ⟨hPk n, hQk n⟩) hP0 hQ0 w hw0 hw
    refine ⟨z, hzk, ?_, hz2⟩
    rw [hz1]
    have hw' : w ^ (p ^ f - 1) = F := by rw [← hQb]; exact hw
    exact RatioValueConstantPower.val_main p W0 y0.toRingEquiv hk0 N (fun c hc => hc0y c hc) f hf M hM hN1'
      c0 F w hc0k hc00 hc0v (hyF y0 hu0) hw'
  obtain ⟨z, hzk, hze, hzc⟩ := hval W c y ph hy hyW hyU hyc hc
  obtain ⟨z', hzk', hze', hzc'⟩ := hval W' c' y' ph' hy' hyW' hyU' hyc' hc'
  have hphK : ph ∈ (D.Km m'').fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone le_sup_left hph
  have hphK' : ph' ∈ (D.Km m'').fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone le_sup_left hph'
  have hgbar := LevelConstantsFixedEval.fr_bar p D m'' ph ph' hphK hphK' s s' N hFr hFr'
  have hgla : ph * ph'⁻¹ ∈ GLa l D m'' b := Subgroup.mul_mem _ hph (Subgroup.inv_mem _ hph')
  have hhLf : P.eval t / Q.eval t ∈ LevelCompositumField l D m'' b := hLf _ (hO.2.1 hm'' hh)
  have hchF := hKo.2.1 m'' b hb _ hhLf hh0
  have hmul := hchF.1 _ hgla _ hph'
  rw [inv_mul_cancel_right] at hmul
  have hlev := hKo.2.2.2.2.1 m' b m'' b hb hm'' le_rfl _ ((le_sup_left : D.Omm m' ≤ _) hh) hh0
    _ hgla
  have hQQ : (Qb l D b - 1) / (Qb l D b - 1) = 1 := Nat.div_self (by rw [hQb]; omega)
  rw [hQQ, pow_one] at hlev
  have hgbar' : ph * ph'⁻¹ ∈ barPart (K := K) p (D.Km m').fixingSubgroup :=
    ⟨IntermediateField.fixingSubgroup_antitone (hO.2.2.2.2.2.2.1 hm'') hgbar.1, hgbar.2⟩
  have hgla' : ph * ph'⁻¹ ∈ GLa l D m' b := LevelMonotonicity.levelGroup_anti l D hO hm'' le_rfl hgla
  obtain ⟨k, hk, hk1⟩ := hB p l hl hpl ka K hK D hR io ch hKo m' b hb _ hh hh0 hz _ hgbar' hgla'
  rw [div_one, ← hlev] at hk1
  have hio : io (z ^ k) = io (z' ^ k) := by
    rw [FrobeniusValueDerivation.constantsMap_pow p D io hKo.1 hzk, FrobeniusValueDerivation.constantsMap_pow p D io hKo.1 hzk', ← hzc, ← hzc', hmul,
      mul_pow, hk1, one_mul]
  have hzz : z ^ k = z' ^ k :=
    hKo.1.1 (FrobeniusValueDerivation.algebraicConstants_pow_mem p D hzk k) (FrobeniusValueDerivation.algebraicConstants_pow_mem p D hzk' k) hio
  have hee : (c ^ M) ^ k = (c' ^ M) ^ k := by
    rw [← hze, ← hze', ← FrobeniusValueDerivation.e1_pow p D e1 hC.1 hzk, ← FrobeniusValueDerivation.e1_pow p D e1 hC.1 hzk', hzz]
  refine ⟨M * k, Nat.Coprime.mul_left hMcop hk, ?_⟩
  rw [div_pow, pow_mul, pow_mul, hee, div_self (pow_ne_zero _ (pow_ne_zero _ hc'.2.1))]

end G
end PadicSections

end
