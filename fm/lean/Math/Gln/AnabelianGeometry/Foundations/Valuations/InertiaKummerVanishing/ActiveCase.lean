import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.RootOfUnitFixed
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.InactiveCaseLemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.AdicProjectionProL
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.Existence
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.FrobeniusQuotient
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.ActionOnConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.PairsEqualDegree
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaClosed
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.FieldSizeExponents
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section

namespace PadicSections
namespace G

open HE

theorem characterTrivialOfConstantValue_nat {G : Type} [Group G] [TopologicalSpace G] (y : G) (k : ℕ) :
    IsProfinitePow y (ProfiniteInteger.ofNat k) (y ^ k) := fun N _ _ => ⟨k, rfl, by simp [N.one_mem]⟩

theorem characterTrivialOfConstantValue_holds : CharacterTrivialOfConstantValue := by
  intro p l _ hl hpl ka K _ _ _ _ _ _ D hR io ch hK m t _ _ e1 MD hC _ _ hComm _ _ s ta W hSyl
    hServ m'' b hm hb hg0 P Q hPQ hP hQ c0 hV
  classical
  have : CharP (Cl K) p := TrivialPartnerConstants.charCl (ka := ka) p
  have : CharP (RatFuncZModClosure p) p := TrivialPartnerConstants.charCl (ka := ZMod p) (K := RatFunc (ZMod p)) p
  have : CharP D.Om p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (datum_natCast_char_eq_zero (ka := ka) D hR)
  obtain ⟨hE1, hDat, hBas, -, -, -, hC3, hStar⟩ := hC
  obtain ⟨-, hC01, -, -, -⟩ := hDat
  have := hC01.isProfinite₂.1
  have := hC01.isProfinite₂.2.1
  obtain ⟨x, hx1, hxW, -, hxl⟩ := hServ
  obtain ⟨e, he, hxe⟩ := hxl m'' b hm
  obtain ⟨-, hB2, -, -, hB5⟩ := hBas m'' b hm
  obtain ⟨x'', hx''⟩ := hB2 _ hg0
  have hta : IsProLElement l ta := hSyl.2.2.1
  have hg0l := TrivialPartnerConstants.proL_pow l hta (Module.finrank K (D.Km m'')).factorial
  obtain ⟨x', hx'p⟩ := ProfinitePowerExistence.exists_pow x'' (ProfiniteLAdicProjector.proj l hl)
  have hg0p := ProjectionProL.proj_fix l hl (ta ^ (Module.finrank K (D.Km m'')).factorial)
    (fun N hN => hg0l N hN.1)
  have hx' := hB5 _ _ _ _ _ hx'' hg0p hx'p
  have hx'l : IsProLElement l x' := ProjectionProL.adicProjection_isProL l hl x'' x' hx'p
  have h1 := hB5 _ _ _ _ _ hx' (characterTrivialOfConstantValue_nat _ e) (characterTrivialOfConstantValue_nat _ e)
  have h2 := hB5 _ _ _ _ _ hxe (characterTrivialOfConstantValue_nat _ (Module.finrank K (D.Km m'')).factorial)
    (characterTrivialOfConstantValue_nat _ (Module.finrank K (D.Km m'')).factorial)
  have hgg : (ta ^ e) ^ (Module.finrank K (D.Km m'')).factorial =
      (ta ^ (Module.finrank K (D.Km m'')).factorial) ^ e := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hgg] at h2
  have hg1 := Subgroup.pow_mem _ hg0 e
  have hfix : ∀ c ∈ kSet (K := K) p, ta c = c := TrivialPartnerConstants.inert_const p ta s hSyl.2.1
  have hfix0 := TrivialPartnerConstants.const_pow p hfix (Module.finrank K (D.Km m'')).factorial
  have hbar : (ta ^ (Module.finrank K (D.Km m'')).factorial) ^ e ∈
      barPart (K := K) p (GLa l D m'' b) := ⟨hg1, TrivialPartnerConstants.const_pow p hfix0 e⟩
  obtain ⟨c, hcU, hcx⟩ := hC3 m'' b hm _ hg1 (Or.inl ⟨TrivialPartnerConstants.proL_pow l hg0l e, hbar⟩) _ h2 _ h1
  have hy0 : InertAt ((x ^ e) ^ (Module.finrank K (D.Km m'')).factorial) W :=
    absGaloisInertiaSubgroup_pow (absGaloisInertiaSubgroup_pow hxW e) _
  have hWt : W ≠ ⊤ := PlaceStabilizerPowers.ne_top_of_inert hx1 hxW
  have hzk : ∀ a, (x' ^ e) a ∈ PlaceStabilizerPowers.mv c W ↔ a ∈ PlaceStabilizerPowers.mv c W := by
    rw [hcx]; exact PlaceStabilizerPowers.keeps_conj hy0.1 c
  have hz1 : x' ^ e ≠ 1 := by
    rw [hcx]
    intro h
    have h' : (x ^ e) ^ (Module.finrank K (D.Km m'')).factorial = 1 := by
      have := congrArg (fun z => c⁻¹ * z * c) h
      simpa [mul_assoc] using this
    rw [← pow_mul] at h'
    exact hx1 (hC01.noTors x _ (Nat.mul_pos (by omega) (Nat.factorial_pos _)) h')
  have hx'k : ∀ a, x' a ∈ PlaceStabilizerPowers.mv c W ↔ a ∈ PlaceStabilizerPowers.mv c W :=
    hComm l hl (Ne.symm hpl) (x' ^ e) hz1 (TrivialPartnerConstants.proL_pow l hx'l e) _
      (PlaceStabilizerPowers.mv_ne_top hWt c) hzk x' (Commute.self_pow x' e)
  have hcd0 : CDegIs p (ta ^ (Module.finrank K (D.Km m'')).factorial) (ProfiniteInteger.ofNat 0) :=
    constantsPower_deg _ 0 (fun a ha => by rw [pow_zero, pow_one]; exact hfix0 a ha)
  have hxd : CDegIs p x' (ProfiniteInteger.ofNat 0) := GeneratorPairDegreeEq.gen D e1 t _ _ hx' _ hcd0
  have hx'c : ∀ a ∈ kSet (K := RatFunc (ZMod p)) p, x' a = a := by
    intro a ha
    obtain ⟨n, hn, han⟩ := ha
    have := hxd ⟨n, hn⟩ a ⟨n, hn, han⟩ han
    simp only [ProfiniteInteger.ofNat, Nat.cast_zero] at this
    rw [ZMod.val_zero, pow_zero, pow_one] at this
    exact this
  obtain ⟨-, hx'U⟩ := LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m'' b _ x' hx'
  have hfP := LevelConstantsFixedEval.fix_eval p l D e1 m'' b x' hx'U P (fun n => (hPQ n).1)
  have hfQ := LevelConstantsFixedEval.fix_eval p l D e1 m'' b x' hx'U Q (fun n => (hPQ n).2)
  have hci : c⁻¹ ∈ LevelConstantsFixingSubgroup p l D e1 m'' b := Subgroup.inv_mem _ hcU
  have hcP := LevelConstantsFixedEval.fix_eval p l D e1 m'' b c⁻¹ hci P (fun n => (hPQ n).1)
  have hcQ := LevelConstantsFixedEval.fix_eval p l D e1 m'' b c⁻¹ hci Q (fun n => (hPQ n).2)
  obtain ⟨hc0k, hc00, hcv⟩ := hV
  have hcc : ((c⁻¹ : RatFuncZModGaloisGroup p)) (c c0) = c0 := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hvW' : (PlaceStabilizerPowers.mv c W).valuation
      ((cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) - c c0) < 1 := by
    rw [RootNearConstantFixed.mv_lt_one, map_sub, map_div₀, hcP, hcQ, hcc]
    exact hcv
  obtain ⟨a, ha, hQa⟩ := ConstantFieldTowerCard.exists_Qb_eq_prime_pow (D := D) (Fact.out : p.Prime) hl hpl b
  have hpa : 2 ≤ p ^ a := le_trans (Fact.out : p.Prime).two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (Fact.out : p.Prime).pos ha)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p)) (n := p ^ a - 1) (by omega)
  obtain ⟨hw0, hxw⟩ := RootNearConstantFixed.fix_root p (PlaceStabilizerPowers.mv c W) x' hx'k hx'c _ (c c0) w
    (by rw [map_div₀, hfP, hfQ]) (FrobeniusOnConstants.map_mem_kSet₂ p c hc0k)
    (by intro h; apply hc00; simpa using congrArg (fun z => (c⁻¹ : RatFuncZModGaloisGroup p) z) h) hvW' a ha hw
  obtain ⟨z, hz, hze, hch⟩ := hStar m'' b hm hb _ x' hx' P Q hPQ hP hQ w hw0 (by rw [hQa]; exact hw)
  rw [hxw, div_self hw0, ← hE1.2.2.1] at hze
  have hz1 : z = 1 := hE1.1 hz (TrivialPartnerConstants.one_kOm p D) hze
  rw [hch, hz1]
  exact hK.1.2.2.1

end G
end PadicSections

end
