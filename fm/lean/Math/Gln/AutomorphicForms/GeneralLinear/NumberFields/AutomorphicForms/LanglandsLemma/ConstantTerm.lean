import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.Finiteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.FiniteSums
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IntertwiningMaps.Invariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem constantTermScalarEigenfunction_of_transitivity : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_sim → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → St_ht → AllBlockMatrixIdentities → ConstantTermModerateGrowth → ConstantTermTransitivity →
    St_pol → St_eig → ConstantTermScalarEigenfunction := by
  intro hB hS hcm hH hbl hct hctc polarization_condition heig k _ _ _ i l a Φ hi hE hne hlow
  obtain ⟨-, ⟨r, hr⟩, hQ, hsat⟩ := hE
  obtain ⟨S, hSat⟩ : ∃ S : Finset (Pl k), ∀ v ∉ S, Sat v Φ (a v) :=
    ⟨(Filter.eventually_cofinite.1 hsat).toFinset, fun v hv => by_contra fun hn => hv ((Set.Finite.mem_toFinset _).2 hn)⟩
  obtain ⟨u, hu, ϖ, hϖ, hw⟩ := place hB hS S i hi
  have hD : (blockScalarDiagonal i (zu u ϖ) : G k (i + l)) = finitePlaceEmbedding u (blockScalarDiagonal i ϖ) := dia_zu_eq_jFin_dia u ϖ i (i + l)
  have hb := hbl (Ad k) i l
  have hc := hct k i l r Φ hr hQ
  obtain ⟨P, hP0, hPann⟩ := polarization_condition k u i l ϖ (a u) hϖ
  have hann : Polynomial.aeval (lT (blockScalarDiagonal i (zu u ϖ) : G k (i + l))) P (ct i Φ) = 0 := by
    funext g
    rw [aeval_apply, Pi.zero_apply, ← Polynomial.sum_over_range P (f := fun j c => c * ct i Φ (_ ^ j * g))
      (fun _ => zero_mul _), hD]
    exact hPann (ct i Φ) hc.2.1.1 (hc.2.2.1 u (a u) (hSat u hu)) g
  obtain ⟨Q, c, ⟨x0, hx0A, hx0⟩, hQc⟩ := heig (G k (i + l) → ℂ) (lT (blockScalarDiagonal i (zu u ϖ) : G k (i + l))) {ct i Φ} P hP0
    ⟨ct i Φ, Set.mem_singleton _, hne⟩ (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hann)
  rw [Set.mem_singleton_iff.1 hx0A] at hx0
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hx0
  let D : G k (i + l) := blockScalarDiagonal i (zu u ϖ)
  have hmg : HasModerateGrowthOfOrder r (Polynomial.aeval (lT D) Q (ct i Φ)) := aeval_mem (lT D) (mgS r) (fun x hx => MG_left_translate (hH k _) D hx) Q hc.1
  have hs : ∀ v ∉ S, Sat v (Polynomial.aeval (lT D) Q (ct i Φ)) (a v) :=
    aeval_mem (lT D) (satakeParameterSubmodule hB.cos S a fun v hv => (hSat v hv).1) (fun x hx v hv => sat_lT_of_sat D (hx v hv)) Q (x := ct i Φ)
      (fun v hv => hc.2.2.1 v (a v) (hSat v hv))
  have hpp := aeval_mem (lT D) ppS (fun x hx => lT_dia_mem_ppS hb (zu u ϖ) hx) Q (ct_mem_ppS hct hr hQ)
  have hPP : PP (i := i) (l := l) (zu u ϖ) c (Polynomial.aeval (lT D) Q (ct i Φ)) :=
    ⟨hpp.1, hpp.2, fun g => congrFun (hQc (ct i Φ) (Set.mem_singleton _)) g⟩
  have hQ' : IsInvariantRationalUnipotentFromRow (i + l) fun g => Φ (g * g₀) := fun γ g hγ => (congrArg Φ (mul_assoc _ _ _)).trans (hQ γ _ hγ)
  have hlow' : ∀ i', 0 < i' → i' < i → ct i' (fun g => Φ (g * g₀)) = 0 := fun i' h1 h2 =>
    funext fun g => (ct_right_translate i' Φ g₀ g).symm.trans (congrFun (hlow i' h1 h2) (g * g₀))
  have hcu := aeval_mem (lT D) (cuS hB.avg) (fun x hx => lT_dia_mem_cuS hB.avg hb (zu u ϖ) hx) Q
    (ct_mem_cuS_of_lower_eq_zero hB.avg hct hctc hb (PairingSatakeParameters.hasModerateGrowthOfOrder_mul_right (hH k _) hr g₀) hQ' hlow')
  have e : (fun x : G k i => Polynomial.aeval (lT D) Q (ct i Φ) (bl x (1 : G k l) * g₀)) =
      fun x : G k i => Polynomial.aeval (lT D) Q (ct i fun g => Φ (g * g₀)) (bl x (1 : G k l)) := funext fun x => aeval_lT_ct_mul_right D Q Φ g₀ _
  refine ⟨fun g => Polynomial.aeval (lT D) Q (ct i Φ) (g * g₀), r, zu u ϖ, c, -lnd (blockScalarDiagonal i (zu u ϖ) : G k i), hw, (neg_neg _).symm, ?_,
    PairingSatakeParameters.hasModerateGrowthOfOrder_mul_right (hH k _) hmg g₀, PairingSatakeParameters.parabolicInvariant_tr hPP g₀, (congrArg IsCuspidalFunction₂ e).mpr (hcu.2 1), ?_⟩
  · show Polynomial.aeval (lT D) Q (ct i Φ) (1 * g₀) ≠ 0
    rw [one_mul]; exact hg₀
  · filter_upwards [S.eventually_cofinite_notMem, (hB.cmp k (i + l)).ae g₀] with v hv hg
    exact ConvolutionCommutation.satake_right_translate (hB.cmp k (i + l)) hcm v (a v) _ (hs v hv) g₀ hg

end GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
