import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.GaloisAction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientPowers.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.Constants
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Existence
noncomputable section
open Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem C1_holds : C1 := by
  intro l f r _ k ρ R _ P D
  obtain ⟨hρ0, hρ1, hlρ, hlC, hlR, h1R⟩ := heightTwoPeriodRing_norm_bounds P
  have hl : l.Prime := Fact.out
  have := P.ul.1.1
  have hNh := P.ul.2.2.2.2.2.2.1
  have hf0 : 0 < f := P.ul.2.1
  obtain ⟨K, iK, ⟨L0⟩⟩ := L0_holds r ℂ_[l] ⟨inferInstance, inferInstance, by simp⟩
  obtain ⟨C, -, hCι⟩ := L2_of L1_holds r (IntegerSubring₃ k) ℂ_[l] K D L0 (IntegerSubring₃ k).subtype (fun c => le_rfl)
  let incl : IntegerSubring₃ k →+* k.1 :=
    { toFun := fun c => ⟨c.1, (mem_and_norm_le_one_of_Ob k c).1⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨K', iK', ⟨L1⟩⟩ := L0_holds r R P.ul.1
  obtain ⟨C', -, hC'ι⟩ := L2_of L1_holds r (IntegerSubring₃ k) R K' D L1 (P.al.comp incl) (fun c => (norm_al_le₂ P _).trans le_rfl)
  have hC'ι' : ∀ c (h : c.1 ∈ k.1), C'.ι c = P.al ⟨c, h⟩ := fun c h => by rw [hC'ι]; rfl
  have hlK := norm_natCast_lt_one_of_Lr C.toLr hlC
  have hlK' := norm_natCast_lt_one_of_Lr C'.toLr hlR
  have hlC' : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := padicComplex_norm_prime₈
  have hl0 : (l : ℂ_[l]) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hlk : (((l : k.1)) : ℂ_[l]) = (l : ℂ_[l]) := by push_cast; rfl
  have hlk0 : (l : k.1) ≠ 0 := fun h => hl0 (by rw [← hlk, h]; rfl)
  have hqC : C.toCe.IsScaledPrimeInvertible l := ql_of_norm_natCast_mul (L3_of L1_holds) C hl (l : ℂ_[l])⁻¹ (mul_inv_cancel₀ hl0)
    (fun x => by rw [norm_mul, hlC']; ring)
  have hqC' : C'.toCe.IsScaledPrimeInvertible l := ql_of_norm_natCast_mul (L3_of L1_holds) C' hl (P.al (l : k.1)⁻¹)
    (by rw [← map_natCast P.al l, ← map_mul, mul_inv_cancel₀ hlk0, map_one])
    (fun x => by rw [← map_natCast P.al l, (P.cs _).2.2.1, hlk, hlC']; ring)
  have hN4 := compatibleSeqPadicLinearity_holds oneUnitNormalForm_holds compatibleSystemsLimit_holds
  obtain ⟨⟨modC, hmdC⟩, hN4C⟩ := hN4 l K C.toCe hlK
  obtain ⟨⟨modC', hmdC'⟩, hN4C'⟩ := hN4 l K' C'.toCe hlK'
  let _ := modC
  let _ := modC'
  have hW2 := LtL_W2_holds oneUnitNormalForm_holds compatibleSystemsLimit_holds
  obtain ⟨ψ, hψ, -⟩ := hW2 l r (IntegerSubring₃ k) ℂ_[l] K R K' D C C' P.s ρ hl hlC hlR hρ0 hρ1 hNh (fun c hc => by
    have hob := (mem_and_norm_le_one_of_Ob k c).1
    rw [hCι, hC'ι' c hob]; exact ((P.cs ⟨c, hob⟩).2.2.2.2.1 hc).2.1)
  have hpow : IsApproximateHom (fun x : ℂ_[l] => x ^ l ^ (2 * f)) ρ := isApproximateHom_pow_prime_pow₂ hl hρ0.le hlρ
  have hcpow : ∀ c, ‖c‖ ≤ 1 → ‖C.ι c ^ l ^ (2 * f) - C.ι c‖ ≤ ρ := fun c hc => by
    have hob := (mem_and_norm_le_one_of_Ob k c).1
    rw [hCι]; exact ((P.cs ⟨c, hob⟩).2.2.2.2.1 hc).2.2
  obtain ⟨π0, hπ0, -⟩ := hW2 l r (IntegerSubring₃ k) ℂ_[l] K ℂ_[l] K D C C (· ^ l ^ (2 * f)) ρ hl hlC hlC hρ0 hρ1 hpow
    (fun c hc => hcpow c hc)
  have hbij := LtL_W3_holds oneUnitNormalForm_holds compatibleSystemsLimit_holds l r (2 * f) (IntegerSubring₃ k) ℂ_[l] K D C ρ π0 hl inferInstance hlρ hρ0 hρ1
    hcpow hπ0
  have hlin : ∀ (c : ℚ_[l]) x, π0 (c • x) = c • π0 x :=
    (hN4C K C.toCe hlK).2 π0 hmdC hmdC (ct_of_lf C C _ hρ0 hρ1 hpow π0 hπ0)
  let πL : C.toCe.Z l →ₗ[ℚ_[l]] C.toCe.Z l := { toFun := π0, map_add' := π0.map_add, map_smul' := hlin }
  let π := LinearEquiv.ofBijective πL hbij
  have hπ : ∀ x, π x = π0 x := fun _ => rfl
  have hgex : ∀ σ : Au l, ∃ φ : C.toCe.Z l →ₗ[ℚ_[l]] C.toCe.Z l, IsIsometryFixingField k σ → C.LiftsCoefficientMap C σ ρ φ.toAddMonoidHom := by
    intro σ
    by_cases hσ : IsIsometryFixingField k σ
    · have hσN : IsApproximateHom (σ : ℂ_[l] → ℂ_[l]) ρ := nearHom_of_ringHom (σ : ℂ_[l] →+* ℂ_[l]) (fun z => (hσ.1 z).le) hρ0.le
      obtain ⟨φ0, hφ0, -⟩ := hW2 l r (IntegerSubring₃ k) ℂ_[l] K ℂ_[l] K D C C σ ρ hl hlC hlC hρ0 hρ1 hσN (fun c hc => by
        rw [hCι]
        show ‖σ (c : ℂ_[l]) - (c : ℂ_[l])‖ ≤ ρ
        rw [hσ.2 _ (mem_and_norm_le_one_of_Ob k c).1, sub_self, norm_zero]; exact hρ0.le)
      have hl2 := (hN4C K C.toCe hlK).2 φ0 hmdC hmdC (ct_of_lf C C _ hρ0 hρ1 hσN φ0 hφ0)
      exact ⟨{ toFun := φ0, map_add' := φ0.map_add, map_smul' := hl2 }, fun _ => hφ0⟩
    · exact ⟨LinearMap.id, fun h => (hσ h).elim⟩
  choose g hg using hgex
  have hN3 := padicLogarithm_of_oneUnitNormalForm oneUnitNormalForm_holds
  obtain ⟨L, hLo, -⟩ := (hN3 l K C.toCe hqC).2.2
  obtain ⟨L', hLo', hb'⟩ := (hN3 l K' C'.toCe hqC').2.2
  let Λ := LogLevelZeroHom C'.toCe hqC' L' hLo'
  let lg : PolarIndex r → C.toCe.Z l →+ R := fun p =>
    { toFun := fun x => po (C'.co (Λ (ψ x))) p
      map_zero' := by simp [po]
      map_add' := fun x y => by simp [po] }
  have hlg : ∀ p x, lg p x = po (C'.co (L' (C'.toCe.at (ψ x) 0))) p := fun _ _ => rfl
  obtain ⟨Ψθ, τθ, hupθ, -, -, hθψ, hLθ⟩ := theta_acts_on_cover P C C' hCι hC'ι' ψ hψ
  obtain ⟨ΨΦ, τΦ, hupΦ, -, -, hΦψ, hLΦ⟩ := phi_acts_on_cover P C C' hCι hC'ι' ψ hψ π0 hπ0
  have hfrob : ∀ p x, lg p (π0 x) = P.Φ (lg p x) := by
    intro p x
    rw [hlg, hlg, ← hΦψ x, ← hLΦ hqC' L' hLo' (ψ x)]
    exact hupΦ _ _ _
  have hiter : ∀ p x n, P.Φ^[n] (lg p x) = lg p (π0^[n] x) := by
    intro p x n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, ← hfrob, ← Function.iterate_succ_apply' (f := π0)]
  let E : ℚ_[l] →+* K' := C'.c.comp (P.al.comp (algebraMap ℚ_[l] k.1))
  have hE : ∀ d w, ‖d‖ ≤ 1 → ‖E d * w‖ ≤ ‖w‖ := by
    intro d w hd
    refine boundedLaurent_norm_le_of_coeff C'.toLr (norm_nonneg w) fun j i => ?_
    have hn : ‖((algebraMap ℚ_[l] k.1 d : k.1) : ℂ_[l])‖ ≤ 1 := by
      have e : ((algebraMap ℚ_[l] k.1 d : k.1) : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] d := rfl
      rw [e, padicComplex_norm_algebraMap₂]; exact hd
    show ‖C'.co (C'.c (P.al (algebraMap ℚ_[l] k.1 d)) * w) j i‖ ≤ ‖w‖
    rw [co_c_mul, (P.cs _).2.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans (boundedLaurent_norm_coeff_le C'.toLr w j i)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.one_lt
  have hq2 : 2 ≤ l ^ (2 * f) := hl.two_le.trans (Nat.le_self_pow (by omega) l)
  refine ⟨K, iK, C, modC, ⟨{ g := g, π := π, L := L, lg := lg, md := ?_, pe := ?_, hat := ?_ }⟩⟩
  · exact ⟨hCι, hmdC, hLo, hπ0, fun σ hσ => hg σ hσ⟩
  · intro p
    refine ⟨fun x => ⟨?_, fun c => ?_, fun σ hσ => ?_⟩, fun x => ⟨?_, ?_, ?_⟩⟩
    · refine ⟨lg p (π.symm x), ?_⟩
      rw [← hfrob, ← hπ, π.apply_symm_apply]
    · have hψlin : ψ (c • x) = c • ψ x := (hN4C K' C'.toCe hlK').2 ψ hmdC hmdC' (ct_of_lf C C' P.s hρ0 hρ1 hNh ψ hψ) c x
      show po (C'.co (Λ (ψ (c • x)))) p = _ * po (C'.co (Λ (ψ x))) p
      rw [hψlin, logLevelZeroHom_smul C'.toCe hmdC' hqC' L' hLo' E hE c (ψ x)]
      exact co_c_mul C'.toLr _ _ _ _
    · obtain ⟨Ψσ, τσ, hupσ, -, -, hσψ, hLσ⟩ := galois_acts_on_cover P C C' hCι hC'ι' ψ hψ σ hσ (g σ).toAddMonoidHom (hg σ hσ)
      have h1 := hσψ x
      rw [LinearMap.toAddMonoidHom_coe] at h1
      rw [hlg, hlg, ← h1, ← hLσ hqC' L' hLo' (ψ x)]
      exact hupσ _ _ _
    · rw [hπ]; exact hfrob p x
    · show P.θ (C'.co (L' (C'.toCe.at (ψ x) 0)) p.1 (-(p.2 + 1 : ℕ))) = C.co (L (C.toCe.at x 0)) p.1 (-(p.2 + 1 : ℕ))
      rw [← hupθ, hLθ hqC' hqC L' L hLo' hLo, hθψ]
    · rw [show (fun n => P.Φ^[n] (lg p x)) = fun n => lg p (π0^[n] x) from funext (hiter p x)]
      obtain ⟨_c, M, hM⟩ := hb' ρ hρ1
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max M 0 / ε) hl1
      filter_upwards [eventually_at_frobenius_iterate_mem hq2 C hρ0 hρ1 hpow π0 hπ0 x m] with n hn
      rw [dist_zero_right, hlg]
      have hG := map_mem_smallClasses C C' P.s hρ0.le hρ1 hNh ψ hψ _ m hn
      have h1 : ‖po (C'.co (L' (C'.toCe.at (ψ (π0^[n] x)) 0))) p‖ ≤ ‖L' (C'.toCe.at (ψ (π0^[n] x)) 0)‖ :=
        boundedLaurent_norm_coeff_le C'.toLr _ _ _
      have h2 : L' (C'.toCe.at (ψ (π0^[n] x)) 0) = (l : K') ^ m * L' (C'.toCe.at (ψ (π0^[n] x)) m) :=
        logLevelZeroHom_eq_pow_mul C'.toCe hqC' L' hLo' _ m
      have h4 : ‖L' (C'.toCe.at (ψ (π0^[n] x)) 0)‖ = ‖L' (C'.toCe.at (ψ (π0^[n] x)) m)‖ / (l : ℝ) ^ m := by
        rw [h2, norm_natCast_pow_mul C'.toCe hqC']
      have h3 : ‖L' (C'.toCe.at (ψ (π0^[n] x)) m)‖ ≤ max M 0 := (hM _ hG).1.trans (le_max_left _ _)
      have hlm : (0 : ℝ) < (l : ℝ) ^ m := pow_pos (by linarith) m
      calc _ ≤ _ := h1
        _ = _ := h4
        _ ≤ max M 0 / (l : ℝ) ^ m := div_le_div_of_nonneg_right h3 hlm.le
        _ < ε := by rw [div_lt_iff₀ hlm]; rw [div_lt_iff₀ hε] at hm; linarith
  · exact ⟨K', iK', C', ψ, L', fun c h => hC'ι' c h, hψ, hLo', fun p x => rfl⟩

end PadicSections.G.LocalCurveModels
