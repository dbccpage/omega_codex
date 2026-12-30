import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.CharacterRestriction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRootsTwistInduction

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms QuaternionForms.Local.Fields
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar ind)
open Automorphic.Curve (extend)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
namespace Rules

theorem logb_root {P : ℝ} {f : ℕ} (hf : 0 < f) (x : ℂ) : Real.logb (P ^ f) ‖x ^ f‖ = Real.logb P ‖x‖ := by
  rw [norm_pow, Real.logb, Real.logb, Real.log_pow, Real.log_pow, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hf.ne')]

theorem sum_sp_nthRoots {P : ℝ} {f k : ℕ} (hf : 0 < f) (hk : 0 < k) (c : Lie.S3) (z : ℂ) :
    ((Polynomial.nthRoots f z).map (sp P k c)).sum = if f ∣ k then f * sp (P ^ f) (k / f) c z else 0 := by
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hf
  have : ∀ x ∈ Polynomial.nthRoots f (y ^ f), sp P k c x = x ^ k * (spinChar ⌊-2 * Real.logb P ‖y‖⌋₊ c / ‖y‖ ^ k) := fun x hx => by
    have e := congrArg norm ((Polynomial.mem_nthRoots hf).1 hx)
    rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hf.ne'] at e
    rw [sp, e]; ring
  rw [Multiset.map_congr rfl this, Multiset.sum_map_mul_right, eisenstein_sums_aux_two _ _ _ hf hk]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [sp, logb_root hf, Nat.mul_div_cancel_left _ hf, norm_pow, pow_mul]
    push_cast; ring
  · exact zero_mul _

theorem four (M : Model) (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : M.Four K p := fun φ γ h => by
  have L := loc M K p
  have dg := s_deg (dirichletMeanRulesImplication_holds s_chr) K
  obtain ⟨e, he⟩ := rational_places_aux_one
  have hp : ((p : ℕ) : 𝓞 ℚ) ∈ (e p).asIdeal := ((he p).2 p).1.2 dvd_rfl
  obtain ⟨T, hT⟩ := LocalRootsTwistInduction.fib (K := K) (e p)
  have h3 : {v : Pl K | ((p : ℕ) : 𝓞 K) ∈ v.asIdeal} = T := hT ▸ Set.ext (dg.mem p _ hp)
  have qv : ∀ v ∈ T, 0 < primeDegreeK v ∧ q v = (p : ℕ) ^ primeDegreeK v := fun v hv => by
    have := (numberFieldPlaces_aux_holds ℚ K).2.2 v
    rwa [← (dg.deg v).1, show v.under (𝓞 ℚ) = e p from hT.ge hv, q.eq_1 (e p), (he p).1] at this
  obtain ⟨m1, m2⟩ := M.means K φ γ h p _ hp
  simp only [WhittakerExponentBound.ind, hT, finsum_mem_coe_finset, ← (dg.deg _).1] at m1 m2
  refine ⟨fun v hv z hz => ?_, fun g k d => ?_⟩
  · have hv : v ∈ T := h3.le hv
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (qv v hv).1
    obtain ⟨n, hn⟩ := m1 y (Multiset.mem_sum.2 ⟨v, hv, Multiset.mem_bind.2 ⟨_, hz, (Polynomial.mem_nthRoots (qv v hv).1).2 rfl⟩⟩)
    exact ⟨n, by rw [norm_pow, hn, (qv v hv).2, Real.rpow_pow_comm (Nat.cast_nonneg _)]⟩
  · obtain ⟨_, c⟩ := h.1
    have s : mean (fun g => ind φ (M.j p g)) g = ∑ t : K →+* PadicAlgCl p, mean (M.loc t φ) g := by
      simp only [mean, average_eq, L.ind φ _ c.map_conj, ← Finset.smul_sum]
      rw [integral_finsetSum _ fun t _ => ?_]
      have := L.cont t φ
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    rw [← s, m2 g k d, h3, finsum_mem_coe_finset, ← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Multiset.coe_mapAddMonoidHom, Multiset.coe_sumAddMonoidHom, Multiset.map_bind, Multiset.sum_bind, sum_sp_nthRoots (qv v hv).1 k.pos, (qv v hv).2]
    split_ifs <;> simp [Multiset.sum_map_mul_left]

end Rules

theorem s_rules : St_rules := fun M K _ _ =>
  have a := s_lr K fun g => ((M.ev K).1 g).2.2.2.1
  ⟨a, LocalRootsTwistInduction.twist a, Rules.tr M K, fun p => ⟨Rules.loc M K p, Rules.four M K p⟩⟩

end GeneralLinearForms.Local
