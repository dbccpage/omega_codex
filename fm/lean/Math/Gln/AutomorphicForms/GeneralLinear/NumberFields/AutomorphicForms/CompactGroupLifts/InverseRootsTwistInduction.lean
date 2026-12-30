import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top LocalInverseRoots
variable {K : Type} [Field K] [NumberField K]

namespace LocalRootsTwistInduction

theorem fib (v : Pl ℚ) : ∃ T : Finset (Pl K), {w : Pl K | w.under (𝓞 ℚ) = v} = T :=
  have ⟨T, _, h⟩ := (s_deg (dirichletMeanRulesImplication_holds s_chr) K).fib v
  ⟨T, Set.ext fun w => (h w).symm⟩

theorem localSum_induced_eq (γ : Sys K) (p : Nat.Primes) (j : ℕ+) : sm (inductionToRat γ) p j = sm γ p j := by
  have dg := s_deg (dirichletMeanRulesImplication_holds s_chr) K
  obtain ⟨e, he⟩ := rational_places_aux_one
  have hp : ((p : ℕ) : 𝓞 ℚ) ∈ (e p).asIdeal := ((he p).2 p).1.2 dvd_rfl
  obtain ⟨T, hT⟩ := fib (K := K) (e p)
  have h1 : {v : Pl ℚ | ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal} = {e p} := Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun v hv => by
    obtain ⟨l, rfl⟩ := e.surjective v
    exact congrArg e (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.2 p.2).1 (((he l).2 p).1.1 hv)))⟩
  have h2 : primeDegreeK (e p) = 1 := by rw [primeDegreeK, (he p).1, ArithmeticFunction.cardFactors_apply_prime p.2]
  have h3 : {v : Pl K | ((p : ℕ) : 𝓞 K) ∈ v.asIdeal} = T := hT ▸ Set.ext (dg.mem p _ hp)
  simp only [sm, h1, h3, finsum_mem_singleton, h2, WhittakerExponentBound.ind, hT, finsum_mem_coe_finset, one_dvd, ite_true, Nat.cast_one, one_mul, Nat.div_one]
  rw [Finset.sum_eq_multiset_sum, show ∀ m : Multiset (Multiset ℂ), m.sum = m.join from fun _ => rfl, ← Multiset.bind, FunctorialLifts₂.ps_bind]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [FunctorialLifts₂.ps_bind, (dg.deg w).1]
  simp only [FunctorialLifts₂.ps, eisenstein_sums_aux_two _ _ _ ((numberFieldPlaces_aux_holds ℚ K).2.2 w).1 j.pos]
  split_ifs <;> simp [Multiset.sum_map_mul_left]

theorem twist (A : LocalRootRules K) : LrTw K := fun γ e h he => funext fun v => by
  have := s_Ra_adelesLocallyCompact K
  have n1 := (s_chr K).norm e he v
  have n0 : e v ≠ 0 := fun h0 => by simp [h0] at n1
  obtain ⟨Y, o, hY, ho, p⟩ := A.ex γ h v
  obtain ⟨W, o', hW, ho', -⟩ := A.ex _ (((cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr K).tw ∅ γ e he).1 h) v
  obtain ⟨d, hd⟩ := he
  have hd : ∀ u, Sat u d.φ {e u} := fun u => hd u (by simp)
  obtain ⟨α, hα, e1⟩ := s_SphericalZetaIntegral_St_sphX K v d _ (.of_forall fun u => ⟨_, hd u⟩) (hd v)
  obtain rfl := Multiset.coe_eq_singleton.1 e1
  have key := s_LiftsWithoutProducts_St_mulS K v _ Y.f d W _ o o' ((hY.2.and hW.2).mono fun u ⟨s, s'⟩ => by
    obtain ⟨b, hb, e2⟩ := (sat_iff hY.1).1 s
    rw [tw, e2, ← Multiset.coe_mapAddMonoidHom, map_sum] at s'
    exact ⟨b, _, hb, hd u, by simpa [ten, Multiset.bind_singleton] using s'⟩) hα ho ho'
  refine A.eq _ v _ ⟨W, o', hW, ho', fun z => ?_⟩
  obtain ⟨x, rfl⟩ := mul_right_surjective₀ n0 z
  rw [tw, Multiset.count_map_eq_count' _ _ (mul_left_injective₀ n0), p]
  refine ite_congr (by simp [n0, n1]) (fun hz => ?_) fun _ => rfl
  simpa [hW.1 _, n0] using (key _ hz.1).symm

theorem cusp (A : LocalRootRules ℚ) (wi : WeakInduction ℚ K) {f : Form K} {S c} (h : Par f S c) : IsWeaklyAutomorphic (inductionToRat c) ∧ lr (inductionToRat c) = inductionToRat (lr c) := by
  have := s_Ra_adelesLocallyCompact K
  have := s_Ra_adelesLocallyCompact ℚ
  have ev : ∀ᶠ w in cofinite, Sat w f.φ (c w) := S.eventually_cofinite_notMem.mono h
  have ei : Eigen f := ev.mono fun w s => ⟨_, s⟩
  obtain ⟨Y, hY⟩ := wi f S c h
  have hs : Has Y (inductionToRat c) := ⟨(s_ExactTransfers_St_c1F ℚ K f Y ⟨c, ev, hY⟩).1, hY⟩
  choose o β ho p _ using fun w => form (v := w) ei
  obtain rfl : lr c = β := funext fun w => eq ⟨⟨1, fun _ => f, 0⟩, fun _ => o w,
    ⟨fun _ => rfl, ev.mono fun u s => (sat_iff fun _ => rfl).2 ⟨fun _ => c u, fun _ => s, by simp⟩⟩, fun _ => ho w, by simpa using p w⟩
  refine ⟨(A.sat Y _ hs).1, funext fun v => ?_⟩
  choose o' ho' using fun i => s_WhittakerRays_St_o0 ℚ v _ (eigen hs i)
  refine eq ⟨Y, o', hs, ho', fun z => ?_⟩
  obtain ⟨T, hT⟩ := fib (K := K) v
  have key := s_SolubleTowerLemmas_St_indT ℚ K v f Y o o' ei ⟨c, ev, hY⟩ (fun w _ => ho w) ho' z
  have ct : ∀ w ∈ T, ((((lr c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 ℚ)))).count z : ℕ) : ℤ) =
      if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then o w (z ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) else 0 := fun w hw => by
    obtain ⟨h0, hq⟩ := (numberFieldPlaces_aux_holds ℚ K).2.2 w
    rw [Proofs₂.ExactTransfers_c1F.cnt _ h0 _ _ (by simpa using p w 0), p, hq, show w.under (𝓞 ℚ) = v from hT.ge hw, norm_pow, pow_right_comm]
    simp only [pow_ne_zero_iff h0.ne', pow_lt_pow_iff_left₀ (sq_nonneg ‖z‖) (zero_le_two.trans ((numberFieldPlaces_residueCard_holds ℚ).1 v)) h0.ne']
  simp only [WhittakerExponentBound.ind, hT, finsum_mem_coe_finset] at key ⊢
  rw [Multiset.count_sum', Nat.cast_sum, Finset.sum_congr rfl ct]
  split_ifs with hz
  · simpa [hs.1 _] using (key hz.1).symm
  · simp

theorem induce (B : LocalRootRules K) (A : LocalRootRules ℚ) (wi : WeakInduction ℚ K) : LrInd K := fun γ h => by
  have dg := s_deg (dirichletMeanRulesImplication_holds s_chr) K
  have wa := cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  have e : ∑ i, c i =ᶠ[cofinite] γ := S.eventually_cofinite_notMem.mono fun v hv => by simp [e v hv]
  have z : inductionToRat (0 : Sys K) = 0 := funext fun v => by simp [WhittakerExponentBound.ind]
  obtain ⟨-, a, b⟩ := Finset.sum_induction (s := Finset.univ) c (fun δ => IsWeaklyAutomorphic δ ∧ IsWeaklyAutomorphic (inductionToRat δ) ∧ lr (inductionToRat δ) = inductionToRat (lr δ))
    (fun α β ⟨a, a', e⟩ ⟨b, b', e'⟩ => by
      rw [B.add.2 _ _ a b, Uniq.ind_add dg, Uniq.ind_add dg, A.add.2 _ _ a' b', e, e']
      exact ⟨Uniq.isWeaklyAutomorphic_add (wa K) a b, Uniq.isWeaklyAutomorphic_add (wa ℚ) a' b', rfl⟩)
    (by rw [B.add.1, z, A.add.1]; exact ⟨⟨∅, 0, by simp⟩, ⟨∅, 0, by simp⟩, rfl⟩)
    fun i _ => ⟨((wa K).cuspCondition₂ S _ (hc i)).1, (hc i).1.elim fun _ => cusp A wi⟩
  have e' := Uniq.ind_congr dg e
  exact ⟨(wa ℚ).congr _ _ a e', by rw [← A.congr _ _ e', ← B.congr _ _ e, b]⟩

end LocalRootsTwistInduction

theorem inverseRootsTwistInduction_holds : InverseRootsTwistInduction := fun _ _ _ => ⟨LocalRootsTwistInduction.localSum_induced_eq, fun B => ⟨LocalRootsTwistInduction.twist B, LocalRootsTwistInduction.induce B⟩⟩

end GeneralLinearForms.Local
