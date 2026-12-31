import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.TemperedFunctionalEquation

open NumberField Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.G
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.SelbergMembership_one GeneralLinearForms.SelbergMembership
variable {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} {a : Sys k} {d : ℕ} {T : Multiset ℝ} {L L' H : ℂ → ℂ}

theorem Completes.congr (h : Completes d S T L) (e : ∀ s : ℂ, 2 < s.re → L s = L' s) : Completes d S T L' := by
  obtain ⟨β, μ, N, ε, Λ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨β, μ, N, ε, Λ, h1, h2, h3, h4, h5, h6, h7, h8, fun s hs => e s hs ▸ h9 s hs⟩

theorem Completes.sum {ι : Type} (t : Finset ι) (d : ι → ℕ) (T : ι → Multiset ℝ) (L : ι → ℂ → ℂ) (h : ∀ i, Completes (d i) S (T i) (L i)) :
    Completes (∑ i ∈ t, d i) S (∑ i ∈ t, T i) fun s => ∏ i ∈ t, L i s := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, 0, 1, 1, fun _ => 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp [loc, eulerFactorPolynomial]⟩
  | insert i t hi ih =>
    obtain ⟨β, μ, N, ε, Λ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h i
    obtain ⟨β', μ', N', ε', Λ', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := ih
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    refine ⟨β + β', μ + μ', N * N', ε * ε', Λ * Λ', fun v hv => ⟨?_, fun z hz => (Multiset.mem_add.1 hz).elim ((h1 v hv).2 z) ((g1 v hv).2 z)⟩, by rw [Multiset.card_add, h2, g2, mul_add],
      fun m hm => (Multiset.mem_add.1 hm).elim (h3 m) (g3 m), mul_pos h4 g4, by simp [h5, g5], h6.mul g6, fun s => ?_, fun s z => (mul_eq_zero.1 z).elim (h8 s) (g8 s), fun s hs => ?_⟩
    · exact (Multiset.card_add _ _).trans_le (add_le_add (h1 v hv).1 (g1 v hv).1)
    · rw [Pi.mul_apply, Pi.mul_apply, h7 s, g7 s, map_mul]; ring
    · have e : loc S (β + β') (μ + μ') s = loc S β μ s * loc S β' μ' s := by
        simp only [loc, Pi.add_apply, eul_add, Finset.prod_mul_distrib, Multiset.map_add, Multiset.prod_add]; ring
      rw [e, Pi.mul_apply, mul_mul_mul_comm, h9 s hs, g9 s hs, ofReal_mul, mul_cpow_ofReal_nonneg h4.le g4.le, Multiset.map_add, Multiset.prod_add]; ring

theorem Completes.poles (h : Completes d S T L) {T' : Multiset ℝ} (hH : Differentiable ℂ H) (h0 : ∀ s : ℂ, s.re = 1 → H s ≠ 0) (e : ∀ s : ℂ, 2 < s.re → L s = H s / pol T' s) : T' = T := by
  obtain ⟨β, μ, N, ε, Λ, h1, -, h3, h4, -, h6, -, h8, h9⟩ := h
  refine poles_on_re_eq_one_unique (h6.mul (loc_diff S β μ)).differentiableOn (((pow_diff h4).mul (differentiable_imaginaryAxisPolynomial T)).mul hH).differentiableOn
    (fun s hs => mul_ne_zero (fun z => by linarith [h8 s z]) (mul_ne_zero (prod_eulerFactor_ne_zero (fun v hv => (h1 v hv).2) (by linarith)) (invGammaProd_ne_zero_of_re_pos μ h3 s (by linarith))))
    (fun s hs => mul_ne_zero (mul_ne_zero (pow_ne h4 _) (imaginaryAxisPolynomial_ne_zero T (by linarith))) (h0 s hs)) _ _ fun s hs => ?_
  simp only [Pi.mul_apply]
  rw [h9 s hs, e s hs, mul_assoc, div_mul_cancel₀ _ (pol_ne T' (by linarith)), Multiset.prod_map_mul]; ring

theorem lam {β : Sys k} {G : ℂ → ℂ} {m : ℕ} (hβ : ∀ v ∈ S, (β v).card ≤ d ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) (dG : Differentiable ℂ G) (e : ∀ s, G s * ∏ v ∈ S, eulerFactorPolynomial (β v) (qs v s) = H s)
    (fe : ClearedFunctionalEquation (Module.finrank ℚ k * d) m G) (h0 : ∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0) : Completes d S (Multiset.replicate m 0) fun s => H s / (s - 1) ^ m := by
  obtain ⟨N, μ, ε, hN, hμ, m0, -, fe⟩ := fe
  have dI := invGammaProd_differentiable μ
  have dA : Differentiable ℂ fun s => (N : ℂ) ^ (s / 2) * G s * s ^ m := ((pow_diff hN).mul dG).mul (differentiable_pow m)
  have a1 : ∀ s, (N : ℂ) ^ (s / 2) * G s * s ^ m * st (ig μ) s = ε * st (fun s => (N : ℂ) ^ (s / 2) * G s * s ^ m) s * ig μ s := fun s => by
    have c : conj ((N : ℂ) ^ ((1 - conj s) / 2)) = (N : ℂ) ^ ((1 - s) / 2) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hN.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.2 hN.ne'), ← ofReal_log hN.le, ← exp_conj]
      simp only [map_mul, conj_ofReal, map_div₀, map_sub, map_one, conj_conj, map_ofNat]
    have x : s ^ m = (-1) ^ m * (-s) ^ m := by rw [← mul_pow]; ring
    have y : (1 - s) ^ m = (-1) ^ m * (s - 1) ^ m := by rw [← mul_pow]; ring
    simp only [st, map_mul, map_pow, map_sub, map_one, conj_conj, c]
    rw [x, y]
    linear_combination (-1) ^ m * fe s
  obtain ⟨Λ, dΛ, hΛ⟩ := quo _ (ig μ) _ _ dA dI ((st_diff dA).const_mul ε) (st_diff dI) (invGammaProd_ne_zero_of_re_pos μ m0) (st_ne (invGammaProd_ne_zero_of_re_pos μ m0)) a1
  have f : ∀ s, Λ s = ε * st Λ s := entire_mul_right_cancel dΛ ((st_diff dΛ).const_mul ε) (dI.mul (st_diff dI))
    (fun z => mul_ne_zero (invGammaProd_ne_zero_of_re_pos μ m0 (1 / 2) (by simp)) (st_ne (invGammaProd_ne_zero_of_re_pos μ m0) (1 / 2) (by simp; norm_num)) (congrFun z _)) fun s => by
      have := a1 s
      simp only [← hΛ, st, map_mul, Pi.mul_apply] at this ⊢
      linear_combination this
  have l : ∀ s, Λ s * loc S β μ s = (N : ℂ) ^ (s / 2) * s ^ m * H s := fun s => by
    rw [← e s, loc, ← ig]
    linear_combination (∏ v ∈ S, eulerFactorPolynomial (β v) (qs v s)) * hΛ s
  have n : ∀ s : ℂ, 1 / 2 < s.re → Λ s ≠ 0 := fun s hs z => mul_ne_zero (mul_ne_zero (pow_ne hN _) (pow_ne_zero m fun x : s = 0 => by rw [x] at hs; norm_num at hs)) (h0 s hs) (by rw [← l, z, zero_mul])
  refine ⟨β, μ, N, ε, Λ, hβ, hμ, m0, hN, ?_, dΛ, f, half f n, fun s hs => ?_⟩
  · have x := congrArg norm (f 1)
    have y := congrArg norm (f 0)
    have z := norm_pos_iff.2 (n 1 (by norm_num))
    simp only [st, norm_mul, norm_conj, map_one, map_zero, sub_self, sub_zero] at x y
    rw [y, ← mul_assoc] at x
    have := mul_right_cancel₀ z.ne' ((one_mul _).trans x)
    nlinarith [norm_nonneg ε]
  · have : (s - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 fun x => by rw [x] at hs; norm_num at hs)
    rw [l]
    simp only [Multiset.map_replicate, Multiset.prod_replicate, ofReal_zero, zero_mul, sub_zero, mul_pow]
    field_simp

theorem residueCardPow_add₃ (v : Pl k) (s t : ℂ) : qs v (s + t) = qs v s * qs v t := by
  rw [qs, neg_add, cpow_add _ _ (ofReal_ne_zero.2 (by linarith [(numberFieldPlaces_residueCard_holds k).1 v]))]; rfl

theorem shift (u : ℝ) (h : Completes 1 (∅ : Finset (Pl k)) {0} L) : Completes 1 S {u} fun s => L (s - u * I) * ∏ v ∈ S, eulerFactorPolynomial {qs v (-(u * I))} (qs v s) := by
  obtain ⟨β, μ, N, ε, Λ, -, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have c := pow_ne h4 (u * I / 2)
  refine ⟨fun v => {qs v (-(u * I))}, μ.map (· - u * I), N, ε * ((N : ℂ) ^ (u * I / 2) / conj ((N : ℂ) ^ (u * I / 2))), fun s => (N : ℂ) ^ (u * I / 2) * Λ (s - u * I),
    fun v _ => ⟨by simp, fun z hz => ?_⟩, by simpa using h2, fun m hm => ?_, h4, by simp [h5, h4.ne'], by fun_prop, fun s => ?_, fun s z => ?_, fun s hs => ?_⟩
  · rw [Multiset.mem_singleton.1 hz, qs, norm_cpow_eq_rpow_re_of_pos (by linarith [(numberFieldPlaces_residueCard_holds k).1 v])]
    simp
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hm
    simpa using h3 x hx
  · have := (map_ne_zero conj).2 c
    simp only [map_mul]
    rw [h7, show 1 - conj (s - u * I) = 1 - conj s - u * I by simp; ring]
    field_simp
  · simpa using h8 _ ((mul_eq_zero.1 z).resolve_left c)
  · have := h9 (s - u * I) (by simpa using hs)
    have p : (N : ℂ) ^ (s / 2) = (N : ℂ) ^ (u * I / 2) * (N : ℂ) ^ ((s - u * I) / 2) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.2 h4.ne')]; congr 1; ring
    have g : ∀ m : ℂ, s + (m - u * I) = s - u * I + m := fun m => by ring
    simp only [loc, Finset.prod_empty, Multiset.map_map, Function.comp, g, p, Multiset.map_singleton, Multiset.prod_singleton, ofReal_zero] at this ⊢
    linear_combination ((N : ℂ) ^ (u * I / 2) * ∏ v ∈ S, eulerFactorPolynomial {qs v (-(u * I))} (qs v s)) * this

theorem std {f : Form k} (hf : Par f S a) : ∃ (H : ℂ → ℂ) (u : ℝ) (m : ℕ), Differentiable ℂ H ∧ PairGroupings.IsZeroFreePairContinuation S a one H u m ∧
    IsEuler S (fun v => eulerFactorPolynomial (a v)) (fun s => H s / pol (Multiset.replicate m u) s) ∧ (m = 0 ∨ m = 1 ∧ f.n = 1 ∧ ∀ v ∉ S, a v = {qs v (-(u * I))}) ∧
    (Critical S a → ∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0) := by
  obtain ⟨H, u, m, dH, hPF⟩ := s_StandardEntire_St_ent.1 k S a ⟨f, hf⟩
  have hq := (numberFieldPlaces_residueCard_holds k).1
  have eu : IsEuler S (fun v => eulerFactorPolynomial (a v)) fun s => H s / pol (Multiset.replicate m u) s := by
    simpa [one, Proofs₂.StandardEntireGluing.tensor_singleton_one₄, pol] using hPF.1.2.2
  refine ⟨H, u, m, dH, hPF, eu, or_iff_not_imp_left.2 fun hm => ?_, fun ⟨T, G, _, h2, h3, h4⟩ s hs z => ?_⟩
  · have hm1 : m = 1 := by have := hPF.1.1; omega
    have ha : ∀ v ∉ S, a v = {qs v (-(u * I))} := by
      intro v hv
      have h := hPF.2.1.1 hm1 v hv
      have hc := congrArg Multiset.card h
      simp only [SatakeSystemBackground.one, Multiset.card_singleton, Multiset.card_map] at hc
      obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 hc.symm
      rw [hz] at h ⊢
      simp only [SatakeSystemBackground.one, Multiset.map_singleton, Multiset.singleton_inj] at h ⊢
      have h' := congrArg conj h
      rw [map_one, map_mul, Complex.conj_conj, qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_conj] at h'
      rw [eq_inv_of_mul_eq_one_left h'.symm, qs_eq_exp_neg_log_mul v (hq v), ← Complex.exp_neg]
      congr 1
      generalize Real.log (q v) = x
      simp
    have := (numberFieldPlaces_residueCard_holds k).2.1
    obtain ⟨w, hw⟩ := S.eventually_cofinite_notMem.exists
    exact ⟨hm1, by rw [← (hf w hw).1, ha w hw]; simp, ha⟩
  · have := idt (dH.mul (pol_diff T)).differentiableOn (h2.mul (pol_diff (Multiset.replicate m u)).differentiableOn) (fun s hs =>
      (div_eq_div_iff (pol_ne _ (by linarith)) (pol_ne _ (by linarith))).1 ((eu s hs).unique (h4 s (by linarith)))) (s := s) (by linarith)
    simp only [Pi.mul_apply, z, zero_mul] at this
    exact hs.ne' (h3 s (by linarith) ((mul_eq_zero.1 this.symm).resolve_right (pol_ne _ fun x => hPF.2.2 s x.ge z)))

theorem single [IsTotallyReal k] (t1 : WhittakerExponentBound.T1F k) (tI : HalfIntegralAtInfinity k) (ur : Main.Unramified k) (cr : ∀ (f : Form k) S a, Par f S a → Critical S a)
    {f : Form k} (hf : Par f S a) : ∃ T L, IsEuler S (fun v => eulerFactorPolynomial (a v)) L ∧ Completes f.n S T L := by
  have := s_Ra_adelesLocallyCompact k
  have key : ∀ (f : Form k) S a H u m, Par f S a → Differentiable ℂ H → PairGroupings.IsZeroFreePairContinuation S a one H u m → m = 0 ∨ u = 0 ∧ S = ∅ → (∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0) →
      Completes f.n S (Multiset.replicate m 0) fun s => H s / (s - 1) ^ m := fun f S a H u m hf dH pf hm nz => by
    have t : f.IsTemperedAtAlmostAllPlaces := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv, ur f v _ (hf v hv)⟩
    obtain ⟨β, G, h1, h2, h3, h4⟩ := core f S a hf (fun v z hz => t1 v _ 0 z (t.mono fun v ⟨a, ha, h⟩ => ⟨a, ha, fun z hz => by rw [h z hz, Real.rpow_zero]⟩) hz) (tI _ t) H u m dH pf hm
    exact lam h1 h2 h3 h4 nz
  obtain ⟨H, u, m, dH, pf, eu, rfl | ⟨rfl, hn, ha⟩, nz⟩ := std hf
  · exact ⟨_, _, eu, Completes.congr (key f S a H u 0 hf dH pf (.inl rfl) (nz (cr f S a hf))) fun s _ => by simp [pol]⟩
  obtain ⟨o, ho, hs, -⟩ := s_GammaMultiplicativity_St_triv k
  have hP : Par o ∅ one := fun v _ => hs v
  obtain ⟨H', u', m', dH', pf', eu', -, nz'⟩ := std hP
  obtain ⟨rfl, rfl⟩ := pf'.2.1.2 fun v _ => by simp [one]
  have z := key o ∅ one H' 0 1 hP dH' pf' (.inr ⟨rfl, rfl⟩) (nz' (cr _ _ _ hP))
  rw [ho] at z
  refine ⟨_, _, eu, hn ▸ Completes.congr (shift u z) fun s hs => ?_⟩
  have e : ∀ v : Pl k, eulerFactorPolynomial (one v) (qs v (s - u * I)) = eulerFactorPolynomial {qs v (-(u * I))} (qs v s) := fun v => by simp [one, eulerFactorPolynomial, sub_eq_add_neg s, residueCardPow_add₃, mul_comm]
  have p := eu' (s - u * I) (by simpa using hs)
  have p' := less (g := fun v => (eulerFactorPolynomial {qs v (-(u * I))} (qs v s))⁻¹) (Finset.empty_subset S) (L := H s / pol (Multiset.replicate 1 u) s) (by
    convert eu s hs using 4 with v; exact (ha _ v.2).symm)
  simp only [e] at p
  have n : ∏ v ∈ S, eulerFactorPolynomial {qs v (-(u * I))} (qs v s) ≠ 0 := by
    simp only [← e]
    exact prod_eulerFactor_ne_zero (by simp [one]) (by simp; linarith)
  have := p.unique p'
  rw [Finset.sdiff_empty, Finset.prod_inv_distrib, eq_mul_inv_iff_mul_eq₀ n] at this
  rw [← this]
  simp [pol]

end GeneralLinearForms.Link.G
