import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.AsaiPoles
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Zeros

open NumberField Filter Complex RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Link GeneralLinearForms.Link.G GeneralLinearForms.Twisted.Pol
open GeneralLinearForms.Proofs₂.SelbergMembership_one (invGammaProd_ne_zero_of_re_pos)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Analytic
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem poles_eq {F : Type} [Field F] [NumberField F] {d} {S : Finset (Pl K)} {S₀ : Finset (Pl F)} {a : Sys K} {T T' L} (c : Critical S a T) (e : IsEuler S (fun v => eulerFactorPolynomial (a v)) L)
    (h : Completes d S₀ T' L) : T = T' := by
  obtain ⟨H, -, dH, zH, pH⟩ := c
  obtain ⟨β, μ, N, ε, Λ, b, -, m, hN, -, dΛ, -, z, x⟩ := h
  refine poles_on_re_eq_one_unique (dΛ.mul (loc_diff S₀ β μ)).differentiableOn (((pow_diff hN).mul (differentiable_imaginaryAxisPolynomial T')).differentiableOn.mul dH)
    (fun s hs => mul_ne_zero (fun y => by linarith [z s y]) (mul_ne_zero (prod_eulerFactor_ne_zero (fun v hv => (b v hv).2) (by linarith)) (invGammaProd_ne_zero_of_re_pos μ m s (by linarith))))
    (fun s hs => mul_ne_zero (mul_ne_zero (pow_ne hN _) (imaginaryAxisPolynomial_ne_zero T' (by linarith))) fun y => by linarith [zH s (by linarith) y]) _ _ fun s hs => ?_
  have n := pol_ne T (s := s) (by linarith)
  simp only [Pi.mul_apply]
  rw [x s hs, (e s hs).unique (pH s (by linarith)), Multiset.prod_map_mul, mul_assoc, div_mul_cancel₀ _ n]
  ring

theorem standard (h : Link.Standard K) (w : CompletedRiemannHypothesisForms K) : Standard K := fun f S a p => by
  obtain ⟨⟨T, x⟩, y, z, T₁, L, e, -, -, c⟩ := h f S a p
  obtain ⟨-, T₂, -, -, -, -, o, L₂, e₂, c₂⟩ := w f S a p
  obtain rfl : T = T₂ := poles_eq x e₂ c₂
  refine ⟨all y, fun g b o => ⟨(z g b o).1, all (z g b o).2⟩, T, L, e, x, o, ?_, fun S₀ i j => poles_eq x e (c S₀ i j) ▸ c S₀ i j⟩
  obtain ⟨β, μ, N, ε, Λ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := c₂
  exact ⟨β, μ, N, ε, Λ, h1, h2, h3, h4, h5, h6, h7, h8, fun s hs => (e₂ s hs).unique (e s hs) ▸ h9 s hs⟩

theorem OnLine.off {a : Sys K} {T} (W : OnLine a T) : ∃ (μ : Multiset ℂ) (N : ℝ) (Λ : ℂ → ℂ), 0 < N ∧ Differentiable ℂ Λ ∧ ∀ S : Finset (Pl K),
    (∀ s : ℂ, 1 / 2 < s.re → Λ s * loc S a μ s ≠ 0) ∧ IsEuler S (fun v => eulerFactorPolynomial (a v)) fun s => Λ s * loc S a μ s / ((N : ℂ) ^ (s / 2) * (imaginaryAxisPolynomial T s * G.pol T s)) := by
  obtain ⟨b, μ, N, ε, Λ, m, ⟨hN, d, -, L, e, x⟩, z⟩ := W
  refine ⟨μ, N, Λ, hN, d, fun S => ⟨fun s hs => mul_ne_zero (fun y => hs.ne' (z s y))
    (mul_ne_zero (prod_eulerFactor_ne_zero (fun v _ => b v) (by linarith)) (invGammaProd_ne_zero_of_re_pos μ m s (by linarith))), fun s hs => ?_⟩⟩
  convert Analytic.off b S (two_pos.trans hs) ((Y.all_iff _).1 (e s hs)) using 1
  have := x s hs
  rw [loc, Finset.prod_empty, one_mul, Multiset.prod_map_mul] at this
  rw [div_eq_iff (mul_ne_zero (pow_ne hN _) (mul_ne_zero (imaginaryAxisPolynomial_ne_zero T (by linarith)) (pol_ne T (by linarith)))), loc, mul_left_comm, this]
  ring

theorem zeros_free (a : Sys K) (T S β μ N ε T' Λ) (W : OnLine a T) (c : IsCompletionOff S a β μ N ε T' Λ) :
    T ≤ T' ∧ ∀ s, Λ s = 0 → s.re = 1 / 2 ∨ ∃ u ∈ T' - T, s = u * I ∨ s = 1 + u * I := by
  obtain ⟨μ₀, N₀, Λ₀, h4, h6, h⟩ := W.off
  obtain ⟨hN, d, fe, L, hL, e⟩ := c
  have k (s : ℂ) (hs : 2 < s.re) : Λ₀ s * loc S a μ₀ s = (N₀ : ℂ) ^ (s / 2) * (imaginaryAxisPolynomial T s * G.pol T s) * L s := by
    rw [(hL s hs).unique ((h S).2 s hs), mul_div_cancel₀ _ (mul_ne_zero (pow_ne h4 _) (mul_ne_zero (imaginaryAxisPolynomial_ne_zero T (by linarith)) (pol_ne T (by linarith))))]
  have dA := (d.mul (loc_diff S β μ)).mul (pow_diff h4)
  have dB := (h6.mul (loc_diff S a μ₀)).mul (pow_diff hN)
  have nB : ∀ s : ℂ, 1 / 2 < s.re → Λ₀ s * loc S a μ₀ s * (N : ℂ) ^ (s / 2) ≠ 0 := fun s hs => mul_ne_zero ((h S).1 s hs) (pow_ne hN _)
  have le : T ≤ T' := MainTheorems₃.MaassForms₂.pol_le (dA.mul (differentiable_imaginaryAxisPolynomial T)) (dB.mul (differentiable_imaginaryAxisPolynomial T')) (fun s hs => mul_ne_zero (nB s (by linarith)) (imaginaryAxisPolynomial_ne_zero _ (by linarith))) _ _ fun s hs => by
    simp only [Pi.mul_apply]
    rw [e s hs, k s hs, Multiset.prod_map_mul]; ring
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 le
  have right : ∀ s : ℂ, 1 / 2 < s.re → Λ s = 0 → ∃ τ ∈ D, s = 1 + τ * I := fun s hs z => by
    have := idt dA.differentiableOn (dB.mul ((differentiable_imaginaryAxisPolynomial D).mul (pol_diff D))).differentiableOn (fun s hs => by
      simp only [Pi.mul_apply]
      rw [e s hs, k s hs, Multiset.map_add, Multiset.prod_add, Multiset.prod_map_mul, Multiset.prod_map_mul]; ring) (s := s) (by linarith)
    simp only [Pi.mul_apply, z, zero_mul] at this
    obtain ⟨τ, hτ, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (nB s hs))).resolve_left (imaginaryAxisPolynomial_ne_zero D (by linarith))))
    exact ⟨τ, hτ, by linear_combination e⟩
  refine ⟨le, fun s z => ?_⟩
  rw [add_tsub_cancel_left]
  rcases lt_trichotomy s.re (1 / 2) with x | x | x
  · obtain ⟨τ, hτ, e⟩ := right (1 - conj s) (by simp; linarith) (by rw [fe]; simp [z])
    refine .inr ⟨τ, hτ, .inl ?_⟩
    have := congrArg conj e
    simp only [map_sub, map_add, map_one, conj_conj, map_mul, conj_ofReal, conj_I] at this
    linear_combination -this
  · exact .inl x
  · exact .inr ((right s x z).imp fun τ h => ⟨h.1, .inr h.2⟩)

theorem poles_add {a a' : Sys K} {T T' D} (W : OnLine a T) (W' : OnLine a' T') {S : Finset (Pl K)} {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (h0 : ∀ s : ℂ, s.re = 1 → H s ≠ 0)
    (p : IsEuler S (fun v => eulerFactorPolynomial (a v + a' v)) fun s => H s / G.pol D s) : D = T + T' := by
  obtain ⟨μ, N, Λ, hN, d, h⟩ := W.off
  obtain ⟨μ', N', Λ', hN', d', h'⟩ := W'.off
  refine poles_on_re_eq_one_unique ((d.mul (loc_diff S a μ)).mul (d'.mul (loc_diff S a' μ'))).differentiableOn
    ((((pow_diff hN).mul (differentiable_imaginaryAxisPolynomial T)).mul ((pow_diff hN').mul (differentiable_imaginaryAxisPolynomial T'))).differentiableOn.mul hH)
    (fun s hs => mul_ne_zero ((h S).1 s (by linarith)) ((h' S).1 s (by linarith)))
    (fun s hs => mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne hN _) (imaginaryAxisPolynomial_ne_zero T (by linarith))) (mul_ne_zero (pow_ne hN' _) (imaginaryAxisPolynomial_ne_zero T' (by linarith)))) (h0 s hs)) _ _ fun s hs => ?_
  have e := (p s hs).unique (by simpa only [G.eul_add, mul_inv] using ((h S).2 s hs).mul ((h' S).2 s hs))
  rw [div_mul_div_comm, div_eq_div_iff (pol_ne D (by linarith)) (mul_ne_zero (mul_ne_zero (pow_ne hN _) (mul_ne_zero (imaginaryAxisPolynomial_ne_zero T (by linarith)) (pol_ne T (by linarith))))
    (mul_ne_zero (pow_ne hN' _) (mul_ne_zero (imaginaryAxisPolynomial_ne_zero T' (by linarith)) (pol_ne T' (by linarith)))))] at e
  simp only [Pi.mul_apply]
  rw [← e, G.pol, G.pol, G.pol, Multiset.map_add, Multiset.prod_add]
  ring

theorem asai_free (c : Gal(E/K)) (π : CuspidalRep E) (Q Q' : Isobaric K) (T T' : Multiset ℝ) (h2 : Module.finrank K E = 2) (hc : c ≠ 1)
    (h : IsAsai 1 π Q) (h' : IsAsai (-1) π Q') (W : OnLine Q.roots T) (W' : OnLine Q'.roots T') :
    (T + T' = 0 ∨ ∃ u, T + T' = {u} ∧ DualTwist π.roots (fun w => π.roots (below (c : E →+* E) w)) u) ∧ (DualTwist π.roots (fun w => π.roots (below (c : E →+* E) w)) 0 → T + T' = {0}) := by
  simp only [show ∀ w, below (c : E →+* E) w = Hk.gal c⁻¹ w from below_eq c]
  have := (s_SolubleTowerLemmas_St_q2 K E h2).1
  have a := add_eq h2 (inv_ne_one.2 hc) h h'
  set δ := π.roots
  have b : ∀ᶠ w in cofinite, Sat w π.form.φ (δ w) ∧ ((∀ᶠ w in cofinite, δ (Hk.gal c⁻¹ w) = cj δ w) → δ (Hk.gal c⁻¹ w) = cj δ w) :=
    (sat_free (Local.s_lr E (GeneralLinearForms.main.1.2 E).1) π).and (eventually_imp_distrib_left.2 id)
  obtain ⟨S₁, o⟩ := (numberFieldPlaces_aux_holds K E).1 ((eventually_cofinite.1 a).toFinset ∪ (eventually_cofinite.1 b).toFinset.image (·.under (𝓞 K)))
  have b1 := fun w (hw : w ∉ S₁) => not_not.1 fun z => hw ((o w).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((eventually_cofinite.1 b).mem_toFinset.2 z))))
  have cu : satakeSystemTheory.Cusp S₁ δ := ⟨π.form, fun w hw => (b1 w hw).1⟩
  obtain ⟨H, u, m, ⟨hm, dH, eu⟩, ⟨p1, p2⟩, nz⟩ := s_PairGroupings_St_pf0 _ s_RankinSelbergIntegrals_St_ok0 E S₁ _ _ cu
    (every_place_aux_one K E c⁻¹ S₁ S₁ δ (fun w hw z => hw ((o w).2 (((separating_hecke_characters_galois_statement K E).under c⁻¹ w).1 ▸ (o _).1 z))) cu)
  rw [← poles_add W W' (D := Multiset.replicate m u) dH (fun s hs => nz s hs.ge) fun s hs => by
    have := s_WhittakerExponentBound_St_cL K E _ S₁ (fun w => ten (δ w) (δ (Hk.gal c⁻¹ w))) (fun _ => 1) s (H s / (s - 1 - u * I) ^ m) o (by simpa [GammaMultiplicativity.LR, characterBaseChange] using eu s hs)
    simp only [GammaMultiplicativity.LR, one_mul] at this
    convert this using 4 with v
    · rw [← Pi.add_apply, ← Sum.roots_add]
      exact not_not.1 fun z => v.2 (Finset.mem_union_left _ ((eventually_cofinite.1 a).mem_toFinset.2 z))
    · rw [G.pol, Multiset.map_replicate, Multiset.prod_replicate]]
  refine ⟨(Nat.le_one_iff_eq_zero_or_eq_one.1 hm).imp (fun e => by simp [e]) fun e => ⟨u, by simp [e], S₁.eventually_cofinite_notMem.mono fun w hw => ?_⟩, fun e => ?_⟩
  · simpa only [cj, Multiset.map_map, Function.comp_def, Sum.qs_neg_mul_I_eq_wave_log] using p1 e w hw
  · obtain ⟨rfl, rfl⟩ := p2 fun w hw => (b1 w hw).2 (by simpa [DualTwist, expImaginaryMul₂, cj] using e)
    rfl

end GeneralLinearForms.MainStatements₂.Analytic
