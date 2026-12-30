import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.EntireGrowth

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Link.G

namespace Ord
variable {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} {a : Sys k}

theorem small (v : Pl k) {s : ℂ} {x : ℝ} (hs : x ≤ s.re) : ‖qs v s‖ ≤ q v ^ (-x) := by
  have := (numberFieldPlaces_residueCard_holds k).1 v
  rw [qs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hs)

theorem euler_product_and_inv_growth (h : ∀ v ∈ S, ∀ z ∈ a v, ‖z‖ ≤ 1) : (HasOrderOneGrowthRightHalfPlane fun s => ∏ v ∈ S, eulerFactorPolynomial (a v) (qs v s)) ∧ HasOrderOneGrowthRightHalfPlane fun s => (∏ v ∈ S, eulerFactorPolynomial (a v) (qs v s))⁻¹ := by
  have c : ∀ v : Pl k, q v ^ (-(1 / 2 : ℝ)) < 1 := fun v => Real.rpow_lt_one_of_one_lt_of_neg (by linarith [(numberFieldPlaces_residueCard_holds k).1 v]) (by norm_num)
  have b : ∀ v ∈ S, ∀ z ∈ a v, ∀ s : ℂ, 1 / 2 ≤ s.re → ‖z * qs v s‖ ≤ q v ^ (-(1 / 2 : ℝ)) := fun v hv z hz s hs =>
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h v hv z hz)).trans (small v hs))
  simp only [← Finset.prod_inv_distrib, eulerFactorPolynomial, ← Multiset.prod_map_inv]
  refine ⟨prod S.val _ fun v hv => prod _ (fun z s => 1 - z * qs v s) fun z hz => bdd 2 fun s hs => ?_,
    prod S.val _ fun v hv => prod _ (fun z s => (1 - z * qs v s)⁻¹) fun z hz => bdd (1 - q v ^ (-(1 / 2 : ℝ)))⁻¹ fun s hs => ?_⟩
  · linarith [norm_sub_le 1 (z * qs v s), norm_one (α := ℂ), b v hv z hz s hs, c v]
  · rw [norm_inv]
    exact inv_anti₀ (by linarith [c v]) (by linarith [norm_sub_norm_le 1 (z * qs v s), norm_one (α := ℂ), b v hv z hz s hs])

theorem right {n : ℕ} {L : ℂ → ℂ} (u : ∀ v, (a v).card ≤ n ∧ ∀ z ∈ a v, ‖z‖ ≤ 1) (h : IsEuler S (fun v => eulerFactorPolynomial (a v)) L) : ∃ C : ℝ, ∀ s : ℂ, 2 < s.re → ‖L s‖ ≤ C := by
  have q2 := (numberFieldPlaces_residueCard_holds k).1
  have m := ((number_field_places_second_quadratic_statement k 2 one_lt_two).subtype (· ∉ S)).mul_left (4 ^ n)
  refine ⟨Real.exp _, fun s hs => le_of_tendsto' (Tendsto.norm (h s hs)) fun t => le_trans ?_ (Real.exp_le_exp.2 (m.sum_le_tsum t fun v _ =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [q2 v]) _)))⟩
  rw [norm_prod, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => le_trans ?_ (Real.add_one_le_exp _)
  have b := (eul_bd _ (u v).2 ((small v.1 (x := 1) (s := s) (by linarith)).trans (by
    rw [Real.rpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le two_pos (q2 v)))).trans
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (u v).1) (small v.1 hs.le) (norm_nonneg _) (by positivity))
  have c := norm_sub_norm_le (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹ 1
  rw [norm_one] at c
  exact (sub_le_iff_le_add.1 c).trans (add_le_add_left b _)

theorem poly (T : Multiset ℝ) : IsEntireFiniteOrderInStrips (fun s => (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod) ∧
    (∃ C : ℝ, ∀ s : ℂ, ‖(T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod‖ ≤ C * (1 + ‖s‖) ^ (2 * T.card)) ∧ ∃ R : ℝ, ∀ s : ℂ, R ≤ |s.im| → 1 ≤ ‖G.pol T s‖ := by
  obtain ⟨mul, sh, c, -⟩ := converseParameterLists_fo_holds
  have i : IsEntireFiniteOrderInStrips id := ⟨differentiable_id, fun _ => ⟨1, 1, fun s _ => by simp; linarith [Real.add_one_le_exp (1 + ‖s‖)]⟩⟩
  have l : ∀ s x : ℂ, ‖s - x‖ ≤ (1 + ‖x‖) * (1 + ‖s‖) := fun s x => by nlinarith [norm_sub_le s x, norm_nonneg s, norm_nonneg x]
  induction T using Multiset.induction_on with
  | empty => exact ⟨c 1, ⟨1, by simp⟩, 0, by simp [G.pol]⟩
  | cons τ T ih =>
    obtain ⟨f, ⟨C, b⟩, R, r⟩ := ih
    simp only [G.pol, Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons]
    refine ⟨?_, ⟨(1 + ‖τ * I‖) * (1 + ‖1 + τ * I‖) * C, fun s => ?_⟩, max R (1 + |τ|), fun s hs => one_le_mul_of_one_le_of_one_le (le_trans ?_ (abs_im_le_norm _)) (r s (le_of_max_le_left hs))⟩
    · convert mul _ _ (mul _ _ (sh _ (-(τ * I)) i) (sh _ (-1 - τ * I) i)) f using 2 with s
      simp only [Pi.mul_apply, id]; ring
    · rw [sub_sub]
      exact (mul_le_mul (mul_le_mul (l s _) (l s _) (norm_nonneg _) (by positivity)) (b s) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · simp; linarith [abs_sub_abs_le_abs_sub s.im τ, le_of_max_le_right hs]

open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters in
theorem form {f : Form ℚ} {S a} (hf : Par f S a) : ∃ H T, IsEntireFiniteOrderInStrips H ∧ IsEuler S (fun v => eulerFactorPolynomial (a v)) fun s => H s / G.pol T s := by
  have := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨H, u, m, dH, pf, eu, -⟩ := std hf
  obtain ⟨μ, hμ⟩ := s_ArchimedeanParameters_St_sd.1
  obtain ⟨A, -⟩ := s_ArchimedeanParameters_St_arR ℚ
  obtain ⟨B, hB⟩ := functional_equation_level_holds ℚ μ A hμ
  obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := s_ArchimedeanParameters_St_cs ℚ f S a hf
  obtain ⟨L, hL, -⟩ := archimedean_models_model_statement ℚ ℝ μ (ℚ →+* ℂ) A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  choose μ' hμ' using fun v : Pl ℚ => (s_GodementJacquet_St_lcF ℚ v).2.1
  choose c P Q β C j hG hR hP _ using fun v => @s_SelbergMembership_St_loc ℚ _ _ _ v (μ' v) (hμ' v) f (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv⟩)
  exact ⟨H, _, (hB f S a L μ' c P Q H u m hf hL hμ' (fun v _ => ⟨hG v, hR v, hP v⟩) dH pf).1, eu⟩

theorem sums (api : LocalRootRules ℚ) {γ : Sys ℚ} (wa : IsWeaklyAutomorphic γ) : ∃ S H T, IsEntireFiniteOrderInStrips H ∧ IsEuler S (fun v => eulerFactorPolynomial (lr γ v)) fun s => H s / G.pol T s := by
  obtain ⟨S, r, c, hc, e⟩ := wa.fam
  choose f hf using fun i => (hc i).1
  choose H T fo eu using fun i => form (hf i)
  have y : ∀ v ∉ S, RealIsobaricSum.HasIsobaricSatakeParameters ⟨r, f, 0⟩ v (γ v) := fun v hv => (LocalInverseRoots.sat_iff fun _ => rfl).2 ⟨fun i => c i v, fun i => hf i v hv, e v hv⟩
  have l := fun v hv => ((api.sat _ γ ⟨fun _ => rfl, S.eventually_cofinite_notMem.mono y⟩).2 v _ (y v hv)).trans (e v hv)
  refine ⟨S, ∏ i, H i, ∑ i, T i, Finset.prod_induction _ _ converseParameterLists_fo_holds.1 (converseParameterLists_fo_holds.2.2.1 1) fun i _ => fo i, fun s hs => ?_⟩
  have ms : ∀ {α : Type} (g : α → ℂ) (m : Fin r → Multiset α), ((∑ i, m i).map g).prod = ∏ i, ((m i).map g).prod := fun g m =>
    (congrArg _ (map_sum (Multiset.mapAddMonoidHom g) m _)).trans (Multiset.prod_sum ..)
  convert hasProd_prod (s := Finset.univ) fun i _ => eu i s hs using 1
  · funext v
    simp [l _ v.2, eulerFactorPolynomial, ms]
  · simp [G.pol, ms]

theorem le_one (w : CompletedRiemannHypothesisSystems k) {γ : Sys k} (wa : IsWeaklyAutomorphic γ) : ∀ v, ∀ z ∈ lr γ v, ‖z‖ ≤ 1 :=
  have ⟨Y, h⟩ := LocalInverseRoots.has wa
  have ⟨_, hL, _⟩ := (exact_transfers_aux_one k).2.2.1 Y γ h.2
  (w γ _ wa hL).choose_spec.1

end Ord
open GeneralLinearForms.MainTheorems₃.MaassForms₂.Ord GeneralLinearForms.Proofs₂.SelbergMembership_one

theorem order (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : FiniteOrder K := by
  rintro γ wa S β μ N ε T Λ ⟨hN, d, fe, L, hL, e⟩ hβ hμ
  have o := analytic t
  obtain ⟨wq, li⟩ := ((inverseRootsTwistInduction_holds K).2 (o.systems K)).2 (o.systems ℚ) ((AdelicTransferComparison.toBoth t).2 ℚ K).1 γ wa
  obtain ⟨S₀, H, T₀, fo, eu⟩ := sums (o.systems ℚ) wq
  have b := le_one (o.riemann K).2.1 wa
  have b₀ := fun v (_ : v ∈ S₀) => le_one (o.riemann ℚ).2.1 wq v
  obtain ⟨Y, -, r⟩ := (o.systems K).full γ wa
  obtain ⟨C, hC⟩ := right (fun v => ⟨(r v).1, b v⟩) hL
  obtain ⟨fP, ⟨D, hD⟩, -⟩ := poly T
  obtain ⟨-, -, R, hR⟩ := poly T₀
  have m : HasOrderOneGrowthRightHalfPlane fun s => (N : ℂ) ^ (s / 2) * (loc S β μ s)⁻¹ := by
    simpa only [loc, mul_inv, Multiset.prod_map_inv, inv_inv] using (pow hN).mul ((euler_product_and_inv_growth hβ).2.mul (prod μ _ fun x hx => gamma (hμ x hx)))
  have n : ∀ s : ℂ, 0 < s.re → loc S β μ s ≠ 0 := fun s hs => mul_ne_zero (prod_eulerFactor_ne_zero hβ hs) (invGammaProd_ne_zero_of_re_pos μ hμ s hs)
  refine Ord.main (R := R) d fe (m.mul (bdd (f := fun _ => (C * D : ℝ)) _ fun _ _ => le_rfl)) (m.mul ((euler_product_and_inv_growth (S := S) fun v _ => b v).1.mul (euler_product_and_inv_growth b₀).2))
    (converseParameterLists_fo_holds.1 _ _ fP fo) (fun s hs => ?_) fun s hs hi => ?_
  · rw [(eq_mul_inv_iff_mul_eq₀ (n s (by linarith))).2 (e s (by linarith)), mul_assoc _ _ (L s), mul_right_comm, norm_mul, norm_mul (_ * _), mul_assoc ‖_‖, norm_mul _ (L s), norm_real]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul (hD s) (hC s (by linarith)) (norm_nonneg _) ((norm_nonneg _).trans (hD s))).trans ?_) (norm_nonneg _)
    rw [mul_right_comm, mul_comm D]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have i := idt (((d.mul (pol_diff T₀)).mul (loc_diff S β μ)).mul (differentiable_prod_eulerFactor S₀ (lr (inductionToRat γ)))).differentiableOn
    (((pow_diff hN).mul (differentiable_prod_eulerFactor S (lr γ))).mul (fP.1.mul fo.1)).differentiableOn (fun s hs => by
      have p := G.up (S₀ := ∅) (fun _ => by simp) (less (g := fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹) (Finset.empty_subset S) (hL s hs))
      rw [← inductionToRat, ← li] at p
      have x := p.unique (less (g := fun v => (eulerFactorPolynomial (lr (inductionToRat γ) v) (qs v s))⁻¹) (Finset.empty_subset S₀) (eu s hs))
      simp only [Finset.sdiff_empty, Finset.prod_inv_distrib, ← div_eq_mul_inv, div_div] at x
      rw [div_eq_div_iff (prod_eulerFactor_ne_zero (fun v _ => b v) (by linarith)) (mul_ne_zero (pol_ne T₀ (by linarith)) (prod_eulerFactor_ne_zero b₀ (by linarith)))] at x
      simp only [Pi.mul_apply]
      linear_combination (G.pol T₀ s * ∏ v ∈ S₀, eulerFactorPolynomial (lr (inductionToRat γ) v) (qs v s)) * e s hs + (N : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod * x) (s := s) (by linarith)
  refine (le_mul_of_one_le_right (norm_nonneg _) (hR s hi)).trans_eq ?_
  have := n s (by linarith)
  have := prod_eulerFactor_ne_zero b₀ (s := s) (by linarith)
  simp only [← norm_mul, Pi.mul_apply] at i ⊢
  congr 1
  field_simp
  linear_combination i

end GeneralLinearForms.MainTheorems₃.MaassForms₂
