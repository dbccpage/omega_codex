import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.StepStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.LocalFactorComparison

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Link.Y
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SelbergMembership GeneralLinearForms.Main.Top G
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open GeneralLinearForms.Proofs₂.SelbergMembership_gam (differentiable_invGammaProd)

theorem Whole.sum {k : Type} [Field k] [NumberField k] (api : LocalRootRules k) {ι : Type} (t : Finset ι) {γ : ι → Sys k} {l : ι → Multiset ℂ} {T : ι → Multiset ℝ}
    (w : ∀ i, IsWeaklyAutomorphic (γ i)) (h : ∀ i, Whole (γ i) (l i) (T i)) : Whole (∑ i ∈ t, γ i) (∑ i ∈ t, l i) (∑ i ∈ t, T i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨by simp [api.add.1], 0, 1, 1, fun _ => 1, by simp [Artin.Match], by simp, by simp, by simp, by simp, by simp, by simp, by simp [api.add.1, eulerFactorPolynomial]⟩
  | insert i t hi ih =>
    obtain ⟨h1, μ, N, ε, Λ, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h i
    obtain ⟨g1, μ', N', ε', Λ', g2, g3, g4, g5, g6, g7, g8, g9⟩ := ih
    simp only [Finset.sum_insert hi, Whole, api.add.2 _ _ (w i) (IsWeaklyAutomorphic.sum t γ fun i _ => w i)]
    refine ⟨fun v z hz => (Multiset.mem_add.1 hz).elim (h1 v z) (g1 v z), μ + μ', N * N', ε * ε', Λ * Λ', ?_, fun m hm => (Multiset.mem_add.1 hm).elim (h3 m) (g3 m),
      mul_pos h4 g4, by simp [h5, g5], h6.mul g6, fun s => ?_, fun s z => (mul_eq_zero.1 z).elim (h8 s) (g8 s), fun s hs => ?_⟩
    · simp only [Artin.Match, Multiset.map_add] at h2 g2 ⊢
      rw [add_add_add_comm, h2, g2, add_add_add_comm]
    · rw [Pi.mul_apply, Pi.mul_apply, h7 s, g7 s, map_mul]; ring
    · convert (h9 s hs).mul (g9 s hs) using 1
      · funext v; rw [Pi.add_apply, eul_add, mul_inv]
      · simp only [Pi.mul_apply, ofReal_mul, mul_cpow_ofReal_nonneg h4.le g4.le, Multiset.map_add, Multiset.prod_add]; ring

theorem eul_filter (b : Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (b.filter (· ≠ 0)) x = eulerFactorPolynomial b x := by
  induction b using Multiset.induction_on with
  | empty => rfl
  | cons z b ih => by_cases h : z = 0 <;> simp_all [eulerFactorPolynomial]

theorem wholeOne (ur : Main.Unramified ℚ) (api : LocalRootRules ℚ) (cmp : Cmp) {f : Form ℚ} {S : Finset (Pl ℚ)} {a : Sys ℚ} {l μ : Multiset ℂ} {T : Multiset ℝ} {L : ℂ → ℂ} (hf : Par f S a)
    (hm : Artin.Match l μ) (hL : IsEuler S (fun v => eulerFactorPolynomial (a v)) L) : H.Right S a → CompletesAt μ f.n S T L → Whole a l T := by
  rintro ⟨T', H, -, h2, -, h4⟩ ⟨β, N, ε, Λ, g1, g3, g4, g5, g6, g7, g8, g9⟩
  have u := fun v hv => ur f v _ (hf v hv)
  have wa : IsWeaklyAutomorphic a := IsUnimodularCuspidalOff.wa ⟨⟨f, hf⟩, u⟩
  obtain ⟨A, aS, aU⟩ : ∃ A : Sys ℚ, (∀ v ∈ S, A v = (β v).filter (· ≠ 0)) ∧ ∀ v ∉ S, A v = a v := ⟨fun v => if v ∈ S then _ else _, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
  have hA : ∀ v, ∀ z ∈ A v, z ≠ 0 ∧ ‖z‖ ≤ 1 := fun v z hz => by
    by_cases hv : v ∈ S
    · rw [aS v hv, Multiset.mem_filter] at hz
      exact ⟨hz.2, (g1 v hv).2 z hz.1⟩
    · have := u v hv z (aU v hv ▸ hz)
      exact ⟨norm_ne_zero_iff.1 (this ▸ one_ne_zero), this.le⟩
  have d1 := g6.mul (differentiable_invGammaProd μ)
  have d2 := (pow_diff g4).mul ((differentiable_imaginaryAxisPolynomial T).mul (pol_diff T))
  have hp : ∀ s : ℂ, 1 < s.re → HasProd (fun v => (eulerFactorPolynomial (A v) (qs v s))⁻¹) (Λ s * ig μ s / ((N : ℂ) ^ (s / 2) * (imaginaryAxisPolynomial T s * pol T s))) := fun s hs => by
    have e := idt ((g6.mul (loc_diff S β μ)).mul (pol_diff T')).differentiableOn (d2.differentiableOn.mul h2) (fun s hs => by
      simp only [Pi.mul_apply]
      rw [g9 s hs, (hL s hs).unique (h4 s (by linarith)), mul_assoc, div_mul_cancel₀ _ (pol_ne T' (by linarith)), Multiset.prod_map_mul]) (one_pos.trans hs)
    convert (S.hasProd fun v => (eulerFactorPolynomial (A v) (qs v s))⁻¹).mul_compl (b := H s / pol T' s) (Eq.mpr (congrArg (HasProd · _) (funext fun v => congrArg (fun c => (eulerFactorPolynomial c _)⁻¹) (aU _ v.2))) (h4 s hs))
    rw [Finset.prod_inv_distrib, Finset.prod_congr rfl fun v hv => by rw [aS v hv, eul_filter], ← div_eq_inv_mul, div_div, div_eq_div_iff
      (mul_ne_zero (pow_ne g4 _) (mul_ne_zero (imaginaryAxisPolynomial_ne_zero T (by linarith)) (pol_ne T hs.ne'))) (mul_ne_zero (pol_ne T' hs.ne') (prod_eulerFactor_ne_zero (fun v hv => (g1 v hv).2) (one_pos.trans hs)))]
    simp only [Pi.mul_apply, loc] at e
    rw [ig]
    linear_combination e
  obtain ⟨e, he⟩ := Cmp.rat_places
  obtain ⟨R, hR⟩ := ((μ.map fun m => |m.im|) + T.map abs).toFinset.bddAbove
  simp only [mem_upperBounds, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_add, or_imp, forall_and, Multiset.forall_mem_map_iff] at hR
  have c := cmp a (fun p j => FunctorialLifts₂.ps j (A (e.symm p))) wa ⟨fun p => A (e.symm p), 0, _, R, fun p z hz => hA _ z (by simpa using hz), fun p j => by simp [FunctorialLifts₂.ps], (mero d1).div (mero d2),
    fun s h1 h2 => ?_, fun s hs => e.hasProd_iff.1 ?_⟩ ((e.symm.injective.tendsto_cofinite.eventually S.eventually_cofinite_notMem).mono fun p hp j => by
      rw [aU _ hp, ← (he _).2, e.apply_symm_apply])
  · obtain rfl : A = lr a := funext fun v => vandermonde_moment_uniqueness.2 _ _ (fun z => (Multiset.mem_add.1 z).elim (fun z => (hA v 0 z).1 rfl) fun z => by
      obtain ⟨_, _, -, -, po⟩ := api.ex a wa v
      exact Multiset.count_ne_zero.2 z (by simpa using po 0)) fun j hj => by simpa [(he v).2, FunctorialLifts₂.ps] using c (e v) ⟨j, hj⟩
    exact ⟨fun v z hz => (hA v z hz).2, μ, N, ε, Λ, hm, g3, g4, g5, g6, g7, g8, fun s hs => by rw [Multiset.prod_map_mul]; exact hp s hs⟩
  · have p : ∀ x : ℝ, (T.map fun τ : ℝ => s - x - τ * I).prod ≠ 0 := fun x => Multiset.prod_ne_zero fun z => by
      obtain ⟨τ, hτ, z⟩ := Multiset.mem_map.1 z
      have : s.im = τ := by simpa [sub_eq_zero] using congrArg im z
      exact (hR.2 τ hτ).not_gt (this ▸ h2)
    have n := mul_ne_zero (pow_ne g4 (s / 2)) (mul_ne_zero (show imaginaryAxisPolynomial T s ≠ 0 by simpa only [ofReal_zero, sub_zero] using p 0) (p 1))
    refine .zero ((d1.analyticAt s).div (d2.analyticAt s) n) (div_ne_zero (mul_ne_zero (fun z => h1 (g8 s z)) (Multiset.prod_ne_zero fun z => ?_)) n)
    obtain ⟨m, hm, z⟩ := Multiset.mem_map.1 z
    obtain ⟨j, z⟩ := Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 z)
    have : s.im = -m.im := by simpa [add_eq_zero_iff_eq_neg] using congrArg im z
    exact (hR.1 m hm).not_gt (by rwa [this, abs_neg] at h2)
  · convert hp s hs using 2 with v
    simp [eulerFactorPolynomial, qs, (he v).1]

theorem s_wholeQ : St_wholeQ := fun ur rt mu api cmp γ L wa hL => by
  obtain ⟨S, r, c, hc, e⟩ := wa.fam
  obtain ⟨uq, -, -, ex, sum, -⟩ := exact_transfers_aux_one ℚ
  have one : ∀ i, ∃ M T, HasIsobaricInfinitesimalCharacter₂ (c i) M ∧ Whole (c i) (∑ τ, M τ) T := fun i => by
    obtain ⟨f, hf⟩ := (hc i).1
    obtain ⟨g, -, -, hg, hi⟩ := s_ExactTransfers_St_rep ℚ f
    have p : Par g S (c i) := fun v hv => hg v _ (hf v hv)
    obtain ⟨l, hl⟩ := (hi (Rat.castHom ℂ)).1
    obtain ⟨M, hM, eM⟩ := ex g _ (S.eventually_cofinite_notMem.mono p)
    obtain ⟨μ, T, E, h1, h2, h3⟩ := mu g S _ _ l p hl
    exact ⟨M, T, hM, by rw [Fintype.sum_subsingleton _ (Rat.castHom ℂ), ← eM _ l hl]; exact wholeOne ur api cmp p h1 h2 (rt g S _ p) h3⟩
  choose M T hM hW using one
  have w := Whole.sum api Finset.univ (fun i => (hc i).wa) hW
  rw [uq _ _ _ _ hL (sum _ c M 0 hM) (S.eventually_cofinite_notMem.mono fun v hv => by simp [e v hv])]
  refine ⟨∑ i, T i, ?_⟩
  rw [Whole, ← api.congr γ _ (S.eventually_cofinite_notMem.mono fun v hv => by rw [e v hv, Finset.sum_apply]), Finset.sum_comm] at w
  simpa only [Whole, Pi.zero_apply, ofReal_zero, add_zero, Multiset.map_id'] using w

end GeneralLinearForms.Link.Y
