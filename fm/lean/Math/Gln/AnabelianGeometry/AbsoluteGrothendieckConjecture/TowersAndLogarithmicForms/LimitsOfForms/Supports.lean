import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitsOfForms.FactorConvergence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.FormOfPoints

namespace AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
open AbsoluteGrothendieck.L0 Filter Topology MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [NontriviallyNormedField Ω] [Algebra ℂ_[p] Ω] {n δ : ℕ}
  {U : Ultrafilter ℕ} {Cht : ℕ → BigradedPolynomial p n} {Ch : BigradedPolynomial p n}

theorem tendsto_aeval_ultrafilter (hiso : ∀ a, ‖algebraMap ℂ_[p] Ω a‖ = ‖a‖) (hB : ∀ᶠ t in (U : Filter ℕ), IsBihomogeneous₂ p δ (Cht t))
    (hco : ∀ m, Tendsto (fun t => (Cht t).coeff m) (U : Filter ℕ) (𝓝 (Ch.coeff m)))
    {xt : ℕ → Fin n ⊕ Fin n → Ω} {x : Fin n ⊕ Fin n → Ω} (hx : Tendsto xt (U : Filter ℕ) (𝓝 x)) :
    Tendsto (fun t => MvPolynomial.aeval (xt t) (Cht t)) (U : Filter ℕ) (𝓝 (MvPolynomial.aeval x Ch)) :=
  lm_ev_tend (AddMonoidHomClass.isometry_of_norm (algebraMap ℂ_[p] Ω) hiso).continuous
    (hB.mono fun _ h => lm_bi_supp h) (lm_supp_lim (hB.mono fun _ h => lm_bi_supp h) hco) hco hx

theorem lm_supp (hiso : ∀ a, ‖algebraMap ℂ_[p] Ω a‖ = ‖a‖) (hB : ∀ᶠ t in (U : Filter ℕ), IsBihomogeneous₂ p δ (Cht t))
    (hco : ∀ m, Tendsto (fun t => (Cht t).coeff m) (U : Filter ℕ) (𝓝 (Ch.coeff m)))
    {yt : ℕ → Fin n → Ω} {y : Fin n → Ω} (hy : y ≠ 0) (hyt : Tendsto yt (U : Filter ℕ) (𝓝 y))
    (hS : ∀ᶠ t in (U : Filter ℕ), Supp p (Cht t) (yt t)) : Supp p Ch y := by
  obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
    by_contra hc; push Not at hc; exact hy (funext hc)
  intro t' w' ht' hw'
  let F : (Fin n → Ω) → (Fin n → Ω) → Fin n → Ω := fun a z i =>
    z k * a i - (∑ l, a l * z l) * if i = k then 1 else 0
  have hFc : ∀ a, Continuous (F a) := fun a => by fun_prop
  have hFperp : ∀ a z, ∑ i, F a z i * z i = 0 := by
    intro a z
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, SplitForms.sum_mul_sub_sum_mul_ite (k := k) z a z]
    rw [Finset.sum_congr rfl fun j _ => mul_comm (z j) (a j)]; ring
  have hFy : ∀ s : Fin n → Ω, ∑ i, s i * y i = 0 → F (fun i => s i / y k) y = s := by
    intro s hs; funext i
    have : ∑ l, s l / y k * y l = 0 := by
      rw [Finset.sum_congr rfl fun l _ => by rw [div_mul_eq_mul_div], ← Finset.sum_div, hs, zero_div]
    simp only [F, this, zero_mul, sub_zero]
    field_simp
  have hlim := tendsto_aeval_ultrafilter hiso hB hco (lm_elim_tend (((hFc _).tendsto y).comp hyt) (((hFc _).tendsto y).comp hyt))
    (xt := fun t => Sum.elim (F (fun i => t' i / y k) (yt t)) (F (fun i => w' i / y k) (yt t)))
  rw [hFy t' ht', hFy w' hw'] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hS.mono fun t ht => ?_))
  exact (ht _ _ (hFperp _ _) (hFperp _ _)).symm

theorem lm_bi (hB : ∀ᶠ t in (U : Filter ℕ), IsBihomogeneous₂ p δ (Cht t))
    (hco : ∀ m, Tendsto (fun t => (Cht t).coeff m) (U : Filter ℕ) (𝓝 (Ch.coeff m))) : IsBihomogeneous₂ p δ Ch := by
  intro m hm
  obtain ⟨t, ht1, ht2⟩ := (hB.and ((hco m).eventually_ne hm)).exists
  exact ht1 ht2

theorem lm_sq {P : BigradedPolynomial p n} (hP : P ≠ 0) {c0 : ℂ_[p]} (he : MvPolynomial.rename Sum.swap P = MvPolynomial.C c0 * P) :
    c0 = 1 ∨ c0 = -1 := by
  have h1 := congrArg (MvPolynomial.rename Sum.swap) he
  rw [MvPolynomial.rename_rename, Sum.swap_swap_eq, MvPolynomial.rename_id, AlgHom.id_apply, map_mul, MvPolynomial.rename_C, he,
    ← mul_assoc, ← map_mul] at h1
  have h2 : (MvPolynomial.C (c0 * c0) - 1 : BigradedPolynomial p n) * P = 0 := by rw [sub_mul, ← h1, one_mul, sub_self]
  have h3 := (mul_eq_zero.mp h2).resolve_right hP
  rw [← map_one MvPolynomial.C, ← map_sub, MvPolynomial.C_eq_zero, sub_eq_zero] at h3
  exact mul_self_eq_one_iff.mp h3

end
end AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
