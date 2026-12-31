import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Poles

open NumberField Filter RamanujanSelberg Complex
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local

namespace Pole
variable {K : Type} [Field K] [NumberField K]

theorem move {b b' : Sys K} {n : ℕ} (e : b' =ᶠ[cofinite] b) (h : ∀ v, ∀ z ∈ b v, ‖z‖ ≤ 1) (h' : ∀ v, ∀ z ∈ b' v, ‖z‖ ≤ 1) (p : EulerPole b n) : EulerPole b' n := by
  obtain ⟨F, dF, zF, pF⟩ := p
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 e).exists_finset
  have ne {c : Sys K} (hc : ∀ v, ∀ z ∈ c v, ‖z‖ ≤ 1) (T : Finset (Pl K)) {s : ℂ} (hs : 0 < s.re) : ∏ v ∈ T, eulerFactorPolynomial (c v) (qs v s) ≠ 0 := G.prod_eulerFactor_ne_zero (fun v _ => hc v) hs
  refine ⟨fun s => F s * ((∏ v ∈ S, eulerFactorPolynomial (b v) (qs v s)) / ∏ v ∈ S, eulerFactorPolynomial (b' v) (qs v s)),
    dF.mul ((G.differentiable_prod_eulerFactor S b).differentiableOn.div (G.differentiable_prod_eulerFactor S b').differentiableOn fun s hs => ne h' S hs),
    fun s hs z => zF s hs ((mul_eq_zero.1 z).resolve_right (div_ne_zero (ne h S hs) (ne h' S hs))), fun s hs => ?_⟩
  have hs' : 0 < s.re := one_pos.trans hs
  have n1 {c : Sys K} (hc : ∀ v, ∀ z ∈ c v, ‖z‖ ≤ 1) (v) : eulerFactorPolynomial (c v) (qs v s) ≠ 0 := by simpa using ne hc {v} hs'
  have R : HasProd (fun v => eulerFactorPolynomial (b v) (qs v s) / eulerFactorPolynomial (b' v) (qs v s)) (∏ v ∈ S, eulerFactorPolynomial (b v) (qs v s) / eulerFactorPolynomial (b' v) (qs v s)) :=
    hasProd_prod_of_ne_finset_one fun v hv => by
      have : b' v = b v := by simpa using mt (hS v).2 hv
      rw [this, div_self (n1 h v)]
  convert (pF s hs).mul R using 1
  · funext v
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ (n1 h v)]
  · rw [Finset.prod_div_distrib]; ring

theorem one {a b : Sys K} {n : ℕ} (e : b =ᶠ[cofinite] a) (h : ∀ v, ∀ z ∈ b v, ‖z‖ ≤ 1) (p : EulerPole b n) : HasPole a n :=
  ⟨e.mono fun v x => x ▸ h v, fun _ e' h' => move (e'.trans e.symm) h h' p⟩

theorem cut {a : Sys K} (h : ∀ᶠ v in cofinite, ∀ z ∈ a v, ‖z‖ ≤ 1) : ∃ b : Sys K, b =ᶠ[cofinite] a ∧ ∀ v, ∀ z ∈ b v, ‖z‖ ≤ 1 :=
  ⟨fun v => if ∀ z ∈ a v, ‖z‖ ≤ 1 then a v else 0, h.mono fun _ x => ite_eq_left x, fun v => by
    dsimp only
    split_ifs with x
    exacts [x, by simp]⟩

theorem pol_rep (n : ℕ) (s : ℂ) : G.pol (Multiset.replicate n 0) s = (s - 1) ^ n := by simp [G.pol]

theorem pow_ne (n : ℕ) {s : ℂ} (hs : 1 < s.re) : (s - 1) ^ n ≠ 0 := pol_rep n s ▸ G.pol_ne _ hs.ne'

theorem edge {F : ℂ → ℂ} (z : ∀ s : ℂ, 0 < s.re → F s = 0 → s.re = 1 / 2) (s : ℂ) (hs : s.re = 1) : F s ≠ 0 := fun e => by
  linarith [z s (by linarith) e]
end Pole

open Pole in
theorem s_pole (K : Type) [Field K] [NumberField K] : St_pole K where
  one _ _ _ := one
  sum s a c n e h := by
    choose b eb hb using fun i => cut (h i).1
    choose F dF zF pF using fun i => (h i).2 _ (eb i) (hb i)
    refine one (b := ∑ i, b i) ?_ (fun v z m => ?_) ⟨fun x => ∏ i, F i x, .fun_finsetProd fun i _ => dF i, fun x hx z => ?_, fun x hx => ?_⟩
    · filter_upwards [e, eventually_all.2 eb] with v h1 h2
      simp only [h1, Finset.sum_apply, h2]
    · rw [Finset.sum_apply] at m
      obtain ⟨i, -, m⟩ := Multiset.mem_sum.1 m
      exact hb i v z m
    · obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 z
      exact zF i x hx z
    · convert hasProd_prod (s := Finset.univ) fun i _ => pF i x hx using 1
      · funext v
        have (t : Finset (Fin s)) : eulerFactorPolynomial (∑ i ∈ t, b i v) (qs v x) = ∏ i ∈ t, eulerFactorPolynomial (b i v) (qs v x) := by
          induction t using Finset.induction_on with
          | empty => simp [eulerFactorPolynomial]
          | insert i t n ih => rw [Finset.sum_insert n, Finset.prod_insert n, G.eul_add, ih]
        rw [Finset.sum_apply, this, Finset.prod_inv_distrib]
      · rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  uniq a m n h h' := by
    obtain ⟨b, e, hb⟩ := cut h.1
    obtain ⟨F, dF, zF, pF⟩ := h.2 b e hb
    obtain ⟨F', dF', zF', pF'⟩ := h'.2 b e hb
    have := G.poles_on_re_eq_one_unique dF dF' (edge zF) (edge zF') (Multiset.replicate n 0) (Multiset.replicate m 0) fun s hs => by
      have hs' : 1 < s.re := by linarith
      rw [pol_rep, pol_rep, ← div_eq_div_iff (pow_ne m hs') (pow_ne n hs')]
      exact (pF s hs').unique (pF' s hs')
    simpa using (congrArg Multiset.card this).symm
  whole a n l T h e W := by
    obtain ⟨F, dF, zF, pF⟩ := h.2 _ e W.1
    obtain ⟨μ, N, -, Λ, -, -, h4, h6, -, -, w⟩ := MainTheorems₃.MaassForms₂.whole_at W
    refine (G.poles_on_re_eq_one_unique (h6.mul (G.loc_diff ∅ (lr a) μ)).differentiableOn (((G.pow_diff h4).mul (G.differentiable_imaginaryAxisPolynomial T)).differentiableOn.mul dF) (fun s hs => (w ∅).1 s (by linarith))
      (fun s hs => mul_ne_zero (mul_ne_zero (G.pow_ne h4 _) (G.imaginaryAxisPolynomial_ne_zero T (by linarith))) (edge zF s hs)) _ _ fun s hs => ?_).symm
    have hs' : 1 < s.re := by linarith
    simp only [Pi.mul_apply]
    rw [(w ∅).2 s _ hs' ((Y.all_iff fun v => (eulerFactorPolynomial (lr a v) (qs v s))⁻¹).2 (pF s hs')), pol_rep, mul_assoc, div_mul_cancel₀ _ (pow_ne n hs')]; ring

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
