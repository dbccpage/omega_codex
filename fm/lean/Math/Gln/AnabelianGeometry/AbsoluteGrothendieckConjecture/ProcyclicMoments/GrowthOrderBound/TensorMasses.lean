import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.O
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments.W
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem o_w_eq {e : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ e)) {j : ℕ} (hj : j < p ^ e) :
    ‖(CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ j - 1)‖ = P p (wk p e j) := by
  have e1 : ‖(CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ j - 1)‖ = ∏ a ∈ Finset.Icc 1 j, ‖ζ ^ a - 1‖ := by
    rw [Nn_eval, norm_prod]
    have hfac : ∀ a ∈ Finset.range j, ‖ζ ^ j - ζ ^ a‖ = ‖ζ ^ (j - a) - 1‖ := by
      intro a ha
      rw [Finset.mem_range] at ha
      have : ζ ^ j - ζ ^ a = ζ ^ a * (ζ ^ (j - a) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' ha.le]
      rw [this, norm_mul, root_norm p hζ, one_mul]
    rw [Finset.prod_congr rfl hfac]
    have himg : Finset.Icc 1 j = (Finset.range j).image (fun a => j - a) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hd; exact ⟨j - d, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [himg, Finset.prod_image]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only at hab
    omega
  rw [e1, wk, ← P_sum]
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Finset.mem_Icc] at hb
  rw [(AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms.rho_main (p := p)) e ζ hζ b (by omega) (by omega), P, rho, neg_div]

theorem O1 : TensorMassWeightBound p := by
  intro ι _ μ e ζ _ hζ hFT
  obtain ⟨L, hL, hLb⟩ := gam_chr_bound p hζ (gridValueNormBound_holds p)
  have hchr : ∀ K : ι → ℕ, (∀ l, K l < p ^ e) →
      ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p (chr p e ζ) K x :=
    tens_real p (chr p e ζ) (del p e) (fun u b => ζ ^ (u * b)) (p ^ e) (p ^ e)
      (fun u _ x => chr_del p e ζ u x) (fun K hK => del_real p e K hK)
  refine tensorPower_changeOfBasis_bound p ι μ (gam p e ζ) (chr p e ζ) L (fun k => P p (wk p e k)) (fun _ => 1) (p ^ e) (p ^ e)
    1 (fun j hj x => hL j hj x) ?_ (fun _ => zero_le_one) hchr (fun _ => (P_pos p _).le)
    zero_le_one (SB_chr_of_FT p μ hζ hFT)
  intro j hj u hu
  rw [← o_w_eq p hζ hj]
  exact hLb j hj u hu

theorem weighted_bound_zero_of_cell_bound {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (m : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hcell : ∀ a f, IsInd p f (cell p m a) → ‖μ f‖ ≤ c) : BB p μ m 0 c := by
  have hS : TensorWeightedMassBound p μ (del p m) (fun _ => 1) (p ^ m) c := by
    intro K hK f hf
    rw [Finset.prod_const_one, mul_one]
    refine hcell (fun l => (K l : ℤ_[p])) f fun y => ?_
    have hiff : y ∈ cell p m (fun l => (K l : ℤ_[p])) ↔ ∀ l, ap p m (y l) = K l := by
      rw [mem_cell_iff]; simp only [ap_natCast p (hK _)]
    rw [hf y, tens_del]
    exact ⟨fun hy => if_pos (hiff.1 hy), fun hy => if_neg (fun h => hy (hiff.2 h))⟩
  refine tensorPower_changeOfBasis_bound p ι μ (levelBinomialFunction p m) (del p m) (fun i j => ((j.choose i : ℕ) : ℂ_[p]))
    (fun k => P p (k * 0)) (fun _ => 1) (p ^ m) (p ^ m) _ (fun i _ x => (binomial_basis_holds p).1 m i x) ?_
    (fun _ => zero_le_one) (fun K hK => del_real p m K hK) (fun _ => (P_pos p _).le) hc hS
  intro i _ j _
  rw [mul_zero, P_zero, mul_one]
  exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] _

theorem O1b : TensorMassCellBound p := by
  intro ι _ μ e ζ c he hζ hc hcell
  have h := (binomialDualWeightedBoundIff_holds p ι μ e ζ 0 c he hζ le_rfl (rho_nonneg p e)).1 (weighted_bound_zero_of_cell_bound p μ e c hc hcell)
  have hfun : (fun j : ℕ => P p (j * 0)) = fun _ => 1 := by
    funext j; rw [mul_zero, P_zero]
  rwa [hfun] at h

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.O
