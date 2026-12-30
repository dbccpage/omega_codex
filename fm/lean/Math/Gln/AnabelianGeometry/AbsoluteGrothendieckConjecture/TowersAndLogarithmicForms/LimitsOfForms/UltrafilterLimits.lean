import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.Basic

namespace AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
open AbsoluteGrothendieck.L0 Filter Topology MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def boundedExponentFinset (n δ : ℕ) : Finset (Fin n ⊕ Fin n →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => 2 * δ)

theorem lm_le_w {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) (v : Fin n ⊕ Fin n) :
    m v ≤ (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) m).1 +
      (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) m).2 := by
  rw [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib]
  have e : ∀ x ∈ m.support, ((m x • (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) x).1 +
      (m x • (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) x).2) = m x := by
    intro x _; cases x <;> simp
  rw [Finset.sum_congr rfl e]
  by_cases hv : v ∈ m.support
  · exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv
  · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _

theorem lm_bi_supp {n δ : ℕ} {P : BigradedPolynomial p n} (h : IsBihomogeneous₂ p δ P) : P.support ⊆ boundedExponentFinset n δ := by
  intro m hm
  have hw := h (MvPolynomial.mem_support_iff.mp hm)
  simp only [boundedExponentFinset, Finset.mem_Iic, Finsupp.le_def]
  intro v
  have := lm_le_w m v
  rw [hw] at this
  have e : (Finsupp.equivFunOnFinite.symm fun _ : Fin n ⊕ Fin n => 2 * δ) v = 2 * δ := by simp
  rw [e]; omega

theorem lm_supp_lim {σ : Type} {U : Ultrafilter ℕ} {Pt : ℕ → MvPolynomial σ ℂ_[p]} {P : MvPolynomial σ ℂ_[p]}
    {S : Finset (σ →₀ ℕ)} (hPt : ∀ᶠ t in (U : Filter ℕ), (Pt t).support ⊆ S)
    (hco : ∀ m, Tendsto (fun t => (Pt t).coeff m) (U : Filter ℕ) (𝓝 (P.coeff m))) : P.support ⊆ S := by
  intro m hm
  by_contra hmS
  have h1 : ∀ᶠ t in (U : Filter ℕ), (Pt t).coeff m = 0 :=
    hPt.mono fun t ht => MvPolynomial.notMem_support_iff.mp fun h => hmS (ht h)
  have h0 := tendsto_nhds_unique (hco m) (tendsto_const_nhds.congr' (h1.mono fun t ht => ht.symm))
  exact (MvPolynomial.mem_support_iff.mp hm) h0

theorem lm_ev_tend {Ω : Type} [NormedField Ω] [Algebra ℂ_[p] Ω] (hc : Continuous (algebraMap ℂ_[p] Ω))
    {σ : Type} [Fintype σ] {U : Filter ℕ} {Pt : ℕ → MvPolynomial σ ℂ_[p]} {P : MvPolynomial σ ℂ_[p]}
    {S : Finset (σ →₀ ℕ)} (hPt : ∀ᶠ t in U, (Pt t).support ⊆ S) (hP : P.support ⊆ S)
    (hco : ∀ m, Tendsto (fun t => (Pt t).coeff m) U (𝓝 (P.coeff m)))
    {xt : ℕ → σ → Ω} {x : σ → Ω} (hx : Tendsto xt U (𝓝 x)) :
    Tendsto (fun t => MvPolynomial.aeval (xt t) (Pt t)) U (𝓝 (MvPolynomial.aeval x P)) := by
  have hform : ∀ (Q : MvPolynomial σ ℂ_[p]) (y : σ → Ω), Q.support ⊆ S →
      MvPolynomial.aeval y Q = ∑ d ∈ S, algebraMap ℂ_[p] Ω (Q.coeff d) * ∏ i, y i ^ d i := by
    intro Q y hQ
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Finset.sum_subset hQ
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul]
  rw [hform P x hP]
  refine Tendsto.congr' (hPt.mono fun t ht => (hform _ _ ht).symm) ?_
  refine tendsto_finsetSum _ fun d _ => ?_
  refine ((hc.tendsto _).comp (hco d)).mul (tendsto_finsetProd _ fun i _ => ?_)
  exact (((continuous_apply i).tendsto x).comp hx).pow _

theorem lm_elim_tend {Ω : Type} [NormedField Ω] {n : ℕ} {U : Filter ℕ} {at' bt : ℕ → Fin n → Ω}
    {a b : Fin n → Ω} (ha : Tendsto at' U (𝓝 a)) (hb : Tendsto bt U (𝓝 b)) :
    Tendsto (fun t => (Sum.elim (at' t) (bt t) : Fin n ⊕ Fin n → Ω)) U (𝓝 (Sum.elim a b)) := by
  rw [tendsto_pi_nhds]; intro v
  cases v with
  | inl i => exact ((continuous_apply i).tendsto a).comp ha
  | inr i => exact ((continuous_apply i).tendsto b).comp hb

end
end AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
