import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.DiscRefinement.CardinalityBound

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r m : ℕ}

def loop_Con (S : Fam CC μ0 r m) (H : Set S.G) (e ε : ℝ) : Prop :=
  ∀ (Γ : Finset CC) (x l : CC) (lam : ℝ) (a : Fin m → ℕ) (n' : ℕ), 0 < lam → μ0 ≤ lam → lam < ‖l‖ →
    μ0 / ‖l‖ ≤ e → IsSeparatedPointSet Γ lam → x ∈ Γ → (∀ σ ∈ H, ‖S.ac σ x / S.v σ - x‖ ≤ lam) → S.Stage Γ lam a n' →
    ∃ (P0 : Polynomial CC) (a' : Fin m → ℕ) (n'' : ℕ), P0.Monic ∧ (∀ k, ‖P0.coeff k‖ ≤ 1) ∧
      ∀ z : Ix m, (∀ i, (a' i : ℕ∞) ≤ z.a i) → n'' ≤ z.n → ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P →
        P.natDegree = P0.natDegree ∧ ∀ k, ‖P.coeff k - algebraMap CC _ (P0.coeff k)‖ ≤ ε

theorem loop_split [IsUltrametricDist CC] (hC : PolynomialExistsApproxUnique CC μ0 r) (hP : SplittingProperty CC μ0 r) (S : Fam CC μ0 r m)
    (H : Set S.G) (e ε q : ℝ) (hε : loop_Con S H e ε) (hq0 : 0 < q) (hq1 : q < 1) (hqr : max ε e < q ^ r)
    (Γ : Finset CC) (lam : ℝ) (a : Fin m → ℕ) (n : ℕ) (h0 : 0 < lam) (h1 : μ0 ≤ lam) (hs : IsSeparatedPointSet Γ lam)
    (hst : S.Stage Γ lam a n) (hac : ∀ σ ∈ H, ∀ x ∈ Γ, ‖S.ac σ x / S.v σ - x‖ ≤ lam) (l : CC)
    (hl : lam < ‖l‖) (hle : μ0 / ‖l‖ ≤ e) :
    ∃ (A : Fin m → ℕ) (N : ℕ) (Γ1 : Finset CC), (∀ i, a i ≤ A i) ∧ n ≤ N ∧
      ∀ z : Ix m, (∀ i, (A i : ℕ∞) ≤ z.a i) → N ≤ z.n → ∀ x ∈ Γ, ∀ w ∈ (S.pt z).GrowthSpace₂ x lam,
        w ∈ Submodule.span (S.pt z).Ψ
          (⋃ p ∈ {p : CC | p ∈ Γ1 ∧ ‖p - x‖ ≤ ‖l‖}, (S.pt z).GrowthSpace₂ p (q * ‖l‖)) := by
  classical
  have h : ∀ x : CC, ∃ (P0 : Polynomial CC) (a' : Fin m → ℕ) (n'' : ℕ), x ∈ Γ →
      (P0.Monic ∧ (∀ k, ‖P0.coeff k‖ ≤ 1) ∧
      ∀ z : Ix m, (∀ i, (a' i : ℕ∞) ≤ z.a i) → n'' ≤ z.n → ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P →
        P.natDegree = P0.natDegree ∧ ∀ k, ‖P.coeff k - algebraMap CC _ (P0.coeff k)‖ ≤ ε) := by
    intro x
    by_cases hx : x ∈ Γ
    · obtain ⟨P0, a', n'', h⟩ := hε Γ x l lam a n h0 h1 hl hle hs hx (fun σ hσ => hac σ hσ x hx) hst
      exact ⟨P0, a', n'', fun _ => h⟩
    · exact ⟨1, a, n, fun h => absurd h hx⟩
  choose P0 a' n'' h using h
  refine ⟨fun i => max (a i) (Γ.sup fun x => a' x i), max n (Γ.sup n''),
    Γ.biUnion (fun x => (P0 x).roots.toFinset.image (fun α => x + l * α)), fun i => le_max_left _ _,
    le_max_left _ _, ?_⟩
  intro z hzA hzN x hx w hw
  obtain ⟨hm, hc1, hcl⟩ := h x hx
  have hz1 : ∀ i, (a' x i : ℕ∞) ≤ z.a i := fun i => le_trans
    (Nat.cast_le.2 ((Finset.le_sup (f := fun x => a' x i) hx).trans (le_max_right (a i) _))) (hzA i)
  have hz2 : n'' x ≤ z.n := ((Finset.le_sup (f := n'') hx).trans (le_max_right n _)).trans hzN
  obtain ⟨Q, hQ⟩ := (hC (S.pt z) x l lam h1 hl).1
  obtain ⟨hdeg, hclose⟩ := hcl z hz1 hz2 Q hQ
  have h2 := hP (S.pt z) x l lam (max ε e) q Q (P0 x) h1 hl (hle.trans (le_max_right _ _)) hq0 hq1 hqr hQ hm
    hc1 hdeg (fun k => (hclose k).trans (le_max_left _ _)) w hw
  refine Submodule.span_mono ?_ h2
  intro t ht
  obtain ⟨α, hα, ht⟩ := Set.mem_iUnion₂.1 ht
  have hα' : (P0 x).IsRoot α := hα
  refine Set.mem_iUnion₂.2 ⟨x + l * α, ⟨Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2
    ⟨α, Multiset.mem_toFinset.2 ((mem_roots hm.ne_zero).2 hα'), rfl⟩⟩, ?_⟩, ht⟩
  rw [add_sub_cancel_left, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (loop_root_le _ hm hc1 α hα')

end
end AbsoluteGrothendieck.DifferentialModuleFamily
