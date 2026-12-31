import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.BoundedOrbits.FiniteExtension
noncomputable section
open Classical Polynomial
namespace PadicSections.G.MonicOrbitProduct
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.NearRootFiniteExtension

variable {l : ℕ} [Fact l.Prime]

theorem prod_monic (O : Finset ℂ_[l]) : (∏ w ∈ O, (X - C w)).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun w _ => monic_X_sub_C w)

theorem prod_deg (O : Finset ℂ_[l]) : (∏ w ∈ O, (X - C w)).natDegree = O.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun w _ => monic_X_sub_C w)]
  simp

theorem coeff_hi (O : Finset ℂ_[l]) (m : ℕ) (hm : O.card ≤ m) :
    (∏ w ∈ O, (X - C w)).coeff m = if m = O.card then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [← prod_deg O]
    exact (prod_monic O).coeff_natDegree
  · exact coeff_eq_zero_of_natDegree_lt (by rw [prod_deg]; omega)

theorem eval_mem (O : Finset ℂ_[l]) (t : ℂ_[l]) (ht : t ∈ O) : (∏ w ∈ O, (X - C w)).eval t = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero ht (by simp)

theorem net (hAx : AxLemma₄) (hU : U0) (k : FinitePadicSubfield l) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset ℂ_[l], (∀ t ∈ S, ∃ p : ℂ_[l][X], p.Monic ∧ (∀ m, p.coeff m ∈ k.1) ∧ p.eval t = 0) ∧
      ∀ x : ℂ_[l], ‖x‖ ≤ 1 → ∀ O : Finset ℂ_[l], (∀ w, w ∈ O ↔ ∃ σ, IsIsometryFixingField k σ ∧ σ x = w) → O.card ≤ N →
        ∃ O' ⊆ S, O'.card ≤ N ∧ ‖(∏ w ∈ O', (X - C w)).eval x‖ ≤ ε := by
  let Bk : Set ℂ_[l] := {c | c ∈ k.1 ∧ ‖c‖ ≤ 1}
  have hBk : IsCompact Bk := (hU l k).2.1
  let V : Finset ℂ_[l] → Prop := fun O => ∃ x : ℂ_[l], ‖x‖ ≤ 1 ∧ ∀ w, w ∈ O ↔ ∃ σ, IsIsometryFixingField k σ ∧ σ x = w
  let vec : (d : ℕ) → Finset ℂ_[l] → (Fin d → ℂ_[l]) := fun d O m => (∏ w ∈ O, (X - C w)).coeff m
  have htb : ∀ d : ℕ, ∃ t : Set (Fin d → ℂ_[l]), t.Finite ∧
      Set.pi Set.univ (fun _ => Bk) ⊆ ⋃ y ∈ t, Metric.ball y (ε / 2) := by
    intro d
    exact Metric.totallyBounded_iff.1 (isCompact_univ_pi (fun _ => hBk)).totallyBounded (ε / 2) (by positivity)
  choose t htf hcov using htb
  let pick : (d : ℕ) → (Fin d → ℂ_[l]) → Finset ℂ_[l] := fun d y =>
    if h : ∃ O, V O ∧ O.card = d ∧ vec d O ∈ Metric.ball y (ε / 2) then h.choose else ∅
  let S : Finset ℂ_[l] := (Finset.range (N + 1)).biUnion (fun d => (htf d).toFinset.biUnion (fun y => pick d y))
  refine ⟨S, ?_, ?_⟩
  · intro w hw
    simp only [S, Finset.mem_biUnion, Set.Finite.mem_toFinset] at hw
    obtain ⟨d, -, y, -, hwy⟩ := hw
    by_cases h : ∃ O, V O ∧ O.card = d ∧ vec d O ∈ Metric.ball y (ε / 2)
    · have hp : pick d y = h.choose := dif_pos h
      obtain ⟨⟨x, -, hO⟩, -, -⟩ := h.choose_spec
      rw [hp] at hwy
      exact ⟨_, prod_monic _, orb_coeff hAx hU k x _ hO, eval_mem _ w hwy⟩
    · have hp : pick d y = ∅ := dif_neg h
      rw [hp] at hwy
      simp at hwy
  · intro x hx O hO hN
    set d := O.card with hd
    have hmem : vec d O ∈ Set.pi Set.univ (fun _ => Bk) := by
      intro m _
      refine ⟨orb_coeff hAx hU k x O hO m, norm_coeff_prod_X_sub_C_le_one₂ O (fun w hw => ?_) m⟩
      obtain ⟨σ, hσ, rfl⟩ := (hO w).1 hw
      rw [hσ.1]; exact hx
    obtain ⟨y, hy, hyb⟩ := Set.mem_iUnion₂.1 (hcov d hmem)
    have hex : ∃ O₁, V O₁ ∧ O₁.card = d ∧ vec d O₁ ∈ Metric.ball y (ε / 2) := ⟨O, ⟨x, hx, hO⟩, rfl, hyb⟩
    have hp : pick d y = hex.choose := dif_pos hex
    obtain ⟨-, hc, hb⟩ := hex.choose_spec
    refine ⟨hex.choose, ?_, by omega, ?_⟩
    · intro w hw
      simp only [S, Finset.mem_biUnion, Set.Finite.mem_toFinset]
      exact ⟨d, Finset.mem_range.2 (by omega), y, hy, hp ▸ hw⟩
    · have hcl : ∀ m, ‖(∏ w ∈ hex.choose, (X - C w)).coeff m - (∏ w ∈ O, (X - C w)).coeff m‖ ≤ ε := by
        intro m
        by_cases hm : m < d
        · have h1 := Metric.mem_ball.1 hb
          have h2 := Metric.mem_ball.1 hyb
          have h3 : dist (vec d hex.choose) (vec d O) < ε := by
            calc _ ≤ dist (vec d hex.choose) y + dist y (vec d O) := dist_triangle _ _ _
              _ < ε / 2 + ε / 2 := by rw [dist_comm y]; exact add_lt_add h1 h2
              _ = ε := by ring
          have h4 := (dist_pi_lt_iff hε).1 h3 ⟨m, hm⟩
          simp only [vec] at h4
          rw [dist_eq_norm] at h4
          exact h4.le
        · push Not at hm
          rw [coeff_hi _ m (by rw [hc]; exact hm), coeff_hi _ m hm, hc, sub_self, norm_zero]
          exact hε.le
      have := eval_sub_le _ _ x hx ε hε.le hcl
      rwa [eval_mem O x ((hO x).2 ⟨1, fixingBase_one k, rfl⟩), sub_zero] at this

end PadicSections.G.MonicOrbitProduct
