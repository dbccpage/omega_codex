import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrabilityPositive.PointBounds
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrabilityPositiveCase
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.CoreIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

section Bds3
variable (S : Set (Q.SectionCoordinates n r j × (Fin r → Q.x.K)))
  (hH : ∀ a b, Bd S (fun q => TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 a b))
include hH

theorem rowBd1 (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) (i : Fin n) (hi : r ≤ i.val) :
    ∀ m : ℕ, ∀ c : Fin n, c.val = m → r ≤ c.val → Bd S (fun q => U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i c) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c hcm hc
  rcases lt_trichotomy c.val i.val with hlt | heq | hgt
  · exact Bd_congr (fun q _ => U_zero Q _ _ _ i c hi hlt (Or.inl hc)) Bd_zero
  · have e : c = i := Fin.ext heq
    subst e
    exact Bd_congr (fun q _ => U_diag Q _ _ _ c) (Bd_const _)
  · by_cases hk : j ≤ i.val ∧ j ≤ c.val
    · have ei : i = ⟨j + (i.val - j), by have := i.isLt; omega⟩ := Fin.ext (by simp only; omega)
      refine Bd_congr (fun q _ => by rw [ei]) ?_
      exact bounded_U0_lower_row_of_lt_add Q S hH h2 hrj hL hjn ⟨i.val - j, by have := i.isLt; omega⟩ c
    · have key : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K), 2 * U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i c =
          -∑ k ∈ Finset.univ.erase c, U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i k *
            H0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 k c := by
        intro q
        have e := row_equation_conj Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hL i c
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), H0_apply_self Q _ _ _ _ _ h2 hrj hL c hc, mul_one,
          sigma_U0_eq_neg_of_lt_add Q _ _ _ hrj hL i c hi hgt hk] at e
        have e2 : (if h : j ≤ i.val then 2 * Q.δv * Q.σ (U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1
            ⟨i.val - (n - r), by have := i.isLt; omega⟩ c) else 0) = 0 := by
          split_ifs with h
          · rw [U_top Q _ _ _ _ c (by simp only; omega), if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), map_zero,
              mul_zero]
          · rfl
        rw [e2, add_zero] at e
        linear_combination e
      refine Bd_cancel 2 two_ne_zero (Bd_congr (fun q _ => key q) (Bd_neg (Bd_sum _ _ fun k hk' => ?_)))
      have hkc : k ≠ c := Finset.ne_of_mem_erase hk'
      by_cases hk1 : k.val < r
      · exact Bd_congr (fun q _ => by rw [H0_apply_of_row_lt Q _ _ _ _ _ h2 hrj hL k c hk1, if_neg hkc, mul_zero]) Bd_zero
      · by_cases hk2 : c.val < k.val
        · exact Bd_congr (fun q _ => by rw [H0_eq_zero_of_below_diag Q _ _ _ _ _ h2 hrj hL _ k rfl c hc hk2, mul_zero]) Bd_zero
        · exact Bd_mul (ih k.val (by have := Fin.val_ne_of_ne hkc; omega) k rfl (by omega))
            (bounded_H0_apply Q S hH h2 hrj hL hjn k c)

theorem bounded_U0_lower_left (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) (i c : Fin n) (hi : r ≤ i.val)
    (hij : i.val < j) (hc : c.val < r) : Bd S (fun q => U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i c) := by
  have key : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K), 2 * U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i c =
      -∑ k ∈ Finset.univ.erase c, U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i k *
        H0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 k c := by
    intro q
    have e := row_equation_conj Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hL i c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), H0_apply_of_row_lt Q _ _ _ _ _ h2 hrj hL c c hc, if_pos rfl, mul_one,
      conj_U0_lowerLeft_eq_neg Q _ _ _ i c hi hij hc, dif_neg (by omega), add_zero] at e
    linear_combination e
  refine Bd_cancel 2 two_ne_zero (Bd_congr (fun q _ => key q) (Bd_neg (Bd_sum _ _ fun k hk' => ?_)))
  have hkc : k ≠ c := Finset.ne_of_mem_erase hk'
  by_cases hk1 : k.val < r
  · exact Bd_congr (fun q _ => by rw [H0_apply_of_row_lt Q _ _ _ _ _ h2 hrj hL k c hk1, if_neg hkc, mul_zero]) Bd_zero
  · exact Bd_mul (rowBd1 Q S hH h2 hrj hL hjn i hi k.val k rfl (by omega)) (bounded_H0_apply Q S hH h2 hrj hL hjn k c)

theorem bounded_section_coords (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) :
    (∀ p, Bd S (fun q => q.1.1 p)) ∧ (∀ d, Bd S (fun q => q.1.2.1 d)) ∧ (∀ e, Bd S (fun q => q.1.2.2.1 e)) ∧
      (∀ p, Bd S (fun q => q.1.2.2.2 p)) ∧ (∀ i, Bd S (fun q => q.2 i)) := by
  have hdv := delta_ne_zero₂ Q
  refine ⟨fun p => ?_, fun d => ?_, fun e => ?_, fun p => ?_, fun i => ?_⟩
  · refine bounded_of_bounded_ringHom_comp Q.e.f Q.e.cont (Bd_cancel Q.δv hdv ?_)
    refine Bd_congr (fun q _ => (U_X1 Q q.1.1 q.1.2.1 q.1.2.2.1 hrj hjn p).symm) ?_
    exact bounded_U0_lower_left Q S hH h2 hrj hL hjn _ _ (by simp only; omega) (by simp only; have := p.1.isLt; omega) (by simp only; exact p.2.isLt)
  · refine bounded_of_bounded_ringHom_comp Q.e.f Q.e.cont (Bd_cancel Q.δv hdv ?_)
    refine Bd_congr (fun q _ => (U0_apply_TYd_of_lt_add Q q.1.1 q.1.2.1 q.1.2.2.1 hrj hL d).symm) ?_
    exact rowBd1 Q S hH h2 hrj hL hjn _ (by simp only; omega) _ _ rfl (by simp only; omega)
  · refine Bd_congr (fun q _ => (U0_apply_TYk_of_lt_add Q q.1.1 q.1.2.1 q.1.2.2.1 hrj hL e).symm) ?_
    exact rowBd1 Q S hH h2 hrj hL hjn _ (by simp only; omega) _ _ rfl (by simp only; omega)
  · exact Bd_congr (fun q _ => (NN_apply_upper_right Q q.1.2.2.2 q.2 hrj p).symm) (bounded_NN_apply Q S hH h2 hrj hL hjn _ _)
  · exact Bd_congr (fun q _ => (N_z Q q.1.2.2.2 q.2 hrj hjn i).symm) (bounded_NN_apply Q S hH h2 hrj hL hjn _ _)
end Bds3

section fin
variable (m r' j : ℕ) (g : Q.x.G (r' + 1))

theorem prop_l1 (h2 : 2 * (r' + 1) < m + 1) (hrj : r' + 1 < j) (hL : m + 1 < j + (r' + 1)) (hjn : j < m + 1) (M : ℝ) :
    ∃ C : Set (Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)), IsCompact C ∧ ∀ q, (∀ a b,
      ‖Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
        (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val) a b‖ ≤ M) → q ∈ C := by
  have hH := bounded_HH_apply Q m r' j g h2 M
  obtain ⟨hX, hd, hk, hzz, hz⟩ := bounded_section_coords Q _ hH h2 hrj hL hjn
  obtain ⟨B1, hB1⟩ := Bd_unif (fun p (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.1.1 p) hX
  obtain ⟨B2, hB2⟩ := Bd_unif (fun d (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.1.2.1 d) hd
  obtain ⟨B3, hB3⟩ := Bd_unif (fun e (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.1.2.2.1 e) hk
  obtain ⟨B4, hB4⟩ := Bd_unif (fun p (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.1.2.2.2 p) hzz
  obtain ⟨B5, hB5⟩ := Bd_unif (fun i (q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) => q.2 i) hz
  let B := max (max (max B1 B2) (max B3 B4)) B5
  have e1 : B1 ≤ B := (le_max_left B1 B2).trans ((le_max_left _ _).trans (le_max_left _ _))
  have e2 : B2 ≤ B := (le_max_right B1 B2).trans ((le_max_left _ _).trans (le_max_left _ _))
  have e3 : B3 ≤ B := (le_max_left B3 B4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have e4 : B4 ≤ B := (le_max_right B3 B4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have e5 : B5 ≤ B := le_max_right _ _
  refine ⟨((Set.univ.pi fun _ => Metric.closedBall (0 : Q.y.K) B) ×ˢ ((Set.univ.pi fun _ => Metric.closedBall (0 : Q.y.K) B) ×ˢ
    ((Set.univ.pi fun _ => Metric.closedBall (0 : Q.x.K) B) ×ˢ (Set.univ.pi fun _ => Metric.closedBall (0 : Q.x.K) B)))) ×ˢ
    (Set.univ.pi fun _ => Metric.closedBall (0 : Q.x.K) B), ?_, ?_⟩
  · exact ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)))).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  · intro q hq
    simp only [Set.mem_prod, Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
    exact ⟨⟨fun p => (hB1 q hq p).trans e1, fun d => (hB2 q hq d).trans e2, fun e => (hB3 q hq e).trans e3,
      fun p => (hB4 q hq p).trans e4⟩, fun i => (hB5 q hq i).trans e5⟩

theorem core_l1 (h2 : 2 * (r' + 1) < m + 1) (hrj : r' + 1 < j) (hL : m + 1 < j + (r' + 1)) (hjn : j < m + 1)
    {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    Integrable (fun q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K) =>
      Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
        (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val)) *
        conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1)))
      ((Q.muJ (m + 1) (r' + 1) j).prod (Measure.pi fun _ => Q.Dx.dx)) := by
  haveI := isFiniteMeasureOnCompacts_muJ_prod_pi Q (m + 1) (r' + 1) j
  haveI := opM Q (m + 1) (r' + 1) j
  exact integ_of Q ((Q.muJ (m + 1) (r' + 1) j).prod (Measure.pi fun _ => Q.Dx.dx)) hΦ
    (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
    (fun q => Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val)
    (((cont_uP Q).mul (cont_nCol Q)).mul continuous_const) (isUnit_det_uP_mul_nCol_mul_ul Q m r' j g h2 hrj)
    (fun q => conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1))) (hc_l Q m r' j) (prop_l1 Q m r' j g h2 hrj hL hjn)
end fin
end ArtinGaloisProofs.CoreIntegrabilityPositiveCase
