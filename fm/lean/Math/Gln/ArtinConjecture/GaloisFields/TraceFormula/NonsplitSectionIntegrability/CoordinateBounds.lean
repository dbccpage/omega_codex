import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.ColumnBounds
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

section Bds3
variable (S : Set (Q.SectionCoordinates n r j × (Fin r → Q.x.K)))
  (hH : ∀ a b, Bd S (fun q => TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 a b))
include hH

theorem rowBd (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (i : Fin n) (hi : r ≤ i.val) :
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
  · by_cases hk : j ≤ i.val ∧ n - r ≤ c.val
    · have ec : c = ⟨n - r + (c.val - (n - r)), by have := c.isLt; omega⟩ := Fin.ext (by simp only; omega)
      rw [ec]
      exact bounded_U0_last_columns Q S hH h2 hrj hjr i hk.1 (fun k hk1 hk2 => ih k.val (by omega) k rfl hk1)
        ⟨c.val - (n - r), by have := c.isLt; omega⟩
    · have key : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K), 2 * U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i c =
          -∑ k ∈ Finset.univ.erase c, U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i k *
            H0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 k c := by
        intro q
        have e := rowEq0 Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hjr i c
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), H0_diag Q _ _ _ _ _ h2 hrj hjr c hc, mul_one,
          U_anti Q _ _ _ hrj hjr i c hi hgt hk] at e
        have e2 : (if h : n - r ≤ i.val then 2 * Q.δv * Q.σ (U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1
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
      · exact Bd_congr (fun q _ => by rw [H0_top Q _ _ _ _ _ h2 hrj hjr k c hk1, if_neg hkc, mul_zero]) Bd_zero
      · by_cases hk2 : c.val < k.val
        · exact Bd_congr (fun q _ => by rw [H0_tri Q _ _ _ _ _ h2 hrj hjr _ k rfl c hc hk2, mul_zero]) Bd_zero
        · exact Bd_mul (ih k.val (by have := Fin.val_ne_of_ne hkc; omega) k rfl (by omega))
            (H0_bd Q S hH h2 hrj hjr k c)

theorem X_bd (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (i c : Fin n) (hi : r ≤ i.val) (hij : i.val < j)
    (hc : c.val < r) : Bd S (fun q => U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i c) := by
  have key : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K), 2 * U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i c =
      -∑ k ∈ Finset.univ.erase c, U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 i k *
        H0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 k c := by
    intro q
    have e := rowEq0 Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hjr i c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), H0_top Q _ _ _ _ _ h2 hrj hjr c c hc, if_pos rfl, mul_one,
      conj_U0_lowerLeft_eq_neg Q _ _ _ i c hi hij hc, dif_neg (by omega), add_zero] at e
    linear_combination e
  refine Bd_cancel 2 two_ne_zero (Bd_congr (fun q _ => key q) (Bd_neg (Bd_sum _ _ fun k hk' => ?_)))
  have hkc : k ≠ c := Finset.ne_of_mem_erase hk'
  by_cases hk1 : k.val < r
  · exact Bd_congr (fun q _ => by rw [H0_top Q _ _ _ _ _ h2 hrj hjr k c hk1, if_neg hkc, mul_zero]) Bd_zero
  · exact Bd_mul (rowBd Q S hH h2 hrj hjr i hi k.val k rfl (by omega)) (H0_bd Q S hH h2 hrj hjr k c)

theorem coords_bd (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) :
    (∀ p, Bd S (fun q => q.1.1 p)) ∧ (∀ d, Bd S (fun q => q.1.2.1 d)) ∧ (∀ e, Bd S (fun q => q.1.2.2.1 e)) ∧
      (∀ p, Bd S (fun q => q.1.2.2.2 p)) ∧ (∀ i, Bd S (fun q => q.2 i)) := by
  have hdv := delta_ne_zero₂ Q
  refine ⟨fun p => ?_, fun d => ?_, fun e => ?_, fun p => ?_, fun i => ?_⟩
  · refine bounded_of_bounded_ringHom_comp Q.e.f Q.e.cont (Bd_cancel Q.δv hdv ?_)
    refine Bd_congr (fun q _ => (U_X Q q.1.1 q.1.2.1 q.1.2.2.1 hrj hjr p).symm) ?_
    exact X_bd Q S hH h2 hrj hjr _ _ (by simp only; omega) (by simp only; have := p.1.isLt; omega) (by simp only; exact p.2.isLt)
  · refine bounded_of_bounded_ringHom_comp Q.e.f Q.e.cont (Bd_cancel Q.δv hdv ?_)
    refine Bd_congr (fun q _ => (U0_apply_TYd_of_add_le Q q.1.1 q.1.2.1 q.1.2.2.1 hrj hjr d).symm) ?_
    exact rowBd Q S hH h2 hrj hjr _ (by simp only; omega) _ _ rfl (by simp only; omega)
  · refine Bd_congr (fun q _ => (U0_apply_TYk_of_add_le Q q.1.1 q.1.2.1 q.1.2.2.1 hrj hjr e).symm) ?_
    exact rowBd Q S hH h2 hrj hjr _ (by simp only; omega) _ _ rfl (by simp only; omega)
  · exact Bd_congr (fun q _ => (NN_apply_upper_right Q q.1.2.2.2 q.2 hrj p).symm) (N_bd Q S hH h2 hrj hjr _ _)
  · have hjn : j < n := by have := i.isLt; omega
    exact Bd_congr (fun q _ => (N_z Q q.1.2.2.2 q.2 hrj hjn i).symm) (N_bd Q S hH h2 hrj hjr _ _)
end Bds3
end ArtinGaloisProofs.CoreIntegrability
