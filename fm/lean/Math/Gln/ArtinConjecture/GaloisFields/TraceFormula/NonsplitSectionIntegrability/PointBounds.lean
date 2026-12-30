import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.Corner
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

section Bds
variable (S : Set (Q.SectionCoordinates n r j × (Fin r → Q.x.K)))
  (hH : ∀ a b, Bd S (fun q => TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 a b))
include hH

theorem Cc_bd (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (d d' : Fin r) :
    Bd S (fun q => SectionLowerRightCorner Q n r j q.1.1 q.1.2.1 q.1.2.2.1 (by omega) d d') := by
  refine Bd_congr (fun q _ => by
    rw [Cc_eq Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hjr, Matrix.smul_apply, smul_eq_mul]) ?_
  refine Bd_cont (fun A : Matrix (Fin r) (Fin r) Q.x.K => 2 * Q.δv * ((2 * Q.δv) ^ r)⁻¹ * A.adjugate d d')
    (continuous_const.mul ((continuous_id.matrix_adjugate).matrix_elem d d')) _ (fun a c => ?_)
  exact hH _ _

theorem bounded_U0_last_rows (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (d : Fin r) (k : Fin n) :
    Bd S (fun q => U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 ⟨n - r + d.val, by have := d.isLt; omega⟩ k) := by
  by_cases hk : k.val < n - r
  · exact Bd_congr (fun q _ => U_zero Q _ _ _ _ k (by simp only; omega) (by simp only; omega)
      (Or.inr (by simp only; omega))) Bd_zero
  · have ek : k = ⟨n - r + (k.val - (n - r)), by have := k.isLt; omega⟩ := Fin.ext (by simp only; omega)
    refine Bd_congr (fun q _ => by rw [ek]) ?_
    exact Cc_bd Q S hH h2 hrj hjr d ⟨k.val - (n - r), by have := k.isLt; omega⟩

theorem N_bd (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (i c : Fin n) :
    Bd S (fun q => NN Q n r j q.1.2.2.2 q.2 i c) := by
  by_cases hi : r ≤ i.val
  · exact Bd_congr (fun q _ => N_low Q _ _ hrj i c hi) (Bd_const _)
  by_cases hc : c.val < j
  · exact Bd_congr (fun q _ => NN_apply_of_col_lt Q _ _ hrj i c hc) (Bd_const _)
  have h0 : (2 * Q.δv) ≠ 0 := mul_ne_zero two_ne_zero (delta_ne_zero₂ Q)
  let κ : Fin n := ⟨n - r + i.val, by omega⟩
  have hi0 : (⟨κ.val - (n - r), by have := κ.isLt; omega⟩ : Fin n) = i := Fin.ext (by simp only [κ]; omega)
  refine bounded_of_bounded_ringHom_comp Q.σ.toRingHom Q.cont (Bd_cancel (2 * Q.δv) h0 ?_)
  have key : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K), 2 * Q.δv * Q.σ.toRingHom (NN Q n r j q.1.2.2.2 q.2 i c) =
      ∑ k, U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 κ k * TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 k c -
        Q.σ (U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 κ c) := by
    intro q
    have e := rowEq Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hjr κ c
    rw [Finset.sum_congr rfl (fun k _ => by rw [h_low Q _ _ _ _ _ hrj κ k (by simp only [κ]; omega)]),
      h_low Q _ _ _ _ _ hrj κ c (by simp only [κ]; omega), dif_pos (by simp only [κ]; omega), hi0,
      h_top Q _ _ _ _ _ hrj i c (by omega)] at e
    rw [e]; simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]; ring
  refine Bd_congr (fun q _ => key q) (Bd_sub (Bd_sum _ _ fun k _ => Bd_mul ?_ (hH k c)) (Bd_map Q.σ Q.cont ?_))
  · exact bounded_U0_last_rows Q S hH h2 hrj hjr ⟨i.val, by omega⟩ k
  · exact bounded_U0_last_rows Q S hH h2 hrj hjr ⟨i.val, by omega⟩ c

theorem H0_bd (h2 : 2 * r < n) (hrj : r < j) (hjr : j + r ≤ n) (i c : Fin n) :
    Bd S (fun q => H0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 i c) := by
  have e : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K), H0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 i c =
      ∑ k, (∑ l, NN Q n r j q.1.2.2.2 q.2 i l * TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 l k) *
        Q.σ ((1 : Matrix (Fin n) (Fin n) Q.x.K) k c - (NN Q n r j q.1.2.2.2 q.2 k c - (1 : Matrix (Fin n) (Fin n) Q.x.K) k c)) := by
    intro q; simp only [H0, Matrix.mul_apply]; rfl
  refine Bd_congr (fun q _ => e q) ?_
  refine Bd_sum _ _ fun k _ => Bd_mul (Bd_sum _ _ fun l _ => Bd_mul (N_bd Q S hH h2 hrj hjr i l) (hH l k)) ?_
  exact Bd_map Q.σ Q.cont (Bd_sub (Bd_const _) (Bd_sub (N_bd Q S hH h2 hrj hjr k c) (Bd_const _)))
end Bds
end ArtinGaloisProofs.CoreIntegrability
