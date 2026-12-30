import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.SesquilinearDeterminants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.IndependentFamilies

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det4
open Matrix AbsoluteGrothendieck.WeightTowerSplitting.Det1
noncomputable section
variable {Λ : Type} [CommRing Λ] {t R : ℕ}

def minorContraction (lam : (Fin t → Fin R) → Λ) (I : Fin t → Fin R) (j : Fin t) : Fin R → Λ :=
  fun l => lam (Function.update I j l)
def semilinearMulVec₂ (s : Λ →+* Λ) (V : Matrix (Fin R) (Fin R) Λ) (x : Fin R → Λ) : Fin R → Λ := V *ᵥ fun l => s (x l)

theorem semilinearMulVec_smul (s : Λ →+* Λ) (V : Matrix (Fin R) (Fin R) Λ) (c : Λ) (x : Fin R → Λ) :
    semilinearMulVec₂ s V (c • x) = s c • semilinearMulVec₂ s V x := by
  rw [semilinearMulVec₂, semilinearMulVec₂, ← mulVec_smul]; congr 1; funext l; simp

theorem semilinearMulVec_sum (s : Λ →+* Λ) (V : Matrix (Fin R) (Fin R) Λ) (β : Fin t → Λ) (v : Fin t → Fin R → Λ) :
    semilinearMulVec₂ s V (∑ j, β j • v j) = ∑ j, s (β j) • semilinearMulVec₂ s V (v j) := by
  funext l
  simp only [semilinearMulVec₂, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem prod_mul_minor_eq_det_mul_minor (D : Fin t → Λ) (M : Matrix (Fin t) (Fin t) Λ) (w v : Fin t → Fin R → Λ)
    (h : ∀ i, D i • w i = ∑ j, M i j • v j) (J : Fin t → Fin R) : (∏ i, D i) * columnMinor w J = M.det * columnMinor v J := by
  rw [columnMinor, columnMinor, ← det_mul, ← det_diagonal, ← det_mul]
  congr 1
  ext i l
  have := congrFun (h i) (J l)
  rw [diagonal_mul, Matrix.mul_apply]
  simpa using this

variable (n : Fin t → Fin R → Λ) (a : Λ) (lam : (Fin t → Fin R) → Λ)

theorem smul_dualRow_eq_sum_adjugate_smul (hN : ∀ I, columnMinor n I = a * lam I) (I : Fin t → Fin R) (j : Fin t) :
    a • minorContraction lam I j = ∑ i, (Matrix.of fun i j => n i (I j)).adjugate j i • n i := by
  funext l
  have := adjugate_mul_apply_eq_columnMinor n I j l
  rw [hN, Matrix.mul_apply] at this
  simpa [minorContraction] using this.symm

variable [IsDomain Λ]

theorem smul_row_eq_sum_smul_dualRow (ha : a ≠ 0) (hN : ∀ I, columnMinor n I = a * lam I) (I : Fin t → Fin R) (i : Fin t) :
    lam I • n i = ∑ j, n i (I j) • minorContraction lam I j := by
  funext k
  have h2 := congrFun (congrFun (Matrix.mul_assoc (of fun i j => n i (I j))
    (of fun i j => n i (I j)).adjugate (of n)) i) k
  rw [mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.mul_apply] at h2
  simp only [adjugate_mul_apply_eq_columnMinor, hN, of_apply, smul_eq_mul] at h2
  have h3 := hN I
  rw [columnMinor] at h3
  rw [h3] at h2
  refine mul_left_cancel₀ ha ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, minorContraction, Finset.mul_sum]
  rw [← mul_assoc, h2]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem dualRow_apply (ha : a ≠ 0) (hN : ∀ I, columnMinor n I = a * lam I) (I : Fin t → Fin R) (j j' : Fin t) :
    minorContraction lam I j (I j') = if j = j' then lam I else 0 := by
  have h1 := congrFun (smul_dualRow_eq_sum_adjugate_smul n a lam hN I j) (I j')
  have h2 := congrFun (congrFun (adjugate_mul (of fun i j => n i (I j))) j) j'
  have h3 := hN I
  rw [columnMinor] at h3
  rw [Matrix.mul_apply, h3] at h2
  refine mul_left_cancel₀ ha ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h1
  simp only [of_apply] at h2
  rw [h1, h2]
  by_cases e : j = j' <;> simp [e, one_apply]

theorem smul_eq_sum_smul_dualRow_of_span (ha : a ≠ 0) (hN : ∀ I, columnMinor n I = a * lam I) (I : Fin t → Fin R) {w : Fin R → Λ} {D : Λ}
    {β : Fin t → Λ} (hD : D ≠ 0) (h : D • w = ∑ i, β i • n i) : lam I • w = ∑ j, w (I j) • minorContraction lam I j := by
  funext l
  refine mul_left_cancel₀ hD ?_
  have h1 := fun l => congrFun h l
  have h2 := fun i => congrFun (smul_row_eq_sum_smul_dualRow n a lam ha hN I i) l
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h1 h2 ⊢
  rw [mul_left_comm, h1, Finset.mul_sum, Finset.mul_sum]
  simp only [← mul_assoc, h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (lam I), mul_assoc, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pow_mul_columnMinor_semilinearMulVec (ha : a ≠ 0) (hN : ∀ I, columnMinor n I = a * lam I) (s : Λ →+* Λ) (V : Matrix (Fin R) (Fin R) Λ)
    (I J : Fin t → Fin R) : s (lam I) ^ t * columnMinor (fun i => semilinearMulVec₂ s V (n i)) J =
      s a * s (lam I) * columnMinor (fun j => semilinearMulVec₂ s V (minorContraction lam I j)) J := by
  have := prod_mul_minor_eq_det_mul_minor (fun _ => s (lam I)) (s.mapMatrix (of fun i j => n i (I j))) (fun i => semilinearMulVec₂ s V (n i))
    (fun j => semilinearMulVec₂ s V (minorContraction lam I j)) (fun i => by
      rw [← semilinearMulVec_smul, smul_row_eq_sum_smul_dualRow n a lam ha hN I i, semilinearMulVec_sum]; rfl) J
  rw [← RingHom.map_det, ← columnMinor, hN, map_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem exists_columnMinor_semilinearMulVec_eq [UniqueFactorizationMonoid Λ] (ha : a ≠ 0) (hN : ∀ I, columnMinor n I = a * lam I)
    (hl : ∀ π : Λ, Prime π → ∃ I, ¬ π ∣ lam I) (s : Λ ≃+* Λ) (V : Matrix (Fin R) (Fin R) Λ) (D : Fin t → Λ)
    (M : Matrix (Fin t) (Fin t) Λ) (hD : ∏ i, D i ≠ 0)
    (h : ∀ i, D i • semilinearMulVec₂ (s : Λ →+* Λ) V (n i) = ∑ j, M i j • n j) :
    ∃ c, M.det * a = (∏ i, D i) * s a * c ∧
      ∀ J, columnMinor (fun i => semilinearMulVec₂ (s : Λ →+* Λ) V (n i)) J = s a * c * lam J := by
  have hs : s a ≠ 0 := fun e => ha (s.injective (e.trans (map_zero s).symm))
  have h1 : ∀ J, s a ∣ columnMinor (fun i => semilinearMulVec₂ (s : Λ →+* Λ) V (n i)) J := fun J =>
    dvd_of_forall_dvd_mul_of_primitive _ (exists_not_dvd_pow_of_primitive _ t (exists_not_dvd_map_of_primitive s lam hl)) _ hs _ fun I => by
      have := pow_mul_columnMinor_semilinearMulVec n a lam ha hN (s : Λ →+* Λ) V I J
      simp only [RingHom.coe_coe] at this
      rw [mul_comm, this, mul_assoc]
      exact dvd_mul_right _ _
  have h2 := prod_mul_minor_eq_det_mul_minor D M _ n h
  obtain ⟨c, hc⟩ := dvd_of_forall_dvd_mul_of_primitive lam hl _ (mul_ne_zero hD hs) (M.det * a) fun J => by
    rw [mul_assoc, ← hN, ← h2]
    exact mul_dvd_mul_left _ (h1 J)
  refine ⟨c, hc, fun J => mul_left_cancel₀ hD ?_⟩
  rw [h2, hN, ← mul_assoc, hc]
  ring

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det4
