import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.SesquilinearDeterminants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.IndependentFamilies

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det1
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : ChainFormData p)

local instance instIsDomainPadicIntMvPowerSeries (h : ℕ) : IsDomain (padicIntMvPowerSeries p h) := NoZeroDivisors.to_isDomain _

theorem exists_b_eq_dotProduct (hA : A.Ok) (c : A.P) : ∃ v : A.P, ∀ u, A.b u v = c ⬝ᵥ u := by
  refine ⟨fun j => inv p A.h ((c ᵥ* A.B⁻¹) j), fun u => ?_⟩
  simp only [ChainFormData.b, ap_inv_inv]
  rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ hA.2.1, vecMul_one]

theorem exists_not_dvd_inv_d (hA : A.Ok) (hρ : ∀ π : padicIntMvPowerSeries p A.h, Prime π → ∃ i, ¬ π ∣ A.ρ i) (π : padicIntMvPowerSeries p A.h)
    (hπ : Prime π) : ∃ v : A.P, ¬ π ∣ inv p A.h (A.d v) := by
  obtain ⟨i, hi⟩ := hρ π hπ
  obtain ⟨v, hv⟩ := exists_b_eq_dotProduct A hA (Pi.single i 1)
  refine ⟨v, ?_⟩
  rw [← hA.2.2.1, hv]
  simpa using hi

theorem exists_not_dvd_d (hA : A.Ok) (hρ : ∀ π : padicIntMvPowerSeries p A.h, Prime π → ∃ i, ¬ π ∣ A.ρ i) (π : padicIntMvPowerSeries p A.h)
    (hπ : Prime π) : ∃ v : A.P, ¬ π ∣ A.d v := by
  simpa only [inversionRingEquiv_apply, ap_inv_inv] using exists_not_dvd_map_of_primitive (inversionRingEquiv p A.h) _ (exists_not_dvd_inv_d A hA hρ) π hπ

theorem mul_inv_dvd_det_b_of_cycles (hF : UniqueFactorizationMonoid (padicIntMvPowerSeries p A.h)) (hA : A.Ok)
    (hρ : ∀ π : padicIntMvPowerSeries p A.h, Prime π → ∃ i, ¬ π ∣ A.ρ i) {r e k : ℕ} (m : Fin r → A.P) (a : padicIntMvPowerSeries p A.h)
    (lam : (Fin (r + 1) → Fin A.R) → padicIntMvPowerSeries p A.h) (ha : a ≠ 0)
    (hN : ∀ I, columnMinor (Fin.cons A.ρ m : Fin (r + 1) → A.P) I = a * lam I)
    (hl : ∀ π : padicIntMvPowerSeries p A.h, Prime π → ∃ I, ¬ π ∣ lam I) (hk : k = r + e) (u w : Fin k → A.P)
    (hu : ∀ (i : Fin r) (j : Fin k), j.val = i.val → u j = m i)
    (hw : ∀ (i : Fin r) (j : Fin k), j.val = i.val → w j = m i) (du : ∀ i, A.d (u i) = 0) (dw : ∀ i, A.d (w i) = 0) :
    a * inv p A.h a ∣ (Matrix.of fun i j => A.b (u i) (w j)).det := by
  have hρ0 : A.d A.ρ = 0 := hA.2.2.2.2.2.2 _ hA.2.2.2.2.2.1
  have pre : ∀ (u : Fin k → A.P) (s : A.P), (∀ (i : Fin r) (j : Fin k), j.val = i.val → u j = m i) →
      ∀ (i : Fin (r + 1)) (j : Fin (k + 1 + 1)), j.val = i.val →
        (Fin.cons A.ρ (Fin.snoc u s : Fin (k + 1) → A.P) : Fin (k + 1 + 1) → A.P) j =
          (Fin.cons A.ρ m : Fin (r + 1) → A.P) i := by
    intro u s hu i
    refine Fin.cases (fun j hj => ?_) (fun i j hj => ?_) i
    · rw [show j = 0 from Fin.ext hj]; rfl
    · have hi : i.val < k := by have := i.2; omega
      rw [show j = (Fin.castSucc ⟨i.val, hi⟩).succ from Fin.ext hj]
      simp only [Fin.cons_succ, Fin.snoc_castSucc]
      exact hu i _ rfl
  have h0 : a * inv p A.h a ≠ 0 := mul_ne_zero ha fun h => ha (ap_inv_eq_zero.1 h)
  refine dvd_of_forall_dvd_mul_of_primitive _ (exists_not_dvd_inv_d A hA hρ) _ h0 _ fun x => dvd_of_forall_dvd_mul_of_primitive _ (exists_not_dvd_d A hA hρ) _ h0 _ fun s => ?_
  have h1 := mul_map_dvd_det_sesquilinear (e := e + 1) (inversionRingEquiv p A.h) A.B _ a lam ha hN hl (by omega) _ _ (pre u s hu) (pre w x hw)
  change a * inv p A.h a ∣ (Matrix.of fun i j => A.b ((Fin.cons A.ρ (Fin.snoc u s : Fin (k + 1) → A.P) :
    Fin (k + 1 + 1) → A.P) i) ((Fin.cons A.ρ (Fin.snoc w x : Fin (k + 1) → A.P) : Fin (k + 1 + 1) → A.P) j)).det at h1
  rw [det_bordered₂] at h1
  · simp only [of_apply, Fin.cons_succ, Fin.snoc_castSucc, Fin.cons_zero, ← Fin.succ_last, Fin.snoc_last,
      hA.2.2.1, hA.2.2.2.1] at h1
    convert h1 using 1
    ring
  · intro i
    simp only [of_apply, Fin.cons_zero, hA.2.2.2.1, neg_eq_zero]
    refine Fin.cases hρ0 (fun i => ?_) i
    rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc, du]
  · intro j
    simp only [of_apply, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, hA.2.2.1, dw, ap_inv_zero]

theorem b_sum_right {n : ℕ} (z : A.P) (β : Fin n → padicIntMvPowerSeries p A.h) (v : Fin n → A.P) (hv : ∀ i, A.b z (v i) = 0) :
    A.b z (∑ i, β i • v i) = 0 :=
  Finset.sum_induction _ (fun w => A.b z w = 0) (fun x y hx hy => by rw [ap_b_add_right, hx, hy, add_zero])
    (ap_b_zero_right A z) fun i _ => by rw [ap_b_smul_right, hv, mul_zero]

theorem b_eq_zero_of_cycle_of_orthogonal (hA : A.Ok) {r : ℕ} (hr : Module.finrank (padicIntMvPowerSeries p A.h) A.J = r + 1) (m : Fin r → A.P)
    (hm : ∀ i, m i ∈ A.J) (hi : LinearIndependent (padicIntMvPowerSeries p A.h) (Fin.cons A.ρ m : Fin (r + 1) → A.P)) (z : A.P)
    (dz : A.d z = 0) (hz : ∀ j, A.b z (m j) = 0) (w : A.P) (hw : w ∈ A.J) : A.b z w = 0 := by
  obtain ⟨c, β, hc, e⟩ := exists_smul_eq_sum_of_finrank_eq A.J _ (fun i => Fin.cases hA.2.2.2.2.2.1 hm i) hi hr w hw
  have := b_sum_right A z β (Fin.cons A.ρ m : Fin (r + 1) → A.P) fun i => by
    refine Fin.cases ?_ (fun i => hz i) i
    rw [Fin.cons_zero, hA.2.2.2.1, dz, neg_zero]
  rw [← e, ap_b_smul_right] at this
  exact (mul_eq_zero.1 this).resolve_left fun h => hc (ap_inv_eq_zero.1 h)

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det1
