import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.DirichletSeriesShiftBound
import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductShiftBound
open GeneralLinearForms.SatakeSystemBackground

theorem pw (a b : ℝ) (j : ℕ) (ha : 0 < a) : ((a : ℝ) ^ j) ^ b = (a ^ b) ^ j := by
  rw [← Real.rpow_natCast a j, ← Real.rpow_mul ha.le, ← Real.rpow_natCast (a ^ b) j, ← Real.rpow_mul ha.le, mul_comm]

theorem multiset_sum_map_le_card_mul (s : Multiset ℂ) (f : ℂ → ℝ) (b : ℝ) (h : ∀ z ∈ s, f z ≤ b) : (s.map f).sum ≤ s.card * b := by
  calc (s.map f).sum ≤ (s.map fun _ => b).sum := Multiset.sum_map_le_sum_map _ _ h
    _ = s.card * b := by simp [Multiset.map_const', Multiset.sum_replicate]

def LogResidueWeight {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (p : PlaceExponentPair F) : ℝ := if p.1 ∈ S then 0 else Real.log (q p.1)

theorem lwW {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (f : PlaceExponentPair F → ℂ) (p : PlaceExponentPair F) :
    lw S f p = f p * (LogResidueWeight S p : ℂ) := by
  unfold lw LogResidueWeight
  split_ifs <;> simp

theorem Wt_ne {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (p : PlaceExponentPair F) (h : LogResidueWeight S p ≠ 0) : p.1 ∉ S := by
  intro hp
  apply h
  simp [LogResidueWeight, hp]

theorem norm_powerSum_le_card_mul_pow₃ {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (a : Sys F) (l : ℝ) (hl : IsLev S a l)
    (hq : ∀ v : Pl F, 2 ≤ q v) (p : PlaceExponentPair F) (hp : p.1 ∉ S) : ‖ps 1 a p‖ ≤ ((a p.1).card : ℝ) * Qp p ^ l := by
  unfold ps Qp
  have hq0 : 0 < q p.1 := by linarith [hq p.1]
  calc ‖((a p.1).map (· ^ (1 * (p.2 : ℕ)))).sum‖ ≤ (((a p.1).map (· ^ (1 * (p.2 : ℕ)))).map norm).sum :=
        norm_multiset_sum_le _
    _ = ((a p.1).map fun z => ‖z‖ ^ (p.2 : ℕ)).sum := by
        rw [Multiset.map_map]
        apply congrArg
        apply Multiset.map_congr rfl
        intro z _
        simp [norm_pow]
    _ ≤ ((a p.1).card : ℝ) * (q p.1 ^ (p.2 : ℕ)) ^ l := by
        apply multiset_sum_map_le_card_mul
        intro z hz
        have h1 : ‖z‖ ≤ q p.1 ^ l := (hl p.1 hp).2 ⟨z, hz, rfl⟩
        rw [pw _ _ _ hq0]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 _

theorem place {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (a b : Sys F) (m : Multiset (ℝ × Sys F))
    (l l' t : ℝ) (hT : Terms S a b m) (hl : IsLev S a l) (hl' : IsLev S b l') (hq : ∀ v : Pl F, 2 ≤ q v)
    (v : Pl F) (hv : v ∉ S) (x : ℝ × Sys F) (hx : x ∈ m) (ht : IsLev S x.2 t) : x.1 + t ≤ l + l' := by
  have hq1 : 1 < q v := by linarith [hq v]
  have hq0 : 0 < q v := by linarith
  obtain ⟨z, hz, hzn⟩ := (ht v hv).1
  have hw : z * ((q v ^ x.1 : ℝ) : ℂ) ∈ ten (a v) (b v) := by
    rw [hT v hv]
    exact Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map_of_mem _ hz⟩
  unfold ten at hw
  obtain ⟨z1, hz1, hw1⟩ := Multiset.mem_bind.1 hw
  obtain ⟨z2, hz2, hw2⟩ := Multiset.mem_map.1 hw1
  have n1 : ‖z1‖ ≤ q v ^ l := (hl v hv).2 ⟨z1, hz1, rfl⟩
  have n2 : ‖z2‖ ≤ q v ^ l' := (hl' v hv).2 ⟨z2, hz2, rfl⟩
  have e : ‖z * ((q v ^ x.1 : ℝ) : ℂ)‖ = q v ^ (x.1 + t) := by
    rw [norm_mul, hzn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hq0 _),
      Real.rpow_add hq0]
    ring
  have e2 : ‖z * ((q v ^ x.1 : ℝ) : ℂ)‖ ≤ q v ^ (l + l') := by
    rw [← hw2, norm_mul, Real.rpow_add hq0]
    exact mul_le_mul n1 n2 (norm_nonneg _) (Real.rpow_nonneg hq0.le _)
  rw [e] at e2
  exact (Real.rpow_le_rpow_left_iff hq1).1 e2

end GeneralLinearForms.Proofs₂.EulerProductShiftBound
