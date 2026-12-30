import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.SmallCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem eventually_atBot_gap_coeff_eq_zero {r : ℕ} {O : Type} [NormedCommRing O] (D : PolarGapData r O) (p : PolarIndex r) (j : Fin (r + 1)) :
    ∀ᶠ i in atBot, D.a p j i = 0 := by
  by_cases hp : p ∈ D.Γ
  · exact Filter.Eventually.of_forall fun i => by simp [(D.ec p).1 hp]
  · have hM1 : p.2 ≤ p.2 + ∑ q ∈ D.Γ, q.2 := Nat.le_add_right _ _
    have hM2 : ∑ q ∈ D.Γ, q.2 ≤ p.2 + ∑ q ∈ D.Γ, q.2 := Nat.le_add_left _ _
    rw [Filter.eventually_atBot]
    refine ⟨-(((p.2 + ∑ q ∈ D.Γ, q.2 : ℕ) : ℤ) + 2), fun i hi => ?_⟩
    have hk : (((-i - 1).toNat : ℕ) : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
    have hq : (j, (-i - 1).toNat) ∉ D.Γ := by
      intro h
      have := Finset.single_le_sum (f := fun q : PolarIndex r => q.2) (fun _ _ => Nat.zero_le _) h
      simp only at this
      omega
    have hne : (j, (-i - 1).toNat) ≠ p := by
      intro h
      have : p.2 = (-i - 1).toNat := by rw [← h]
      omega
    have e := (D.ec p).2.2.1 (j, (-i - 1).toNat) hq hp
    simp only [po, hne, if_false] at e
    have hi' : -(((-i - 1).toNat : ℤ) + 1) = i := by omega
    rw [hi'] at e
    exact e

theorem exists_finset_norm_polar_le {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (x : K)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ F : Finset (PolarIndex r), ∀ p ∉ F, ‖po (L.co x) p‖ ≤ ρ := by
  choose a ha using fun j => exists_norm_coeff_le_of_index_le L x j hρ
  refine ⟨Finset.univ ×ˢ Finset.range (∑ j, (-a j).toNat), fun p hp => ?_⟩
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, not_lt] at hp
  have h1 : (-a p.1).toNat ≤ ∑ j, (-a j).toNat :=
    Finset.single_le_sum (f := fun j => (-a j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.1)
  have h2 : -a p.1 ≤ ((-a p.1).toNat : ℤ) := Int.self_le_toNat _
  exact ha p.1 (-((p.2 : ℤ) + 1)) (by omega)

theorem ultrametric_norm_sub_le₅ {S : Type} [NormedCommRing S] [IsUltrametricDist S] {a b : S} {t : ℝ} (ha : ‖a‖ ≤ t)
    (hb : ‖b‖ ≤ t) : ‖a - b‖ ≤ t := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le₅ ha (by rwa [norm_neg])

theorem norm_sub_sum_le_of_hasSum {S : Type} [NormedCommRing S] [IsUltrametricDist S] {ι : Type} (F : Finset ι) {f : ι → S}
    {c : S} {t : ℝ} (ht : 0 ≤ t) (hc : HasSum f c) (ho : ∀ i ∉ F, ‖f i‖ ≤ t) : ‖c - ∑ i ∈ F, f i‖ ≤ t := by
  have e : ∑ i ∈ F, (if i ∈ F then f i else 0) = ∑ i ∈ F, f i := Finset.sum_congr rfl (fun i hi => if_pos hi)
  have h2 : HasSum (fun i => if i ∈ F then f i else 0) (∑ i ∈ F, (if i ∈ F then f i else 0)) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => if_neg hi)
  rw [e] at h2
  refine norm_le_of_hasSum_ultrametric₃ ht (hc.sub h2) (fun i => ?_)
  by_cases hi : i ∈ F
  · simp [hi, ht]
  · simp only [hi, if_false, sub_zero]; exact ho i hi
end PadicSections.G.LocalCurveModels
