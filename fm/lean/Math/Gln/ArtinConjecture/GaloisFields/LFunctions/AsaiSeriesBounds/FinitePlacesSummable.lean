import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.InductionStep
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AW ArtinGalois.AW.Places

theorem summable_primeNorm_rpow_neg_of_ncard_le (B : Places) (M : ℕ) (hM : ∀ m, {p : B.P | nm p = m}.Finite ∧ {p : B.P | nm p = m}.ncard ≤ M)
    (s : ℝ) (hs : 1 < s) : Summable (fun p : B.P => (nm p : ℝ) ^ (-s)) := by
  classical
  have hsum : Summable (fun m : ℕ => (m : ℝ) ^ (-s)) := Real.summable_nat_rpow.mpr (by linarith)
  apply summable_of_sum_le (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) (c := M * ∑' m : ℕ, (m : ℝ) ^ (-s))
  intro u
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : B.P => nm p) (t := u.image (fun p : B.P => nm p))
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  have hcard : ∀ m : ℕ, ((u.filter (fun p : B.P => nm p = m)).card : ℝ) ≤ M := by
    intro m
    have hsub : ((u.filter (fun p : B.P => nm p = m) : Finset B.P) : Set B.P) ⊆ {p | nm p = m} :=
      fun p hp => (Finset.mem_filter.mp hp).2
    have := Set.ncard_le_ncard hsub (hM m).1
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this.trans (hM m).2
  calc ∑ m ∈ u.image (fun p : B.P => nm p), ∑ p ∈ u with nm p = m, (nm p : ℝ) ^ (-s)
      = ∑ m ∈ u.image (fun p : B.P => nm p), ((u.filter (fun p : B.P => nm p = m)).card : ℝ) * (m : ℝ) ^ (-s) := by
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ u.image (fun p : B.P => nm p), (M : ℝ) * (m : ℝ) ^ (-s) :=
        Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_right (hcard m) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = M * ∑ m ∈ u.image (fun p : B.P => nm p), (m : ℝ) ^ (-s) := by rw [Finset.mul_sum]
    _ ≤ M * ∑' m : ℕ, (m : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Nat.cast_nonneg _)

theorem nm_rpow_neg_le_two_rpow_pow_deg (B : Places) (hq : ∀ v, 2 ≤ B.q v) (s : ℝ) (hs : 0 ≤ s) (p : B.P) :
    (nm p : ℝ) ^ (-s) ≤ ((2 : ℝ) ^ (-s)) ^ (deg p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  unfold nm; push_cast
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq (pl p)) _

theorem sum_fin (B : Places) (hq : ∀ v, 2 ≤ B.q v) (F : Finset B.V) (s : ℝ) (hs : 0 < s) :
    Summable (fun p : B.P => if pl p ∈ F then (nm p : ℝ) ^ (-s) else 0) := by
  classical
  set r : ℝ := (2 : ℝ) ^ (-s) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  have hnn : ∀ p : B.P, 0 ≤ (if pl p ∈ F then (nm p : ℝ) ^ (-s) else 0) := by
    intro p; split_ifs <;> positivity
  apply summable_of_sum_le hnn (c := ((F ×ˢ (Finset.univ : Finset Bool)).card : ℝ) * ∑' d : ℕ, r ^ d)
  intro u
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : B.P => (pl p, p.1.2.1)) (t := F ×ˢ (Finset.univ : Finset Bool))
    (fun p hp => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩)]
  apply Finset.sum_le_card_nsmul _ _ _ _ |>.trans (by rw [nsmul_eq_mul])
  intro key _
  calc ∑ p ∈ u.filter (fun p => pl p ∈ F) with (pl p, p.1.2.1) = key, (nm p : ℝ) ^ (-s)
      ≤ ∑ p ∈ u.filter (fun p => pl p ∈ F) with (pl p, p.1.2.1) = key, r ^ (deg p) :=
        Finset.sum_le_sum (fun p _ => nm_rpow_neg_le_two_rpow_pow_deg B hq s hs.le p)
    _ = ∑ d ∈ (u.filter (fun p => pl p ∈ F) |>.filter (fun p => (pl p, p.1.2.1) = key)).image (fun p => deg p), r ^ d := by
        rw [Finset.sum_image]
        intro p hp p' hp' hd
        have h1 := (Finset.mem_filter.mp hp).2
        have h2 := (Finset.mem_filter.mp hp').2
        rw [← h2] at h1
        simp only [Prod.mk.injEq] at h1
        apply Subtype.ext
        have hd' : p.1.2.2 = p'.1.2.2 := PNat.coe_injective hd
        exact Prod.ext h1.1 (Prod.ext h1.2 hd')
    _ ≤ ∑' d : ℕ, r ^ d := hgeo.sum_le_tsum _ (fun d _ => by positivity)

end ArtinGaloisProofs.a12_s3a
