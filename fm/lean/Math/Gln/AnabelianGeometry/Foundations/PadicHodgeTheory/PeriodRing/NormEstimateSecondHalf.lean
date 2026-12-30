import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.ExpansionNormBound
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem B4q_of (h1 : B1) (h2 : B2) : B4q := by
  intro l _ B _ O sh k ϖ q R _ D te θ t X hB ht hX i y w hy hyw
  have H1 := h1 l B O sh k ϖ q R D te θ hB
  have H2 := h2 l B O sh k ϖ q R D te θ t X hB ht hX
  have := D.uf.2.2.2
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  have hϖc : (ϖ : ℂ_[l]) ≠ 0 := by exact_mod_cast hϖ
  have hρ0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.mpr hϖc
  have hρ1 : ‖(ϖ : ℂ_[l])‖ ≤ 1 := D.uf.1.2.1.le
  have hmono : ∀ a b : ℕ, a ≤ b → ‖(ϖ : ℂ_[l])‖ ^ b ≤ ‖(ϖ : ℂ_[l])‖ ^ a := fun a b h =>
    pow_le_pow_of_le_one hρ0.le hρ1 h
  have hθX : θ X = 0 := by
    have e := congrArg θ hX
    rw [map_mul, map_sub, hB.2.1, (hB.1 t).2, ht, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left hϖc
  have hXi : ∀ y, ‖X * y‖ = ‖y‖ := fun y => (H2.1 y).1
  obtain ⟨f, hf, hq⟩ := D.uf.1.2.2.1
  have hq2 : 2 ≤ q := by rw [hq]; exact (Fact.out : l.Prime).two_le.trans (Nat.le_self_pow hf.ne' l)
  have hte : (te t : R) = D.al ϖ * (1 - X) := by linear_combination hX
  have hΦX : D.Φ X = 1 - D.al ϖ ^ (q - 1) * (1 - X) ^ q := by
    have e := congrArg D.Φ hX
    rw [map_mul, map_sub, D.frb.2.1 ϖ, H1.1 t, hte, mul_pow] at e
    have hp : D.al ϖ ^ q = D.al ϖ * D.al ϖ ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have e2 : D.al ϖ * (D.Φ X - (1 - D.al ϖ ^ (q - 1) * (1 - X) ^ q)) = 0 := by
      linear_combination e - (1 - X) ^ q * hp
    have e3 := congrArg (D.al ϖ⁻¹ * ·) e2
    simp only [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hϖ, map_one, one_mul] at e3
    exact sub_eq_zero.mp e3
  obtain ⟨Hh, hHh, hbin⟩ := exists_isPolyDegreeLE_one_sub_pow_eq D X q hq2
  obtain ⟨halA, -⟩ := D.cst ϖ hρ1
  have hξA : D.al ϖ * X ∈ D.A := by rw [hX]; exact sub_mem halA (te t).2
  set c0 : R := 1 - D.al ϖ ^ (q - 1) + (q : R) * D.al ϖ ^ (q - 2) * (D.al ϖ * X) with hyp372
  have hc0A : c0 ∈ D.A :=
    add_mem (sub_mem (one_mem _) (pow_mem halA _)) (mul_mem (mul_mem (natCast_mem _ _) (pow_mem halA _)) hξA)
  set Y : R := -(D.al ϖ ^ (q - 1) * (X ^ 2 * Hh)) with hYdef
  have hΦXY : D.Φ X = c0 + Y := by
    have hp2 : D.al ϖ ^ (q - 1) = D.al ϖ ^ (q - 2) * D.al ϖ := by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
    rw [hΦX, hbin, hyp372, hYdef, hp2]; ring
  have hcl := (H2.1 y).2.2.mp hy
  obtain ⟨p, hp, hyp⟩ := Metric.mem_closure_iff.mp hcl (‖(ϖ : ℂ_[l])‖ ^ (2 * i)) (pow_pos hρ0 _)
  have hΦp : D.Φ p ∈ Subring.closure (insert Y (D.A : Set R)) := by
    have hmap : (Subring.closure (insert X (D.A : Set R))).map D.Φ ≤ Subring.closure (insert Y (D.A : Set R)) := by
      rw [RingHom.map_closure]
      refine Subring.closure_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with rfl | hx
      · rw [hΦXY]
        exact add_mem (Subring.subset_closure (Or.inr hc0A)) (Subring.subset_closure (Or.inl rfl))
      · obtain ⟨h', -⟩ := D.frb.2.2 ⟨x, hx⟩
        exact Subring.subset_closure (Or.inr h')
    exact hmap ⟨p, hp, rfl⟩
  have hrng : Subring.closure (insert Y (D.A : Set R)) ≤ (Polynomial.eval₂RingHom D.A.subtype Y).range := by
    refine Subring.closure_le.mpr ?_
    rintro x (rfl | hx)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C ⟨x, hx⟩, by simp⟩
  obtain ⟨Qp, hQp⟩ := hrng hΦp
  have hsum : D.Φ p = ∑ m ∈ Finset.range (Qp.natDegree + 1), (Qp.coeff m : R) * Y ^ m := by
    rw [← hQp, Polynomial.coe_eval₂RingHom]
    exact Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _) Y
  set T : ℕ → R := fun m => (Qp.coeff m : R) * (-(X ^ 2 * Hh)) ^ m with hTdef
  have hT : ∀ m, IsPolyDegreeLE D X (q * m) (T m) := fun m => by
    have h0 := isPolyDegreeLE_mul D X (isPolyDegreeLE_const D X (Qp.coeff m)) (isPolyDegreeLE_pow D X (isPolyDegreeLE_neg D X
      (isPolyDegreeLE_mul D X (isPolyDegreeLE_pow D X (isPolyDegreeLE_X D X) 2) hHh)) m)
    refine isPolyDegreeLE_mono D X (le_of_eq ?_) h0
    rw [show 1 * 2 + (q - 2) = q by omega, zero_add]
  have hYm : ∀ m, (Qp.coeff m : R) * Y ^ m = D.al ϖ ^ ((q - 1) * m) * T m := fun m => by
    rw [show Y = D.al ϖ ^ (q - 1) * (-(X ^ 2 * Hh)) by rw [hYdef, mul_neg], mul_pow, ← pow_mul, hTdef]
    ring
  set S := Finset.range (Qp.natDegree + 1)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun m => (q - 1) * m < i)
    (fun m => D.al ϖ ^ ((q - 1) * m) * T m)
  set y0 := ∑ m ∈ S.filter (fun m => ¬ (q - 1) * m < i), D.al ϖ ^ ((q - 1) * m) * T m
  have hy0 : ‖y0‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m hm =>
      (norm_uniformizer_pow_mul_le D X hXi (hT m) _).trans (hmono _ _ (by have := (Finset.mem_filter.mp hm).2; omega))
  let P : ℕ → R := fun s => ∑ m ∈ (S.filter (fun m => (q - 1) * m < i)).filter (fun m => (q - 1) * m = s), T m
  have hP : ∀ s, IsPolyDegreeLE D X (2 * s) (P s) := fun s =>
    isPolyDegreeLE_sum D X _ _ _ fun m hm => by
      have hms := (Finset.mem_filter.mp hm).2
      refine isPolyDegreeLE_mono D X ?_ (hT m)
      rw [← hms]
      have : q ≤ 2 * (q - 1) := by omega
      calc q * m ≤ (2 * (q - 1)) * m := Nat.mul_le_mul_right m this
        _ = 2 * ((q - 1) * m) := by ring
  have hlev : ∑ m ∈ S.filter (fun m => (q - 1) * m < i), D.al ϖ ^ ((q - 1) * m) * T m =
      ∑ s ∈ Finset.Ico 0 i, D.al ϖ ^ s * P s := by
    rw [← Finset.range_eq_Ico]
    simp only [P, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => (q - 1) * m) (t := Finset.range i)
      (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  have hpy : ‖D.Φ p - D.Φ y‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (2 * i) := by
    rw [← map_sub]
    refine (H1.2.1 _).trans ?_
    rw [dist_eq_norm, norm_sub_rev] at hyp
    exact hyp.le
  have hFw : ‖D.Φ p - X ^ (2 * i) * w‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i := by
    have e : D.Φ p - X ^ (2 * i) * w = (D.Φ p - D.Φ y) + (D.Φ y - X ^ (2 * i) * w) := by ring
    rw [e]
    exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le (hpy.trans (hmono _ _ (by omega)))
      (hyw.trans (hmono _ _ (by omega))))
  have hΦpn : ‖D.Φ p‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i := by
    refine norm_le_uniformizer_pow_of_expansion D X hB ht hX hθX hXi i (2 * i) le_rfl (D.Φ p) w hFw i 0 (zero_add i)
      ⟨P, hP, y0, hy0, ?_⟩
    rw [hsum, Finset.sum_congr rfl fun m _ => hYm m, ← hsplit, hlev]
  have e : D.Φ y = D.Φ p + (-(D.Φ p - D.Φ y)) := by ring
  rw [e]
  refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le hΦpn ?_)
  show ‖-(D.Φ p - D.Φ y)‖ ≤ _
  rw [norm_neg]; exact hpy.trans (hmono _ _ (by omega))
end PadicSections.G.HilbertFormsHodgeTate
