import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.TailBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem coeffLiftInSubring_holds : CoeffLiftInSubring := by
  intro r O S K S' K' _ _ _ _ _ D C C' s ρ hy x hxA hx
  have : IsUltrametricDist S' := C'.ul.1
  have : IsUltrametricDist S := C.ul.1
  obtain ⟨hρ0, hρ1, hN, hι⟩ := hy
  set σ : S → S' := fun c => if ‖s c‖ ≤ ρ then 0 else s c with hσ
  have hσs : ∀ c, ‖σ c - s c‖ ≤ ρ := fun c => by
    simp only [hσ]; split_ifs with h
    · simpa using h
    · simp [hρ0.le]
  have hσ1 : ∀ c : S, ‖c‖ ≤ 1 → ‖σ c‖ ≤ 1 := fun c hc => by
    simp only [hσ]; split_ifs
    · simp
    · exact approximateHom_norm_le_one₂ hN hρ1.le hc
  have hal : ∀ p j n, ‖D.a p j n‖ ≤ 1 := fun p j n => (D.ec p).2.2.2 j n
  have hι1 : ∀ p j n, ‖C'.ι (D.a p j n)‖ ≤ 1 := fun p j n => (C'.io _).trans (hal p j n)
  have hιS : ∀ p j n, ‖C.ι (D.a p j n)‖ ≤ 1 := fun p j n => (C.io _).trans (hal p j n)
  have hxl : ∀ j i, ‖C.co x j i‖ ≤ 1 := fun j i => (boundedLaurent_norm_coeff_le _ x j i).trans hx
  have hpl : ∀ p, ‖po (C.co x) p‖ ≤ 1 := fun p => hxl p.1 _
  obtain ⟨F, hF⟩ := exists_finset_norm_polar_le C.toLr x hρ0
  set g : LaurentCoefficientFamily r S' := fun j n => (if n = 0 then σ (C.co x 0 0) else 0) +
    ∑ p ∈ F, σ (po (C.co x) p) * C'.ι (D.a p j n) with hg
  have hgb : ∃ M : ℝ, ∀ j i, ‖g j i‖ ≤ M := ⟨1, fun j n => by
    refine ultrametric_norm_add_le₅ ?_ (ultrametric_norm_sum_le₂ F _ zero_le_one fun p _ => (norm_mul_le _ _).trans ?_)
    · split_ifs
      · exact hσ1 _ (hxl 0 0)
      · simp
    · nlinarith [hσ1 _ (hpl p), hι1 p j n, norm_nonneg (σ (po (C.co x) p)), norm_nonneg (C'.ι (D.a p j n))]⟩
  have hgt : ∀ j, Tendsto (g j) atBot (nhds 0) := by
    intro j
    refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ n in atBot, ∀ p ∈ F, D.a p j n = 0 :=
      (Filter.eventually_all_finset F).2 fun p _ => eventually_atBot_gap_coeff_eq_zero D p j
    filter_upwards [h1, Filter.eventually_le_atBot (-1 : ℤ)] with n hn hn1
    have h0 : n ≠ 0 := by omega
    have : g j n = 0 := by
      simp only [hg, h0, if_false, zero_add]
      exact Finset.sum_eq_zero fun p hp => by rw [hn p hp, map_zero, mul_zero]
    exact this.symm
  have hco : C'.co (C'.toLr.of g) = g := boundedLaurent_coeff_of₂ C'.toLr g hgb hgt
  have hpo : ∀ p', p' ∉ D.Γ → po g p' = if p' ∈ F then σ (po (C.co x) p') else 0 := by
    intro p' hp'
    have ht : ∀ p, σ (po (C.co x) p) * C'.ι (D.a p p'.1 (-((p'.2 : ℤ) + 1))) =
        if p = p' then σ (po (C.co x) p) else 0 := by
      intro p
      by_cases hp : p ∈ D.Γ
      · have : p ≠ p' := fun h => hp' (h ▸ hp)
        rw [(D.ec p).1 hp, if_neg this]; simp
      · have e := (D.ec p).2.2.1 p' hp' hp
        simp only [po] at e
        rw [e]
        by_cases h : p = p'
        · subst h; simp
        · rw [if_neg (Ne.symm h), if_neg h]; simp
    have hne : -((p'.2 : ℤ) + 1) ≠ 0 := by omega
    show g p'.1 (-((p'.2 : ℤ) + 1)) = _
    simp only [hg, hne, if_false, zero_add]
    rw [Finset.sum_congr rfl fun p _ => ht p, Finset.sum_ite_eq']
  have hx'A : C'.toLr.of g ∈ C'.A := by
    refine (C'.ft _).1.2 fun j n => ?_
    rw [hco]
    have hg00 : g 0 0 = σ (C.co x 0 0) := by
      simp only [hg, ↓reduceIte]
      rw [Finset.sum_eq_zero fun p _ => by rw [(D.ec p).2.1, map_zero, mul_zero], add_zero]
    have hf : (fun p' => po g p' * C'.ι (D.a p' j n)) =
        fun p' => if p' ∈ F then σ (po (C.co x) p') * C'.ι (D.a p' j n) else 0 := by
      funext p'
      by_cases hp' : p' ∈ D.Γ
      · rw [(D.ec p').1 hp']; simp
      · rw [hpo p' hp']; split_ifs <;> simp
    rw [hf, hg00]
    have e : ∑ p ∈ F, (if p ∈ F then σ (po (C.co x) p) * C'.ι (D.a p j n) else 0) =
        ∑ p ∈ F, σ (po (C.co x) p) * C'.ι (D.a p j n) := Finset.sum_congr rfl (fun p hp => if_pos hp)
    have h2 : HasSum (fun p => if p ∈ F then σ (po (C.co x) p) * C'.ι (D.a p j n) else 0)
        (∑ p ∈ F, (if p ∈ F then σ (po (C.co x) p) * C'.ι (D.a p j n) else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => if_neg hi)
    rw [e] at h2
    convert h2 using 1
    simp only [hg, add_sub_cancel_left]
  refine ⟨C'.toLr.of g, hx'A, fun j n => ?_⟩
  rw [hco]
  have hS := (C.ft x).1.1 hxA j n
  set c0 : S := if n = 0 then C.co x 0 0 else 0 with hc0d
  set R := C.co x j n - c0 with hRd
  set P := ∑ p ∈ F, po (C.co x) p * C.ι (D.a p j n) with hPd
  have hT : ‖R - P‖ ≤ ρ := norm_sub_sum_le_of_hasSum F hρ0.le hS fun p hp => (norm_mul_le _ _).trans (by
    nlinarith [hF p hp, hιS p j n, norm_nonneg (po (C.co x) p), norm_nonneg (C.ι (D.a p j n))])
  have hc0 : ‖c0‖ ≤ 1 := by
    simp only [hc0d]; split_ifs
    · exact hxl 0 0
    · simp
  have hR : ‖R‖ ≤ 1 := ultrametric_norm_sub_le₅ (hxl j n) hc0
  have hmul1 : ∀ p, ‖po (C.co x) p * C.ι (D.a p j n)‖ ≤ 1 := fun p => (norm_mul_le _ _).trans (by
    nlinarith [hpl p, hιS p j n, norm_nonneg (po (C.co x) p), norm_nonneg (C.ι (D.a p j n))])
  have hP : ‖P‖ ≤ 1 := ultrametric_norm_sum_le₂ F _ zero_le_one fun p _ => hmul1 p
  have e1 : ‖(if n = 0 then σ (C.co x 0 0) else 0) - s c0‖ ≤ ρ := by
    simp only [hc0d]; split_ifs
    · exact hσs _
    · simpa using approximateHom_norm_zero_le hN hρ0.le
  have e2 : ‖s (c0 + R) - s c0 - s R‖ ≤ ρ := (hN.2 c0 R hc0 hR).2.1
  have e3 : ‖s R - s P‖ ≤ ρ := approximateHom_norm_sub_le_of_near hN hρ1.le hP hT
  have e4 := approximateHom_norm_sum_sub_le hN hρ0.le F (fun p => po (C.co x) p * C.ι (D.a p j n)) (fun p _ => hmul1 p)
  have e5 : ‖∑ p ∈ F, (σ (po (C.co x) p) * C'.ι (D.a p j n) - s (po (C.co x) p * C.ι (D.a p j n)))‖ ≤ ρ :=
    ultrametric_norm_sum_le₂ F _ hρ0.le fun p _ => norm_mul_sub_approximateHom_mul_le hN hρ1.le (hpl p) (hιS p j n) (hι1 p j n) (hσs _)
      (by rw [norm_sub_rev]; exact hι _ (hal p j n))
  rw [Finset.sum_sub_distrib] at e5
  have hcx : C.co x j n = c0 + R := by simp only [hRd]; abel
  rw [hcx]
  have eq : g j n - s (c0 + R) = ((if n = 0 then σ (C.co x 0 0) else 0) - s c0) - (s (c0 + R) - s c0 - s R) -
      (s R - s P) - (s P - ∑ p ∈ F, s (po (C.co x) p * C.ι (D.a p j n))) +
      (∑ p ∈ F, σ (po (C.co x) p) * C'.ι (D.a p j n) - ∑ p ∈ F, s (po (C.co x) p * C.ι (D.a p j n))) := by
    simp only [hg]; ring
  rw [eq]
  exact ultrametric_norm_add_le₅ (ultrametric_norm_sub_le₅ (ultrametric_norm_sub_le₅ (ultrametric_norm_sub_le₅ e1 e2) e3) e4) e5
end PadicSections.G.LocalCurveModels
