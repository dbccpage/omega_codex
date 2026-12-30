import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.FrobeniusApproximation
noncomputable section
open Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section CvC
variable {r : ℕ} {O S S' K K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing S'] [NormedCommRing K] [NormedCommRing K']
  {D : PolarGapData r O}

theorem coeff_one_eq_ite (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) (i : ℤ) : C.co 1 j i = if i = 0 then 1 else 0 := by
  have := C.cs 1 j i
  rwa [map_one] at this

theorem norm_coeff_sub_ite_le_norm_sub_one [IsUltrametricDist S] (C : PolarGapLaurentChart D S K) {u : K} (j : Fin (r + 1)) (i : ℤ) :
    ‖C.co u j i - (if i = 0 then 1 else 0)‖ ≤ ‖u - 1‖ := by
  have h := (C.nr (u - 1) ‖u - 1‖ (norm_nonneg _)).1 le_rfl j i
  rwa [map_sub, Pi.sub_apply, Pi.sub_apply, coeff_one_eq_ite] at h

theorem norm_ite_one_zero_le_one (C : PolarGapLaurentChart D S K) (i : ℤ) : ‖(if i = 0 then (1 : S) else 0)‖ ≤ 1 := by
  split_ifs
  · exact C.ul.2.2
  · simp

theorem norm_coeff_le_one_of_principalUnit [IsUltrametricDist S] (C : PolarGapLaurentChart D S K) {u : K} (hu : U1 u) (j : Fin (r + 1)) (i : ℤ) :
    ‖C.co u j i‖ ≤ 1 := by
  have e : C.co u j i = (C.co u j i - (if i = 0 then 1 else 0)) + (if i = 0 then 1 else 0) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_coeff_sub_ite_le_norm_sub_one C j i).trans hu.le) (norm_ite_one_zero_le_one C i))
end CvC

section CvD
variable {r : ℕ} {O S S' K K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing S'] [NormedCommRing K] [NormedCommRing K']
  {D : PolarGapData r O}

theorem lifts_id_comp (hN : N1) [IsUltrametricDist S] [IsUltrametricDist S'] {l : ℕ} (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K')
    (s : S → S') (s' : S' → S) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hs : IsApproximateHom s ρ) (hs' : IsApproximateHom s' ρ)
    (hss : ∀ z, ‖z‖ ≤ 1 → ‖s' (s z) - z‖ ≤ ρ) (ψ : C.toCe.Z l →+ C'.toCe.Z l) (ψ' : C'.toCe.Z l →+ C.toCe.Z l)
    (h1 : C.LiftsCoefficientMap C' s ρ ψ) (h2 : C'.LiftsCoefficientMap C s' ρ ψ') : C.LiftsCoefficientMap C id ρ (ψ'.comp ψ) := by
  have := C'.um.1
  intro x n u u' hu hat hcl
  set f' : LaurentCoefficientFamily r S' := fun j i => if ‖C.co u j i‖ ≤ ρ then 0 else s (C.co u j i) with hf'
  have hsz : ∀ z : S, ‖z‖ ≤ 1 → ‖s z‖ ≤ 1 := fun z hz => (hs.2 z z hz hz).1.trans (max_le hz hρ.le)
  have hrg : ∃ w, C'.co w = f' := by
    obtain ⟨-, ht⟩ := (C.rg (C.co u)).1 ⟨u, rfl⟩
    refine (C'.rg f').2 ⟨⟨1, fun j i => ?_⟩, fun j => ?_⟩
    · simp only [f']; split_ifs
      · simp
      · exact hsz _ (norm_coeff_le_one_of_principalUnit C hu j i)
    · have hev : ∀ᶠ i in atBot, ‖C.co u j i‖ ≤ ρ := by
        have := (ht j).norm
        rw [norm_zero] at this
        exact this.eventually (Iic_mem_nhds hρ0)
      refine (tendsto_const_nhds (x := (0 : S'))).congr' ?_
      filter_upwards [hev] with i hi
      simp [f', hi]
  obtain ⟨w, hw⟩ := hrg
  have hw1 : ∀ j i, ‖C'.co w j i - s (C.co u j i)‖ ≤ ρ := by
    intro j i; rw [hw]; simp only [f']; split_ifs with h
    · rw [zero_sub, norm_neg]; exact ((hs.2 _ _ (h.trans hρ.le) (h.trans hρ.le)).1).trans (max_le h le_rfl)
    · simp [hρ0.le]
  have hs0 : ‖s 0‖ ≤ ρ := by
    have := (hs.2 0 0 (by simp) (by simp)).1
    rwa [norm_zero, max_eq_right hρ0.le] at this
  have hwU : U1 w := by
    have hb : ‖w - 1‖ ≤ max ‖u - 1‖ ρ := by
      refine (C'.nr (w - 1) _ (le_max_of_le_right hρ0.le)).2 fun j i => ?_
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, coeff_one_eq_ite]
      have e1 := hw1 j i
      have e2 : ‖s (C.co u j i) - s (if i = 0 then 1 else 0)‖ ≤ max ‖u - 1‖ ρ :=
        (approximateHom_norm_sub_le_max₂ hs (norm_coeff_le_one_of_principalUnit C hu j i) ((norm_coeff_sub_ite_le_norm_sub_one C j i).trans hu.le)).trans
          (max_le_max_right _ (norm_coeff_sub_ite_le_norm_sub_one C j i))
      have e3 : ‖s (if i = 0 then (1 : S) else 0) - (if i = 0 then (1 : S') else 0)‖ ≤ ρ := by
        split_ifs
        · exact hs.1
        · simpa using hs0
      have e : C'.co w j i - (if i = 0 then 1 else 0) = (C'.co w j i - s (C.co u j i)) +
          (s (C.co u j i) - s (if i = 0 then 1 else 0)) + (s (if i = 0 then (1 : S) else 0) - (if i = 0 then (1 : S') else 0)) := by
        ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (e1.trans (le_max_right _ _)) e2)) (e3.trans (le_max_right _ _)))
    exact lt_of_le_of_lt hb (max_lt hu hρ)
  have hst := h1 x n u w hu hat hw1
  obtain ⟨hN1, hN2, hN3⟩ := hN K' C'.toCe
  obtain ⟨z, -, hz1, hzρ, hzg⟩ := ((hN3 ρ hρ0.le).1 _).1 hst
  have hunit : ∀ v : K', U1 v → IsUnit v := fun v hv => by
    obtain ⟨v', -, hvv, -⟩ := hN1 v hv
    exact (Units.mkOfMulEqOne _ _ hvv).isUnit
  have h1z : U1 (1 + z) := by simpa [U1] using hz1
  have hat' : C'.toCe.at (ψ x) n = C'.toCe.cl (w * (1 + z)) := by
    rw [(hN2 w (1 + z) (hunit w hwU) (hunit _ h1z)).1, ← hzg]; abel
  have hwn : ‖w‖ ≤ 1 := by
    have e : w = (w - 1) + 1 := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hwU.le C'.um.2.2.1)
  have hwzl : ‖w * z‖ ≤ ‖z‖ := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg z, norm_nonneg w])
  have hw'U : U1 (w * (1 + z)) := by
    have e : w * (1 + z) - 1 = (w - 1) + w * z := by ring
    show ‖w * (1 + z) - 1‖ < 1
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hwU (lt_of_le_of_lt hwzl hz1))
  have hwz : ‖w * (1 + z) - w‖ ≤ ρ := by
    rw [mul_add, mul_one, add_sub_cancel_left]; exact hwzl.trans hzρ
  have hco' : ∀ j i, ‖C'.co (w * (1 + z)) j i - C'.co w j i‖ ≤ ρ := fun j i => by
    have := (C'.nr _ ρ hρ0.le).1 hwz j i
    rwa [map_sub, Pi.sub_apply, Pi.sub_apply] at this
  have hcl2 : ∀ j i, ‖C.co u' j i - s' (C'.co (w * (1 + z)) j i)‖ ≤ ρ := by
    intro j i
    have a1 : ‖C.co u' j i - C.co u j i‖ ≤ ρ := by simpa using hcl j i
    have a2 : ‖C.co u j i - s' (s (C.co u j i))‖ ≤ ρ := by
      rw [← norm_neg, neg_sub]; exact hss _ (norm_coeff_le_one_of_principalUnit C hu j i)
    have a3 : ‖C'.co (w * (1 + z)) j i - s (C.co u j i)‖ ≤ ρ := by
      have e : C'.co (w * (1 + z)) j i - s (C.co u j i) = (C'.co (w * (1 + z)) j i - C'.co w j i) + (C'.co w j i - s (C.co u j i)) := by
        ring
      rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hco' j i) (hw1 j i))
    have a4 : ‖s' (s (C.co u j i)) - s' (C'.co (w * (1 + z)) j i)‖ ≤ ρ := by
      rw [← norm_neg, neg_sub]
      exact (approximateHom_norm_sub_le_max₂ hs' (norm_coeff_le_one_of_principalUnit C' hw'U j i) (a3.trans hρ.le)).trans (max_le a3 le_rfl)
    have e : C.co u' j i - s' (C'.co (w * (1 + z)) j i) = (C.co u' j i - C.co u j i) + (C.co u j i - s' (s (C.co u j i))) +
        (s' (s (C.co u j i)) - s' (C'.co (w * (1 + z)) j i)) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le a1 a2)) a4)
  exact h2 (ψ x) n _ u' hw'U hat' hcl2

theorem lifts_id_id (hN : N1) [IsUltrametricDist S] {l : ℕ} (C : PolarGapLaurentChart D S K) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    C.LiftsCoefficientMap C id ρ (AddMonoidHom.id (C.toCe.Z l)) := by
  have := C.um.1
  intro x n u u' hu hat hcl
  obtain ⟨hN1, hN2, -⟩ := hN K C.toCe
  have hd : ‖u' - u‖ ≤ ρ := (C.nr _ ρ hρ0).2 fun j i => by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]; simpa using hcl j i
  have hu' : U1 u' := by
    have e : u' - 1 = (u' - u) + (u - 1) := by ring
    show ‖u' - 1‖ < 1
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hd hρ) hu)
  obtain ⟨v, hv1, huv, -⟩ := hN1 u' hu'
  have hvn : ‖v‖ ≤ 1 := by
    have e : v = (v - 1) + 1 := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv1.trans hu'.le) C.um.2.2.1)
  have hq : ‖u * v - 1‖ ≤ ρ := by
    have e : u * v - 1 = (u - u') * v := by rw [sub_mul, huv]
    rw [e]; refine (norm_mul_le _ _).trans ?_
    have : ‖u - u'‖ ≤ ρ := by rw [← norm_neg, neg_sub]; exact hd
    nlinarith [norm_nonneg (u - u'), norm_nonneg v]
  have hunit : ∀ w : K, U1 w → IsUnit w := fun w hw => by
    obtain ⟨w', -, hww, -⟩ := hN1 w hw
    exact (Units.mkOfMulEqOne _ _ hww).isUnit
  have hqU : U1 (u * v) := lt_of_le_of_lt hq hρ
  have hsplit : C.toCe.cl u = C.toCe.cl u' + C.toCe.cl (u * v) := by
    have e : u = u' * (u * v) := by
      calc u = u * (u' * v) := by rw [huv, mul_one]
        _ = u' * (u * v) := by ring
    conv_lhs => rw [e]
    exact (hN2 _ _ (hunit _ hu') (hunit _ hqU)).1
  simp only [AddMonoidHom.id_apply]
  rw [hat, hsplit, add_sub_cancel_left]
  exact AddSubgroup.subset_closure ⟨u * v, ⟨hqU, hq⟩, rfl⟩

theorem isApproximateHom_id {ρ : ℝ} (hρ0 : 0 ≤ ρ) : IsApproximateHom (id : S → S) ρ :=
  ⟨by simp [hρ0], fun _ _ _ _ => ⟨le_max_left _ _, by simp [hρ0], by simp [hρ0]⟩⟩

theorem bijective_of_lifts_of_lifts (hN : N1) (hW : W2) [IsUltrametricDist S] [IsUltrametricDist S'] {l : ℕ} (hl : l.Prime)
    (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') (s' : S' → S) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hlS : ‖(l : S)‖ < 1) (hlS' : ‖(l : S')‖ < 1) (hs : IsApproximateHom s ρ) (hs' : IsApproximateHom s' ρ)
    (hss : ∀ z, ‖z‖ ≤ 1 → ‖s' (s z) - z‖ ≤ ρ) (hss' : ∀ z, ‖z‖ ≤ 1 → ‖s (s' z) - z‖ ≤ ρ)
    (ψ : C.toCe.Z l →+ C'.toCe.Z l) (ψ' : C'.toCe.Z l →+ C.toCe.Z l)
    (h1 : C.LiftsCoefficientMap C' s ρ ψ) (h2 : C'.LiftsCoefficientMap C s' ρ ψ') : Function.Bijective ψ := by
  obtain ⟨χ, -, hχ⟩ := hW l r O S K S K D C C id ρ hl hlS hlS hρ0 hρ (isApproximateHom_id hρ0.le) (fun c _ => by simp [hρ0.le])
  obtain ⟨χ', -, hχ'⟩ := hW l r O S' K' S' K' D C' C' id ρ hl hlS' hlS' hρ0 hρ (isApproximateHom_id hρ0.le) (fun c _ => by simp [hρ0.le])
  have e1 : ψ'.comp ψ = AddMonoidHom.id _ :=
    (hχ _ (lifts_id_comp hN C C' s s' hρ0 hρ hs hs' hss ψ ψ' h1 h2)).trans (hχ _ (lifts_id_id hN C hρ0.le hρ)).symm
  have e2 : ψ.comp ψ' = AddMonoidHom.id _ :=
    (hχ' _ (lifts_id_comp hN C' C s' s hρ0 hρ hs' hs hss' ψ' ψ h2 h1)).trans (hχ' _ (lifts_id_id hN C' hρ0.le hρ)).symm
  refine Function.bijective_iff_has_inverse.2 ⟨ψ', fun x => ?_, fun y => ?_⟩
  · exact congrArg (fun f => f x) e1
  · exact congrArg (fun f => f y) e2
end CvD
end PadicSections.G.LocalCurveModels
