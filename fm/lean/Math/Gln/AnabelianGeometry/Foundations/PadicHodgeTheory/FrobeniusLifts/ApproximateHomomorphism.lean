import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ComparisonBijective
noncomputable section
open Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section Y1cNh
variable {r : ℕ} {O S S' S'' K K' K'' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing S'] [NormedCommRing S'']
  [NormedCommRing K] [NormedCommRing K'] [NormedCommRing K''] {D : PolarGapData r O}

theorem lifts_congr_of_close [IsUltrametricDist S] [IsUltrametricDist S'] {l : ℕ} (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K')
    (s s' : S → S') {ρ : ℝ} (hss : ∀ c, ‖c‖ ≤ 1 → ‖s c - s' c‖ ≤ ρ) (ψ : C.toCe.Z l →+ C'.toCe.Z l)
    (h : C.LiftsCoefficientMap C' s ρ ψ) : C.LiftsCoefficientMap C' s' ρ ψ := by
  intro x n u u' hu hat hcl
  refine h x n u u' hu hat fun j i => ?_
  have e : C'.co u' j i - s (C.co u j i) = (C'.co u' j i - s' (C.co u j i)) + (s' (C.co u j i) - s (C.co u j i)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcl j i) ?_)
  rw [← norm_neg, neg_sub]; exact hss _ (norm_coeff_le_one_of_principalUnit C hu j i)

theorem lifts_comp₂ (hN : N1) [IsUltrametricDist S] [IsUltrametricDist S'] [IsUltrametricDist S''] {l : ℕ} (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K')
    (C'' : PolarGapLaurentChart D S'' K'') (s : S → S') (s' : S' → S'') {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hs : IsApproximateHom s ρ) (hs' : IsApproximateHom s' ρ)
    (ψ : C.toCe.Z l →+ C'.toCe.Z l) (ψ' : C'.toCe.Z l →+ C''.toCe.Z l)
    (h1 : C.LiftsCoefficientMap C' s ρ ψ) (h2 : C'.LiftsCoefficientMap C'' s' ρ ψ') : C.LiftsCoefficientMap C'' (s' ∘ s) ρ (ψ'.comp ψ) := by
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
  have hcl2 : ∀ j i, ‖C''.co u' j i - s' (C'.co (w * (1 + z)) j i)‖ ≤ ρ := by
    intro j i
    have a1 : ‖C''.co u' j i - s' (s (C.co u j i))‖ ≤ ρ := hcl j i
    have a3 : ‖C'.co (w * (1 + z)) j i - s (C.co u j i)‖ ≤ ρ := by
      have e : C'.co (w * (1 + z)) j i - s (C.co u j i) = (C'.co (w * (1 + z)) j i - C'.co w j i) + (C'.co w j i - s (C.co u j i)) := by
        ring
      rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hco' j i) (hw1 j i))
    have a4 : ‖s' (s (C.co u j i)) - s' (C'.co (w * (1 + z)) j i)‖ ≤ ρ := by
      rw [← norm_neg, neg_sub]
      exact (approximateHom_norm_sub_le_max₂ hs' (norm_coeff_le_one_of_principalUnit C' hw'U j i) (a3.trans hρ.le)).trans (max_le a3 le_rfl)
    have e : C''.co u' j i - s' (C'.co (w * (1 + z)) j i) = (C''.co u' j i - s' (s (C.co u j i))) +
        (s' (s (C.co u j i)) - s' (C'.co (w * (1 + z)) j i)) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a1 a4)
  exact h2 (ψ x) n _ u' hw'U hat' hcl2

theorem isApproximateHom_pow_prime_pow₂ {T : Type} [NormedField T] [IsUltrametricDist T] {l m : ℕ} (hl : l.Prime) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hlρ : ‖(l : T)‖ ≤ ρ) : IsApproximateHom (fun x : T => x ^ l ^ m) ρ := by
  have hq : l ^ m ≠ 0 := pow_ne_zero _ hl.ne_zero
  refine ⟨by simp [hρ0], fun x y hx hy => ⟨?_, ?_, ?_⟩⟩
  · dsimp only; rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) hx hq).trans (le_max_left _ _)
  · dsimp only
    set t := ∑ k ∈ Finset.Ioo 0 (l ^ m), x ^ (k - 1) * y ^ (l ^ m - k - 1) * ((((l ^ m).choose k / l : ℕ)) : T) with ht
    have hs1 : ‖t‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (by positivity) (pow_le_one₀ (norm_nonneg _) hy))
        (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one T _)
    have e : (x + y) ^ l ^ m - x ^ l ^ m - y ^ l ^ m = (l : T) * x * y * t := by
      rw [(Commute.all x y).add_pow_prime_pow_eq hl m]; ring
    rw [e, norm_mul, norm_mul, norm_mul]
    have h1 : ‖(l : T)‖ * ‖x‖ ≤ ρ := (mul_le_of_le_one_right (norm_nonneg _) hx).trans hlρ
    have h2 : ‖(l : T)‖ * ‖x‖ * ‖y‖ ≤ ρ := (mul_le_of_le_one_right (by positivity) hy).trans h1
    exact (mul_le_of_le_one_right (by positivity) hs1).trans h2
  · dsimp only; rw [mul_pow, sub_self, norm_zero]; exact hρ0

theorem isApproximateHom_frobenius_comp {S T : Type} [NormedCommRing S] [NormedField T] {l m : ℕ} [Fact l.Prime] [CharP T l] {s : S → T}
    {ρ : ℝ} (hs : IsApproximateHom s ρ) (hρ1 : ρ ≤ 1) : IsApproximateHom (fun x => s x ^ l ^ m) ρ := by
  have hq : l ^ m ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have key : ∀ a : T, ‖a‖ ≤ ρ → ‖a ^ l ^ m‖ ≤ ρ := fun a ha => by
    rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) (ha.trans hρ1) hq).trans ha
  refine ⟨?_, fun x y hx hy => ⟨?_, ?_, ?_⟩⟩
  · dsimp only; have := key _ hs.1; rwa [sub_pow_char_pow, one_pow] at this
  · dsimp only; rw [norm_pow]
    have h := (hs.2 x y hx hy).1
    exact (pow_le_of_le_one (norm_nonneg _) (h.trans (max_le hx hρ1)) hq).trans h
  · dsimp only; have := key _ (hs.2 x y hx hy).2.1; rwa [sub_pow_char_pow, sub_pow_char_pow] at this
  · dsimp only; have := key _ (hs.2 x y hx hy).2.2; rwa [sub_pow_char_pow, mul_pow] at this

end Y1cNh
end PadicSections.G.LocalCurveModels
