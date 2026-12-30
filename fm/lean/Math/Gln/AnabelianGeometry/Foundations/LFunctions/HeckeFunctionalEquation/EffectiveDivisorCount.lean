import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PoissonExactOrder

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def isDivisorClassReps (n : ℤ) (S : Finset (B.HDiv ka K)) : Prop :=
  (∀ D ∈ S, D.deg = n) ∧ (∀ E : B.HDiv ka K, E.deg = n → ∃ D ∈ S, E - D ∈ B.Prin ka K) ∧
    ∀ D ∈ S, ∀ D' ∈ S, D - D' ∈ B.Prin ka K → D = D'

def exactOrderFunctions (f : Finset (B.HPlace ka K)) (D : B.HDiv ka K) : Finset K :=
  (riemannRochFinset D).filter fun a => a ≠ 0 ∧ ∀ V ∈ f, chosenDivisor (ka := ka) a V = -(D V)

theorem divisor_add_deg (D E : B.HDiv ka K) : (D + E).deg = D.deg + E.deg :=
  (B.degHom ka K).map_add D E

theorem divisor_sub_deg (D E : B.HDiv ka K) : (D - E).deg = D.deg - E.deg :=
  (B.degHom ka K).map_sub D E

theorem isDivOf_algebraMap_zero₆ {c : ka} (hc : c ≠ 0) : B.IsDivOf ka K (algebraMap ka K c) 0 := by
  intro V t _
  rw [valuation_algebraMap_const_eq_one₁₂ V hc]; simp

theorem chosenDivisor_const_smul (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {c : ka} (hc : c ≠ 0) {a : K}
    (ha : a ≠ 0) : chosenDivisor (ka := ka) (c • a) = chosenDivisor (ka := ka) a := by
  have h1 : c • a ≠ 0 := smul_ne_zero hc ha
  refine isDivOf_unique_of_exists_unif₂ hu (isDivOf_chosenDivisor hd h1) ?_
  rw [Algebra.smul_def, ← zero_add (chosenDivisor (ka := ka) a)]
  exact isDivOf_mul₁₀ (isDivOf_algebraMap_zero₆ hc) (isDivOf_chosenDivisor hd ha)

theorem card_fiber_exactOrderFunctions [Finite ka] (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D)
    (h1 : Module.finrank ka (B.LSp (0 : B.HDiv ka K)) = 1)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) {n : ℤ} {S : Finset (B.HDiv ka K)}
    (hS : isDivisorClassReps n S) (f : Finset (B.HPlace ka K)) {E : B.HDiv ka K} (hE0 : 0 ≤ E)
    (hEn : E.deg = n) (hEf : ∀ v ∈ f, E v = 0) :
    ((S.sigma (exactOrderFunctions f)).filter (fun x => chosenDivisor (ka := ka) x.2 + x.1 = E)).card =
      Nat.card ka - 1 := by
  obtain ⟨D0, hD0, hP⟩ := hS.2.1 E hEn
  obtain ⟨a0, ha0, hdiv⟩ := hP
  have hdv0 : chosenDivisor (ka := ka) a0 = E - D0 := isDivOf_unique_of_exists_unif₂ hu (isDivOf_chosenDivisor hd ha0) hdiv
  have hL0 : a0 ∈ B.LSp D0 := by
    rw [mem_riemannRochSpace_iff_inL₄, inL_iff_nonneg_add hu hdiv, sub_add_cancel]; exact hE0
  letI := Fintype.ofFinite ka
  have hcard : ((Finset.univ : Finset ka).filter (· ≠ 0)).card = Nat.card ka - 1 := by
    rw [Finset.filter_ne' Finset.univ (0 : ka), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.card_eq_fintype_card]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun c _ => (⟨D0, c • a0⟩ : Σ _ : B.HDiv ka K, K)) (fun c hc => ?_)
    (fun c _ c' _ h => ?_) (fun x hx => ?_)
  · have hc0 : c ≠ 0 := (Finset.mem_filter.1 hc).2
    have hdvc := chosenDivisor_const_smul hu hd hc0 ha0
    rw [Finset.mem_filter, Finset.mem_sigma]
    refine ⟨⟨hD0, ?_⟩, by simp only [hdvc, hdv0, sub_add_cancel]⟩
    rw [exactOrderFunctions, Finset.mem_filter, mem_riemannRochFinset (hfd _)]
    refine ⟨(B.LSp D0).smul_mem c hL0, smul_ne_zero hc0 ha0, fun V hV => ?_⟩
    rw [hdvc, hdv0]
    simp only [Finsupp.coe_sub, Pi.sub_apply, hEf V hV, zero_sub]
  · have h2 : c • a0 = c' • a0 := by
      have := congrArg Sigma.snd h; simpa using this
    exact smul_left_injective ka ha0 h2
  · obtain ⟨D, a⟩ := x
    rw [Finset.mem_filter, Finset.mem_sigma] at hx
    obtain ⟨⟨hD, ha⟩, hE⟩ := hx
    simp only at hE
    rw [exactOrderFunctions, Finset.mem_filter] at ha
    obtain ⟨-, ha1, -⟩ := ha
    have hdva := isDivOf_chosenDivisor hd ha1
    have hDD : D = D0 := by
      refine hS.2.2 D hD D0 hD0 ⟨a0 * a⁻¹, mul_ne_zero ha0 (inv_ne_zero ha1), ?_⟩
      have := isDivOf_mul₁₀ hdiv (isDivOf_inv₁₁ hdva)
      have he : E - D0 + -chosenDivisor (ka := ka) a = D - D0 := by rw [← hE]; abel
      rwa [he] at this
    subst hDD
    have hq : B.IsDivOf ka K (a * a0⁻¹) 0 := by
      have := isDivOf_mul₁₀ hdva (isDivOf_inv₁₁ hdiv)
      have he : chosenDivisor (ka := ka) a + -(E - D) = 0 := by rw [← hE]; abel
      rwa [he] at this
    have hq0 : a * a0⁻¹ ∈ B.LSp (0 : B.HDiv ka K) := by
      rw [mem_riemannRochSpace_iff_inL₄, inL_iff_nonneg_add hu hq, add_zero]
    obtain ⟨c, hc⟩ := L0_const h1 hq0
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact mul_ne_zero ha1 (inv_ne_zero ha0) hc.symm
    refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc0⟩, ?_⟩
    have : c • a0 = a := by
      rw [Algebra.smul_def, hc, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
    rw [this]

theorem card_sub_one_mul_finsum_effectiveDivisors {R : Type} [CommRing R] [Finite ka]
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D)
    (h1 : Module.finrank ka (B.LSp (0 : B.HDiv ka K)) = 1)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D))
    (hdeg0 : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D → D.deg = 0)
    (hfin : ∀ n : ℤ, {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n}.Finite) {n : ℤ}
    {S : Finset (B.HDiv ka K)} (hS : isDivisorClassReps n S) (f : Finset (B.HPlace ka K))
    (φ : B.HDiv ka K → R) :
    ((Nat.card ka : R) - 1) * ∑ᶠ (E : B.HDiv ka K) (_ : 0 ≤ E ∧ E.deg = n ∧ ∀ v ∈ f, E v = 0), φ E =
      ∑ D ∈ S, ∑ a ∈ exactOrderFunctions f D, φ (chosenDivisor (ka := ka) a + D) := by
  set s : Set (B.HDiv ka K) := {E | 0 ≤ E ∧ E.deg = n ∧ ∀ v ∈ f, E v = 0} with hsdef
  have hs : s.Finite := (hfin n).subset fun E hE => ⟨hE.1, hE.2.1⟩
  have hL : ∑ᶠ (E : B.HDiv ka K) (_ : 0 ≤ E ∧ E.deg = n ∧ ∀ v ∈ f, E v = 0), φ E =
      ∑ E ∈ hs.toFinset, φ E := by
    rw [← finsum_mem_eq_finite_toFinset_sum φ hs]
    rfl
  have hsig := Finset.sum_sigma S (exactOrderFunctions f) (fun x => φ (chosenDivisor (ka := ka) x.2 + x.1))
  simp only at hsig
  rw [hL, ← hsig]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S.sigma (exactOrderFunctions f)) (t := hs.toFinset)
    (g := fun x => chosenDivisor (ka := ka) x.2 + x.1)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [Set.Finite.mem_toFinset] at hE
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
      card_fiber_exactOrderFunctions hu hd h1 hfd hS f hE.1 hE.2.1 hE.2.2, nsmul_eq_mul]
    have hq : 1 ≤ Nat.card ka := Nat.one_le_iff_ne_zero.2 (Nat.card_pos.ne')
    rw [Nat.cast_sub hq, Nat.cast_one]
  · intro x hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨hD, ha⟩ := hx
    rw [exactOrderFunctions, Finset.mem_filter, mem_riemannRochFinset (hfd _), mem_riemannRochSpace_iff_inL₄] at ha
    obtain ⟨haL, ha0, hex⟩ := ha
    have hdva := isDivOf_chosenDivisor hd ha0
    rw [Set.Finite.mem_toFinset]
    refine ⟨(inL_iff_nonneg_add hu hdva x.1).1 haL, ?_, fun v hv => ?_⟩
    · rw [divisor_add_deg, hdeg0 _ _ ha0 hdva, hS.1 _ hD, zero_add]
    · simp only [Finsupp.coe_add, Pi.add_apply, hex v hv, neg_add_cancel]

end FunctionFieldLFunctionRoots
end G
end PadicSections
