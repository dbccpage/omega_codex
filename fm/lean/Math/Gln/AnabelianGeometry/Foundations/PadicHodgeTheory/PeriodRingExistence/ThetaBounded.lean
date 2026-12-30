import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.TwoGeneratorIdeal.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.AdicNorm

noncomputable section
open Classical

namespace PadicSections.G.ThetaNormBound
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.IdealPowerFiltration

variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
  {θ₀ : WittVector l O →+* ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R0 : Type} [CommRing R0]
  {al : k.1 →+* R0} {A : Subring R0} {pr : A →+* O} {te : O →* A} {θ : R0 →+* ℂ_[l]}

theorem r_pos (hU : IsUniformizerWithResiduePower k ϖ q) : 0 < ‖(ϖ : ℂ_[l])‖ := by
  apply norm_pos_iff.mpr
  intro h; apply hU.1; ext; simpa using h

theorem ex_t (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) : ∃ t : O, sh t = ϖ := by
  let ξ : ℕ → ℂ_[l] := fun n => Nat.rec (motive := fun _ => ℂ_[l]) (ϖ : ℂ_[l])
    (fun _ z => Classical.choose (IsAlgClosed.exists_pow_nat_eq z (Fact.out : l.Prime).pos)) n
  have hξ : ∀ n, ξ (n + 1) ^ l = ξ n := fun n =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (ξ n) (Fact.out : l.Prime).pos)
  obtain ⟨a, ha, _⟩ := hT.sys ξ hξ
  have h0 : sh a = ϖ := ha 0 a (by simp)
  have hm : a ∈ O := (hT.mem a).mpr (by rw [h0]; exact hU.2.1.le)
  exact ⟨⟨a, hm⟩, h0⟩

theorem sh_ne (hT : IsTiltOf O sh θ₀) {b : B} (hb : b ≠ 0) : sh b ≠ 0 := by
  intro h
  have : sh b * sh b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb, map_one]
  rw [h, zero_mul] at this; exact zero_ne_one this

def πA (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hU : IsUniformizerWithResiduePower k ϖ q) : A := ⟨al ϖ, (hS.cst ϖ).2 hU.2.1.le⟩

theorem map_uniformizer_mul_map_inv (hU : IsUniformizerWithResiduePower k ϖ q) : al ϖ * al ϖ⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ hU.1, map_one]

theorem ker_iff (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hU : IsUniformizerWithResiduePower k ϖ q) (a : A) : pr a = 0 ↔ πA hS hU ∣ a := by
  rw [(hS.str.2.1 a).2]
  constructor
  · rintro ⟨b, hb, he⟩; exact ⟨⟨b, hb⟩, Subtype.ext he⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, b.2, rfl⟩

theorem nzd (hU : IsUniformizerWithResiduePower k ϖ q) (y : R0) (h : al ϖ * y = 0) : y = 0 := by
  have : al ϖ⁻¹ * (al ϖ * y) = y := by rw [← mul_assoc, mul_comm (al ϖ⁻¹), map_uniformizer_mul_map_inv hU, one_mul]
  rw [← this, h, mul_zero]

theorem fin (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hU : IsUniformizerWithResiduePower k ϖ q) (y : R0) : ∃ m : ℕ, al ϖ ^ m * y ∈ A := by
  obtain ⟨a, ha, c, rfl⟩ := hS.gen.1 y
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (‖(c : ℂ_[l])‖ + 1)⁻¹ by positivity) hU.2.1
  refine ⟨m, ?_⟩
  rw [← mul_assoc, ← map_pow, ← map_mul]
  refine A.mul_mem ((hS.cst _).2 ?_) ha
  have h1 : ‖((ϖ ^ m * c : k.1) : ℂ_[l])‖ = ‖(ϖ : ℂ_[l])‖ ^ m * ‖(c : ℂ_[l])‖ := by
    simp [norm_mul, norm_pow]
  rw [h1]
  have h2 : ‖(c : ℂ_[l])‖ < ‖(c : ℂ_[l])‖ + 1 := by linarith
  calc ‖(ϖ : ℂ_[l])‖ ^ m * ‖(c : ℂ_[l])‖ ≤ (‖(c : ℂ_[l])‖ + 1)⁻¹ * ‖(c : ℂ_[l])‖ :=
        mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)
    _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith

end PadicSections.G.ThetaNormBound

namespace PadicSections.G.ThetaNormBound
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.IdealPowerFiltration PadicSections.G.FiltrationRingNorm

variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
  {θ₀ : WittVector l O →+* ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R0 : Type} [CommRing R0]
  {al : k.1 →+* R0} {A : Subring R0} {pr : A →+* O} {te : O →* A} {θ : R0 →+* ℂ_[l]}

theorem sh_le (hT : IsTiltOf O sh θ₀) (b : O) : ‖sh b‖ ≤ 1 := (hT.mem b).mp b.2

theorem hyp (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ) :
    Hyp A (Ideal.span {πA hS hU, te t}) (πA hS hU) := by
  have hA : ∀ a : A, πA hS hU * a = 0 → a = 0 := fun a h =>
    Subtype.ext (nzd hU _ (congrArg Subtype.val h))
  have ht0 : pr (te t) ≠ 0 := by
    rw [(hS.str.1 t).1]
    intro h0; apply (r_pos hU).ne'; rw [← ht, show (t : B) = 0 by simp [h0]]; simp
  have hM := twoGeneratorIdeal_holds A O pr (πA hS hU) (te t) (ker_iff hS hU) hA ht0
  refine ⟨Ideal.subset_span (by simp), fin hS hU, nzd hU, fun n a h => hM.1 n a (Or.inl h), hM.2 ?_ ?_⟩
  · intro a ha
    apply Subtype.ext
    apply hS.gen.2 a.1
    intro n
    obtain ⟨b, hb⟩ := ha n
    exact ⟨b.1, b.2, by rw [hb]; simp [πA]⟩
  · intro b hb
    rw [(hS.str.1 t).1] at hb
    have hle : ∀ n : ℕ, ‖sh b‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n := by
      intro n
      obtain ⟨c, hc⟩ := hb n
      rw [hc]
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, norm_mul, norm_pow, ht]
      exact mul_le_of_le_one_right (by positivity) (sh_le hT c)
    have h0 : ‖sh b‖ ≤ 0 :=
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hU.2.1) hle
    have : sh b = 0 := norm_le_zero_iff.mp h0
    by_contra hne
    exact sh_ne hT (fun h => hne (Subtype.ext h)) this

theorem th_I (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ) (n : ℕ) :
    ∀ a ∈ Ideal.span {πA hS hU, te t} ^ n, ‖θ a‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n := by
  induction n with
  | zero => intro a _; simpa using (hS.str.2.1 a).1
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro u hu w hw
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hw
      have hw' : ‖θ (c * πA hS hU + d * te t : A)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
        simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, πA, (hS.cst ϖ).1, (hS.str.1 t).2, ht]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
          exact mul_le_of_le_one_left (norm_nonneg _) (hS.str.2.1 _).1
      simp only [Subring.coe_mul, map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih u hu) hw' (norm_nonneg _) (by positivity)
    · intro x y hx hy
      simp only [Subring.coe_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem th_le (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ) (y : R0) :
    ‖θ y‖ ≤ N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) y := by
  by_cases hy : y = 0
  · subst hy; simp [N_zero]
  apply N_sup (hyp hS hT hU t ht) hy
  rintro z ⟨m, n, hm, hI, rfl⟩
  have h1 := th_I hS hU t ht n _ hI
  have hr := r_pos hU
  have h2 : θ ((πA hS hU : R0) ^ m * y) = (ϖ : ℂ_[l]) ^ m * θ y := by
    simp [πA, (hS.cst ϖ).1]
  simp only at h1
  rw [h2, norm_mul, norm_pow] at h1
  rw [zpow_sub₀ hr.ne', zpow_natCast, zpow_natCast, le_div_iff₀ (by positivity), mul_comm]
  exact h1

end PadicSections.G.ThetaNormBound
