import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.ThetaBounded

noncomputable section
open Classical

namespace PadicSections.G.FiltrationNormScalars
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.IdealPowerFiltration PadicSections.G.FiltrationRingNorm PadicSections.G.ThetaNormBound

variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
  {θ₀ : WittVector l O →+* ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R0 : Type} [CommRing R0]
  {al : k.1 →+* R0} {A : Subring R0} {pr : A →+* O} {te : O →* A} {θ : R0 →+* ℂ_[l]}

theorem J_eq (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ) :
    Ideal.span {b : A | ‖sh (pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} = Ideal.span {πA hS hU, te t} := by
  have ht0 : (t : B) ≠ 0 := by
    intro h0; apply (r_pos hU).ne'; rw [← ht, h0]; simp
  apply le_antisymm
  · rw [Ideal.span_le]
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb
    have hsht : ‖sh t‖ ≠ 0 := by rw [ht]; exact (r_pos hU).ne'
    have ho : (pr b : B) / t ∈ O := by
      rw [hT.mem, map_div₀, norm_div, ht]
      exact div_le_one_of_le₀ hb (norm_nonneg _)
    have hpb : pr b = t * ⟨_, ho⟩ := by
      apply Subtype.ext; simp [mul_div_cancel₀ _ ht0]
    have hk : pr (b - te (pr b)) = 0 := by rw [map_sub, (hS.str.1 _).1, sub_self]
    obtain ⟨c, hc⟩ := (ker_iff hS hU _).mp hk
    have : b = πA hS hU * c + te t * te ⟨_, ho⟩ := by
      rw [← map_mul, ← hpb, ← hc]; ring
    rw [SetLike.mem_coe, this]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le]
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    apply Ideal.subset_span
    simp only [Set.mem_ofPred_eq]
    rcases hb with rfl | rfl
    · rw [(ker_iff hS hU _).mpr dvd_rfl]; simp [(r_pos hU).le]
    · rw [(hS.str.1 t).1, ht]

theorem E_map (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ)
    (G : R0 →+* R0) (g : O →+* O) (hG : ∀ c, G (al c) = al c)
    (hA : ∀ a : A, ∃ h : G a ∈ A, pr ⟨_, h⟩ = g (pr a)) (hg : ‖sh (g t)‖ ≤ ‖(ϖ : ℂ_[l])‖) (y : R0) (z : ℤ)
    (hz : z ∈ E A (Ideal.span {πA hS hU, te t}) (πA hS hU) y) :
    z ∈ E A (Ideal.span {πA hS hU, te t}) (πA hS hU) (G y) := by
  obtain ⟨m, n, hm, hI, rfl⟩ := hz
  let GA : A →+* A := G.restrict A A (fun x hx => (hA ⟨x, hx⟩).1)
  have hGA : ∀ a : A, ((GA a : A) : R0) = G a := fun a => rfl
  have hpi : (πA hS hU : R0) = al ϖ := rfl
  have h2 : (πA hS hU : R0) ^ m * G y ∈ A := by
    rw [hpi, ← hG, ← map_pow, ← map_mul]; exact (hA ⟨_, hm⟩).1
  refine ⟨m, n, h2, ?_, rfl⟩
  have he : (⟨_, h2⟩ : A) = GA ⟨_, hm⟩ := by
    apply Subtype.ext; rw [hGA]; simp only [hpi, map_mul, map_pow, hG]
  rw [he]
  have hle : Ideal.span {πA hS hU, te t} ≤ (Ideal.span {πA hS hU, te t}).comap GA := by
    rw [Ideal.span_le]
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rcases hb with rfl | rfl
    · have : GA (πA hS hU) = πA hS hU := Subtype.ext (by rw [hGA]; exact hG ϖ)
      rw [this]; exact Ideal.subset_span (by simp)
    · rw [← J_eq hS hT hU t ht]
      apply Ideal.subset_span
      simp only [Set.mem_ofPred_eq]
      have := (hA (te t)).2
      rw [(hS.str.1 t).1] at this
      have e2 : pr (GA (te t)) = g t := this
      rw [e2]; exact hg
  exact (Ideal.le_comap_pow GA n) ((Ideal.pow_right_mono hle n) hI)

end PadicSections.G.FiltrationNormScalars

namespace PadicSections.G.FiltrationNormScalars
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.IdealPowerFiltration PadicSections.G.FiltrationRingNorm PadicSections.G.ThetaNormBound

variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
  {θ₀ : WittVector l O →+* ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R0 : Type} [CommRing R0]
  {al : k.1 →+* R0} {A : Subring R0} {pr : A →+* O} {te : O →* A} {θ : R0 →+* ℂ_[l]}

theorem coe_zpow_padicComplex (x : k.1) (n : ℤ) : ((x ^ n : k.1) : ℂ_[l]) = (x : ℂ_[l]) ^ n :=
  map_zpow₀ (IntermediateField.val k.1) x n

theorem disc (hU : IsUniformizerWithResiduePower k ϖ q) (c : k.1) (hc : c ≠ 0) : ∃ i : ℤ, ‖(c : ℂ_[l])‖ = ‖(ϖ : ℂ_[l])‖ ^ i := by
  have hr := r_pos hU
  have hr1 := hU.2.1
  have hcpos : 0 < ‖(c : ℂ_[l])‖ := norm_pos_iff.mpr (by simpa using hc)
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hcpos (one_lt_inv₀ hr |>.mpr hr1)
  rw [inv_zpow'] at hn1 hn2
  refine ⟨-(n + 1), ?_⟩
  set a : k.1 := c * ϖ ^ (n + 1) with ha
  have hna : ‖(a : ℂ_[l])‖ = ‖(c : ℂ_[l])‖ * ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := by
    show ‖(c : ℂ_[l]) * ((ϖ ^ (n + 1) : k.1) : ℂ_[l])‖ = _
    rw [coe_zpow_padicComplex, norm_mul, norm_zpow]
  have hle1 : ‖(a : ℂ_[l])‖ ≤ 1 := by
    rw [hna]
    have h3 : ‖(c : ℂ_[l])‖ * ‖(ϖ : ℂ_[l])‖ ^ (n + 1) ≤ ‖(ϖ : ℂ_[l])‖ ^ (-(n+1)) * ‖(ϖ : ℂ_[l])‖ ^ (n + 1) :=
      mul_le_mul_of_nonneg_right hn2 (by positivity)
    rwa [← zpow_add₀ hr.ne', neg_add_cancel, zpow_zero] at h3
  have hgt : ‖(ϖ : ℂ_[l])‖ < ‖(a : ℂ_[l])‖ := by
    rw [hna]
    have h3 : ‖(ϖ : ℂ_[l])‖ ^ (-n) * ‖(ϖ : ℂ_[l])‖ ^ (n + 1) < ‖(c : ℂ_[l])‖ * ‖(ϖ : ℂ_[l])‖ ^ (n + 1) :=
      mul_lt_mul_of_pos_right hn1 (by positivity)
    rwa [← zpow_add₀ hr.ne', show -n + (n + 1) = 1 by ring, zpow_one] at h3
  have heq : ‖(a : ℂ_[l])‖ = 1 := by
    by_contra hne
    have := (hU.2.2.2 (a : ℂ_[l]) a.2).1 (lt_of_le_of_ne hle1 hne)
    linarith
  rw [hna] at heq
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left heq

theorem N_unit (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ)
    (u : k.1) (hu : ‖(u : ℂ_[l])‖ = 1) (y : R0) :
    N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) (al u * y) =
      N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) y := by
  have h := hyp hS hT hU t ht
  have hr := r_pos hU
  have hr1 := hU.2.1
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hui : ‖((u⁻¹ : k.1) : ℂ_[l])‖ = 1 := by push_cast; rw [norm_inv, hu, inv_one]
  have key : ∀ (w : k.1), ‖(w : ℂ_[l])‖ = 1 → ∀ x : R0,
      N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) (al w * x) ≤
        N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) x := by
    intro w hw x
    refine (N_mul h hr hr1 _ _).trans ?_
    exact mul_le_of_le_one_left (N_nonneg hr _) (N_A h hr hr1 ((hS.cst w).2 hw.le))
  apply le_antisymm (key u hu y)
  have : y = al u⁻¹ * (al u * y) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu0, map_one, one_mul]
  conv_lhs => rw [this]
  exact key _ hui _

theorem N_powϖ (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ)
    (m : ℕ) (y : R0) :
    N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) (al ϖ ^ m * y) =
      ‖(ϖ : ℂ_[l])‖ ^ m * N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, show al ϖ = (πA hS hU : R0) from rfl,
      N_pi (hyp hS hT hU t ht) (r_pos hU) hU.2.1]
    rw [show (πA hS hU : R0) = al ϖ from rfl, ih, pow_succ']; ring

theorem adicNorm_scalar_mul (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ)
    (c : k.1) (y : R0) :
    N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) (al c * y) =
      ‖(c : ℂ_[l])‖ * N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) y := by
  by_cases hc : c = 0
  · subst hc; simp [N_zero]
  have hr := r_pos hU
  obtain ⟨i, hi⟩ := disc hU c hc
  have hϖ0 : ϖ ≠ 0 := hU.1
  set u : k.1 := c * ϖ ^ (-i) with hu
  have hnu : ‖(u : ℂ_[l])‖ = 1 := by
    show ‖(c : ℂ_[l]) * ((ϖ ^ (-i) : k.1) : ℂ_[l])‖ = 1
    rw [coe_zpow_padicComplex, norm_mul, norm_zpow, hi, ← zpow_add₀ hr.ne', add_neg_cancel, zpow_zero]
  set a := i.toNat
  set b := (-i).toNat
  have hab : (a : ℤ) - b = i := by omega
  have hfield : ϖ ^ b * c = ϖ ^ a * u := by
    have hz2 : ϖ ^ (a : ℤ) * ϖ ^ (-i) = ϖ ^ (b : ℤ) := by
      rw [← zpow_add₀ hϖ0]; congr 1; omega
    rw [hu, ← zpow_natCast ϖ b, ← hz2, zpow_natCast]; ring
  have e1 : al ϖ ^ b * (al c * y) = al ϖ ^ a * (al u * y) := by
    rw [← mul_assoc, ← mul_assoc, ← map_pow, ← map_pow, ← map_mul, ← map_mul, hfield]
  have e2 := congrArg (N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU)) e1
  rw [N_powϖ hS hT hU t ht, N_powϖ hS hT hU t ht, N_unit hS hT hU t ht u hnu] at e2
  rw [hi, ← hab, zpow_sub₀ hr.ne', zpow_natCast, zpow_natCast]
  have hb0 : (0 : ℝ) < ‖(ϖ : ℂ_[l])‖ ^ b := by positivity
  field_simp
  linarith

end PadicSections.G.FiltrationNormScalars
