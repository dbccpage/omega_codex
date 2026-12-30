import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.CompatibleRoots
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace LtL_P4_T
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P2_K LtL_P4_S
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem pow_sub_le (x y : ℂ_[l]) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (j : ℕ) : ‖y ^ j - x ^ j‖ ≤ ‖y - x‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : y ^ (j + 1) - x ^ (j + 1) = y * (y ^ j - x ^ j) + (y - x) * x ^ j := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans ih
    · rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

theorem teich_uniq (x y : ℂ_[l]) (g : ℕ) (hg : 0 < g) (hx1 : ‖x‖ ≤ 1) (hy1 : ‖y‖ ≤ 1)
    (hx : x ^ (l ^ g) = x) (hy : y ^ (l ^ g) = y) (hxy : ‖y - x‖ < 1) : x = y := by
  set Q := l ^ g with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  set S := ∑ j ∈ Finset.range Q, y ^ j * x ^ (Q - 1 - j) with hS
  have hgeo : S * (y - x) = y ^ Q - x ^ Q := by rw [hS]; exact geom_sum₂_mul y x Q
  have hSd : ‖S - (Q : ℂ_[l]) * x ^ (Q - 1)‖ ≤ ‖y - x‖ := by
    have e : S - (Q : ℂ_[l]) * x ^ (Q - 1) = ∑ j ∈ Finset.range Q, (y ^ j - x ^ j) * x ^ (Q - 1 - j) := by
      have hxx : (Q : ℂ_[l]) * x ^ (Q - 1) = ∑ j ∈ Finset.range Q, x ^ j * x ^ (Q - 1 - j) := by
        rw [Finset.sum_congr rfl fun j hj => (by
          rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.mp hj; omega)] : x ^ j * x ^ (Q - 1 - j) = x ^ (Q - 1))]
        simp
      rw [hS, hxx, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine sum_bd _ _ _ (norm_nonneg _) fun j _ => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx1)).trans (pow_sub_le x y hx1 hy1 j)
  have hQn : ‖(Q : ℂ_[l]) * x ^ (Q - 1)‖ < 1 := by
    rw [norm_mul, norm_pow, hQ, Nat.cast_pow, norm_pow]
    have h1 : ‖(l : ℂ_[l])‖ ^ g < 1 := pow_lt_one₀ (norm_nonneg _) (norm_prime_padicComplex_lt_one₇ l) hg.ne'
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx1)) h1
  have hSn : ‖S‖ < 1 := by
    have e : S = (S - (Q : ℂ_[l]) * x ^ (Q - 1)) + (Q : ℂ_[l]) * x ^ (Q - 1) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hSd hxy) hQn)
  have h0 : (y - x) * (1 - S) = 0 := by
    have : (y - x) * (1 - S) = (y - x) - S * (y - x) := by ring
    rw [this, hgeo, hx, hy, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact (sub_eq_zero.mp h).symm
  · exfalso
    have : S = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hSn
    exact lt_irrefl _ hSn

theorem pr_al_eq_zero_of_norm_lt_one (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (c : k.1) (hc : ‖(c : ℂ_[l])‖ < 1) (h : D.al c ∈ D.A) :
    D.pr ⟨D.al c, h⟩ = 0 := by
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  have hϖn : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.mpr (by exact_mod_cast hϖ)
  have hcρ : ‖(c : ℂ_[l])‖ ≤ ‖(ϖ : ℂ_[l])‖ := (D.uf.1.2.2.2 _ c.2).1 hc
  have hd : ‖((c / ϖ : k.1) : ℂ_[l])‖ ≤ 1 := by
    rw [IntermediateField.coe_div, norm_div, div_le_one hϖn]; exact hcρ
  obtain ⟨hdA, -⟩ := D.cst _ hd
  refine (D.str.2.1 _).2 ⟨_, hdA, ?_⟩
  rw [← map_mul, mul_div_cancel₀ _ hϖ]

theorem norm_sharp_reduction_scalar_sub_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (c : k.1) (hc : ‖(c : ℂ_[l])‖ ≤ 1) (h : D.al c ∈ D.A) :
    ‖sh (D.pr ⟨D.al c, h⟩ : B) - c‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  obtain ⟨-, -, ϖ', q', hUf', -, ζ, hζk, hζq, hζu⟩ := PadicSections.G.LocalFieldUniformizerData.U0_of l k
  have hsm : ∀ a ∈ k.1, ‖a‖ < 1 → ‖a‖ ≤ ‖(ϖ : ℂ_[l])‖ := fun a ha => (D.uf.1.2.2.2 a ha).1
  rcases lt_or_eq_of_le hc with hlt | heq
  · rw [pr_al_eq_zero_of_norm_lt_one D c hlt h, ZeroMemClass.coe_zero, map_zero, zero_sub, norm_neg]
    exact hsm _ c.2 hlt
  obtain ⟨g', hg', hq'⟩ := hUf'.2.2.1
  obtain ⟨i, hi⟩ := hζu _ c.2 heq
  let ζ' : k.1 := ⟨ζ, hζk⟩
  have hζ1 : ‖ζ‖ ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h2 : 2 ≤ q' := by
      rw [hq']; exact le_trans (Fact.out : l.Prime).two_le (Nat.le_self_pow hg'.ne' l)
    have : ‖ζ‖ < ‖ζ‖ ^ q' := by
      calc ‖ζ‖ = ‖ζ‖ ^ 1 := (pow_one _).symm
        _ < ‖ζ‖ ^ q' := pow_lt_pow_right₀ hcon (by omega)
    rw [← norm_pow, hζq] at this
    exact lt_irrefl _ this
  obtain ⟨hζA, hζc⟩ := D.cst ζ' hζ1
  set d : k.1 := c - ζ' ^ i with hd
  have hdn : ‖(d : ℂ_[l])‖ < 1 := by
    rw [hd]; push_cast; exact hi
  have hdA : D.al d ∈ D.A := (D.cst d hdn.le).1
  have hsplit : (⟨D.al c, h⟩ : D.A) = (⟨D.al ζ', hζA⟩ : D.A) ^ i + ⟨D.al d, hdA⟩ := by
    apply Subtype.ext
    simp only [Subring.coe_add, SubmonoidClass.coe_pow, hd, map_sub, map_pow]
    ring
  have hpr : D.pr ⟨D.al c, h⟩ = D.pr ⟨D.al ζ', hζA⟩ ^ i := by
    rw [hsplit, map_add, map_pow, pr_al_eq_zero_of_norm_lt_one D d hdn hdA, add_zero]
  set η := sh (D.pr ⟨D.al ζ', hζA⟩ : B) with hη
  have hηq : η ^ q' = η := by
    have e1 : (⟨D.al ζ', hζA⟩ : D.A) ^ q' = ⟨D.al ζ', hζA⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, ← map_pow]
      congr 1
      exact Subtype.ext (by push_cast; exact hζq)
    rw [hη, ← map_pow, ← SubmonoidClass.coe_pow, ← map_pow, e1]
  have hη1 : ‖η‖ ≤ 1 := (hT.mem _).1 (D.pr ⟨D.al ζ', hζA⟩).2
  have hηζ : ζ = η := by
    rw [hq'] at hζq hηq
    exact teich_uniq ζ η g' hg' hζ1 hη1 hζq hηq hζc
  rw [hpr, SubmonoidClass.coe_pow, map_pow, ← hη, ← hηζ]
  have : ‖ζ ^ i - (c : ℂ_[l])‖ = ‖(d : ℂ_[l])‖ := by
    rw [hd, ← norm_neg]; push_cast; congr 1; ring
  rw [this]
  exact hsm _ d.2 hdn

theorem slc (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (c : k.1)
    (hc : ‖(c : ℂ_[l])‖ ≤ 1) : ‖((te (fl D c) : D.A) : R) - D.al c‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  obtain ⟨om, hom⟩ := wittLiftExists_holds l B O sh k ϖ q R D te θ hB
  obtain ⟨h, -⟩ := D.cst c hc
  have := norm_le_uniformiser_of_norm_sharp_pr_le D (te (fl D c) - ⟨D.al c, h⟩) (by
    rw [map_sub, (hB.1 _).1]
    have h2 := norm_sharp_sub_sharp_sub_sharp_sub_le D te θ hB om hom (fl D c) (D.pr ⟨D.al c, h⟩)
    rw [sh_fl D c hc] at h2
    have h3 := norm_sharp_reduction_scalar_sub_le D c hc h
    push_cast
    have e : sh ((fl D c : B) - (D.pr ⟨D.al c, h⟩ : B)) =
        -((c : ℂ_[l]) - sh (D.pr ⟨D.al c, h⟩ : B) - sh ((fl D c : B) - (D.pr ⟨D.al c, h⟩ : B))) +
          -(sh (D.pr ⟨D.al c, h⟩ : B) - c) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]; exact h2.trans (l_le D)
    · rw [norm_neg]; exact h3)
  simpa using this

theorem unit_of_pow (x : ℂ_[l]) (Q : ℕ) (hQ : 2 ≤ Q) (hx : x ^ Q = x) : ‖x‖ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have : ‖x‖ < ‖x‖ ^ Q := by
    calc ‖x‖ = ‖x‖ ^ 1 := (pow_one _).symm
      _ < ‖x‖ ^ Q := pow_lt_pow_right₀ hcon (by omega)
  rw [← norm_pow, hx] at this
  exact lt_irrefl _ this

theorem exists_teichmuller_eq_al (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (c : k.1)
    (g : ℕ) (hg : 0 < g) (hc : (c : ℂ_[l]) ^ (l ^ g) = c) :
    ∃ b : O, b ^ (l ^ g) = b ∧ sh (b : B) = c ∧ ((te b : D.A) : R) = D.al c := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  have := tiltIntegers_charP D
  set Q := l ^ g with hQ
  have hQ2 : 2 ≤ Q := le_trans (Fact.out : l.Prime).two_le (Nat.le_self_pow hg.ne' l)
  have hc1 : ‖(c : ℂ_[l])‖ ≤ 1 := unit_of_pow _ Q hQ2 hc
  obtain ⟨hA, hcc⟩ := D.cst c hc1
  set x : D.A := ⟨D.al c, hA⟩ with hx
  have hck : c ^ Q = c := Subtype.ext (by push_cast; exact hc)
  have hxQ : x ^ Q = x := by
    apply Subtype.ext; simp only [hx, SubmonoidClass.coe_pow, ← map_pow, hck]
  set b := D.pr x with hb
  have hbQ : b ^ Q = b := by rw [hb, ← map_pow, hxQ]
  have hsb : sh (b : B) = c := by
    have h1 : (sh (b : B)) ^ Q = sh (b : B) := by rw [← map_pow, ← SubmonoidClass.coe_pow, hbQ]
    exact (teich_uniq (c : ℂ_[l]) (sh (b : B)) g hg hc1 ((hT.mem _).1 b.2) hc h1 hcc).symm
  refine ⟨b, hbQ, hsb, ?_⟩
  set y : D.A := te b with hy
  have hyQ : y ^ Q = y := by rw [hy, ← map_pow, hbQ]
  have hpry : D.pr y = b := (hB.1 b).1
  set S : D.A := ∑ j ∈ Finset.range Q, x ^ j * y ^ (Q - 1 - j) with hS
  have hprS : D.pr S = 0 := by
    rw [hS, map_sum]
    simp only [map_mul, map_pow, hpry, ← hb]
    rw [Finset.sum_congr rfl fun j hj => (by
      rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.mp hj; omega)] : b ^ j * b ^ (Q - 1 - j) = b ^ (Q - 1))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (Q : O) = 0 := (CharP.cast_eq_zero_iff O l Q).2 (dvd_pow_self l hg.ne')
    rw [this, zero_mul]
  obtain ⟨s', hs'A, hs'⟩ := (D.str.2.1 S).1 hprS
  have hSn : ‖(S : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
    rw [hs', (D.nr s').1 ϖ]
    exact mul_le_of_le_one_right (norm_nonneg _) (HilbertFormsHodgeTate.bmaxPeriodRing_norm_coe_le_one D ⟨s', hs'A⟩)
  have hgeo : S * (x - y) = x ^ Q - y ^ Q := by rw [hS]; exact geom_sum₂_mul x y Q
  have hxy : (x : R) - y = ((x : R) - y) * S := by
    have := congrArg (fun z : D.A => (z : R)) hgeo
    push_cast at this
    have ex : (x : R) ^ Q = x := by rw [← SubmonoidClass.coe_pow, hxQ]
    have ey : (y : R) ^ Q = y := by rw [← SubmonoidClass.coe_pow, hyQ]
    rw [ex, ey] at this
    rw [mul_comm]; exact this.symm
  have hle : ‖(x : R) - y‖ ≤ ‖(ϖ : ℂ_[l])‖ * ‖(x : R) - y‖ := by
    calc ‖(x : R) - y‖ = ‖((x : R) - y) * S‖ := by rw [← hxy]
      _ ≤ ‖(x : R) - y‖ * ‖(S : R)‖ := norm_mul_le _ _
      _ ≤ ‖(x : R) - y‖ * ‖(ϖ : ℂ_[l])‖ := by gcongr
      _ = _ := mul_comm _ _
  have hρ := D.uf.1.2.1
  have h0 : ‖(x : R) - y‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖(x : R) - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have := le_of_mul_le_mul_right (by linarith : 1 * ‖(x : R) - y‖ ≤ ‖(ϖ : ℂ_[l])‖ * ‖(x : R) - y‖) hp
    linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
end LtL_P4_T
end PadicSections.G.LocalCurveModels
