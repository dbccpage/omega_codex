import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Height
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.JoinAndSpan
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Recursion
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.Quotients
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Cut.Sections

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Cut

open MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LU.S
open scoped MumfordTateTateForms.LU

variable {K₀ K : IntermediateField ℚ ℂ} {n g l p δ : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
  {io : ℂ →+* ℂ_[p]} {z : Fin n → ℂ} {x : Fin n → ℂ_[p]} {φ : RegK Φ K →+* ℂ_[p]}

structure IsEvaluation (io : ℂ →+* ℂ_[p]) (z : Fin n → ℂ) (x : Fin n → ℂ_[p])
    (φ : RegK Φ K →+* ℂ_[p]) : Prop where
  mem : z ∈ Φ.T
  fld_le : Φ.fld z ≤ K
  point : Φ.Point io K z x
  eq_val : ∀ f, φ f = Φ.val io z x (MumfordTateTateForms.LG.ext Φ f)
  adjoin_range : IntermediateField.adjoin ℚ (Set.range φ) = Φ.Kx io K z x

theorem flatSection_eq_deRham (e : TensorCoordinates₂ g δ ℤ) :
    MumfordTateTateForms.LU.S.fl Φ (fun s => (2 * Real.pi * Complex.I : ℂ) ^ δ * e s) = Φ.deRhamFormOfTensor e := by
  ext t τ
  simp only [MumfordTateTateForms.LU.S.fl, Raw.deRhamFormOfTensor, MumfordTateTateForms.slotwiseTensorAction, Finset.mul_sum, mul_left_comm]

namespace IsEvaluation

variable (h : IsEvaluation io z x φ)
include h

theorem val_mem {F : Fn n} (hF : ∀ β, MvPowerSeries.coeff β (Φ.ser z F) ∈ K) :
    Φ.val io z x F ∈ padicClosureField p io K :=
  val_mem_padicClosureField io hF h.point.2.2.1.1 fun i => h.fld_le
    (le_sup_right (α := IntermediateField ℚ ℂ) (IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)))

variable (hΦ : MumfordTateTateForms.LG.Std Φ K l)
include hΦ

theorem apply_mem (f : RegK Φ K) : φ f ∈ padicClosureField p io K := by
  obtain ⟨F, hF⟩ := MumfordTateTateForms.LU.ser_K hΦ ⟨z, h.mem⟩ h.fld_le f.2
  refine h.eq_val f ▸ h.val_mem fun β => ?_
  rw [← hF, MvPowerSeries.coeff_map]
  exact (MvPowerSeries.coeff β F).2

theorem exists_combination {ι : Type} [Fintype ι]
    (U : Submodule (Φ.Kx io K z x) (ι → Φ.Kx io K z x)) {y : ι → ℂ_[p]}
    (hy : ∀ s, y s ∈ padicClosureField p io K) (hU : y ∈ Submodule.span ℂ_[p]
      ((fun w s => (w s : ℂ_[p])) '' (U : Set (ι → Φ.Kx io K z x)))) :
    ∃ (c : Fin (Module.finrank (Φ.Kx io K z x) U) → ℂ_[p]) (b : _ → ι → RegK Φ K),
      (∀ u, c u ∈ padicClosureField p io K) ∧ ∀ s, y s = ∑ u, c u * φ (b u s) := by
  have hle : Φ.Kx io K z x ≤
      (quotientSubfield (padicClosureField p io K) φ.range).toIntermediateField (ratCast_mem_quotientSubfield _ _) := by
    rw [← h.adjoin_range, IntermediateField.adjoin_le_iff]
    rintro _ ⟨f, rfl⟩
    exact ⟨h.apply_mem hΦ f, 1, one_mem _, one_ne_zero, f, (one_mul _).symm⟩
  obtain ⟨c, b, hcb, rfl⟩ := MumfordTateTateForms.LU.S.truncatedSeriesSpan_holds ℂ_[p] ι _ (padicClosureField p io K) φ.range U y
    (fun _ ha => hle ha) (by rintro _ ⟨f, rfl⟩; exact h.apply_mem hΦ f) hy hU
  choose f hf using fun u s => RingHom.mem_range.1 ((hcb u).2 s)
  exact ⟨c, f, fun u => (hcb u).1, fun s => by simp [hf]⟩

theorem value_sum_mul_flatSection {v : TensorCoordinates₂ g δ ℂ} {a : ℕ} (hv : ∀ s β,
    ‖io (MvPowerSeries.coeff β (Φ.ser z (MumfordTateTateForms.LU.S.fl Φ v s)))‖ ≤ ((β.degree : ℝ) + 2) ^ a)
    (q : TensorCoordinates₂ g δ (RegK Φ K)) {F : BaseFunction Φ} (hF : ∀ τ, F τ = ∑ s, (q s).1 τ * MumfordTateTateForms.LU.S.fl Φ v s τ) :
    Φ.val io z x (MumfordTateTateForms.LG.ext Φ F) = ∑ s, φ (q s) * Φ.val io z x (MumfordTateTateForms.LU.S.fl Φ v s) := by
  obtain rfl : F = ∑ s, (q s).1 * fun τ : Φ.T => MumfordTateTateForms.LU.S.fl Φ v s τ := funext fun τ => by simp [hF]
  rw [val_ext_sum_mul hΦ.fam io h.mem h.point.2.1 _ _ (fun s => regularSubring_le_analyticSubring hΦ.fam (q s).2)
    (flatSection_mem_analytic hΦ.fam v) (fun s => polynomialGrowth_of_mem_integralSeries (reg_ser hΦ io ⟨z, h.mem⟩ h.point.1 (q s).2))
    fun s => ⟨1, a, fun β => ?_⟩]
  · exact Finset.sum_congr rfl fun s _ => by rw [h.eq_val, val_res hΦ.fam io h.mem]
  · rw [ser_res hΦ.fam _ h.mem, MvPowerSeries.coeff_map, one_mul]
    exact hv s β

theorem exists_taylor [Fact l.Prime] (hζ : ee (1 / (16 * l)) ∈ K) (v : TensorCoordinates₂ g δ ℂ)
    (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g δ (Φ.Kx io K z x))) (hv : ∀ s, MumfordTateTateForms.LU.S.fl Φ v s z ∈ K)
    (hU : (fun s => Φ.val io z x (MumfordTateTateForms.LU.S.fl Φ v s)) ∈ Submodule.span ℂ_[p]
      ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g δ (Φ.Kx io K z x))))) :
    ∃ (Γ : Type) (_ : Fintype Γ) (G : Γ → RegK Φ K) (y : Fin n → Γ)
      (c : Fin (Module.finrank (Φ.Kx io K z x) U) → ℂ_[p]) (a : ℕ),
      (∀ i, φ (G (y i)) = x i) ∧ (∀ u, c u ∈ padicClosureField p io K) ∧
      ∀ (M : ℕ) s, ∃ F : Fin (Module.finrank (Φ.Kx io K z x) U) → MvPolynomial (Γ ⊕ Fin n) ℤ,
        (∀ u, Low (a * ((M + 1) * Nat.log 2 (M + 2))) (F u)) ∧ ∀ β : Fin n →₀ ℕ, β.degree < M →
          (∑ u, c u • (M.factorial : ℂ_[p])⁻¹ • substitute (fun b => φ (G b)) (F u)).coeff β =
          Φ.val io z x (MumfordTateTateForms.LG.ext Φ (dy Φ β fun τ => MumfordTateTateForms.LU.S.fl Φ v s τ)) /
            (∏ i, (β i).factorial : ℕ) := by
  obtain ⟨a, hslow, hcut⟩ := MumfordTateTateForms.LU.S.truncatedSeriesHeightBound_of_recursion MumfordTateTateForms.LU.S.truncatedSeriesRecursion_holds K₀ n g l Φ K hΦ.fam hΦ.le hΦ.fin hζ p δ
    io z v h.mem h.fld_le h.point.1 hv
  have hK (s) (β : Fin n →₀ ℕ) : MvPowerSeries.coeff β (Φ.ser z (MumfordTateTateForms.LU.S.fl Φ v s)) ∈ K := by
    obtain ⟨T, hT, -⟩ := hcut (β.degree + 1)
    exact (hT s β).trans (ite_eq_left (Nat.lt_succ_self _)) ▸ SetLike.coe_mem _
  obtain ⟨c, b, hc, hval⟩ := h.exists_combination hΦ U (fun s => h.val_mem (hK s)) hU
  obtain ⟨m, a₀, w, hrec⟩ := MumfordTateTateForms.LU.S.truncatedSeriesRecursion_holds K₀ n g l Φ K hΦ.fam hΦ.le hΦ.fin hζ δ
  choose Q hQ hdy using hrec
  refine ⟨Fin n ⊕ Fin m ⊕ _ × _, inferInstance,
    Sum.elim (fun i => ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩) (Sum.elim w (Function.uncurry b)), .inl, c, _,
    fun i => (h.eq_val _).trans (value_extendZero_coordinate hΦ.fam io h.mem x i), hc,
    fun M s => ⟨sectionPolynomial M fun β => Q β s, fun u => low_sectionPolynomial M a₀ _ u fun β hβ t => ?_,
      fun β hβ => ?_⟩⟩
  · have := (mem_exponentsDegreeLt.1 hβ).le
    refine low_of_le₂ (hQ β s t) ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.log_mono_right (by omega)))
  have hdvd : ∏ i, (β i).factorial ∣ M.factorial :=
    (Nat.prod_factorial_dvd_factorial_sum Finset.univ β).trans
      (Nat.factorial_dvd_factorial (by rw [← Finsupp.degree_eq_sum]; omega))
  have hM : (M.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 M.factorial_ne_zero
  rw [h.value_sum_mul_flatSection hΦ hslow _ (hdy β s v)]
  simp only [coeff_sum, coeff_smul, substitute, coeff_aeval_sectionPolynomial _ _ _ _ hβ, hval,
    Nat.cast_div_charZero hdvd, Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair,
    ringHom_aeval_int_comm₂, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by field_simp

end IsEvaluation

end MainClauses.AnabelianReciprocity.ProP.Bound.Cut
