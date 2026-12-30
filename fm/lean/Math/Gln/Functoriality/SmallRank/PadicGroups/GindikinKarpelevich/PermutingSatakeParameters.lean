import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.GeneralLinearLocalCase
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v}
section lau
variable {σ : Type} [Fintype σ] {q : ℝ}
theorem laurent_mvPolynomial_eval_shift (hq : 1 < q) (c : σ → ℂ) (P : MvPolynomial σ ℂ) :
    LocalFactorsTheory.Laurent q fun z => MvPolynomial.eval (LocalFactorsTheory.powerPoint q fun i => z i + c i) P := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  induction P using MvPolynomial.induction_on with
  | C a => simpa using LocalFactorsTheory.Laurent.const a
  | add p p' h h' => simpa only [map_add] using h.add h'
  | mul_X p i h =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine h.mul ?_
    have : (fun z : σ → ℂ => LocalFactorsTheory.powerPoint q (fun i => z i + c i) i) =
        fun z => (q : ℂ) ^ c i * MvPolynomial.eval (LocalFactorsTheory.powerPoint q z) (MvPolynomial.X i) := funext fun z => by
      simp only [LocalFactorsTheory.powerPoint, MvPolynomial.eval_X, Complex.cpow_add _ _ q0]; ring
    rw [this]; exact (LocalFactorsTheory.Laurent.const _).mul (LocalFactorsTheory.Laurent.poly _)
theorem laurent_comp_add_const (hq : 1 < q) (c : σ → ℂ) {F : (σ → ℂ) → ℂ} (hF : LocalFactorsTheory.Laurent q F) :
    LocalFactorsTheory.Laurent q fun z => F fun i => z i + c i := by
  obtain ⟨P, N, h⟩ := hF
  have h2 : LocalFactorsTheory.Laurent q fun z : σ → ℂ => (∏ i, (LocalFactorsTheory.powerPoint q (fun i => z i + c i) i)⁻¹) ^ N := by
    have : (fun z : σ → ℂ => (∏ i, (LocalFactorsTheory.powerPoint q (fun i => z i + c i) i)⁻¹) ^ N) =
        fun z => ((∏ i, ((q : ℂ) ^ c i)⁻¹) * ∏ i, (LocalFactorsTheory.powerPoint q z i)⁻¹) ^ N := funext fun z => by
      have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
      simp only [LocalFactorsTheory.powerPoint, Complex.cpow_add _ _ q0, mul_inv, Finset.prod_mul_distrib]; ring
    rw [this]
    exact ((LocalFactorsTheory.Laurent.const _).mul (SymplecticTransfer.LC.laurent_finset_prod₂ Finset.univ fun i _ => LocalFactorsTheory.Laurent.inv_var hq i)).pow N
  convert (laurent_mvPolynomial_eval_shift hq c P).mul h2 using 1
  funext z
  have hz : ∀ i, LocalFactorsTheory.powerPoint q (fun i => z i + c i) i ≠ 0 := fun i => by
    simp only [LocalFactorsTheory.powerPoint]; exact Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast (zero_lt_one.trans hq).ne'))
  rw [← h, mul_assoc, ← mul_pow, ← Finset.prod_mul_distrib]
  simp [hz]
end lau
def cc (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) (χ : ZZ 𝔉) : ZZ 𝔉 := fun j =>
  -Complex.log (χ ⟨j.1, π j.1 j.2⟩ / χ j) / (Real.log (qv j.1.1) : ℂ)
def TT (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) (χ z : ZZ 𝔉) : ZZ 𝔉 := fun j =>
  z ⟨j.1, π j.1 j.2⟩ + cc π χ j
theorem cc_re {π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)} {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1) (j) :
    (cc π χ j).re = 0 := by
  simp only [cc, ← Complex.ofReal_log, Complex.div_ofReal_re, Complex.neg_re, Complex.log_re, norm_div, h1,
    div_one, Real.log_one, neg_zero, zero_div]
theorem cc_pow {π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)} {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1) (j : FamilyBlockIndex 𝔉) :
    χ j * (qv j.1.1 : ℂ) ^ (-cc π χ j) = χ ⟨j.1, π j.1 j.2⟩ := by
  have q1 := one_lt_residueCard₇ j.1.1
  have q0 : (qv j.1.1 : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ j.1.1).ne'
  have l0 : Real.log (qv j.1.1) ≠ 0 := (Real.log_pos q1).ne'
  have c0 : ∀ i, χ i ≠ 0 := fun i e => by have := h1 i; rw [e, norm_zero] at this; exact zero_ne_one this
  rw [Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log (residueCard_pos₃ j.1.1).le, cc]
  rw [show (Real.log (qv j.1.1) : ℂ) * -(-Complex.log (χ ⟨j.1, π j.1 j.2⟩ / χ j) / (Real.log (qv j.1.1) : ℂ)) =
    Complex.log (χ ⟨j.1, π j.1 j.2⟩ / χ j) by
      have : (Real.log (qv j.1.1) : ℂ) ≠ 0 := by exact_mod_cast l0
      field_simp, Complex.exp_log (div_ne_zero (c0 _) (c0 _))]
  field_simp [c0 j]
theorem cc_re' {π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)} {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1) (z : ZZ 𝔉) (j) :
    (TT π χ z j).re = (z ⟨j.1, π j.1 j.2⟩).re := by simp [TT, cc_re h1]
theorem TT_line (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) (χ z : ZZ 𝔉) (s : ℂ) :
    TT π χ (fun j => z j + s) = fun j => TT π χ z j + s := funext fun j => by simp only [TT]; ring
theorem laurent_comp_TT (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) (χ : ZZ 𝔉) {F : ZZ 𝔉 → ℂ}
    (hF : LocalFactorsTheory.Laurent (residueCardAbove v) F) : LocalFactorsTheory.Laurent (residueCardAbove v) fun z => F (TT π χ z) :=
  Fl.laurent_comp (one_lt_placeResidueCard v) (fun j : FamilyBlockIndex 𝔉 => (⟨j.1, π j.1 j.2⟩ : FamilyBlockIndex 𝔉)) (laurent_comp_add_const (one_lt_placeResidueCard v) (cc π χ) hF)
def bw (hU : IsUnramifiedFamily 𝔉) (w : Ov v) : Fin n ≃ Fin (𝔉 w).β.r := Equiv.ofBijective _ ⟨(hU w).1, (𝔉 w).β.surj⟩
def rho (hU : IsUnramifiedFamily 𝔉) (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) (w : Ov v) : Equiv.Perm (Fin n) :=
  (bw hU w).trans ((π w).trans (bw hU w).symm)
theorem yV_TT_eq_comp_rho (hU : IsUnramifiedFamily 𝔉) (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1)
    (z : ZZ 𝔉) (w : Ov v) : yV 𝔉 χ (TT π χ z) w = yV 𝔉 χ z w ∘ rho hU π w := funext fun a => by
  have e : (𝔉 w).β.blk (rho hU π w a) = π w ((𝔉 w).β.blk a) := by
    simp only [rho, Equiv.trans_apply]
    exact (bw hU w).apply_symm_apply _
  have q0 : (qv w.1 : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ w.1).ne'
  simp only [yV, Fam.y, zc, Function.comp_apply, e, TT]
  rw [neg_add, Complex.cpow_add _ _ q0, ← mul_assoc]
  rw [show χ ⟨w, (𝔉 w).β.blk a⟩ * (qv w.1 : ℂ) ^ (-z ⟨w, π w ((𝔉 w).β.blk a)⟩) * (qv w.1 : ℂ) ^
    (-cc π χ ⟨w, (𝔉 w).β.blk a⟩) = (χ ⟨w, (𝔉 w).β.blk a⟩ * (qv w.1 : ℂ) ^ (-cc π χ ⟨w, (𝔉 w).β.blk a⟩)) *
      (qv w.1 : ℂ) ^ (-z ⟨w, π w ((𝔉 w).β.blk a)⟩) by ring]
  rw [cc_pow h1 (⟨w, (𝔉 w).β.blk a⟩ : FamilyBlockIndex 𝔉)]
theorem isTensorCasselmanShalika_perm {y y' : Ov v → Fin n → ℂ} (ρ : Ov v → Equiv.Perm (Fin n)) (e : ∀ w, y' w = y w ∘ ρ w)
    {W : FnL n v} : IsTensorCasselmanShalika ψ y' W ↔ IsTensorCasselmanShalika ψ y W := by
  have : ∀ w (W'' : GL (Fin n) (Fv E w.1) → ℂ), IsCasselmanShalika (ψ w) (y' w) W'' ↔ IsCasselmanShalika (ψ w) (y w) W'' := fun w W'' => by
    simp only [IsCasselmanShalika, e, PolynomialSectionFamilies.schur_perm]
  simp only [IsTensorCasselmanShalika, this]
theorem isTensorCasselmanShalika_unique {y : Ov v → Fin n → ℂ} {W W₂ : FnL n v} (h : IsTensorCasselmanShalika ψ y W) (h₂ : IsTensorCasselmanShalika ψ y W₂) : W = W₂ := by
  obtain ⟨W', h', rfl⟩ := h
  obtain ⟨W'', h'', rfl⟩ := h₂
  rw [show W' = W'' from funext fun w => PolynomialSectionFamilies.cs_uniq (h' w) (h'' w)]
theorem exists_dom (z : ZZ 𝔉) {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1) :
    ∃ π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r), ∀ w, Antitone fun i => (zc (TT π χ z) w i).re := by
  refine ⟨fun w => Tuple.sort fun i => -(z ⟨w, i⟩).re, fun w a b hab => ?_⟩
  have := Tuple.monotone_sort (fun i => -(z ⟨w, i⟩).re) hab
  simp only [zc, cc_re' h1, Function.comp_apply] at this ⊢
  linarith
end UnitaryLift.SphericalIntertwiner
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v}
structure Dat (ψ : Psi v) (𝔉 : FamilyOverPlaces n v) (χ : ZZ 𝔉) (du : Bool) : Type where
  Wd : ZZ 𝔉 → FnL n v
  fo : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v
  D : ZZ 𝔉 → ℂ
  L : ZZ 𝔉 → ℂ
  N : ℕ
  N0 : 0 < N
  casselmanShalikaValue₂ : ∀ z, IsTensorCasselmanShalika ψ (yS 𝔉 du χ z) (Wd z)
  one : ∀ z, Wd z 1 = 1
  whittakerFamilyIntegralInvariant : ∀ z, ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (Wd z) = Wd z
  whittakerProperty : ∀ z, WhL ψ (Wd z)
  bd : ∀ (B : ℝ) z, (∀ j, |(z j).re| ≤ B) → SemilocalWhittakerBound B 1 0 (n * (n - 1)) (Wd z)
  line : ∀ z (s : ℂ) a, Wd (fun j => z j + s) a = (abA a : ℂ) ^ (boolSignComplex du * s) * Wd z a
  sph : ∀ z, IsSph (Wd z) (fo z)
  uniq : ∀ z f, IsSph (Wd z) f → f = fo z
  dl : LocalFactorsTheory.Laurent (residueCardAbove v) D
  dn : NonzeroOnDiagonalLines D
  ll : LocalFactorsTheory.Laurent (residueCardAbove v) L
  dom : ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re →
    (∀ w, Antitone fun i => (zc (fun j => z₀ j + s) w i).re) → ∀ a,
      (N : ℂ) * D (fun j => z₀ j + s) * SiegelIntertwiningIntegral (fo fun j => z₀ j + s) 1 a =
        L (fun j => z₀ j + s) * dualWhittakerFunction₂ (Wd fun j => z₀ j + s) a
  sym : ∀ π z, Wd (TT π χ z) = Wd z
theorem norm_satakeParameter {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1) (z : ZZ 𝔉) (w : Ov v) (i : Fin n) :
    ‖yV 𝔉 χ z w i‖ = residueCardAbove v ^ (-(z ⟨w, (𝔉 w).β.blk i⟩).re) := by
  simp only [yV, Fam.y, zc, norm_mul, h1, one_mul, qv_placeOver_eq_qE]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (residueCardAbove_pos₂ v), Complex.neg_re]
theorem norm_yV_le_and_inv_norm_le {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1) {B : ℝ} {z : ZZ 𝔉} (hz : ∀ j, |(z j).re| ≤ B) (w : Ov v) (i : Fin n) :
    ‖yV 𝔉 χ z w i‖ ≤ qv w.1 ^ B ∧ ‖yV 𝔉 χ z w i‖⁻¹ ≤ qv w.1 ^ B := by
  rw [norm_satakeParameter h1, qv_placeOver_eq_qE, ← Real.rpow_neg (residueCardAbove_pos₂ v).le, neg_neg]
  have := abs_le.1 (hz ⟨w, (𝔉 w).β.blk i⟩)
  exact ⟨Real.rpow_le_rpow_of_exponent_le (one_lt_placeResidueCard v).le (by linarith),
    Real.rpow_le_rpow_of_exponent_le (one_lt_placeResidueCard v).le (by linarith)⟩
theorem norm_yD_le_and_inv_norm_le {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1) {B : ℝ} {z : ZZ 𝔉} (hz : ∀ j, |(z j).re| ≤ B) (w : Ov v) (i : Fin n) :
    ‖yD (yV 𝔉 χ z) w i‖ ≤ qv w.1 ^ B ∧ ‖yD (yV 𝔉 χ z) w i‖⁻¹ ≤ qv w.1 ^ B := by
  have := norm_yV_le_and_inv_norm_le h1 hz (cO w) i
  simp only [yD, norm_inv, inv_inv]
  rw [qv_placeOver_eq_qE] at this ⊢
  exact ⟨this.2, this.1⟩
end UnitaryLift.SphericalIntertwiner
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
theorem exists_perm_yS_TT_eq_comp (hU : IsUnramifiedFamily 𝔉) (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1)
    (du : Bool) (z : ZZ 𝔉) : ∃ ρ : Ov v → Equiv.Perm (Fin n), ∀ w,
      yS 𝔉 du χ (TT π χ z) w = yS 𝔉 du χ z w ∘ ρ w := by
  cases du
  · exact ⟨rho hU π, fun w => by simp only [yS, Bool.false_eq_true, if_false]; exact yV_TT_eq_comp_rho hU π h1 z w⟩
  · refine ⟨fun w => rho hU π (cO w), fun w => funext fun i => ?_⟩
    simp only [yS, if_true, yD, yV_TT_eq_comp_rho hU π h1 z, Function.comp_apply]
theorem cpow_inv_real {r : ℝ} (hr : 0 < r) (s : ℂ) : ((r⁻¹ : ℝ) : ℂ) ^ s = (r : ℂ) ^ (-1 * s) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne),
    neg_one_mul, Complex.cpow_neg]
theorem dat_exists (h : IsUnramifiedAdditiveDatum ψ) (ho : Odd ψ) (hU : IsUnramifiedFamily 𝔉) {χ : ZZ 𝔉} (hχ : IsSat 𝔉 χ) (h1 : ∀ j, ‖χ j‖ = 1)
    (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hR : StRat ψ 𝔉) (hC : CasselmanShalikaFamilies ψ 𝔉) (du : Bool) :
    Nonempty (Dat ψ 𝔉 χ du) := by
  obtain ⟨W, lam, c1, c2, c3, cdom, hS⟩ := sph_data ho hU hχ h1 hΛ (fun du => (hA du).1) hC
  obtain ⟨C1, -⟩ := hC ho
  have P := fun z => C1 _ (W z) (satakeParameter_ne_zero₂ h1 z) (c1 z)
  have Q := fun z => C1 (yD (yV 𝔉 χ z)) (dualWhittakerFunction₂ (W z)) (fun w i => inv_ne_zero (satakeParameter_ne_zero₂ h1 z _ i)) (P z).2.2.2.1
  set Wd : ZZ 𝔉 → FnL n v := fun z => if du then dualWhittakerFunction₂ (W z) else W z with hWd
  have ex := fun z => (hA du).2.sph (Wd z) ((hS du).sphericalLineIntegralInvariant z)
  choose fo hfo using fun z => (ex z).exists
  obtain ⟨D, L, N, N0, d1, d2, l1, H⟩ := dom_ident h hA hR (hS du) hfo
  have casselmanShalikaValue₂ : ∀ z, IsTensorCasselmanShalika ψ (yS 𝔉 du χ z) (Wd z) := fun z => by
    cases du
    · simpa [yS, hWd] using c1 z
    · simpa [yS, hWd] using (P z).2.2.2.1
  refine ⟨⟨Wd, fo, D, L, N, N0, casselmanShalikaValue₂, fun z => ?_, (hS du).sphericalLineIntegralInvariant, fun z => ?_, fun B z hz => ?_,
    fun z s a => ?_, hfo, fun z f hf => (ex z).unique hf (hfo z), d1, d2, l1, fun B => ?_, fun π z => ?_⟩⟩
  · cases du
    · simpa [hWd] using (P z).1
    · have := congrFun ((P z).2.2.1 _ signDiagonal_mem_integralGL) 1
      simp only [rt, one_mul] at this
      simp [hWd, dualWhittakerFunction₂, this, (P z).1]
  · cases du
    · simpa [hWd] using (P z).2.1
    · simpa [hWd] using (Q z).2.1
  · cases du
    · simpa [hWd] using (P z).2.2.2.2.2 B (norm_yV_le_and_inv_norm_le h1 hz)
    · simpa [hWd] using (Q z).2.2.2.2.2 B (norm_yD_le_and_inv_norm_le h1 hz)
  · cases du
    · simp [hWd, c3, boolSignComplex]
    · simp only [hWd, if_true, dualWhittakerFunction₂, c3, absDet_signDiagonal_mul_outerInvolution, cpow_inv_real (absDet_pos₃ a), boolSignComplex]
  · obtain ⟨X, hX⟩ := H B
    refine ⟨X, fun z₀ hz s hs hd a => ?_⟩
    have e := (hX z₀ hz s hs).2 a
    refine mul_right_cancel₀ (cdom _ hd) ?_
    linear_combination e
  · obtain ⟨ρ, hρ⟩ := exists_perm_yS_TT_eq_comp hU π h1 du z
    exact isTensorCasselmanShalika_unique ((isTensorCasselmanShalika_perm ρ hρ).1 (casselmanShalikaValue₂ _)) (casselmanShalikaValue₂ z)
end UnitaryLift.SphericalIntertwiner
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
theorem circle_inf {r : ℝ} (hr : 0 < r) : {x : ℂ | ‖x‖ = r}.Infinite := by
  refine Set.Infinite.of_image Complex.re (Set.Infinite.mono (fun t (ht : t ∈ Set.Icc (-r) r) => ?_)
    (Set.Icc_infinite (by linarith)))
  refine ⟨⟨t, Real.sqrt (r ^ 2 - t ^ 2)⟩, ?_, rfl⟩
  have h2 : 0 ≤ r ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
  show ‖(⟨t, Real.sqrt (r ^ 2 - t ^ 2)⟩ : ℂ)‖ = r
  rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.sq_sqrt h2]
  simp [Real.sqrt_sq hr.le]
variable {σ : Type} [Fintype σ] {q : ℝ}
theorem laurent_eq_zero_of_vanish_on_re_eq (hq : 1 < q) {F : (σ → ℂ) → ℂ} (hF : LocalFactorsTheory.Laurent q F) (t₀ : ℝ)
    (h : ∀ θ : σ → ℝ, F (fun j => (t₀ : ℂ) + (θ j : ℂ) * Complex.I) = 0) : F = 0 := by
  obtain ⟨P, N, hP⟩ := hF
  have q0 : 0 < q := zero_lt_one.trans hq
  have l0 : 0 < Real.log q := Real.log_pos hq
  have P0 : P = 0 := by
    refine MvPolynomial.funext_set (fun _ => {x : ℂ | ‖x‖ = q ^ t₀})
      (fun _ => circle_inf (Real.rpow_pos_of_pos q0 _)) fun x hx => ?_
    set θ : σ → ℝ := fun j => Complex.arg (x j) / Real.log q
    have ex : LocalFactorsTheory.powerPoint q (fun j => (t₀ : ℂ) + (θ j : ℂ) * Complex.I) = x := funext fun j => by
      have hj : ‖x j‖ = q ^ t₀ := hx j trivial
      simp only [LocalFactorsTheory.powerPoint, θ]
      rw [Complex.cpow_add _ _ (by exact_mod_cast q0.ne'), ← Complex.ofReal_cpow q0.le, ← hj,
        Complex.cpow_def_of_ne_zero (by exact_mod_cast q0.ne'), ← Complex.ofReal_log q0.le]
      rw [show (Real.log q : ℂ) * ((Complex.arg (x j) / Real.log q : ℝ) * Complex.I) =
        (Complex.arg (x j) : ℂ) * Complex.I by
        have : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast l0.ne'
        push_cast; field_simp]
      exact Complex.norm_mul_exp_arg_mul_I (x j)
    rw [← ex, ← hP, h θ, zero_mul, map_zero]
  funext z
  have := hP z
  rw [P0, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ =>
    Complex.cpow_ne_zero_iff.2 (.inl (by exact_mod_cast q0.ne'))))
end UnitaryLift.SphericalIntertwiner
end
end
