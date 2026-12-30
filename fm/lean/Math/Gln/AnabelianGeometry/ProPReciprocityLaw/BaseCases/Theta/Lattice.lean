import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Theta.Jacobi
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.CurveSteps
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.SectionSums

set_option autoImplicit false

open scoped MatrixGroups ModularForm UpperHalfPlane Real
open Complex Matrix MumfordTateTateForms

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Theta

variable {R : Subring ℂ} {g : ℕ}

def thetaSpan (R : Subring ℂ) : Submodule R (ℍ → ℂ) :=
  .span R (Set.image2 theta (fractions R) (fractions R))

def forms (hF : FormFacts R) (k : ℤ) : Submodule R (ℍ → ℂ) where
  carrier := {f | IsFormOver R k f}
  zero_mem' := hF.zero k
  add_mem' := hF.add k _ _
  smul_mem' c _ hf := zero_add k ▸ hF.mul _ _ _ _ (hF.const c c.2) hf

theorem thetaSpan_pow_le (hR : IsCoefficientRing R) (hF : FormFacts R) (g : ℕ) :
    thetaSpan R ^ g * thetaSpan R ^ g ≤ forms hF g := by
  have one : thetaSpan R * thetaSpan R ≤ forms hF 1 := by
    rw [thetaSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    exact isFormOver_theta_mul hR ha hb hc hd
  rw [← mul_pow]
  induction g with
  | zero => exact Submodule.one_le.2 (hF.const 1 R.one_mem)
  | succ g ih =>
    rw [pow_succ, Submodule.mul_le]
    exact fun f hf h hh => hF.mul _ _ _ _ (ih hf) (one hh)

theorem prod_mem_pow {V : Submodule R (ℍ → ℂ)} {f : Fin g → ℍ → ℂ} (h : ∀ i, f i ∈ V) :
    ∏ i, f i ∈ V ^ g := by
  induction g with
  | zero => exact Submodule.one_le.1 le_rfl
  | succ g ih =>
    rw [Fin.prod_univ_castSucc, pow_succ]
    exact Submodule.mul_mem_mul (ih fun i => h _) (h _)

theorem hasSum_prod {f : Fin g → ℤ → ℂ} {s : Fin g → ℂ} (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun n : Fin g → ℤ => ∏ i, f i (n i)) (∏ i, s i) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [← (Fin.consEquiv fun _ => ℤ).hasSum_iff, Fin.prod_univ_succ]
    refine (hasSum_mul (h 0) (ih fun i => h i.succ)).congr_fun fun n => ?_
    simp [Fin.prod_univ_succ]

theorem exists_cosets {B : Mat ℤ g} (hB : B.det ≠ 0) : ∃ (ι : Type) (_ : Fintype ι) (r : ι → Fin g → ℤ),
    Function.Bijective fun p : ι × (Fin g → ℤ) => r p.1 + B *ᵥ p.2 := by
  have inj : Function.Injective B.mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun v => eq_zero_of_mulVec_eq_zero hB
  let L := LinearMap.range B.mulVecLin
  have := L.finiteQuotientOfFreeOfRankEq (LinearMap.finrank_range_of_inj inj)
  choose r hr using L.mkQ_surjective
  have zero (n : Fin g → ℤ) : L.mkQ (B *ᵥ n) = 0 := (Submodule.Quotient.mk_eq_zero L).2 ⟨n, rfl⟩
  refine ⟨(Fin g → ℤ) ⧸ L, .ofFinite _, r, ?_, fun l => ?_⟩
  · rintro ⟨s, m⟩ ⟨t, n⟩ e
    obtain rfl : s = t := by simpa only [map_add, hr, zero, add_zero] using congrArg L.mkQ e
    exact congrArg _ (inj (add_left_cancel e))
  · obtain ⟨n, hn⟩ := (Submodule.Quotient.eq L).1 (hr (L.mkQ l)).symm
    exact ⟨(L.mkQ l, n), eq_sub_iff_add_eq'.1 hn⟩

theorem dotProduct_mem {n : ℕ} {S : Subring ℂ} {x y : Fin n → ℂ} (hx : ∀ i, x i ∈ S)
    (hy : ∀ i, y i ∈ S) : x ⬝ᵥ y ∈ S :=
  sum_mem fun i _ => mul_mem (hx i) (hy i)

theorem thetaSeries_lattice_mem_jacobiThetaSums (hR : IsCoefficientRing R) {A : Mat ℂ g} {B : Mat ℤ g}
    (hAB : A * B.map ((↑) : ℤ → ℂ) = 1) (hA : ∀ i j, A i j ∈ fractions R) {x : Fin (g + g) → ℝ}
    (hx : ∀ i, (x i : ℂ) ∈ fractions R) :
    (fun τ : ℍ => thetaConstantWithChar ((τ : ℂ) • (Aᵀ * A)) x) ∈ thetaSpan R ^ g := by
  have hB : B.det ≠ 0 := by
    have := det_ne_zero_of_left_inverse hAB
    rwa [← Int.cast_det, Int.cast_ne_zero] at this
  obtain ⟨ι, _, r, hr⟩ := exists_cosets hB
  have ha (i : Fin g) : rc (fs x) i ∈ fractions R := hx _
  have hb (i : Fin g) : rc (sn x) i ∈ fractions R := hx _
  unfold thetaConstantWithChar
  generalize rc (fs x) = a at ha
  generalize rc (sn x) = b at hb
  let c (s : ι) := A *ᵥ (zc (r s) + a)
  let e := b ᵥ* B.map ((↑) : ℤ → ℂ)
  have hc (s i) : c s i ∈ fractions R := dotProduct_mem (hA i) fun j => add_mem (intCast_mem _ _) (ha j)
  have he (i) : e i ∈ fractions R := dotProduct_mem hb fun j => intCast_mem _ _
  let ζ (s : ι) : R := ⟨cexp (π * I * (((2 : ℂ) • zc (r s) + a) ⬝ᵥ b - 2 * (c s ⬝ᵥ e))),
    exp_fraction_mem hR (sub_mem
      (dotProduct_mem (fun j => add_mem (mul_mem (ofNat_mem _ 2) (intCast_mem _ _)) (ha j)) hb)
      (mul_mem (ofNat_mem _ 2) (dotProduct_mem (hc s) he)))⟩
  have mem : ∑ s, ζ s • ∏ i, theta (c s i) (e i) ∈ thetaSpan R ^ g :=
    sum_mem fun s _ => Submodule.smul_mem _ _
      (prod_mem_pow fun i => Submodule.subset_span (Set.mem_image2_of_mem (hc s i) (he i)))
  convert mem using 1
  funext τ
  let t (p : ι × (Fin g → ℤ)) : ℂ := ζ p.1 * ∏ i, thetaTerm (c p.1 i) (e i) τ (p.2 i)
  have ht (s : ι) : HasSum (fun n => t (s, n)) (ζ s * ∏ i, theta (c s i) (e i) τ) :=
    (hasSum_prod fun i => hasSum_theta (c s i) (e i) τ).mul_left (ζ s : ℂ)
  have hs : Summable t := .of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2
    ⟨fun s => (ht s).summable.norm, .of_finite⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, Subring.smul_def, smul_eq_mul]
  rw [(hasSum_fintype _).unique (hs.hasSum.prod_fiberwise ht), ← (Equiv.ofBijective _ hr).tsum_eq]
  refine tsum_congr fun ⟨s, n⟩ => ?_
  have cast : zc (r s + B *ᵥ n) = zc (r s) + B.map ((↑) : ℤ → ℂ) *ᵥ zc n := by
    funext i
    simp [zc, mulVec, dotProduct]
  have square (v : Fin g → ℂ) : v ⬝ᵥ ((τ : ℂ) • (Aᵀ * A)) *ᵥ v = τ * (A *ᵥ v ⬝ᵥ A *ᵥ v) := by
    rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_eq_mul]
  have image : A *ᵥ (zc (r s + B *ᵥ n) + a) = c s + zc n := by
    rw [cast, add_right_comm, mulVec_add, mulVec_mulVec, hAB, one_mulVec]
  have linear : ((2 : ℂ) • zc (r s + B *ᵥ n) + a) ⬝ᵥ b =
      ((2 : ℂ) • zc (r s) + a) ⬝ᵥ b + 2 * (e ⬝ᵥ zc n) := by
    rw [cast, smul_add, add_right_comm, add_dotProduct, smul_dotProduct, dotProduct_comm (_ *ᵥ _),
      dotProduct_mulVec, smul_eq_mul]
  simp only [Equiv.ofBijective_apply, square, image, linear, t, ζ, thetaTerm, ← exp_sum, ← exp_add]
  congr 1
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Pi.add_apply, zc]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem X0_mem (hR : IsCoefficientRing R) {A : Mat ℂ g} {B : Mat ℤ g}
    (hAB : A * B.map ((↑) : ℤ → ℂ) = 1) (hA : ∀ i j, A i j ∈ fractions R) {M : ℕ} (hM : M ≠ 0)
    (hMR : (M : ℂ)⁻¹ ∈ R) (β : CharacteristicVector₂ (g + g)) (m : Fin (g + g) → ℤ) :
    (fun τ : ℍ => X0 ((τ : ℂ) • (Aᵀ * A)) β (rr M m)) ∈ thetaSpan R ^ g := by
  have hm (i) : (rr M m i : ℂ) ∈ fractions R := ⟨M, m i, hM, hMR, by simp [rr]⟩
  have hβ (i) : (ch β i : ℂ) ∈ fractions R := ⟨4, (β i : ℕ), by norm_num,
    by convert pow_mem (two_inv_mem hR) 2 using 1; norm_num, by simp [ch]⟩
  have hE : (RealAlternatingForm (ch β) (rr M m) : ℂ) ∈ fractions R := by
    simp only [symplecticForm_eq_dotProduct_sub, dotProduct, ofReal_sub, ofReal_sum, ofReal_mul]
    exact sub_mem (sum_mem fun i _ => mul_mem (hβ _) (hm _)) (sum_mem fun i _ => mul_mem (hβ _) (hm _))
  have root : ee (RealAlternatingForm (ch β) (rr M m) / 2) ∈ R := by
    convert exp_fraction_mem hR hE using 1
    refine congrArg cexp ?_
    push_cast
    ring
  exact Submodule.smul_mem _ (⟨_, root⟩ : R)
    (thetaSeries_lattice_mem_jacobiThetaSums hR hAB hA (x := rr M m + ch β) fun i => by simpa using add_mem (hm i) (hβ i))

theorem isFormOver_scale (hF : FormFacts R) {D : ℕ} (hD : D ≠ 0) (hDR : (D : ℂ)⁻¹ ∈ R) (f : ℂ → ℂ)
    (hf : IsFormOver R g fun τ : ℍ => f τ) : IsFormOver R g fun τ : ℍ => f (D ^ 2 * τ) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : SL(2, ℚ), χ.1 = !![(D : ℚ), 0; 0, (D : ℚ)⁻¹] := ⟨⟨_, by simp [hD]⟩, rfl⟩
  have away : IsIntegralAway D χ := fun a b => ⟨1, !![(D : ℤ) * D, 0; 0, 1] a b, by
    fin_cases a <;> fin_cases b <;> simp [hχ, hD]⟩
  have := hF.mul _ _ _ _ (hF.const _ (pow_mem hDR g)) (hF.hecke D χ _ _ hD hDR away hf)
  rw [zero_add] at this
  convert this using 1
  funext τ
  have det : (toReal χ).det.val = 1 := by simp
  have point : ((toReal χ • τ : ℍ) : ℂ) = D ^ 2 * τ := by
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, hχ]
    ring
  simp [ModularForm.slash_apply, point, UpperHalfPlane.σ, UpperHalfPlane.denom, hχ]
  field_simp

theorem exists_denominator {n : ℕ} (A : Mat ℚ n) :
    ∃ (D : ℕ) (B : Mat ℤ n), D ≠ 0 ∧ ∀ i j, A i j = B i j / D :=
  ⟨A.den, A.num, A.den_ne_zero, fun i j => (A.num_div_den i j).symm⟩

theorem exists_isFormOver (hF : FormsStep) {A : Mat ℚ g} (hA : A.det ≠ 0) : ∃ N : ℕ, N ≠ 0 ∧
    ∀ (R : Subring ℂ) (M : ℕ), IsCoefficientRing R → M ≠ 0 → (N : ℂ)⁻¹ ∈ R → (M : ℂ)⁻¹ ∈ R →
      ∀ β β' m m', IsFormOver R g fun τ : ℍ =>
        X0 (curvePeriod A τ) β (rr M m) * X0 (curvePeriod A τ) β' (rr M m') := by
  obtain ⟨D, B, hD, hB⟩ := exists_denominator A⁻¹
  obtain ⟨E, C, hE, hC⟩ := exists_denominator A
  refine ⟨E * D, mul_ne_zero hE hD, fun R M hR hM hNR hMR β β' m m' => ?_⟩
  have hDR : (D : ℂ)⁻¹ ∈ R := by simpa [hE] using mul_mem hNR (natCast_mem R E)
  let A' : Mat ℂ g := of fun i j => A i j / D
  have inverse : A' * B.map ((↑) : ℤ → ℂ) = 1 := by
    rw [← Matrix.map_one ((↑) : ℚ → ℂ) Rat.cast_zero Rat.cast_one, ← mul_nonsing_inv A hA.isUnit]
    ext i j
    simp only [map_apply, mul_apply, hB, A', of_apply]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by ring
  have period (τ : ℂ) : curvePeriod A τ = (D ^ 2 * τ) • (A'ᵀ * A') := by
    ext i j
    simp only [curvePeriod, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, A', of_apply,
      smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  have mem := X0_mem hR inverse
    (fun i j => ⟨E * D, C i j, mul_ne_zero hE hD, hNR, by simp [A', hC, div_div]⟩) hM hMR
  simp only [period]
  exact isFormOver_scale (hF R hR) hD hDR
    (fun z => X0 (z • (A'ᵀ * A')) β (rr M m) * X0 (z • (A'ᵀ * A')) β' (rr M m'))
    (thetaSpan_pow_le hR (hF R hR) g (Submodule.mul_mem_mul (mem β m) (mem β' m')))

end MainClauses.AnabelianReciprocity.ProP.Seeds.Theta
