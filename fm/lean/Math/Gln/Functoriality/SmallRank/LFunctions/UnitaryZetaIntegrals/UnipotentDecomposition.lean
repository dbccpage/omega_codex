import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.UnramifiedZetaComputation₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem radical_mat_of_mem_evenUnipotent {x : EvenUnitaryGroup n A} (hx : x ∈ EvenUnitaryBorelRadical n A) : Rad (wtB n) (mat x) :=
  mem_unipotentRadicalGL.1 (Subgroup.mem_subgroupOf.1 hx)
theorem NH_block_entries {x : EvenUnitaryGroup n A} (hx : x ∈ EvenUnitaryBorelRadical n A) :
    (∀ i j : Fin n, j ≤ i → mat x (.inl i) (.inl j) = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
    ∀ i j : Fin n, mat x (.inr i) (.inl j) = 0 := by
  have h := radical_mat_of_mem_evenUnipotent hx
  refine ⟨fun i j hij => ?_, fun i j => ?_⟩
  · have := h (.inl i) (.inl j) (by
      have : (j : ℕ) ≤ i := hij
      show (n : ℤ) - (i : ℕ) ≤ n - (j : ℕ); omega)
    rw [this]; simp [one_apply]
  · have := h (.inr i) (.inl j) (by
      have := i.2; have := j.2
      show ((i : ℕ) : ℤ) - n ≤ n - (j : ℕ); omega)
    rw [this]; simp
theorem emb_mem_oddUnitaryBorelRadical₂ {x : EvenUnitaryGroup n A} (hx : x ∈ EvenUnitaryBorelRadical n A) : emb x ∈ OddUnitaryBorelRadical n A := by
  have h := radical_mat_of_mem_evenUnipotent hx
  refine Subgroup.mem_subgroupOf.2 (mem_unipotentRadicalGL.2 ?_)
  rintro (a | a) (b | b) hab
  · show fromBlocks (mat x) 0 0 1 (.inl a) (.inl b) = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (.inl a) (.inl b)
    rw [fromBlocks_apply₁₁, h a b hab]; simp [one_apply]
  · show fromBlocks (mat x) 0 0 1 (.inl a) (.inr b) = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (.inl a) (.inr b)
    simp [one_apply]
  · show fromBlocks (mat x) 0 0 1 (.inr a) (.inl b) = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (.inr a) (.inl b)
    simp [one_apply]
  · show fromBlocks (mat x) 0 0 1 (.inr a) (.inr b) = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (.inr a) (.inr b)
    simp [one_apply]
theorem whittakerArg_emb₂ (x : EvenUnitaryGroup n A) : whittakerArgument (emb x) = supA (mat x).toBlocks₁₁ := by
  show supA (fromBlocks (mat x) 0 0 1).toBlocks₁₁.toBlocks₁₁ + ∑ i, eA n A i * fromBlocks (mat x) 0 0 1 _ _ = _
  simp
theorem mat_mul {S : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A} (g h : UG S) : mat (g * h) = mat g * mat h := rfl
theorem evenUnipotent_eq_levi_mul_skew {x : EvenUnitaryGroup n A} (hx : x ∈ EvenUnitaryBorelRadical n A) : ∃ a : GL (Fin n) A, ∃ b : Skew n A, UniT a ∧ x = mH a * nH b := by
  obtain ⟨h1, h2⟩ := NH_block_entries hx
  have hC : (mat x).toBlocks₂₁ = 0 := Matrix.ext fun i j => h2 i j
  have hM : mat x = fromBlocks (mat x).toBlocks₁₁ (mat x).toBlocks₁₂ 0 (mat x).toBlocks₂₂ := by
    rw [← hC, fromBlocks_toBlocks]
  have hU : mat x * EvenFormMatrix n A * (mat x)ᴴ = EvenFormMatrix n A := x.2
  set P := (mat x).toBlocks₁₁
  set B := (mat x).toBlocks₁₂
  set D := (mat x).toBlocks₂₂
  rw [hM] at hU
  simp only [EvenFormMatrix, fromBlocks_multiply, fromBlocks_conjTranspose, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add, conjTranspose_zero] at hU
  obtain ⟨e11, e12, e21, -⟩ := fromBlocks_inj.1 hU
  have e12' : Dᴴ * P = 1 := mul_eq_one_comm.1 e12
  let a : GL (Fin n) A := ⟨P, Dᴴ, e12, e12'⟩
  have hb : star (Dᴴ * B) = -(Dᴴ * B) := by
    have := congrArg (fun m => Dᴴ * m * D) e11
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.zero_mul, Matrix.mul_zero] at this
    have e3 : Pᴴ * D = 1 := by rw [← conjTranspose_conjTranspose D, ← conjTranspose_mul, e12', conjTranspose_one]
    rw [show Dᴴ * (B * Pᴴ) * D = Dᴴ * B * (Pᴴ * D) by simp only [Matrix.mul_assoc],
      show Dᴴ * (P * Bᴴ) * D = (Dᴴ * P) * Bᴴ * D by simp only [Matrix.mul_assoc], e3, e12'] at this
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_one, Matrix.one_mul] at this
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans this)
  refine ⟨a, ⟨Dᴴ * B, hb⟩, fun i j hij => h1 i j hij, Subtype.ext (Units.ext ?_)⟩
  show mat x = fromBlocks P 0 0 (Dᴴ)ᴴ * fromBlocks 1 (Dᴴ * B) 0 1
  rw [conjTranspose_conjTranspose, fromBlocks_multiply, hM]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, e12,
    Matrix.one_mul]
end UnitaryLift.UnramifiedZetaComputation₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.UnramifiedZetaComputation₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem skewUnipotent_zero : nH (0 : Skew n (SemilocalCompletion v)) = 1 := Subtype.ext (Units.ext (by simp [nH, mkU]))
theorem semilocalCharacter_eq_prod (x : SemilocalCompletion v) : semilocalAddChar₂ ψ x = ∏ w, (ψ w (evO w x) : ℂ) := rfl
theorem tensorCasselmanShalika_unipotent_torus_compact {y : Ov v → Fin n → ℂ} {W : FnL n v} (hW : IsTensorCasselmanShalika ψ y W) {u : LocalSiegelLevi n v} (hu : UniT u)
    (μ : LocalCocharacter n v) {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v) : W (u * tA μ * k) = semilocalAddChar₂ ψ (supA u.val) *
      ∏ w, (if Antitone (μ w) then (δnh w.1 (μ w) : ℂ) * schur (μ w) (y w) else 0) := by
  obtain ⟨W', hW', rfl⟩ := hW
  rw [semilocalCharacter_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have := hW' w (gw w u) (μ w) (gw w k) (mem_semilocalIntegralGL_iff.1 hk w) (unitriangular_iff_components.1 hu w)
  rw [map_mul, map_mul, placeComponent_tA, this, placeComponent_val, superdiagonalSum_map₂]
theorem tensorCasselmanShalika_apply_tA {y : Ov v → Fin n → ℂ} {W : FnL n v} (hW : IsTensorCasselmanShalika ψ y W) (μ : LocalCocharacter n v) : W (tA μ) =
    ∏ w, (if Antitone (μ w) then (δnh w.1 (μ w) : ℂ) * schur (μ w) (y w) else 0) := by
  have := tensorCasselmanShalika_unipotent_torus_compact hW UniT.one μ (one_mem _)
  rwa [one_mul, mul_one, Units.val_one, superdiagonalSum_one, semilocalAddChar_zero₂, one_mul] at this
theorem tensorCasselmanShalika_whittaker (hI : IwasawaProperties n v) {y : Ov v → Fin n → ℂ} {W : FnL n v} (hW : IsTensorCasselmanShalika ψ y W) : WhL ψ W := by
  intro u hu a
  obtain ⟨u', μ, k, hk, hu', rfl⟩ := hI.1 a
  rw [← mul_assoc, ← mul_assoc, tensorCasselmanShalika_unipotent_torus_compact hW (hu.mul hu') μ hk, tensorCasselmanShalika_unipotent_torus_compact hW hu' μ hk,
    superdiagonalSum_mul hu hu', semilocalAddChar_add₂, mul_assoc]
theorem whL_rt_of_whL {W : FnL n v} (hW : WhL ψ W) (a : LocalSiegelLevi n v) : WhL ψ (rt a W) := fun u hu x => by
  simp only [rt, mul_assoc]; exact hW u hu _
theorem whittakerFunction_smul {W : FnL n v} (hW : WhL ψ W) (c : ℂ) : WhL ψ (c • W) := fun u hu x => by
  simp only [Pi.smul_apply, smul_eq_mul, hW u hu x]; ring
theorem sph_at {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (a : LocalSiegelLevi n v) (b) {k : LocalEvenUnitary n v}
    (hk : k ∈ EvenUnitaryIntegralPoints n v) : f (mH a * nH b * k) = ((abA a : ℂ) ^ ((0 : ℂ) + n / 2)) • rt a W := by
  rw [hf.1.2.1, hf.2 k hk]
theorem sphericalSection_levi_mul_integral {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (a : LocalSiegelLevi n v) {k : LocalEvenUnitary n v}
    (hk : k ∈ EvenUnitaryIntegralPoints n v) : f (mH a * k) 1 = (abA a : ℂ) ^ ((0 : ℂ) + n / 2) * W a := by
  have := sph_at hf a 0 hk
  rw [skewUnipotent_zero, mul_one] at this
  rw [this]; simp [rt]
theorem whittaker_sphericalSection_apply (hI : IwasawaProperties n v) {W : FnL n v} (hW : WhL ψ W) {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f)
    (h : LocalEvenUnitary n v) : WhL ψ (f h) := by
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 h
  rw [sph_at hf a b hk]
  exact whittakerFunction_smul (whL_rt_of_whL hW a) _
end UnitaryLift.UnramifiedZetaComputation₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.UnramifiedZetaComputation₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem kreal (μ : LocalCocharacter n v) : δHi μ * δG μ * abA (tA μ) ^ ((n : ℝ) / 2) * ∏ w, δnh w.1 (μ w) =
    residueCardAbove v ^ (∑ w, ∑ i, (-(1 / 2 : ℝ)) * μ w i) := by
  have Q := residueCardAbove_pos₂ v
  simp only [δHi, δG, δnh, absDet_torusElement, qv_placeOver_eq_qE, ← Real.rpow_intCast, ← Real.rpow_mul Q.le, ← Real.rpow_sum_of_pos Q,
    ← Real.rpow_add Q]
  congr 1
  push_cast
  simp only [Finset.sum_neg_distrib, neg_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  ring
theorem modulus_product_eq_prod_residueCard_cpow (μ : LocalCocharacter n v) : (δHi μ : ℂ) * δG μ * (abA (tA μ) : ℂ) ^ ((0 : ℂ) + n / 2) * ∏ w, (δnh w.1 (μ w) : ℂ) =
    ∏ w, ((residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)) ^ (∑ i, μ w i) := by
  have Q := residueCardAbove_pos₂ v
  have e : (0 : ℂ) + n / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_cpow (absDet_pos₃ _).le]
  have e2 : (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ) = ((residueCardAbove v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Q.le]; push_cast; ring_nf
  simp only [e2, ← Complex.ofReal_zpow, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  rw [kreal]
  congr 1
  simp only [← Real.rpow_intCast, ← Real.rpow_mul Q.le, ← Real.rpow_sum_of_pos Q]
  push_cast
  simp only [Finset.mul_sum]
end UnitaryLift.UnramifiedZetaComputation₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.UnramifiedZetaComputation₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem emb_mem_oddUnitaryIntegralPoints₂ {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) : emb k ∈ OddUnitaryIntegralPoints n v := by
  have h := mem_evenUnitaryIntegralPoints_iff.1 hk
  refine mem_oddUnitaryIntegralPoints_iff.2 ?_
  rintro (i | i) (j | j)
  · exact h i j
  · show ‖fromBlocks (mat k) 0 0 1 (.inl i) (.inr j)‖ ≤ 1
    simp
  · show ‖fromBlocks (mat k) 0 0 1 (.inr i) (.inl j)‖ ≤ 1
    simp
  · show ‖fromBlocks (mat k) 0 0 1 (.inr i) (.inr j)‖ ≤ 1
    simp
def UnitaryZetaIntegrand (W : LocalOddUnitary n v → ℂ) (f : LocalEvenUnitary n v → FnL n v) (h : LocalEvenUnitary n v) : ℂ := W (emb h) * f h 1
theorem Fz_smooth {W : LocalOddUnitary n v → ℂ} (hW : IsNormalizedSphericalOddUnitary W) {P s} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P s f) :
    IsLocallyConstant (UnitaryZetaIntegrand W f) := by
  refine FSmooth.isLocallyConstant (smooth_iff_exists_open_subgroup.2 ⟨EvenUnitaryIntegralPoints n v ⊓ stab f, isOpen_evenIntegralSubgroup.inter hf.2.2, fun j hj => ?_⟩)
  funext h
  have e1 := congrFun (hW.2 _ (emb_mem_oddUnitaryIntegralPoints₂ hj.1)) (emb h)
  have e2 := congrFun (mem_stab.1 hj.2) h
  simp only [rt] at e1 e2
  simp only [rt, UnitaryZetaIntegrand, map_mul, e1, e2]
theorem Fz_inv {W : LocalOddUnitary n v → ℂ} (hW : IsUnitaryWhittakerFunction ψ W) {P s} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P s f)
    (hw : ∀ h, WhL ψ (f h)) (x : LocalEvenUnitary n v) (hx : x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v)) (h : LocalEvenUnitary n v) : UnitaryZetaIntegrand W f (x * h) = UnitaryZetaIntegrand W f h := by
  obtain ⟨a, b, ha, rfl⟩ := evenUnipotent_eq_levi_mul_skew hx
  have e1 : whittakerArgument (emb (mH a * nH b)) = supA a.val := by
    rw [whittakerArg_emb₂, mat_mul]
    show supA (fromBlocks a.val 0 0 (a⁻¹).valᴴ * fromBlocks 1 b.1 0 1).toBlocks₁₁ = _
    simp [fromBlocks_multiply]
  have e2 := hw h a ha 1
  rw [mul_one] at e2
  simp only [UnitaryZetaIntegrand]
  rw [map_mul emb (mH a * nH b) h, hW _ (emb_mem_oddUnitaryBorelRadical₂ hx), e1, hf.2.1, absDet_eq_one_of_unitriangular ha]
  simp only [rt, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, Complex.one_cpow, one_mul, e2]
  have := semilocalAddChar_ne_zero (ψ := ψ) (supA a.val)
  field_simp
theorem unitaryZetaIntegrand_torus_mul_integral {W : LocalOddUnitary n v → ℂ} (hW : IsNormalizedSphericalOddUnitary W) {W' : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W' f) (μ : LocalCocharacter n v)
    {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) : UnitaryZetaIntegrand W f (mH (tA μ) * k) =
      W (mG (tA μ)) * ((abA (tA μ) : ℂ) ^ ((0 : ℂ) + n / 2) * W' (tA μ)) := by
  have e1 := congrFun (hW.2 _ (emb_mem_oddUnitaryIntegralPoints₂ hk)) (mG (tA μ))
  simp only [rt] at e1
  rw [UnitaryZetaIntegrand, map_mul, e1, sphericalSection_levi_mul_integral hf _ hk]
end UnitaryLift.UnramifiedZetaComputation₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.UnramifiedZetaComputation₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
def Tm (W : LocalOddUnitary n v → ℂ) (W' : FnL n v) (μ : LocalCocharacter n v) : ℂ :=
  (δHi μ : ℂ) * (W (mG (tA μ)) * ((abA (tA μ) : ℂ) ^ ((0 : ℂ) + n / 2) * W' (tA μ)))
theorem δHi_nonneg (μ : LocalCocharacter n v) : 0 ≤ δHi μ :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => zpow_nonneg (residueCard_pos₃ _).le _
theorem evenUnitaryZetaIntegral_eq_tsum (hI : IwasawaProperties n v) {W : LocalOddUnitary n v → ℂ} (hW : IsNormalizedSphericalOddUnitary W) (hWh : IsUnitaryWhittakerFunction ψ W) {y : Ov v → Fin n → ℂ}
    {W' : FnL n v} (hy : IsTensorCasselmanShalika ψ y W') {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W' f) :
    EvenUnitaryZetaIntegral W f = ∑' μ, Tm W W' μ ∧ zetaIntegrandNorm W f = ∑' μ, ‖Tm W W' μ‖ₑ := by
  have hw : ∀ h, WhL ψ (f h) := whittaker_sphericalSection_apply hI (tensorCasselmanShalika_whittaker hI hy) hf
  obtain ⟨h1, h2, -⟩ := hI.2.2.2.2 (UnitaryZetaIntegrand W f) (Fz_smooth hW hf.1) fun x hx h => Fz_inv hWh hf.1 hw x hx h
  have e : ∀ μ (k : EvenUnitaryIntegralPoints n v), UnitaryZetaIntegrand W f (mH (tA μ) * k.1) =
      W (mG (tA μ)) * ((abA (tA μ) : ℂ) ^ ((0 : ℂ) + n / 2) * W' (tA μ)) := fun μ k => unitaryZetaIntegrand_torus_mul_integral hW hf μ k.2
  refine ⟨(h2.trans ?_), (h1.trans ?_)⟩
  · refine tsum_congr fun μ => ?_
    simp only [e, integral_const, probReal_univ, one_smul, Tm]
  · refine tsum_congr fun μ => ?_
    simp only [e, lintegral_const, measure_univ, mul_one, Tm, enorm_mul]
    congr 1
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (δHi_nonneg μ)]
theorem tsum_enorm_lt {α : Type} {g : α → ℂ} (h : Summable g) : ∑' a, ‖g a‖ₑ < ⊤ := by
  have s := summable_norm_iff.2 h
  rw [show (fun a => ‖g a‖ₑ) = fun a => ENNReal.ofReal ‖g a‖ from funext fun a => (ofReal_norm_eq_enorm _).symm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s]
  exact ENNReal.ofReal_lt_top
def cE (v : V E) : ℂ := (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)
open Classical in
theorem zetaSummand_eq_mul_prod_schur {y : Ov v → Fin n → ℂ} {W' : FnL n v} (hy : IsTensorCasselmanShalika ψ y W') {W : LocalOddUnitary n v → ℂ} (X : LocalCocharacter n v → ℂ)
    (hX : ∀ μ, W (mG (tA μ)) = if IsDominantCocharacter μ then δG μ * X μ else 0) (μ : LocalCocharacter n v) :
    Tm W W' μ = if IsDominantCocharacter μ then X μ * ∏ w, schur (μ w) (fun i => cE v * y w i) else 0 := by
  rw [Tm, hX, tensorCasselmanShalika_apply_tA hy]
  split_ifs with h
  · have e : ∀ w, (if Antitone (μ w) then (δnh w.1 (μ w) : ℂ) * schur (μ w) (y w) else 0) =
        (δnh w.1 (μ w) : ℂ) * schur (μ w) (y w) := fun w => if_pos (h w).1
    have c0 : cE v ≠ 0 := by rw [cE, Ne, Complex.cpow_eq_zero_iff]; simp [(residueCardAbove_pos₂ v).ne']
    have k : (∏ w, cE v ^ ∑ i, μ w i) = _ := (modulus_product_eq_prod_residueCard_cpow μ).symm
    simp only [e, Finset.prod_mul_distrib, LC.schur_mul c0, k]
    ring
  · simp
end UnitaryLift.UnramifiedZetaComputation₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.LocalZetaIntegralConvergence
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnramifiedZetaComputation₂ (UnitaryZetaIntegrand δHi_nonneg kreal)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem order (n : ℕ) (v : V E) : ∃ (N : ℕ) (e : Fin N ≃ Ov v × Fin n), ∀ {D : ℕ}
    (U : Ov v → Fin n → Matrix (Fin D) (Fin D) ℂ) (a : Ov v → Fin n → ℕ),
    matrixPowerProduct U a = (List.ofFn fun j => U (e j).1 (e j).2 ^ a (e j).1 (e j).2).prod := by
  classical
  let L : List (Ov v) := (Finset.univ : Finset (Ov v)).toList
  let Ls : List (Ov v × Fin n) := L.flatMap fun w => List.ofFn fun i => (w, i)
  have nd : Ls.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun w _ => List.nodup_ofFn.2 fun i j h => (Prod.ext_iff.1 h).2, ?_⟩
    refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
    intro p hp hp'
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
    obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 hp'
    exact hab (Prod.ext_iff.1 hj).1.symm
  have mem : ∀ p, p ∈ Ls := fun p => List.mem_flatMap.2 ⟨p.1, by simp [L], (List.mem_ofFn' _ _).2 ⟨p.2, rfl⟩⟩
  refine ⟨Ls.length, List.Nodup.getEquivOfForallMemList Ls nd mem, fun {D} U a => ?_⟩
  have e1 : (List.ofFn fun j => U ((List.Nodup.getEquivOfForallMemList Ls nd mem) j).1
      ((List.Nodup.getEquivOfForallMemList Ls nd mem) j).2 ^ a ((List.Nodup.getEquivOfForallMemList Ls nd mem) j).1
      ((List.Nodup.getEquivOfForallMemList Ls nd mem) j).2) = Ls.map fun p => U p.1 p.2 ^ a p.1 p.2 := by
    conv_rhs => rw [← List.ofFn_get Ls, List.map_ofFn]
    rfl
  have e2 : ∀ L' : List (Ov v), ((L'.flatMap fun w => List.ofFn fun i => (w, i)).map
      fun p : Ov v × Fin n => U p.1 p.2 ^ a p.1 p.2).prod =
      (L'.map fun w => (List.ofFn fun i => U w i ^ a w i).prod).prod := fun L' => by
    induction L' with
    | nil => simp
    | cons w L' ih => simp [List.flatMap_cons, ih, List.map_ofFn, Function.comp_def]
  rw [e1, matrixPowerProduct]
  exact (e2 L).symm
def ex1 (ν : Fin n → ℤ) : ℝ := ∑ i : Fin n, (2 * ((n : ℝ) - i) - 1 - n / 2) * ν i
def ex (μ : LocalCocharacter n v) : ℝ := ∑ w, ex1 (μ w)
theorem kr (μ : LocalCocharacter n v) : residueCardAbove v ^ ex μ = δHi μ * abA (tA μ) ^ ((n : ℝ) / 2) := by
  have Q := residueCardAbove_pos₂ v
  simp only [δHi, absDet_torusElement, qv_placeOver_eq_qE, ex, ex1, ← Real.rpow_intCast, ← Real.rpow_mul Q.le, ← Real.rpow_sum_of_pos Q,
    ← Real.rpow_add Q]
  congr 1
  push_cast
  simp only [neg_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  ring
theorem kc (μ : LocalCocharacter n v) : ((residueCardAbove v ^ ex μ : ℝ) : ℂ) = δHi μ * (abA (tA μ) : ℂ) ^ ((0 : ℂ) + n / 2) := by
  have e : ((0 : ℂ) + n / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [kr, e, ← Complex.ofReal_cpow (absDet_pos₃ _).le, Complex.ofReal_mul]
theorem δ_all (μ : LocalCocharacter n v) : residueCardAbove v ^ ex μ * δG μ * ∏ w, δnh w.1 (μ w) = residueCardAbove v ^ (∑ w, ∑ i, (-(1 / 2 : ℝ)) * μ w i) := by
  rw [← kreal, kr]; ring
theorem modulusExponent_cumulative_eq_sum (c : ℕ) (a : Fin n → ℕ) :
    ex1 (cumulativeExponent c a) = ∑ i : Fin n, ((a i : ℝ) - c) * ex1 (om n (i + 1)) := by
  simp only [ex1, cumulativeExponent, om, Finset.mul_sum, Int.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici j)) fun i _ hi => ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : (j : ℕ) < i + 1 := Nat.lt_succ_of_le (Fin.le_def.1 (Finset.mem_Ici.1 hi))
    simp only [this, if_true]; push_cast; ring
  · have : ¬ (j : ℕ) < i + 1 := fun h => hi (Finset.mem_Ici.2 (Nat.le_of_lt_succ h))
    simp [this]
theorem modulusExponent_zero : ex1 (0 : Fin n → ℤ) = 0 := by simp [ex1]
open Classical in
theorem modulusExponent_fundamentalCoweight (w : Ov v) (i : ℕ) : ex (omV w n i) = ex1 (om n i) := by
  rw [ex, Finset.sum_eq_single w (fun u _ hu => by simp [omV, Pi.single_eq_of_ne hu, modulusExponent_zero]) (by simp)]
  simp [omV]
open Classical in
theorem prod_modulus_fundamentalCoweight (w : Ov v) (i : ℕ) : ∏ u, δnh u.1 (omV w n i u) = δnh w.1 (om n i) := by
  rw [Finset.prod_eq_single w (fun u _ hu => by simp [omV, Pi.single_eq_of_ne hu, δnh]) (by simp)]
  simp [omV]
open Classical in
theorem modulus_product_fundamentalCoweight (w : Ov v) (i : Fin n) : residueCardAbove v ^ ex1 (om n (i + 1)) * δG (omV w n (i + 1)) * δnh w.1 (om n (i + 1)) =
    residueCardAbove v ^ (-(1 / 2 : ℝ) * ((i : ℕ) + 1)) := by
  have := δ_all (omV w n (i + 1))
  rw [modulusExponent_fundamentalCoweight, prod_modulus_fundamentalCoweight, Finset.sum_eq_single w (fun u _ hu => by simp [omV, Pi.single_eq_of_ne hu]) (by simp)] at this
  rw [this, ← Finset.mul_sum]
  simp only [omV, Pi.single_eq_same, LC.sum_fundamentalCoweight₂]
theorem δnh_pos (w : Pl E) (ν : Fin n → ℤ) : 0 < δnh w ν := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (residueCard_pos₃ _) _
theorem δG_pos (μ : LocalCocharacter n v) : 0 < δG μ :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => zpow_pos (residueCard_pos₃ _) _
theorem sgn_sgn (𝔉 : FamilyOverPlaces n v) (du) (z : ZZ 𝔉) : sgn 𝔉 du (sgn 𝔉 du z) = z := by cases du <;> simp [sgn]
theorem laurent_comp_sgn₂ {𝔉 : FamilyOverPlaces n v} (du) {G : ZZ 𝔉 → ℂ} (h : Laurent (residueCardAbove v) G) :
    Laurent (residueCardAbove v) fun z => G (sgn 𝔉 du z) := by
  cases du
  · exact h
  · exact LC.laurent_comp_neg₂ (one_lt_placeResidueCard v) h
theorem red (hI : IwasawaProperties n v) {Z : Type} (G : Z → LocalEvenUnitary n v → ℂ) (J : Subgroup (LocalEvenUnitary n v)) (hJ : IsOpen (J : Set (LocalEvenUnitary n v)))
    (hG : ∀ z, ∀ j ∈ J, rt j (G z) = G z) (hN : ∀ z, ∀ x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ h, G z (x * h) = G z h) :
    ∃ (m : ℕ) (k : Fin m → EvenUnitaryIntegralPoints n v) (w : Fin m → ℂ), ∀ z,
      (∀ i, Summable fun μ => (δHi μ : ℂ) * G z (mH (tA μ) * (k i).1)) →
      doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) (G z) < ⊤ ∧
      doubleCosetIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) (G z) = ∑ i, w i * ∑' μ, (δHi μ : ℂ) * G z (mH (tA μ) * (k i).1) := by
  obtain ⟨m, k, w, h⟩ := LC.int_fin (normalizedHaar (EvenUnitaryIntegralPoints n v) Set.univ) (J.subgroupOf (EvenUnitaryIntegralPoints n v))
    (hJ.preimage continuous_subtype_val)
  refine ⟨m, k, w, fun z hs => ?_⟩
  have sm : FSmooth (G z) := smooth_iff_exists_open_subgroup.2 ⟨J, hJ, hG z⟩
  obtain ⟨e1, e2, -⟩ := hI.2.2.2.2 (G z) sm.isLocallyConstant (hN z)
  have h' := fun μ : LocalCocharacter n v => h (fun x => G z (mH (tA μ) * x.1)) fun x j hj => by
    have := congrFun (hG z j.1 hj) (mH (tA μ) * x.1)
    simpa [rt, mul_assoc] using this
  constructor
  · rw [e1]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun μ => ∑ i,
      ‖(δHi μ : ℂ) * G z (mH (tA μ) * (k i).1)‖ₑ) fun μ => ?_) ?_
    · refine (mul_le_mul_right (h' μ).2 _).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [enorm_mul, ← ofReal_norm (δHi μ : ℂ), Complex.norm_real, Real.norm_of_nonneg (δHi_nonneg μ)]
    · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine ENNReal.sum_lt_top.2 fun i _ => lt_top_iff_ne_top.2 ?_
      exact ENNReal.tsum_coe_ne_top_iff_summable_coe.2 (hs i).norm
  · rw [e2]
    simp only [fun μ => (h' μ).1, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun i _ => ((hs i).mul_left (w i)).congr fun μ => by ring]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← tsum_mul_left]; exact tsum_congr fun μ => by ring
theorem term {P} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P 0 f) (W : LocalOddUnitary n v → ℂ) (μ : LocalCocharacter n v) (k : LocalEvenUnitary n v) :
    (δHi μ : ℂ) * UnitaryZetaIntegrand W f (mH (tA μ) * k) = (residueCardAbove v ^ ex μ : ℝ) * W (emb (mH (tA μ) * k)) * f k (tA μ) := by
  have e := hf.2.1 (tA μ) 0 k
  rw [UnramifiedZetaComputation₂.skewUnipotent_zero, mul_one] at e
  rw [UnitaryZetaIntegrand, e, kc]
  simp [rt]
  ring
end UnitaryLift.LocalZetaIntegralConvergence
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
open scoped Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.LocalZetaIntegralConvergence
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open LC (kron_pow kron_ofFn kron_dot kron_sum IsLaurentMatrix)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem cumulativeCocharacter_inj (c : ℕ) : Function.Injective (cumulativeCocharacter (n := n) (v := v) c) := fun a a' h =>
  funext fun w => LC.cum_injective c (congrFun h w)
theorem core {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {𝔉 : FamilyOverPlaces n v} {θ : ℝ}
    (hG : StMatG ψ 𝒲) (hL : StMatL ψ 𝔉) (h1 : IsUnitaryWhittakerModel ψ 𝒲) (h2 : OddUnitaryExponentBound 𝒲 θ) {Λ} (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (du) {W}
    (hW : W ∈ 𝒲) (k : EvenUnitaryIntegralPoints n v) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ du) :
    let t := fun (z : ZZ 𝔉) (μ : LocalCocharacter n v) => ((residueCardAbove v ^ ex μ : ℝ) : ℂ) * W (emb (mH (tA μ) * k.1)) * F (sgn 𝔉 du z) (tA μ)
    ∃ P Q, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧ ∀ z ∈ shiftedOrthantTubeDomain _ θ, Q z ≠ 0 ∧ Summable (t z) ∧
      (∑' μ, t z μ) * Q z = P z := by
  intro t
  obtain ⟨⟨c1, hc1⟩, -⟩ := hG θ h1 h2 W hW
  obtain ⟨c2, hc2⟩ := hL Λ hΛ du F hF
  obtain ⟨D, U, l, u, -, hU, hW'⟩ := hc1 _ (le_max_left c1 c2)
  obtain ⟨D', U', l', u', -, L1, L2, L3, hU', hξ'⟩ := hc2 _ (le_max_right c1 c2)
  generalize max c1 c2 = c at *
  obtain ⟨N, e, he⟩ := order n v
  have q0 := residueCardAbove_pos₂ v
  have q1 := one_lt_placeResidueCard v
  let x : Ov v × Fin n → ℂ := fun p => (residueCardAbove v ^ ex1 (om n (p.2 + 1)) : ℝ)
  let C : ℂ := (residueCardAbove v ^ (∑ w : Ov v, ∑ i : Fin n, -(c : ℝ) * ex1 (om n (i + 1))) : ℝ)
  obtain ⟨P, Q, hP, hQ, H⟩ := LC.ser (q := residueCardAbove v) (φ := fun (_ : Fin N) (_ : ℕ) => (1 : ℂ)) (U := shiftedOrthantTubeDomain _ θ)
    (T := fun j z => x (e j) • U (e j).1 (e j).2 ⊗ₖ U' (e j).1 (e j).2 (sgn 𝔉 du z))
    (l := fun z p => (C * l p.1) * l' (sgn 𝔉 du z) p.2)
    (v := fun z p => u k p.1 * u' 1 (sgn 𝔉 du z) p.2) (fun j => ⟨0, 1, fun _ _ => rfl⟩)
    (fun j => IsLaurentMatrix.smul (Laurent.const _) fun p p' => (Laurent.const _).mul (laurent_comp_sgn₂ du (L1 _ _ p.2 p'.2)))
    (fun j => (Laurent.const _).mul (laurent_comp_sgn₂ du (L2 _)))
    (fun j => (Laurent.const _).mul (laurent_comp_sgn₂ du (L3 _ _))) (fun z hz j => by
      obtain ⟨η, η0, hη⟩ := Pi.exists_forall_pos_add_lt hz
      obtain ⟨w, i⟩ := e j
      have d0 := δnh_pos w.1 (om n (i + 1))
      have g0 := δG_pos (omV w n (i + 1))
      refine kron_sum _ _ _ (α := δG (omV w n (i + 1)) * qv w.1 ^ (((i : ℕ) + 1 : ℝ) * θ))
        (β := δnh w.1 (om n (i + 1)) * residueCardAbove v ^ (-(((i : ℕ) + 1 : ℝ) * (-1 / 2 + θ + η))))
        (mul_pos g0 (Real.rpow_pos_of_pos (residueCard_pos₃ _) _)) (mul_pos d0 (by positivity)) (hU w i) (fun e' he' => ?_) ?_
      · obtain ⟨I, hI, he''⟩ := hU' w i _ e' he'
        rw [qv_placeOver_eq_qE] at he''
        refine he''.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          q1.le (neg_le_neg ?_)) d0.le)
        rw [sgn_sgn]
        have := Finset.card_nsmul_le_sum I (fun a => (z ⟨if du then cO w else w, (𝔉 _).β.blk a⟩).re) (-1 / 2 + θ + η)
          fun a _ => (hη _).le
        rw [hI, nsmul_eq_mul] at this
        push_cast at this; exact this
      · have e2 := modulus_product_fundamentalCoweight w i
        simp only [x, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos q0 _).le, qv_placeOver_eq_qE]
        rw [show ∀ a b c d f : ℝ, a * (b * c) * (d * f) = a * b * d * c * f from fun a b c d f => by ring, e2,
          ← Real.rpow_add q0, ← Real.rpow_add q0]
        refine Real.rpow_lt_one_of_one_lt_of_neg q1 ?_
        have : (0 : ℝ) < (i : ℕ) + 1 := by positivity
        nlinarith [mul_pos this η0])
  refine ⟨P, Q, hP, hQ, fun z hz => ?_⟩
  obtain ⟨a1, a2, a3⟩ := H z hz
  let ab : (Fin N → ℕ) → Ov v → Fin n → ℕ := fun b w i => b (e.symm (w, i))
  have hab : ∀ b j, ab b (e j).1 (e j).2 = b j := fun b j => by simp [ab]
  have ab_inj : Function.Injective ab := fun b b' h => funext fun j => by rw [← hab b, ← hab b', h]
  have ab_surj : ∀ a, ∃ b, ab b = a := fun a => ⟨fun j => a (e j).1 (e j).2, by
    funext w i; simp [ab]⟩
  have z0 : ∀ μ ∉ Set.range (fun b => cumulativeCocharacter (v := v) c (ab b)), t z μ = 0 := fun μ hμ => by
    simp only [t]
    rw [(hW' k).2 μ fun a ha => by
      obtain ⟨b, rfl⟩ := ab_surj a
      exact hμ ⟨b, ha.symm⟩]
    simp
  have inj : Function.Injective fun b => cumulativeCocharacter (v := v) c (ab b) := fun b b' h => ab_inj (cumulativeCocharacter_inj c h)
  have e1 : ∀ b : Fin N → ℕ, (∏ j : Fin N, (1 : ℂ)) * ((fun p : Fin D × Fin D' => (C * l p.1) *
      l' (sgn 𝔉 du z) p.2) ⬝ᵥ (List.ofFn fun j => (x (e j) • U (e j).1 (e j).2 ⊗ₖ U' (e j).1 (e j).2 (sgn 𝔉 du z)) ^ b j).prod *ᵥ
      fun p => u k p.1 * u' 1 (sgn 𝔉 du z) p.2) = t z (cumulativeCocharacter c (ab b)) := fun b => by
    have b1 := (hξ' (sgn 𝔉 du z) 1) (ab b)
    rw [OneMemClass.coe_one, mul_one, he] at b1
    have b2 := (hW' k).1 (ab b)
    rw [he] at b2
    simp only [hab] at b1 b2
    have b3 : ((residueCardAbove v ^ ex (cumulativeCocharacter c (ab b)) : ℝ) : ℂ) = C * ∏ j, x (e j) ^ b j := by
      simp only [C, x, ← Complex.ofReal_pow, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
        ← Real.rpow_mul_natCast q0.le, ← Real.rpow_sum_of_pos q0, ← Real.rpow_add q0]
      refine congrArg _ (congrArg _ ?_)
      have : ∑ j, ex1 (om n ((e j).2 + 1)) * (b j : ℝ) =
          ∑ w : Ov v, ∑ i : Fin n, ex1 (om n (i + 1)) * (ab b w i : ℝ) := by
        rw [← Fintype.sum_prod_type' (f := fun (w : Ov v) (i : Fin n) => ex1 (om n (i + 1)) * (ab b w i : ℝ)),
          ← e.sum_comp]
        exact Finset.sum_congr rfl fun j _ => by rw [hab]
      rw [this, ← Finset.sum_add_distrib]
      simp only [ex, cumulativeCocharacter, modulusExponent_cumulative_eq_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [t, smul_pow, kron_pow, ofFn_smul, kron_ofFn, smul_mulVec, dotProduct_smul]
    have : ∀ y, (fun j => C * l j) ⬝ᵥ y = C * (l ⬝ᵥ y) := fun y => smul_dotProduct C l y
    rw [kron_dot _ _ (fun j => C * l j), ← b1, this, ← b2, b3, smul_eq_mul]
    simp only [Finset.prod_const_one, one_mul]; ring
  simp only [e1] at a2 a3
  refine ⟨a1, ?_, ?_⟩
  · exact (inj.summable_iff z0).1 a2
  · rw [← a3, inj.tsum_eq (Function.support_subset_iff'.2 z0)]
end UnitaryLift.LocalZetaIntegralConvergence
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.LocalZetaIntegralConvergence
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem summable_pi_prod {ι X : Type} [Fintype ι] {g : X → ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : Summable g) :
    Summable fun x : ι → X => ∏ i, g (x i) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' x, g x) (fun x => Finset.prod_nonneg fun i _ => h0 _) fun S => ?_
  have e : S ⊆ Fintype.piFinset fun i => S.image fun x => x i := fun x hx =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem (fun x : ι → X => x i) hx
  refine (Finset.sum_le_sum_of_subset_of_nonneg e fun x _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun x _ => h0 x) fun i _ => hg.sum_le_tsum _ fun x _ => h0 x
theorem one_add_sum_le {ι : Type} (s : Finset ι) {a : ι → ℝ} (h : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have p : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => h i
    nlinarith [h i, mul_nonneg (h i) p]
def pI (𝔉 : FamilyOverPlaces n v) (du : Bool) (w : Ov v) (i : Fin n) : FamilyBlockIndex 𝔉 := ⟨if du then cO w else w, (𝔉 _).β.blk i⟩
theorem exists_satakeParameter_eq_mul_cpow (𝔉 : FamilyOverPlaces n v) {χ : ZZ 𝔉} (hχ : ∀ j, ‖χ j‖ = 1) (du : Bool) (w : Ov v) (i : Fin n) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z, yS 𝔉 du χ (sgn 𝔉 du z) w i = c * (residueCardAbove v : ℂ) ^ (-z (pI 𝔉 du w i)) := by
  cases du
  · exact ⟨χ ⟨w, (𝔉 w).β.blk i⟩, hχ _, fun z => by simp [yS, sgn, yV, Fam.y, zc, pI, qv_placeOver_eq_qE]⟩
  · refine ⟨(χ ⟨cO w, (𝔉 _).β.blk i⟩)⁻¹, by simp [hχ], fun z => ?_⟩
    have h := qv_placeOver_eq_qE (cO w)
    simp only [cO] at h
    simp [yS, sgn, yV, yD, Fam.y, zc, pI, h, Complex.cpow_neg, mul_comm]
theorem ly {σ : Type} [Fintype σ] (p : σ) {c : ℂ} (hc : c ≠ 0) {q : ℝ} (hq : 1 < q) :
    Laurent q (fun z : σ → ℂ => c * (q : ℂ) ^ (-z p)) ∧ Laurent q fun z : σ → ℂ => (c * (q : ℂ) ^ (-z p))⁻¹ := by
  constructor
  · exact (Laurent.const _).mul (by simpa [powerPoint, Complex.cpow_neg] using Laurent.inv_var hq p)
  · simpa [powerPoint, Complex.cpow_neg, mul_comm] using (Laurent.poly (q := q) (MvPolynomial.X p)).mul (Laurent.const c⁻¹)
theorem cont_term (𝔉 : FamilyOverPlaces n v) {χ : ZZ 𝔉} (hχ : ∀ j, ‖χ j‖ = 1) (du : Bool) (w : Ov v) (ν : Fin n → ℤ) :
    Continuous fun z => schur ν (yS 𝔉 du χ (sgn 𝔉 du z) w) := by
  choose c hc h using exists_satakeParameter_eq_mul_cpow 𝔉 hχ du w
  have c0 : ∀ i, c i ≠ 0 := fun i h0 => by simpa [h0] using hc i
  have e : (fun z => schur ν (yS 𝔉 du χ (sgn 𝔉 du z) w)) =
      fun z => schur ν fun i => c i * (residueCardAbove v : ℂ) ^ (-z (pI 𝔉 du w i)) :=
    funext fun z => congrArg _ (funext fun i => h i z)
  rw [e]
  exact (LC.laurent_schur (fun i => (ly _ (c0 i) (one_lt_placeResidueCard v)).1) (fun i => (ly _ (c0 i) (one_lt_placeResidueCard v)).2) ν).cont (one_lt_placeResidueCard v)
theorem bd {m : ℕ} {𝒲 : Submodule ℂ (LocalOddUnitary (m + 1) v → ℂ)} {𝔉 : FamilyOverPlaces (m + 1) v} {θ : ℝ}
    (hG : StMatG ψ 𝒲) (h1 : IsUnitaryWhittakerModel ψ 𝒲) (h2 : OddUnitaryExponentBound 𝒲 θ) {χ : ZZ 𝔉} (hχ : ∀ j, ‖χ j‖ = 1) (du : Bool)
    {W' : ZZ 𝔉 → FnL (m + 1) v} (hW' : ∀ z, IsTensorCasselmanShalika ψ (yS 𝔉 du χ z) (W' z)) {W} (hW : W ∈ 𝒲)
    (k : EvenUnitaryIntegralPoints (m + 1) v) {η : ℝ} (hη : 0 < η) (Y : ℝ) :
    ∃ u : LocalCocharacter (m + 1) v → ℝ, Summable u ∧ ∀ μ, ∀ z : ZZ 𝔉, (∀ j, (z j).re + 1 / 2 - θ ∈ Set.Ioo η Y) →
      ‖((residueCardAbove v ^ ex μ : ℝ) : ℂ) * W (emb (mH (tA μ) * k.1)) * W' (sgn 𝔉 du z) (tA μ)‖ ≤ u μ := by
  obtain ⟨-, C, c, D, hC⟩ := hG θ h1 h2 W hW
  obtain ⟨u, hu, hu'⟩ := coneSum m (D + 2 * (m + 1) * (m + 1)) c (residueCardAbove v) η Y (one_lt_placeResidueCard v) hη
  have q0 := residueCardAbove_pos₂ v
  refine ⟨fun μ => |C| * ∏ w, |u (μ w)|, (summable_pi_prod (fun _ => abs_nonneg _) hu.abs).mul_left _,
    fun μ z hz => ?_⟩
  obtain ⟨s, b⟩ := hC μ k.1 k.2
  by_cases h0 : W (emb (mH (tA μ) * k.1)) = 0
  · simp only [h0, mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  rw [UnramifiedZetaComputation₂.tensorCasselmanShalika_apply_tA (hW' _)]
  by_cases hA : ∀ w, Antitone (μ w)
  swap
  · obtain ⟨w, hw⟩ := not_forall.1 hA
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (if_neg hw)]
    simp only [mul_zero, norm_zero]
    exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  simp only [if_pos (hA _)]
  set y := fun w => yS 𝔉 du χ (sgn 𝔉 du z) w with hy
  set r : Ov v → Fin (m + 1) → ℝ := fun w i => (z (pI 𝔉 du w i)).re with hr
  have ny : ∀ w i, ‖y w i‖ = residueCardAbove v ^ (-r w i) := fun w i => by
    obtain ⟨c', h1', h2'⟩ := exists_satakeParameter_eq_mul_cpow 𝔉 hχ du w i
    simp only [hy, hr]
    rw [h2', norm_mul, h1', one_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
  have hπ := fun w => WhittakerFunctionals.inSchurBd (m + 1) (μ w) (y w) (hA w)
    fun i => norm_pos_iff.1 (by rw [ny]; positivity)
  choose π hπ using hπ
  have U := fun w => hu' (μ w) (fun i => (s h0 w).2 _ _ (by simp))
    (by rw [← LC.lastZ_eq_apply_last m (μ w)]; exact (s h0 w).1) (fun i => r w i + 1 / 2 - θ)
    (fun i => ⟨(hz _).1.le, (hz _).2.le⟩) (π w)
  set Sw : Ov v → ℝ := fun w => 1 + ∑ i, |(μ w i : ℝ)| with hSw
  have S1 : ∀ w, 1 ≤ Sw w := fun w => by
    have : 0 ≤ ∑ i, |(μ w i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [hSw]; linarith
  set S : ℝ := 1 + ∑ w, ∑ i, |(μ w i : ℝ)| with hS
  have S0 : 0 ≤ S := by
    have : 0 ≤ ∑ w, ∑ i, |(μ w i : ℝ)| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [hS]; linarith
  have SS : S ^ D ≤ ∏ w, Sw w ^ D := by
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ S0 (one_add_sum_le _ fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _) _
  set Tw : Ov v → ℝ := fun w => residueCardAbove v ^ (∑ i, (θ - 1 / 2) * (μ w i : ℝ)) with hTw
  set Yw : Ov v → ℝ := fun w => ∏ i, ‖y w (π w i)‖ ^ μ w i with hYw
  set Pw : Ov v → ℝ := fun w => ∏ i, ∏ j ∈ Finset.Ioi i, (1 + (μ w i : ℝ) - μ w j) with hPw
  have T0 : ∀ w, 0 < Tw w := fun w => by simp only [hTw]; positivity
  have Y0 : ∀ w, 0 < Yw w := fun w => Finset.prod_pos fun i _ => zpow_pos (by rw [ny]; positivity) _
  have P0 : ∀ w, 0 ≤ Pw w := fun w => Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj => by
    have : (μ w j : ℝ) ≤ μ w i := by exact_mod_cast hA w (Finset.mem_Ioi.1 hj).le
    linarith
  have hT : residueCardAbove v ^ ex μ * δG μ * (∏ w, δnh w.1 (μ w)) * residueCardAbove v ^ (θ * ∑ w, ∑ i, (μ w i : ℝ)) = ∏ w, Tw w := by
    rw [δ_all, ← Real.rpow_add q0]
    simp only [hTw]
    rw [← Real.rpow_sum_of_pos q0]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hY : ∀ w, Tw w * Yw w = ∏ i, (residueCardAbove v ^ (-μ w i : ℝ)) ^ (r w (π w i) + 1 / 2 - θ) := fun w => by
    simp only [hTw, hYw, ny]
    rw [Real.rpow_sum_of_pos q0, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_intCast, ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
    congr 1; push_cast; ring
  have hw : ∀ w, Tw w * Sw w ^ D * (Pw w * Yw w) ≤ |u (μ w)| := fun w => by
    have p1 : Pw w ≤ Sw w ^ (2 * (m + 1) * (m + 1)) := LC.poly_le (μ w) (hA w)
    refine le_trans ?_ ((U w).trans (le_abs_self _))
    rw [← hY w, pow_add]
    have s0 : 0 ≤ Sw w := zero_le_one.trans (S1 w)
    have := mul_le_mul_of_nonneg_left p1 (mul_nonneg (mul_nonneg (T0 w).le (pow_nonneg s0 D)) (Y0 w).le)
    calc _ = Tw w * Sw w ^ D * Yw w * Pw w := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have bW : ‖W (emb (mH (tA μ) * k.1))‖ ≤ |C| * (δG μ * residueCardAbove v ^ (θ * ∑ w, ∑ i, (μ w i : ℝ)) * S ^ D) := by
    refine b.trans ?_
    have : 0 ≤ δG μ * residueCardAbove v ^ (θ * ∑ w, ∑ i, (μ w i : ℝ)) * S ^ D :=
      mul_nonneg (mul_nonneg (δG_pos μ).le (Real.rpow_pos_of_pos q0 _).le) (pow_nonneg S0 _)
    calc _ = C * (δG μ * residueCardAbove v ^ (θ * ∑ w, ∑ i, (μ w i : ℝ)) * S ^ D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C) this
  have nz : ∀ w, ‖(δnh w.1 (μ w) : ℂ) * schur (μ w) (yS 𝔉 du χ (sgn 𝔉 du z) w)‖ ≤ δnh w.1 (μ w) * (Pw w * Yw w) := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (δnh_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (hπ w) (δnh_pos _ _).le
  have PY : ∀ w, 0 ≤ Pw w * Yw w := fun w => mul_nonneg (P0 w) (Y0 w).le
  rw [norm_mul, norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos q0 _).le]
  calc _ ≤ residueCardAbove v ^ ex μ * (|C| * (δG μ * residueCardAbove v ^ (θ * ∑ w, ∑ i, (μ w i : ℝ)) * S ^ D)) *
        ∏ w, (δnh w.1 (μ w) * (Pw w * Yw w)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left bW (Real.rpow_pos_of_pos q0 _).le)
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => nz w)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (Real.rpow_pos_of_pos q0 _).le (mul_nonneg (abs_nonneg _)
            (mul_nonneg (mul_nonneg (δG_pos μ).le (Real.rpow_pos_of_pos q0 _).le) (pow_nonneg S0 _))))
    _ = |C| * ((residueCardAbove v ^ ex μ * δG μ * (∏ w, δnh w.1 (μ w)) * residueCardAbove v ^ (θ * ∑ w, ∑ i, (μ w i : ℝ))) * S ^ D *
        ∏ w, (Pw w * Yw w)) := by rw [Finset.prod_mul_distrib (f := fun w : Ov v => δnh w.1 (μ w))]; ring
    _ = |C| * ((∏ w, Tw w) * S ^ D * ∏ w, (Pw w * Yw w)) := by rw [hT]
    _ ≤ |C| * ((∏ w, Tw w) * (∏ w, Sw w ^ D) * ∏ w, (Pw w * Yw w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left SS
          (Finset.prod_nonneg fun w _ => (T0 w).le)) (Finset.prod_nonneg fun w _ => PY w)) (abs_nonneg _)
    _ = |C| * ∏ w, (Tw w * Sw w ^ D * (Pw w * Yw w)) := by simp only [Finset.prod_mul_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun w _ => mul_nonneg (mul_nonneg (T0 w).le
        (pow_nonneg (zero_le_one.trans (S1 w)) _)) (PY w)) fun w _ => hw w) (abs_nonneg _)
end UnitaryLift.LocalZetaIntegralConvergence
end
end
