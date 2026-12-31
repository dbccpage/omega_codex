import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
section
open MeasureTheory Matrix Topology
open scoped MatrixOrder ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
theorem polar (hS : IsHermitianInvolution S) (g : UC S) : ∃ p k : UC S, (mat p)ᴴ = mat p ∧ k ∈ RealUnitaryMaximalCompact S ∧ g = p * k := by
  have hP : 0 ≤ mat g * (mat g)ᴴ := (posSemidef_self_mul_conjTranspose _).nonneg
  obtain ⟨p, p0, pp⟩ : ∃ p : Matrix ι ι ℂ, 0 ≤ p ∧ p * p = mat g * (mat g)ᴴ :=
    ⟨CFC.sqrt _, CFC.sqrt_nonneg _, CFC.sqrt_mul_sqrt_self _ hP⟩
  have ph : pᴴ = p := (nonneg_iff_posSemidef.1 p0).1
  have q0 : 0 ≤ S * p * S := by
    have := (nonneg_iff_posSemidef.1 p0).mul_mul_conjTranspose_same S
    rw [hS.h] at this; exact this.nonneg
  have i1 : (mat g)ᴴ * (S * mat g * S) = 1 := by
    have := congrArg conjTranspose (mat_inv_mul g)
    rwa [mat_inv hS, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hS.h, conjTranspose_one,
      conjTranspose_conjTranspose, ← Matrix.mul_assoc S] at this
  have e : (p * p) * (S * (p * p) * S) = 1 := by
    calc _ = mat g * ((mat g)ᴴ * (S * mat g * S)) * (S * (mat g)ᴴ * S) := by
          rw [pp]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S S, hS.2, Matrix.one_mul]
      _ = 1 := by rw [i1, Matrix.mul_one, ← mat_inv hS, mat_mul_inv]
  let r := p * (S * (p * p) * S)
  have pr : p * r = 1 := by rw [← e]; simp only [r, Matrix.mul_assoc]
  have rp : r * p = 1 := mul_eq_one_comm.1 pr
  have rh : rᴴ = r := by
    have := congrArg conjTranspose pr
    rw [conjTranspose_mul, ph, conjTranspose_one] at this
    rw [← Matrix.mul_one rᴴ, ← pr, ← Matrix.mul_assoc, this, Matrix.one_mul]
  have r0 : 0 ≤ r := by
    have := (nonneg_iff_posSemidef.1 p0).mul_mul_conjTranspose_same r
    rw [rp, Matrix.one_mul, rh] at this; exact this.nonneg
  have e2 : S * p * S = r := by
    rw [← CFC.sq_eq_sq_iff _ _ q0 r0, sq, sq]
    calc _ = r * (r * p) * p * (S * p * (S * S) * p * S) := by
          rw [rp, Matrix.mul_one, rp, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = r * r * ((p * p) * (S * (p * p) * S)) := by rw [hS.2]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = _ := by rw [e, Matrix.mul_one]
  have pm : p * S * pᴴ = S := by
    calc _ = p * (S * p * S) * S := by rw [ph]; simp only [Matrix.mul_assoc, hS.2, Matrix.mul_one]
      _ = S := by rw [e2, pr, Matrix.one_mul]
  refine ⟨mkU hS p pm, (mkU hS p pm)⁻¹ * g, ph, mem_realUnitaryMaximalCompact.2 ?_, by simp⟩
  have : mat (mkU hS p pm)⁻¹ = r := by rw [mat_inv hS, mat_mkU, ph, e2]
  rw [mat_mul, this, conjTranspose_mul, rh]
  calc _ = r * (mat g * (mat g)ᴴ) * r := by simp only [Matrix.mul_assoc]
    _ = (r * p) * (p * r) := by rw [← pp]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [rp, pr, Matrix.one_mul]
theorem unimod (hS : IsHermitianInvolution S) (μ : Measure (UC S)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  refine right_of_mod μ fun g => ?_
  obtain ⟨p, k, hp, hk, rfl⟩ := polar hS g
  let s := mkU hS S (by rw [hS.2, Matrix.one_mul, hS.h])
  have hs : s ∈ RealUnitaryMaximalCompact S := mem_realUnitaryMaximalCompact.2 (by rw [mat_mkU, hS.h, hS.2])
  have e : p * (s * p * s) = 1 := by
    have : s * p * s = p⁻¹ := mat_inj (by rw [mat_inv hS, hp]; rfl)
    rw [this, mul_inv_cancel]
  have := congrArg Measure.modularCharacter e
  rw [map_mul, map_mul, map_mul, WhittakerFunctionals.mod_compact (isCompact_realUnitaryMaximalCompact hS) hs, map_one, one_mul, mul_one, ← sq,
    pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at this
  rw [map_mul, this, WhittakerFunctionals.mod_compact (isCompact_realUnitaryMaximalCompact hS) hk, one_mul]
section vol
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {j : H →* UC S} (ν : Measure H) [ν.IsHaarMeasure]
theorem vol_ball (hS : IsHermitianInvolution S) (hj : IsClosedEmbedding j) : ∃ c : ℝ, 0 ≤ c ∧ ∀ M : ℕ, 1 ≤ M →
    ν.real {h | nrm (j h) ≤ M} ≤ c * (M : ℝ) ^ (4 * Fintype.card ι ^ 2) := by
  classical
  let Ω := j ⁻¹' {g | nrm g ≤ 1 + (n1 (1 : Matrix ι ι ℂ) + cS S * ((Fintype.card ι : ℝ) ^ 2 * 2))}
  have hΩ : ν Ω ≠ ⊤ := (hj.isCompact_preimage (ball_compact hS _)).measure_lt_top.ne
  refine ⟨ν.real Ω * 3 ^ (2 * Fintype.card ι ^ 2), by positivity, fun M hM => ?_⟩
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let x : H → (ι × ι) × Bool → ℝ := fun h p =>
    if p.2 then (mat (j h) p.1.1 p.1.2).re else (mat (j h) p.1.1 p.1.2).im
  let T := Fintype.piFinset fun _ : (ι × ι) × Bool => Finset.Icc (-((M : ℤ) * M)) (M * M)
  let A := fun z : (ι × ι) × Bool → ℤ => {h | nrm (j h) ≤ M ∧ (fun p => ⌊M * x h p⌋) = z}
  have hA : ∀ z, ν (A z) ≤ ν Ω := fun z => by
    rcases (A z).eq_empty_or_nonempty with e | ⟨h0, a0, b0⟩
    · simp [e]
    rw [← measure_preimage_mul ν h0⁻¹ Ω]
    refine measure_mono fun h ⟨_, b⟩ => ?_
    have d : ∀ p, |x h p - x h0 p| ≤ 1 / M := fun p => by
      have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (b.trans b0.symm) p)
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith)] at this
      rw [le_div_iff₀ (by linarith)]; linarith
    have d2 : n1 (mat (j h) - mat (j h0)) ≤ (Fintype.card ι : ℝ) ^ 2 * (2 / M) := n1_le fun a b => by
      have h1 := d ((a, b), true); have h2 := d ((a, b), false)
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [x, if_true, Bool.false_eq_true, if_false] at h1 h2
      rw [Matrix.sub_apply, Complex.sub_re, Complex.sub_im, show (2 : ℝ) / M = 1 / M + 1 / M by ring]; linarith
    have e : mat (j (h0⁻¹ * h)) = 1 + mat (j h0)⁻¹ * (mat (j h) - mat (j h0)) := by
      rw [map_mul, map_inv, mat_mul, Matrix.mul_sub, mat_inv_mul]; abel
    have i : n1 (mat (j h0)⁻¹) ≤ cS S * M := by
      have := nrm_inv hS (j h0)
      have := mul_le_mul_of_nonneg_left a0 (zero_le_one.trans (one_le_cS (S := S)))
      have := nrm_eq (j h0)⁻¹; linarith
    show 1 + n1 _ ≤ _
    rw [e]
    refine add_le_add_right ((n1_add _ _).trans (add_le_add_right ((n1_mul _ _).trans ?_) _)) _
    refine (mul_le_mul i d2 (n1_nonneg _) (by have := one_le_cS (S := S); positivity)).trans_eq ?_
    field_simp
  have sub : {h | nrm (j h) ≤ M} ⊆ ⋃ z ∈ T, A z := fun h hh => by
    refine Set.mem_biUnion (x := fun p => ⌊M * x h p⌋) (Fintype.mem_piFinset.2 fun p => ?_) ⟨hh, rfl⟩
    have : |x h p| ≤ M := by
      have := le_n1 (mat (j h)) p.1.1 p.1.2
      have := nrm_eq (j h)
      have hh : nrm (j h) ≤ M := hh
      have := Complex.abs_re_le_norm (mat (j h) p.1.1 p.1.2)
      have := Complex.abs_im_le_norm (mat (j h) p.1.1 p.1.2)
      simp only [x]; split_ifs <;> linarith
    rw [abs_le] at this
    rw [Finset.mem_Icc, Int.le_floor, Int.floor_le_iff]
    push_cast; constructor <;> nlinarith
  have b : ν {h | nrm (j h) ≤ M} ≤ T.card * ν Ω :=
    (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun z _ => hA z).trans_eq (nsmul_eq_mul _ _)))
  have b2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hΩ) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at b2
  have c : (T.card : ℝ) ≤ (3 * M ^ 2) ^ (2 * Fintype.card ι ^ 2) := by
    have : (M * M + 1 - -((M : ℤ) * M)).toNat = 2 * (M * M) + 1 := by
      rw [← Nat.cast_mul]; omega
    simp only [T, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, this, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    rw [show Fintype.card ι * Fintype.card ι * 2 = 2 * Fintype.card ι ^ 2 by ring]
    push_cast; gcongr; nlinarith
  refine b2.trans ((mul_le_mul_of_nonneg_right c ENNReal.toReal_nonneg).trans_eq ?_)
  rw [mul_pow, ← pow_mul, show 2 * (2 * Fintype.card ι ^ 2) = 4 * Fintype.card ι ^ 2 by ring, Measure.real]; ring
theorem vol_int (hS : IsHermitianInvolution S) (hj : IsClosedEmbedding j) {κ : ℝ} (hκ : 4 * (Fintype.card ι : ℝ) ^ 2 + 1 ≤ κ) :
    Integrable (fun h => nrm (j h) ^ (-κ)) ν := by
  obtain ⟨c, c0, hc⟩ := vol_ball ν hS hj
  have := hj.isEmbedding.t2Space
  have ct : Continuous fun h => nrm (j h) ^ (-κ) :=
    (nrm_cont.comp hj.continuous).rpow_const fun h => .inl (nrm_pos _).ne'
  let A := fun n : ℕ => {h | (2 : ℝ) ^ n ≤ nrm (j h) ∧ nrm (j h) ≤ (2 ^ (n + 1) : ℕ)}
  have sub : ∀ n, A n ⊆ j ⁻¹' {g | nrm g ≤ (2 ^ (n + 1) : ℕ)} := fun n h hh => hh.2
  have U : ⋃ n, A n = Set.univ := Set.eq_univ_of_forall fun h => by
    obtain ⟨n, a, b⟩ := exists_nat_pow_near (one_le_nrm (j h)) one_lt_two
    exact Set.mem_iUnion.2 ⟨n, a, by exact_mod_cast b.le⟩
  have cp := fun R => hj.isCompact_preimage (ball_compact hS R)
  rw [← integrableOn_univ, ← U]
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun n => (ct.continuousOn.integrableOn_compact (cp _)).mono_set (sub n)) ?_
  set d := 4 * Fintype.card ι ^ 2
  refine .of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_geometric_two).mul_left (c * 2 ^ d))
  have fin : ν (A n) < ⊤ := (measure_mono (sub n)).trans_lt (cp _).measure_lt_top
  have := norm_setIntegral_le_of_norm_le_const (f := fun h => ‖nrm (j h) ^ (-κ)‖) (C := ((2 : ℝ) ^ n)⁻¹ ^ (d + 1)) fin
    fun h hh => by
      rw [norm_norm, Real.norm_of_nonneg (Real.rpow_nonneg (nrm_pos _).le _)]
      refine (Real.rpow_le_rpow_of_exponent_le (one_le_nrm _) (neg_le_neg (a := ((d + 1 : ℕ) : ℝ))
        (by simp only [d]; push_cast; exact hκ))).trans ?_
      rw [Real.rpow_neg (nrm_pos _).le, Real.rpow_natCast, inv_pow]
      have := hh.1
      gcongr
  refine (le_abs_self _).trans (this.trans ?_)
  have h2 := (measureReal_mono (sub n) (cp _).measure_lt_top.ne).trans (hc (2 ^ (n + 1)) Nat.one_le_two_pow)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  push_cast
  rw [pow_succ (2 : ℝ) n, mul_pow, pow_succ, one_div, inv_pow (2 : ℝ) n, inv_pow]; field_simp
end vol
theorem integrable_nrm_rpow_neg (hS : IsHermitianInvolution S) (μ : Measure (UC S)) [μ.IsHaarMeasure] {κ : ℝ}
    (hκ : 4 * (Fintype.card ι : ℝ) ^ 2 + 1 ≤ κ) : Integrable (fun h => nrm h ^ (-κ)) μ :=
  vol_int (j := MonoidHom.id _) μ hS .id hκ
theorem stVol : StVol := fun _ _ _ _ hS => ⟨isCompact_realUnitaryMaximalCompact hS, fun μ _ => unimod hS μ,
  fun H hH ν _ _ hκ => vol_int (j := H.subtype) ν hS hH.isClosedEmbedding_subtypeVal hκ⟩
end UnitaryWhittaker
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer
variable {κ : Type} [Fintype κ] [DecidableEq κ] (O : OscillatorRepresentation κ)
theorem hSJ : IsHermitianInvolution (SplitHermitianForm₃ κ) := by
  constructor
  · simp [IsHermitian, SplitHermitianForm₃, fromBlocks_conjTranspose]
  · simp [SplitHermitianForm₃, fromBlocks_multiply, smul_smul]
theorem inv_blk (g : UC (SplitHermitianForm₃ κ)) : mat g⁻¹ = fromBlocks (mat g).toBlocks₂₂ᴴ (-(mat g).toBlocks₁₂ᴴ)
    (-(mat g).toBlocks₂₁ᴴ) (mat g).toBlocks₁₁ᴴ := by
  rw [mat_inv hSJ]
  conv_lhs => rw [← fromBlocks_toBlocks (mat g), fromBlocks_conjTranspose]
  simp [SplitHermitianForm₃, fromBlocks_multiply, smul_smul]
theorem inHermitianUpperHalfSpace_I_smul_diagonal {d : κ → ℝ} (h : ∀ i, 0 < d i) : InHermitianUpperHalfSpace (Complex.I • diagonal fun i => (d i : ℂ)) := by
  have : (2 * Complex.I)⁻¹ • (Complex.I • (diagonal fun i => (d i : ℂ)) - (Complex.I • diagonal fun i => (d i : ℂ))ᴴ) =
      diagonal fun i => (d i : ℂ) := by
    ext i j
    by_cases e : i = j
    · subst e; simp; field_simp; ring_nf; rw [Complex.I_sq]; ring
    · simp [e, Ne.symm e]
  rw [InHermitianUpperHalfSpace, this]
  exact PosDef.diagonal fun i => by exact_mod_cast h i
theorem Hp_I : InHermitianUpperHalfSpace (Complex.I • (1 : Matrix κ κ ℂ)) := by simpa using inHermitianUpperHalfSpace_I_smul_diagonal (κ := κ) (d := 1) fun _ => one_pos
def gaussianVector {Z : Matrix κ κ ℂ} (h : InHermitianUpperHalfSpace Z) : PolynomialGaussianSpace κ := ⟨gam Z, Submodule.subset_span ⟨1, Z, h, by simp⟩⟩
variable (κ) in
def g0 : PolynomialGaussianSpace κ := gaussianVector Hp_I
theorem g0_mem : g0 κ ∈ GaussianGeneratedSubmodule O := Submodule.mem_sInf.2 fun _ h => h.1 _ rfl
theorem a_mem (I) {f} (h : f ∈ GaussianGeneratedSubmodule O) : O.a I f ∈ GaussianGeneratedSubmodule O :=
  Submodule.mem_sInf.2 fun _ w => (w.2 I f (Submodule.mem_sInf.1 h _ w)).1
theorem b_mem (I) {f} (h : f ∈ GaussianGeneratedSubmodule O) : O.b I f ∈ GaussianGeneratedSubmodule O :=
  Submodule.mem_sInf.2 fun _ w => (w.2 I f (Submodule.mem_sInf.1 h _ w)).2
theorem g0_ne (g x) : (O.Ω g (g0 κ)).1 x ≠ 0 := by
  obtain ⟨a, -, c⟩ := O.Ωγ g _ (g0 κ) Hp_I rfl
  rw [c, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero a.ne_zero) (Complex.exp_ne_zero _)
variable (z : κ → Prop) [DecidablePred z]
def LowerLeftColumnsVanish (g : UC (SplitHermitianForm₃ κ)) : Prop := ∀ j i, z i → mat g (.inr j) (.inl i) = 0
def pz (g : UC (SplitHermitianForm₃ κ)) (x : κ → ℂ) : κ → ℂ := fun i => if z i then (x ᵥ* (mat g).toBlocks₁₁) i else 0
theorem poly_ex (P : MvPolynomial (κ ⊕ κ) ℂ) : ∃ f ∈ GaussianGeneratedSubmodule O, ∀ g, LowerLeftColumnsVanish z g → ∀ x, (O.Ω g f).1 x =
    MvPolynomial.eval (Sum.elim (pz z g x) (star (pz z g x))) P * (O.Ω g (g0 κ)).1 x := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨c • g0 κ, Submodule.smul_mem _ _ (g0_mem O), fun g _ x => by simp⟩
  | add P Q a b =>
    obtain ⟨f, a, a'⟩ := a; obtain ⟨f', b, b'⟩ := b
    exact ⟨f + f', add_mem a b, fun g h x => by simp [a' g h, b' g h, add_mul]⟩
  | mul_X P i a =>
    obtain ⟨f, a, a'⟩ := a
    have pI : (Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by simp) Complex.I_ne_zero
    rcases i with i | i <;> by_cases hz : z i
    · refine ⟨O.a (.inl i) f, a_mem O _ a, fun g h x => ?_⟩
      have := congrArg (fun T : Module.End ℂ (PolynomialGaussianSpace κ) => (T f).1 x) (O.Ωa g (.inl i))
      simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type, h _ i hz,
        zero_smul, Finset.sum_const_zero, add_zero, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, O.a_eq, creationOperator, Sum.elim_inl, a' g h, smul_eq_mul] at this
      rw [this, map_mul, MvPolynomial.eval_X, Sum.elim_inl, pz, if_pos hz, vecMul, dotProduct, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [toBlocks₁₁, of_apply]; ring
    · exact ⟨0, zero_mem _, fun g h x => by simp [pz, hz]⟩
    · refine ⟨(Real.pi * Complex.I : ℂ)⁻¹ • O.b (.inr i) f, Submodule.smul_mem _ _ (b_mem O _ a), fun g h x => ?_⟩
      have := congrArg (fun T : Module.End ℂ (PolynomialGaussianSpace κ) => (T f).1 x) (O.Ωb g (.inr i))
      have e1 : ∀ j, mat g⁻¹ (.inr i) (.inl j) = 0 := fun j => by
        rw [inv_blk]; simp [toBlocks₂₁, h j i hz]
      have e2 : ∀ j, mat g⁻¹ (.inr i) (.inr j) = star ((mat g).toBlocks₁₁ j i) := fun j => by rw [inv_blk]; rfl
      simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type, e1, e2,
        zero_smul, Finset.sum_const_zero, zero_add, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, O.b_eq, bW, Sum.elim_inr, a' g h, smul_eq_mul] at this
      rw [map_smul, Submodule.coe_smul, Pi.smul_apply, this, map_mul, MvPolynomial.eval_X, Sum.elim_inr, Pi.star_apply, pz,
        if_pos hz, vecMul, dotProduct, star_sum, Finset.mul_sum, Finset.sum_mul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [transpose_apply, star_mul']; field_simp
    · exact ⟨0, zero_mem _, fun g h x => by simp [pz, hz]⟩
theorem gauss : ∃ f : PolynomialGaussianSpace κ, ∀ R : ℝ, ∃ C, ∀ g, LowerLeftColumnsVanish z g → ∀ x,
    ‖(O.Ω g (g0 κ)).1 x‖ * Real.exp (R * ‖pz z g x‖) ≤ C * ‖(O.Ω g f).1 x‖ := by
  have hp := inHermitianUpperHalfSpace_I_smul_diagonal (κ := κ) (d := fun i => if z i then 1 / 2 else 1) fun i => by split_ifs <;> norm_num
  obtain ⟨f, hf⟩ : ∃ f : PolynomialGaussianSpace κ, f.1 = gam _ := ⟨gaussianVector hp, rfl⟩
  refine ⟨f, fun R => ⟨Real.exp (R ^ 2), fun g h x => ?_⟩⟩
  let E : Matrix κ κ ℂ := diagonal fun i => if z i then 1 else 0
  have eZ : (Complex.I • diagonal fun i => ((if z i then 1 / 2 else 1 : ℝ) : ℂ)) =
      Complex.I • 1 + (-Complex.I / 2) • E := by
    ext i j
    by_cases e : i = j
    · subst e; by_cases hz : z i <;> simp [E, hz]; ring
    · simp [E, e]
  obtain ⟨u, -, e0⟩ := O.Ωγ g _ (g0 κ) Hp_I rfl
  obtain ⟨-, -, e1⟩ := O.Ωγ g _ f hp hf
  have iv := mat_inv_mul g
  rw [inv_blk] at iv
  conv_lhs at iv => rw [← fromBlocks_toBlocks (mat g)]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂] at iv
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at iv
  obtain ⟨-, -, i1, i2⟩ := iv
  have cE : (mat g).toBlocks₂₁ * E = 0 := by
    ext j i; by_cases hz : z i <;> simp [E, mul_diagonal, hz, toBlocks₂₁, h j i]
  have hv : ∀ i, pz z g x i = (x ᵥ* (mat g).toBlocks₁₁ ᵥ* E) i := fun i => by
    simp [pz, E, vecMul_diagonal]
  generalize (mat g).toBlocks₁₁ = a at *
  generalize (mat g).toBlocks₁₂ = b at *
  generalize (mat g).toBlocks₂₁ = c at *
  generalize (mat g).toBlocks₂₂ = d at *
  have EH : Eᴴ = E := by ext i j; by_cases e : i = j <;> simp [E, diagonal_apply, e, Ne.symm, apply_ite]
  have EE : E * E = E := by simp only [E, diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
  have Ec : E * cᴴ = 0 := by rw [← EH, ← conjTranspose_mul, cE, conjTranspose_zero]
  have k : E * aᴴ * (c * (Complex.I • 1) + d) = E := by
    have j1 := congrArg (E * ·) i1
    have j2 := congrArg (E * ·) i2
    simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Ec, Matrix.zero_mul, neg_zero,
      zero_add, Matrix.mul_zero, Matrix.mul_one] at j1 j2
    simp [Matrix.mul_add, j1, j2]
  have k2 : E * (c * (Complex.I • 1) + d)⁻¹ = E * aᴴ := by
    conv_lhs => rw [← k, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
  rw [eZ, Matrix.mul_add c, Matrix.mul_smul c _ E, cE, smul_zero, add_zero, Matrix.mul_add a, add_right_comm,
    Matrix.add_mul _ (a * _), Matrix.mul_smul a _ E, Matrix.smul_mul, Matrix.mul_assoc a E, k2] at e1
  have q : (x ᵥ* (a * (E * aᴴ))) ⬝ᵥ star x = (∑ i, ‖pz z g x i‖ ^ 2 : ℝ) := by
    conv_lhs => rw [← EE, Matrix.mul_assoc, ← Matrix.mul_assoc a, ← vecMul_vecMul, ← dotProduct_mulVec, ← EH,
      ← conjTranspose_mul, ← star_vecMul, ← vecMul_vecMul]
    simp only [hv, dotProduct, Pi.star_apply, RCLike.star_def, EH, vecMul_vecMul]; simp [Complex.mul_conj']
  have e2 : (O.Ω g f).1 x = (O.Ω g (g0 κ)).1 x * Real.exp (Real.pi / 2 * ∑ i, ‖pz z g x i‖ ^ 2) := by
    rw [e0, e1, Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, gam, gam, Complex.ofReal_exp, ← Complex.exp_add,
      vecMul_add, add_dotProduct, vecMul_smul, smul_dotProduct, q, mul_add]
    congr 3; push_cast; simp only [smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring
  rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
  have s : ‖pz z g x‖ ^ 2 ≤ ∑ i, ‖pz z g x i‖ ^ 2 := by
    rw [← Real.le_sqrt (norm_nonneg _) (by positivity), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun i => Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖pz z g x i‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i))
  gcongr
  nlinarith [Real.pi_gt_three, sq_nonneg (R - ‖pz z g x‖), sq_nonneg ‖pz z g x‖, sq_nonneg R]
def Fix (x : κ → ℂ) (g : UC (SplitHermitianForm₃ κ)) (e : ℂ) : Prop := (mat g).toBlocks₂₁ = 0 ∧ x ᵥ* (mat g).toBlocks₁₁ = x ∧
  star (mat g).toBlocks₁₁.det * gam ((mat g).toBlocks₁₂ * (mat g).toBlocks₁₁ᴴ) x = e
theorem Fix.ev {x : κ → ℂ} {g e} (h : Fix x g e) (g' f) : (O.Ω (g * g') f).1 x = e * (O.Ω g' f).1 x := by
  rw [map_mul, Module.End.mul_apply, O.ΩP _ _ h.1, h.2.1, h.2.2]
end UnitaryWhittaker.DualPairNonvanishing
end
end
section
open MeasureTheory Matrix Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
section rel
variable {D D' : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup D'] [Module ℂ D'] (q : D →ₗ[ℂ] D')
def IntertwinesOperatorMatrices (M : Matrix ι ι (Module.End ℂ D)) (N : Matrix ι ι (Module.End ℂ D')) : Prop :=
  ∀ i j x, q (M i j x) = N i j (q x)
variable {q} {M M' : Matrix ι ι (Module.End ℂ D)} {N N' : Matrix ι ι (Module.End ℂ D')}
theorem IntertwinesOperatorMatrices.one : IntertwinesOperatorMatrices q (1 : Matrix ι ι _) 1 := fun i j x => by
  simp only [Matrix.one_apply]; split_ifs <;> simp
theorem IntertwinesOperatorMatrices.mul (h : IntertwinesOperatorMatrices q M N) (h' : IntertwinesOperatorMatrices q M' N') : IntertwinesOperatorMatrices q (M * M') (N * N') := fun i j x => by
  simp only [Matrix.mul_apply, LinearMap.sum_apply, map_sum, Module.End.mul_apply, h _ _ _, h' _ _ _]
theorem IntertwinesOperatorMatrices.pow (h : IntertwinesOperatorMatrices q M N) (k : ℕ) : IntertwinesOperatorMatrices q (M ^ k) (N ^ k) := by
  induction k with
  | zero => exact IntertwinesOperatorMatrices.one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem IntertwinesOperatorMatrices.tr (h : IntertwinesOperatorMatrices q M N) (x) : q (M.trace x) = N.trace (q x) := by
  simp only [Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum, h _ _ _]
theorem IntertwinesOperatorMatrices.sh (h : IntertwinesOperatorMatrices q M N) (k x) : q (shT M k x) = shT N k (q x) :=
  (h.mul (IntertwinesOperatorMatrices.pow (fun i j x => by
    simp only [Matrix.sub_apply, Matrix.smul_apply, LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_nsmul,
      h _ _ _, IntertwinesOperatorMatrices.one (q := q) i j x]) k)).tr x
end rel
theorem der_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E →L[ℂ] F) {f : ℝ → E} {f' : E} {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t => A (f t)) (A f') t :=
  (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
variable {π π' : UnitaryContinuousRep (UC S)}
theorem Diff.der' (d : Diff π) {X γ} (h : IsOneParameterSubgroup₂ X γ) (u : d.D) (g : UC S) :
    HasDerivAt (fun t => π.ρ (g * γ t) u.1) (π.ρ g (d.L X u).1) 0 := by
  simp only [π.mul]
  exact der_clm (π.ρ g).toContinuousLinearEquiv.toContinuousLinearMap (d.der X γ h u)
theorem span_map (T : π.E →ₗ[ℂ] π'.E) (hT : ∀ g x, T (π.ρ g x) = π'.ρ g (T x)) (u : π.E) :
    Submodule.span ℂ ((fun k => π'.ρ k (T u)) '' (RealUnitaryMaximalCompact S : Set (UC S))) =
    (Submodule.span ℂ ((fun k => π.ρ k u) '' (RealUnitaryMaximalCompact S : Set (UC S)))).map T := by
  rw [Submodule.map_span, Set.image_image]; simp only [hT]
theorem IsKFiniteVector₃.map (T : π.E →ₗ[ℂ] π'.E) (hT : ∀ g x, T (π.ρ g x) = π'.ρ g (T x)) {u} (h : IsKFiniteVector₃ π u) : IsKFiniteVector₃ π' (T u) := by
  unfold IsKFiniteVector₃ at *; rw [span_map T hT]; infer_instance
theorem IsKFiniteVector₃.of_map (T : π.E →ₗ[ℂ] π'.E) (hT : ∀ g x, T (π.ρ g x) = π'.ρ g (T x)) (hi : Function.Injective T) {u}
    (h : IsKFiniteVector₃ π' (T u)) : IsKFiniteVector₃ π u := by
  unfold IsKFiniteVector₃ at *; rw [span_map T hT] at h
  exact (Submodule.equivMapOfInjective T hi _).symm.finiteDimensional
def compressedAction {D D' : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup D'] [Module ℂ D']
    (L : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ D) (p : D →ₗ[ℂ] D') (s : D' →ₗ[ℂ] D) : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ D' where
  toFun X := p ∘ₗ L X ∘ₗ s
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp
theorem Diff.push (hS : IsHermitianInvolution S) (d : Diff π) (A : π.E →L[ℂ] π.E) (hA : ∀ g x, A (π.ρ g x) = π.ρ g (A x)) :
    ∃ (d2 : Diff π) (q : d.D →ₗ[ℂ] d2.D), Function.Surjective q ∧ (∀ x, (q x).1 = A x.1) ∧
      ∀ X x, q (d.L X x) = d2.L X (q x) := by
  have dr : ∀ X γ, IsOneParameterSubgroup₂ X γ → ∀ u : d.D, HasDerivAt (fun t => π.ρ (γ t) (A u.1)) (A (d.L X u).1) 0 := fun X γ h u => by
    simp only [← hA]; exact der_clm A (d.der X γ h u)
  have k0 : ∀ x : d.D, A x.1 = 0 → ∀ X, A (d.L X x).1 = 0 := fun x hx => gl_ind hS (fun X hX => by
    obtain ⟨γ, h⟩ := exists_isOneParameterSubgroup hS hX
    have := dr X γ h x
    simp only [hx, map_zero] at this
    exact this.unique (hasDerivAt_const _ _)) fun X Y _ _ a b => by simp [a, b]
  let f := A.toLinearMap ∘ₗ d.D.subtype
  let q := f.rangeRestrict
  have sq : Function.Surjective q := f.surjective_rangeRestrict
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sq)
  have e : ∀ X x, q (d.L X x) = compressedAction d.L q s X (q x) := fun X x => Subtype.ext (by
    have h1 : q (s (q x)) = q x := LinearMap.congr_fun hs _
    have := k0 (x - s (q x)) (by
      rw [Submodule.coe_sub, map_sub, sub_eq_zero]; exact (congrArg Subtype.val h1).symm) X
    rw [map_sub, Submodule.coe_sub, map_sub, sub_eq_zero] at this
    exact this)
  refine ⟨⟨LinearMap.range f, compressedAction d.L q s, fun X Y => LinearMap.ext fun y => ?_, fun X γ h y => ?_, ?_, ?_⟩,
    q, sq, fun _ => rfl, e⟩
  · obtain ⟨x, rfl⟩ := sq y
    simp only [LinearMap.sub_apply, Module.End.mul_apply, ← e, d.br, map_sub q]
  · obtain ⟨x, rfl⟩ := sq y
    rw [← e]; exact dr X γ h x
  · rintro k hk _ ⟨x, rfl⟩
    exact ⟨⟨_, d.compact_stable k hk _ x.2⟩, hA _ _⟩
  · rintro _ ⟨x, rfl⟩
    exact (d.kf _ x.2).map A.toLinearMap hA
theorem Diff.sub (hS : IsHermitianInvolution S) (d : Diff π) {W : Submodule ℂ π.E} (hW : π.IsClosedInvariant W) :
    ∃ (d2 : Diff (π.sub hW)) (q : d2.D →ₗ[ℂ] d.D), Function.Injective q ∧ (∀ x : W, x.1 ∈ d.D → x ∈ d2.D) ∧
      ∀ X x, q (d2.L X x) = d.L X (q x) := by
  have := hW.1.completeSpace_coe
  have k0 : ∀ x : d.D, x.1 ∈ W → ∀ X, (d.L X x).1 ∈ W := fun x hx => gl_ind hS (fun X hX => by
    obtain ⟨γ, h⟩ := exists_isOneParameterSubgroup hS hX
    have := der_clm W.starProjection (d.der X γ h x)
    simp only [Submodule.starProjection_eq_self_iff.2 (hW.2 _ _ hx)] at this
    exact Submodule.starProjection_eq_self_iff.1 (this.unique (d.der X γ h x))) fun X Y _ _ a b => by
      simpa using W.add_mem a (W.smul_mem _ b)
  let D2 : Submodule ℂ W := d.D.comap W.subtype
  let q : D2 →ₗ[ℂ] d.D := (W.subtype ∘ₗ D2.subtype).codRestrict _ fun x => x.2
  have iq : Function.Injective q := fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : d.D => z.1) e))
  obtain ⟨p, hp⟩ := q.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 iq)
  have e : ∀ X x, q (compressedAction d.L p q X x) = d.L X (q x) := fun X x => by
    let y : D2 := ⟨⟨_, k0 (q x) x.1.2 X⟩, (d.L X (q x)).2⟩
    have h1 : d.L X (q x) = q y := rfl
    show q (p (d.L X (q x))) = _
    rw [h1]; exact congrArg q (LinearMap.congr_fun hp y)
  refine ⟨⟨D2, compressedAction d.L p q, fun X Y => LinearMap.ext fun y => iq ?_, fun X γ h y => ?_,
    fun k hk x hx => d.compact_stable k hk _ hx, fun x hx => IsKFiniteVector₃.of_map (π := π.sub hW) W.subtype (fun _ _ => rfl)
      Subtype.val_injective (d.kf _ hx)⟩, q, iq, fun _ h => h, e⟩
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, e, d.br, map_sub q]
  · have := der_clm W.orthogonalProjectionOnto (d.der X γ h (q y))
    rw [← e] at this
    convert this using 1
    · funext t; exact (W.orthogonalProjectionOnto_mem_subspace_eq_self ((π.sub hW).ρ (γ t) y.1)).symm
    · exact (W.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
end UnitaryWhittaker
end
end
section
open MeasureTheory Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.OscillatorCoefficientDecay
open SymplecticTransfer LocalHarmonicAnalysis DualPairNonvanishing
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (O : OscillatorRepresentation κ)
abbrev oscillatorUnitaryRep : UnitaryContinuousRep (UC (SplitHermitianForm₃ κ)) := { E := Lp ℂ 2 (volume : Measure (κ → ℂ)), ρ := O.ρ, cont := O.cont }
theorem continuous_polynomialGaussian (O : OscillatorRepresentation κ) (f : PolynomialGaussianSpace κ) : Continuous f.1 := by
  have := (O.cont2 f).comp (Continuous.prodMk_right (1 : UC (SplitHermitianForm₃ κ)))
  simpa [Function.comp_def] using this
theorem j_inj : Function.Injective O.j := by
  refine (injective_iff_map_eq_zero O.j).2 fun f h => ?_
  have a := O.j_ae f
  rw [h] at a
  have b : (f.1 : (κ → ℂ) → ℂ) =ᵐ[volume] 0 := a.symm.trans (Lp.coeFn_zero _ _ _)
  exact Subtype.ext ((continuous_polynomialGaussian O f).ae_eq_iff_eq volume continuous_zero |>.1 b)
def DD : Submodule ℂ (Lp ℂ 2 (volume : Measure (κ → ℂ))) := (GaussianGeneratedSubmodule O).map O.j
def eW : GaussianGeneratedSubmodule O ≃ₗ[ℂ] DD O := Submodule.equivMapOfInjective O.j (j_inj O) (GaussianGeneratedSubmodule O)
@[simp] theorem gaussianSubmoduleEmbedding_val (f : GaussianGeneratedSubmodule O) : (eW O f).1 = O.j f.1 := rfl
def restrictedCreationOperator (I : κ ⊕ κ) : Module.End ℂ (GaussianGeneratedSubmodule O) := (O.a I).restrict fun _ h => a_mem O I h
def bW' (I : κ ⊕ κ) : Module.End ℂ (GaussianGeneratedSubmodule O) := (O.b I).restrict fun _ h => b_mem O I h
def aD (I : κ ⊕ κ) : Module.End ℂ (DD O) := (eW O).conjAlgEquiv ℂ (restrictedCreationOperator O I)
def bD (I : κ ⊕ κ) : Module.End ℂ (DD O) := (eW O).conjAlgEquiv ℂ (bW' O I)
theorem aD_mul_comm (I J) : aD O I * aD O J = aD O J * aD O I := by
  simp only [aD, ← map_mul]; congr 1
  exact LinearMap.ext fun f => Subtype.ext (LinearMap.congr_fun (O.aa I J) f.1)
theorem bD_mul_comm (I J) : bD O I * bD O J = bD O J * bD O I := by
  simp only [bD, ← map_mul]; congr 1
  exact LinearMap.ext fun f => Subtype.ext (LinearMap.congr_fun (O.bb I J) f.1)
theorem bD_aD_commutator (I J) : bD O I * aD O J - aD O J * bD O I = if I = J then 1 else 0 := by
  have : bW' O I * restrictedCreationOperator O J = restrictedCreationOperator O J * bW' O I + if I = J then 1 else 0 := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    have e := LinearMap.congr_fun (O.ba I J) f.1
    rw [LinearMap.sub_apply, sub_eq_iff_eq_add'] at e
    split_ifs at e ⊢ <;> exact e
  refine (sub_eq_iff_eq_add' (G := Module.End ℂ (DD O))).2 ?_
  simp only [aD, bD, ← map_mul, this, map_add]
  split_ifs <;> simp
abbrev QuadraticOperatorOfMatrix : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ →ₗ[ℂ] Module.End ℂ (DD O) := TT (aD O) (bD O)
theorem TD_eW_val (M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) (f : GaussianGeneratedSubmodule O) :
    (QuadraticOperatorOfMatrix O M (eW O f)).1 = O.j ((∑ I, ∑ J, M I J • (O.a I * O.b J)) f.1) := by
  rw [TT_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum,
    map_smul]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  simp [aD, bD, LinearEquiv.conjAlgEquiv_apply, restrictedCreationOperator, bW']
end UnitaryWhittaker.OscillatorCoefficientDecay
end
end
section
open MeasureTheory Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.OscillatorCoefficientDecay
open SymplecticTransfer LocalHarmonicAnalysis DualPairNonvanishing
variable {κ ι ι' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (O : OscillatorRepresentation κ)
def IsUnitaryElement (k : UC (SplitHermitianForm₃ κ)) : Prop := mat k * (mat k)ᴴ = 1
theorem gaussian_eigenvector_of_KU {k : UC (SplitHermitianForm₃ κ)} (h : IsUnitaryElement k) {f : PolynomialGaussianSpace κ} (hf : f.1 = gam (Complex.I • 1)) : ∃ c : ℂ, O.Ω k f = c • f := by
  have e : (mat k)ᴴ = mat k⁻¹ := by
    have := congrArg (mat k⁻¹ * ·) h
    simpa [← Matrix.mul_assoc, mat_inv_mul] using this
  have e2 := e
  rw [inv_blk] at e2
  conv_lhs at e2 => rw [← fromBlocks_toBlocks (mat k), fromBlocks_conjTranspose]
  rw [fromBlocks_inj] at e2
  obtain ⟨h1, h2, -, -⟩ := e2
  have hD : (mat k).toBlocks₂₂ = (mat k).toBlocks₁₁ := (conjTranspose_injective h1).symm
  have hC : (mat k).toBlocks₂₁ = -(mat k).toBlocks₁₂ := by
    apply conjTranspose_injective; rw [h2, conjTranspose_neg]
  obtain ⟨u, -, c⟩ := O.Ωγ k _ f Hp_I hf
  rw [hD, hC] at u c
  generalize (mat k).toBlocks₁₁ = A at u c
  generalize (mat k).toBlocks₁₂ = B at u c
  set w := -B * Complex.I • 1 + A with hw
  have ew : A * Complex.I • 1 + B = Complex.I • w := by
    rw [hw]; simp [smul_add, smul_smul]; abel
  have ew2 : (A * Complex.I • 1 + B) * w⁻¹ = Complex.I • 1 := by
    rw [ew, Matrix.smul_mul, Matrix.mul_nonsing_inv _ u]
  rw [ew2, ← hf] at c
  exact ⟨(w.det)⁻¹, Subtype.ext c⟩
theorem gam_mem {f : PolynomialGaussianSpace κ} (hf : f.1 = gam (Complex.I • 1)) : f ∈ GaussianGeneratedSubmodule O := Submodule.mem_sInf.2 fun _ h => h.1 _ hf
theorem Ω_a (k : UC (SplitHermitianForm₃ κ)) (I f) : O.Ω k (O.a I f) = ∑ J, mat k J I • O.a J (O.Ω k f) := by
  have := LinearMap.congr_fun (O.Ωa k I) f
  simpa [LinearMap.sum_apply] using this
theorem Ω_b (k : UC (SplitHermitianForm₃ κ)) (I f) : O.Ω k (O.b I f) = ∑ J, mat k⁻¹ I J • O.b J (O.Ω k f) := by
  have := LinearMap.congr_fun (O.Ωb k I) f
  simpa [LinearMap.sum_apply] using this
theorem omega_mem_DW_of_KU {k : UC (SplitHermitianForm₃ κ)} (h : IsUnitaryElement k) {f : PolynomialGaussianSpace κ} (hf : f ∈ GaussianGeneratedSubmodule O) : O.Ω k f ∈ GaussianGeneratedSubmodule O := by
  have : GaussianGeneratedSubmodule O ≤ (GaussianGeneratedSubmodule O).comap (O.Ω k) := sInf_le ⟨fun f hf => ?_, fun I f hf => ⟨?_, ?_⟩⟩
  · exact this hf
  · obtain ⟨c, e⟩ := gaussian_eigenvector_of_KU O h hf
    show O.Ω k f ∈ GaussianGeneratedSubmodule O
    rw [e]; exact Submodule.smul_mem _ _ (gam_mem O hf)
  · show O.Ω k (O.a I f) ∈ GaussianGeneratedSubmodule O
    rw [Ω_a]; exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ (a_mem O J hf)
  · show O.Ω k (O.b I f) ∈ GaussianGeneratedSubmodule O
    rw [Ω_b]; exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ (b_mem O J hf)
def KFiniteVectors₃ : Submodule ℂ (PolynomialGaussianSpace κ) where
  carrier := {f | ∃ V : Submodule ℂ (PolynomialGaussianSpace κ), FiniteDimensional ℂ V ∧ ∀ k, IsUnitaryElement k → O.Ω k f ∈ V}
  add_mem' := by
    rintro f g ⟨V, a, b⟩ ⟨V', a', b'⟩
    exact ⟨V ⊔ V', inferInstance, fun k h => by
      rw [map_add]; exact Submodule.add_mem _ (Submodule.mem_sup_left (b k h)) (Submodule.mem_sup_right (b' k h))⟩
  zero_mem' := ⟨⊥, inferInstance, fun k _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨V, a, b⟩
    exact ⟨V, a, fun k h => by rw [map_smul]; exact Submodule.smul_mem _ _ (b k h)⟩
theorem exists_finiteDimensional_KU_orbit {f : PolynomialGaussianSpace κ} (hf : f ∈ GaussianGeneratedSubmodule O) : ∃ V : Submodule ℂ (PolynomialGaussianSpace κ), FiniteDimensional ℂ V ∧ ∀ k, IsUnitaryElement k → O.Ω k f ∈ V := by
  have : GaussianGeneratedSubmodule O ≤ KFiniteVectors₃ O := sInf_le ⟨fun f hf => ?_, fun I f hf => ⟨?_, ?_⟩⟩
  · exact this hf
  · refine ⟨Submodule.span ℂ {f}, inferInstance, fun k h => ?_⟩
    obtain ⟨c, e⟩ := gaussian_eigenvector_of_KU O h hf
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · obtain ⟨V, a, b⟩ := hf
    refine ⟨⨆ J, V.map (O.a J), Submodule.finiteDimensional_iSup _, fun k h => ?_⟩
    rw [Ω_a]
    exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem J (Submodule.mem_map_of_mem (b k h)))
  · obtain ⟨V, a, b⟩ := hf
    refine ⟨⨆ J, V.map (O.b J), Submodule.finiteDimensional_iSup _, fun k h => ?_⟩
    rw [Ω_b]
    exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem J (Submodule.mem_map_of_mem (b k h)))
variable {T : Matrix ι ι ℂ} (φ : UC T →* UC (SplitHermitianForm₃ κ)) (hφ : Continuous φ)
  (Ψ : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ)
set_option backward.isDefEq.respectTransparency false in
theorem isOneParameterSubgroup_map (hm : ∀ g, mat (φ g) = Ψ (mat g)) {X : Matrix ι ι ℂ} {γ : ℝ → UC T} (h : IsOneParameterSubgroup₂ X γ) :
    IsOneParameterSubgroup₂ (Ψ X) (fun t => φ (γ t)) := fun t => by
  let _ := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := ι) (R := ℚ) (α := ℂ)
  let _ := Matrix.linftyOpNormedRing (n := κ ⊕ κ) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := κ ⊕ κ) (R := ℚ) (α := ℂ)
  rw [hm, h, NormedSpace.map_exp Ψ (LinearMap.continuous_of_finiteDimensional Ψ.toLinearMap), ← Complex.coe_smul, map_smul,
    Complex.coe_smul]
def mkD (hm : ∀ g, mat (φ g) = Ψ (mat g)) (hK : ∀ k ∈ RealUnitaryMaximalCompact T, IsUnitaryElement (φ k)) : Diff ((oscillatorUnitaryRep O).comp φ hφ) where
  D := DD O
  L := (QuadraticOperatorOfMatrix O).comp Ψ.toLinearMap
  br X Y := by
    show QuadraticOperatorOfMatrix O (Ψ (X * Y - Y * X)) = QuadraticOperatorOfMatrix O (Ψ X) * QuadraticOperatorOfMatrix O (Ψ Y) - QuadraticOperatorOfMatrix O (Ψ Y) * QuadraticOperatorOfMatrix O (Ψ X)
    rw [map_sub Ψ, map_mul, map_mul]
    exact TT_commutator (aD_mul_comm O) (bD_mul_comm O) (bD_aD_commutator O) _ _
  der X γ h u := by
    obtain ⟨f, rfl⟩ := (eW O).surjective u
    have := O.der _ _ (isOneParameterSubgroup_map φ Ψ hm h) f.1
    rw [← TD_eW_val] at this
    exact this
  compact_stable k hk u hu := by
    obtain ⟨f, hf, rfl⟩ := hu
    show O.ρ (φ k) (O.j f) ∈ DD O
    rw [O.jΩ]; exact Submodule.mem_map_of_mem (omega_mem_DW_of_KU O (hK k hk) hf)
  kf u hu := by
    obtain ⟨f, hf, rfl⟩ := hu
    obtain ⟨V, fv, hV⟩ := exists_finiteDimensional_KU_orbit O hf
    refine Submodule.finiteDimensional_of_le (S₂ := V.map O.j) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    show O.ρ (φ k) (O.j f) ∈ _
    rw [O.jΩ]; exact Submodule.mem_map_of_mem (hV _ (hK k hk))
theorem mkD_L (hm) (hK) (X) : (mkD O φ hφ Ψ hm hK).L X = QuadraticOperatorOfMatrix O (Ψ X) := rfl
theorem sum_single_kronecker_one_smul {X : Type} [AddCommGroup X] [Module ℂ X] (f : ι × ι' → ι × ι' → X) (i j : ι) :
    ∑ p, ∑ q, (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix ι' ι' ℂ)) p q • f p q = ∑ α, f (i, α) (j, α) := by
  simp [Fintype.sum_prod_type, Matrix.single_apply, Matrix.one_apply, ite_and]
theorem sum_one_kronecker_single_smul {X : Type} [AddCommGroup X] [Module ℂ X] (f : ι × ι' → ι × ι' → X) (α β : ι') :
    ∑ p, ∑ q, ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single α β (1 : ℂ)) p q • f p q = ∑ i, f (i, α) (i, β) := by
  simp [Fintype.sum_prod_type, Matrix.single_apply, Matrix.one_apply, ite_and]
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6400000 in
theorem dual_D (hD : StDual) (Q : Matrix (κ ⊕ κ) (ι × ι') ℂ) (q2 : Qᴴ * Q = 1)
    (L : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ (DD O)) (L' : Matrix ι' ι' ℂ →ₗ[ℂ] Module.End ℂ (DD O))
    (hL : ∀ X, L X = QuadraticOperatorOfMatrix O (Q * (X ⊗ₖ (1 : Matrix ι' ι' ℂ)) * Qᴴ)) (hL' : ∀ X, L' X = QuadraticOperatorOfMatrix O (Q * ((1 : Matrix ι ι ℂ) ⊗ₖ X) * Qᴴ)) (k : ℕ) :
    shT (ElementaryImageMatrix L' : Matrix _ _ (Module.End ℂ (DD O))) k = shT (ElementaryImageMatrix L : Matrix _ _ (Module.End ℂ (DD O))) k :=
  hD ι ι' (Module.End ℂ (DD O)) (aQ Q (aD O)) (bQ Q (bD O)) (aQ_mul_comm (aD_mul_comm O)) (bQ_mul_comm (bD_mul_comm O))
    (ab_Q q2 (bD_aD_commutator O)) (ElementaryImageMatrix L) (ElementaryImageMatrix L') (fun i j => by
      show L _ = _
      rw [hL, TT_conj, sum_single_kronecker_one_smul (f := fun p q => aQ Q (aD O) p * bQ Q (bD O) q)])
    (fun α β => by
      show L' _ = _
      rw [hL', TT_conj, sum_one_kronecker_single_smul (f := fun p q => aQ Q (aD O) p * bQ Q (bD O) q)]) k
end UnitaryWhittaker.OscillatorCoefficientDecay
end
end
section
open MeasureTheory Matrix Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.OscillatorCoefficientDecay
open SymplecticTransfer LocalHarmonicAnalysis DualPairNonvanishing
variable {κ : Type} [Fintype κ] [DecidableEq κ] (O : OscillatorRepresentation κ)
abbrev BB (κ : Type) [Fintype κ] := BoundedContinuousFunction (κ → ℂ) ℂ
def wt (A : ℕ) (x : κ → ℂ) : ℝ := (1 + ‖x‖) ^ A
theorem wt_pos (A : ℕ) (x : κ → ℂ) : 0 < wt A x := by unfold wt; positivity
theorem wt_cont (A : ℕ) : Continuous (wt A : (κ → ℂ) → ℝ) := by unfold wt; fun_prop
def wi (A : ℕ) (x : κ → ℂ) : ℂ := ((wt A x)⁻¹ : ℝ)
theorem continuous_wi (A : ℕ) : Continuous (wi A : (κ → ℂ) → ℂ) :=
  Complex.continuous_ofReal.comp ((wt_cont A).inv₀ fun x => (wt_pos A x).ne')
theorem norm_wi (A : ℕ) (x : κ → ℂ) : ‖wi A x‖ = (1 + ‖x‖) ^ (-(A : ℝ)) := by
  have : (0 : ℝ) < 1 + ‖x‖ := by positivity
  rw [wi, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (wt_pos A x)).le, wt, Real.rpow_neg this.le, Real.rpow_natCast]
theorem wt_mul_wi_eq_one (A : ℕ) (x : κ → ℂ) : (wt A x : ℂ) * wi A x = 1 := by
  rw [wi, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (wt_pos A x).ne')]
variable {A : ℕ}
theorem memLp_two_wi (hA : Fintype.card κ < A) : MemLp (wi A : (κ → ℂ) → ℂ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_wi A).aestronglyMeasurable).2 ?_
  have fr : ((Module.finrank ℝ (κ → ℂ) : ℕ) : ℝ) < 2 * A := by
    rw [Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have : ((Fintype.card κ : ℕ) : ℝ) < A := by exact_mod_cast hA
    push_cast; linarith
  refine (integrable_one_add_norm (E := κ → ℂ) (μ := volume) fr).congr (ae_of_all _ fun x => ?_)
  have : (0 : ℝ) < 1 + ‖x‖ := by positivity
  simp only [norm_wi]
  rw [← Real.rpow_natCast, ← Real.rpow_mul this.le]
  congr 1; push_cast; ring
theorem memLp_two_mul_wi (hA : Fintype.card κ < A) (h : BB κ) : MemLp (fun x => h x * wi A x) 2 (volume : Measure (κ → ℂ)) :=
  (memLp_two_wi hA).of_le_mul (c := ‖h‖) (h.continuous.mul (continuous_wi A)).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm x) (norm_nonneg _))
def divWeightToL2 (hA : Fintype.card κ < A) : BB κ →L[ℂ] Lp ℂ 2 (volume : Measure (κ → ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun h => (memLp_two_mul_wi hA h).toLp _
      map_add' := fun h h' => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp [add_mul])
      map_smul' := fun c h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp [mul_assoc]) }
    ‖(memLp_two_wi hA).toLp _‖ fun h => by
      rw [mul_comm]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_two_mul_wi hA h).coeFn_toLp, (memLp_two_wi hA).coeFn_toLp] with x a b
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [a, b, norm_mul]; exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm x) (norm_nonneg _)
theorem jB_ae_eq_mul_wi (hA : Fintype.card κ < A) (h : BB κ) : divWeightToL2 hA h =ᵐ[volume] fun x => h x * wi A x := (memLp_two_mul_wi hA h).coeFn_toLp
theorem jB_injective₃ (hA : Fintype.card κ < A) : Function.Injective (divWeightToL2 hA) := by
  refine (injective_iff_map_eq_zero (divWeightToL2 hA)).2 fun h e => ?_
  have a := jB_ae_eq_mul_wi hA h
  rw [e] at a
  have b : (fun x => h x * wi A x) =ᵐ[volume] 0 := a.symm.trans (Lp.coeFn_zero _ _ _)
  have c := ((h.continuous.mul (continuous_wi A)).ae_eq_iff_eq volume continuous_zero).1 b
  ext x
  have d := congrFun c x
  have w : wi A x ≠ 0 := by
    rw [wi]; exact Complex.ofReal_ne_zero.2 (inv_ne_zero (wt_pos A x).ne')
  simpa [w] using d
def Gr (O : OscillatorRepresentation κ) (r : ℝ) (A : ℕ) : Prop :=
  ∀ f, ∃ C, 0 ≤ C ∧ ∀ g x, ‖(O.Ω g f).1 x‖ ≤ C * nrm g ^ r * (1 + ‖x‖) ^ (-((A + 1 : ℕ) : ℝ))
theorem gr_ex (A : ℕ) : ∃ r, 0 ≤ r ∧ Gr O r A := by
  obtain ⟨r, h⟩ := O.grow (A + 1)
  refine ⟨|r|, abs_nonneg _, fun f => ?_⟩
  obtain ⟨C, h⟩ := h f
  refine ⟨|C|, abs_nonneg _, fun g x => (h g x).trans ?_⟩
  have n := nrm_pos g
  have n1 := one_le_nrm g
  have p : (0 : ℝ) < 1 + ‖x‖ := by positivity
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg p.le _)
  exact mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le n1 (le_abs_self r)) (Real.rpow_nonneg n.le _)
    (abs_nonneg _)
variable {O} {r : ℝ}
theorem wt_mul_le_of_le_rpow_neg (x : κ → ℂ) {u C : ℝ} (h : u ≤ C * (1 + ‖x‖) ^ (-((A + 1 : ℕ) : ℝ))) :
    wt A x * u ≤ C * (1 + ‖x‖)⁻¹ := by
  have p : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have e : wt A x * (1 + ‖x‖) ^ (-((A + 1 : ℕ) : ℝ)) = (1 + ‖x‖)⁻¹ := by
    rw [Real.rpow_neg p.le, Real.rpow_natCast, wt, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc _ ≤ wt A x * (C * (1 + ‖x‖) ^ (-((A + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left h (wt_pos A x).le
    _ = C * (wt A x * (1 + ‖x‖) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
    _ = _ := by rw [e]
end UnitaryWhittaker.OscillatorCoefficientDecay
end
end
section
open MeasureTheory Matrix Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.OscillatorCoefficientDecay
open SymplecticTransfer LocalHarmonicAnalysis DualPairNonvanishing
variable {κ : Type} [Fintype κ] [DecidableEq κ] {O : OscillatorRepresentation κ} {r : ℝ} {A : ℕ}
def GrowthConstant (hG : Gr O r A) (f : PolynomialGaussianSpace κ) : ℝ := Classical.choose (hG f)
theorem growthConstant_nonneg (hG : Gr O r A) (f : PolynomialGaussianSpace κ) : 0 ≤ GrowthConstant hG f := (Classical.choose_spec (hG f)).1
theorem CG_le (hG : Gr O r A) (f : PolynomialGaussianSpace κ) (g x) :
    ‖(O.Ω g f).1 x‖ ≤ GrowthConstant hG f * nrm g ^ r * (1 + ‖x‖) ^ (-((A + 1 : ℕ) : ℝ)) := (Classical.choose_spec (hG f)).2 g x
theorem norm_wt_mul_oscillator_le_decay (hG : Gr O r A) (f : PolynomialGaussianSpace κ) (g x) :
    ‖(wt A x : ℂ) * (O.Ω g f).1 x‖ ≤ GrowthConstant hG f * nrm g ^ r * (1 + ‖x‖)⁻¹ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos A x).le]
  exact wt_mul_le_of_le_rpow_neg x (CG_le hG f g x)
theorem growthConst_mul_norm_rpow_nonneg (hG : Gr O r A) (f : PolynomialGaussianSpace κ) (g : UC (SplitHermitianForm₃ κ)) : 0 ≤ GrowthConstant hG f * nrm g ^ r :=
  mul_nonneg (growthConstant_nonneg hG f) (Real.rpow_nonneg (nrm_pos g).le _)
theorem continuous_wt_mul_oscillator_prod (f : PolynomialGaussianSpace κ) : Continuous fun p : UC (SplitHermitianForm₃ κ) × (κ → ℂ) => (wt A p.2 : ℂ) * (O.Ω p.1 f).1 p.2 :=
  (Complex.continuous_ofReal.comp ((wt_cont A).comp continuous_snd)).mul (O.cont2 f)
theorem continuous_wt_mul_oscillator (f : PolynomialGaussianSpace κ) (g : UC (SplitHermitianForm₃ κ)) : Continuous fun x : κ → ℂ => (wt A x : ℂ) * (O.Ω g f).1 x :=
  (Complex.continuous_ofReal.comp (wt_cont A)).mul (continuous_polynomialGaussian O _)
theorem norm_wt_mul_oscillator_le (hG : Gr O r A) (f : PolynomialGaussianSpace κ) (g x) : ‖(wt A x : ℂ) * (O.Ω g f).1 x‖ ≤ GrowthConstant hG f * nrm g ^ r := by
  refine (norm_wt_mul_oscillator_le_decay hG f g x).trans (mul_le_of_le_one_right (growthConst_mul_norm_rpow_nonneg hG f g) (inv_le_one_of_one_le₀ ?_))
  have := norm_nonneg x
  linarith
def WeightedOscillatorAction (hG : Gr O r A) (f : PolynomialGaussianSpace κ) (g : UC (SplitHermitianForm₃ κ)) : BB κ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (wt A x : ℂ) * (O.Ω g f).1 x)
    (continuous_wt_mul_oscillator f g) (GrowthConstant hG f * nrm g ^ r) (norm_wt_mul_oscillator_le hG f g)
theorem FG_apply (hG : Gr O r A) (f : PolynomialGaussianSpace κ) (g x) : WeightedOscillatorAction hG f g x = (wt A x : ℂ) * (O.Ω g f).1 x := rfl
theorem FG_norm (hG : Gr O r A) (f : PolynomialGaussianSpace κ) (g) : ‖WeightedOscillatorAction hG f g‖ ≤ GrowthConstant hG f * nrm g ^ r :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (growthConst_mul_norm_rpow_nonneg hG f g) _
theorem FG_cont (r0 : 0 ≤ r) (hG : Gr O r A) (f : PolynomialGaussianSpace κ) : Continuous (WeightedOscillatorAction hG f) := by
  refine continuous_iff_continuousAt.2 fun g0 => Metric.continuousAt_iff'.2 fun ε hε => ?_
  set Cn := GrowthConstant hG f * (nrm g0 + 1) ^ r with hCn
  have Cn0 : 0 ≤ Cn := mul_nonneg (growthConstant_nonneg hG f) (Real.rpow_nonneg (by linarith [nrm_pos g0]) _)
  set R := 4 * Cn / ε with hR
  have R0 : 0 ≤ R := by positivity
  let Fc : C(UC (SplitHermitianForm₃ κ) × (κ → ℂ), ℂ) := ⟨_, continuous_wt_mul_oscillator_prod f (A := A) (O := O)⟩
  have t := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    ((ContinuousMap.curry Fc).continuous.tendsto g0) _ (isCompact_closedBall (0 : κ → ℂ) R)
  have t2 := Metric.tendstoUniformlyOn_iff.1 t (ε / 2) (by positivity)
  filter_upwards [t2, nrm_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one (nrm g0)))] with g a b
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ ε / 2)).2 fun x => ?_) (by linarith)
  by_cases hx : x ∈ Metric.closedBall (0 : κ → ℂ) R
  · rw [dist_comm]; exact (a x hx).le
  · have hx : R < ‖x‖ := by simpa using hx
    have tail : ∀ g', nrm g' ≤ nrm g0 + 1 → ‖WeightedOscillatorAction hG f g' x‖ ≤ ε / 4 := fun g' h' => by
      refine (norm_wt_mul_oscillator_le_decay hG f g' x).trans ?_
      have : GrowthConstant hG f * nrm g' ^ r ≤ Cn :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (nrm_pos g').le h' r0) (growthConstant_nonneg hG f)
      have p : (0 : ℝ) < 1 + ‖x‖ := by positivity
      rw [← div_eq_mul_inv, div_le_iff₀ p]
      have e : Cn = R * ε / 4 := by rw [hR]; field_simp
      have : R * ε ≤ ‖x‖ * ε := mul_le_mul_of_nonneg_right hx.le hε.le
      nlinarith
    rw [dist_eq_norm]
    have := norm_sub_le (WeightedOscillatorAction hG f g x) (WeightedOscillatorAction hG f g0 x)
    linarith [tail g b.le, tail g0 (by linarith)]
theorem jFG (hA : Fintype.card κ < A) (hG : Gr O r A) (f : PolynomialGaussianSpace κ) (g) : divWeightToL2 hA (WeightedOscillatorAction hG f g) = O.ρ g (O.j f) := by
  rw [O.jΩ]
  refine Lp.ext ?_
  filter_upwards [jB_ae_eq_mul_wi hA (WeightedOscillatorAction hG f g), O.j_ae (O.Ω g f)] with x a b
  rw [a, b, FG_apply, mul_right_comm, wt_mul_wi_eq_one, one_mul]
section lam
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {x : Y → κ → ℂ} {c : Y → ℂ} {A0 : ℕ}
theorem lam_i1 (hx : Measurable x) (hc : Measurable c) (hi : Integrable (fun y => ‖c y‖ * (1 + ‖x y‖) ^ (-(A0 : ℝ))) μ)
    (hle : A0 ≤ A) : Integrable (fun y => ‖c y‖ * ‖wi A (x y)‖) μ := by
  refine hi.mono' (hc.norm.mul ((continuous_wi A).norm.measurable.comp hx)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_wi]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by simp) ?_) (norm_nonneg _)
  have : (A0 : ℝ) ≤ A := by exact_mod_cast hle
  linarith
theorem lam_i2 (hx : Measurable x) (hc : Measurable c) (hi : Integrable (fun y => ‖c y‖ * ‖wi A (x y)‖) μ) (h : BB κ) :
    Integrable (fun y => c y * (h (x y) * wi A (x y))) μ := by
  refine (hi.const_mul ‖h‖).mono' (hc.mul ((h.continuous.mul (continuous_wi A)).measurable.comp hx)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [norm_mul, norm_mul]
  calc _ ≤ ‖c y‖ * (‖h‖ * ‖wi A (x y)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
def weightedIntegralFunctional (hx : Measurable x) (hc : Measurable c) (hi : Integrable (fun y => ‖c y‖ * ‖wi A (x y)‖) μ) : BB κ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ y, c y * (h (x y) * wi A (x y)) ∂μ
      map_add' := fun h h' => by
        rw [← integral_add (lam_i2 hx hc hi h) (lam_i2 hx hc hi h')]
        exact integral_congr_ae (ae_of_all _ fun y => by simp; ring)
      map_smul' := fun a h => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => by simp; ring) }
    (∫ y, ‖c y‖ * ‖wi A (x y)‖ ∂μ) fun h => by
      show ‖∫ y, c y * (h (x y) * wi A (x y)) ∂μ‖ ≤ _
      rw [mul_comm, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hi.const_mul ‖h‖) (ae_of_all _ fun y => ?_)
      rw [norm_mul, norm_mul]
      calc _ ≤ ‖c y‖ * (‖h‖ * ‖wi A (x y)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
theorem weightedIntegralFunctional_oscillatorAction (hx : Measurable x) (hc : Measurable c) (hi : Integrable (fun y => ‖c y‖ * ‖wi A (x y)‖) μ)
    (hG : Gr O r A) (f : PolynomialGaussianSpace κ) (g) : weightedIntegralFunctional hx hc hi (WeightedOscillatorAction hG f g) = ∫ y, c y * (O.Ω g f).1 (x y) ∂μ := by
  show ∫ y, c y * (WeightedOscillatorAction hG f g (x y) * wi A (x y)) ∂μ = _
  exact integral_congr_ae (ae_of_all _ fun y => by
    show c y * (WeightedOscillatorAction hG f g (x y) * wi A (x y)) = c y * (O.Ω g f).1 (x y)
    rw [FG_apply, mul_right_comm (wt A (x y) : ℂ), wt_mul_wi_eq_one, one_mul])
end lam
end UnitaryWhittaker.OscillatorCoefficientDecay
end
end
section
open MeasureTheory Matrix Topology Set
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
theorem ibp [μ.IsMulRightInvariant] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ : ℝ → G} (hc : Continuous γ) (ha : ∀ s t, γ (s + t) = γ s * γ t) {f f' : G → E} (c' : Continuous f')
    (i : Integrable f μ) (i' : Integrable f' μ) (h : ∀ g, HasDerivAt (fun t => f (g * γ t)) (f' g) 0) :
    ∫ g, f' g ∂μ = 0 := by
  have hd : ∀ g t, HasDerivAt (fun t => f (g * γ t)) (f' (g * γ t)) t := fun g t => by
    have := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h (g * γ t))
    simpa only [mul_assoc, ← ha, add_sub_cancel] using this
  have c2 : Continuous fun p : G × ℝ => f' (p.1 * γ p.2) := by fun_prop
  have I : Integrable (Function.uncurry fun g t => f' (g * γ t)) (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine (integrable_prod_iff' c2.aestronglyMeasurable).2 ⟨.of_forall fun t => i'.comp_mul_right (γ t), ?_⟩
    simp only [Function.uncurry, integral_mul_right_eq_self (fun g => ‖f' g‖)]
    exact integrable_const _
  have := integral_integral_swap I
  simp only [integral_mul_right_eq_self f', ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const, sub_zero, one_smul] at this
  rw [← this]
  have e : ∀ g, ∫ t in (0 : ℝ)..1, f' (g * γ t) = f (g * γ 1) - f (g * γ 0) := fun g =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd g t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [e]
  rw [integral_sub (i.comp_mul_right _) (i.comp_mul_right _), integral_mul_right_eq_self, integral_mul_right_eq_self,
    sub_self]
theorem unfold0 {N : Subgroup G} (hN : IsClosed (N : Set G)) (ν : Measure N) [ν.IsHaarMeasure] {a : G → ℝ}
    (ac : Continuous a) (a0 : ∀ g, 0 < a g) (ai : ∀ g, Integrable (fun n : N => a (g⁻¹ * n.1)) ν) {f : G → ℂ}
    (fm : StronglyMeasurable f) (fi : Integrable f μ) (h : ∀ g, ∫ n : N, f (n.1 * g) ∂ν = 0) : ∫ g, f g ∂μ = 0 := by
  have := locallyCompactSpace_closed_subgroup hN
  let φ := fun g => ∫ n : N, a (g⁻¹ * n.1) ∂ν
  have c1 : Continuous fun p : N × G => a (p.2⁻¹ * p.1.1) := by fun_prop
  have φm : StronglyMeasurable φ := c1.stronglyMeasurable.integral_prod_left'
  have φ0 : ∀ g, 0 < φ g := fun g =>
    integral_pos_of_integrable_nonneg_nonzero (x := 1) (by fun_prop) (ai g) (fun n => (a0 _).le) (a0 _).ne'
  have φN : ∀ (n : N) g, φ (n.1 * g) = φ g := fun n g => by
    refine Eq.trans ?_ (integral_mul_left_eq_self (fun m : N => a (g⁻¹ * m.1)) n⁻¹)
    simp only [φ, _root_.mul_inv_rev, mul_assoc]; rfl
  have one : ∀ g, ∫ n : N, a (g⁻¹ * n.1) / φ g ∂ν = 1 := fun g => by rw [integral_div]; exact div_self (φ0 g).ne'
  clear_value φ
  let H : N × G → ℂ := fun p => (a (p.2⁻¹ * p.1.1) / φ p.2) • f p.2
  have Hm : StronglyMeasurable H :=
    (c1.measurable.div (φm.measurable.comp measurable_snd)).stronglyMeasurable.smul (fm.comp_measurable measurable_snd)
  have I : Integrable H (ν.prod μ) := by
    refine (integrable_prod_iff' Hm.aestronglyMeasurable).2 ⟨.of_forall fun g =>
      show Integrable (fun n : N => (a (g⁻¹ * n.1) / φ g) • f g) ν from ((ai g).div_const _).smul_const _, ?_⟩
    have : ∀ g, ∫ n : N, ‖H (n, g)‖ ∂ν = ‖f g‖ := fun g => by
      simp only [H, norm_smul, Real.norm_of_nonneg (div_pos (a0 _) (φ0 _)).le]
      rw [integral_mul_const, one, one_mul]
    simp only [this]; exact fi.norm
  have hp : MeasurePreserving (fun p : N × G => (id p.1, p.1.1 * p.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun (n : N) (g : G) => n.1 * g)
      (show Continuous fun p : N × G => p.1.1 * p.2 by fun_prop).measurable
      (.of_forall fun n => map_mul_left_eq_self μ _)
  calc ∫ g, f g ∂μ = ∫ p, H p ∂ν.prod μ := by
        rw [integral_prod_symm _ I]; simp only [H, integral_smul_const, one, one_smul]
    _ = ∫ p, H (id p.1, p.1.1 * p.2) ∂ν.prod μ := by
        conv_lhs => rw [← hp.map_eq]
        exact integral_map hp.measurable.aemeasurable Hm.aestronglyMeasurable
    _ = 0 := by
        rw [integral_prod_symm (fun p : N × G => H (id p.1, p.1.1 * p.2)) (hp.integrable_comp_of_integrable I)]
        simp only [H, id, φN, _root_.mul_inv_rev, inv_mul_cancel_right, integral_smul, h, smul_zero, integral_zero]
end gen
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
theorem unfold1 (hS : IsHermitianInvolution S) (μ : Measure (UC S)) [μ.IsHaarMeasure] {N : Subgroup (UC S)}
    (hN : IsClosed (N : Set (UC S))) (ν : Measure N) [ν.IsHaarMeasure] {f : UC S → ℂ}
    (fm : StronglyMeasurable f) (fi : Integrable f μ) (h : ∀ g, ∫ n : N, f (n.1 * g) ∂ν = 0) : ∫ g, f g ∂μ = 0 := by
  obtain ⟨κ, hκ, k0⟩ : ∃ κ : ℝ, 4 * (Fintype.card ι : ℝ) ^ 2 + 1 ≤ κ ∧ 0 ≤ κ := ⟨_, le_rfl, by positivity⟩
  have c : Continuous fun g : UC S => nrm g ^ (-κ) := nrm_cont.rpow_const fun h => .inl (nrm_pos _).ne'
  refine unfold0 μ hN ν c (fun g => Real.rpow_pos_of_pos (nrm_pos _) _) (fun g => ?_) fm fi h
  refine ((vol_int (j := N.subtype) ν hS hN.isClosedEmbedding_subtypeVal hκ).const_mul (nrm g ^ κ)).mono'
    (c.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun n => ?_)
  have h1 : nrm n.1 / nrm g ≤ nrm (g⁻¹ * n.1) := by
    rw [div_le_iff₀' (nrm_pos _)]; simpa using nrm_mul g (g⁻¹ * n.1)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (nrm_pos _).le _)]
  refine (Real.rpow_le_rpow_of_nonpos (div_pos (nrm_pos _) (nrm_pos _)) h1 (neg_nonpos.2 k0)).trans_eq ?_
  rw [Real.div_rpow (nrm_pos _).le (nrm_pos _).le, Real.rpow_neg (nrm_pos g).le, div_inv_eq_mul, mul_comm]; rfl
theorem int_decay (hS : IsHermitianInvolution S) (μ : Measure (UC S)) [μ.IsHaarMeasure] {m : UC S → ℂ} (mc : Continuous m)
    {C κ r : ℝ} (h : ∀ g, ‖m g‖ ≤ C * nrm g ^ (-κ)) (hκ : r + 4 * (Fintype.card ι : ℝ) ^ 2 + 1 ≤ κ) :
    Integrable (fun g => ‖m g‖ * nrm g ^ r) μ := by
  refine ((integrable_nrm_rpow_neg hS μ (κ := κ - r) (by linarith)).const_mul C).mono'
    (mc.norm.mul (nrm_cont.rpow_const fun h => .inl (nrm_pos _).ne')).aestronglyMeasurable (.of_forall fun g => ?_)
  have := Real.rpow_nonneg (nrm_pos g).le r
  rw [Real.norm_of_nonneg (by positivity), show -(κ - r) = -κ + r by ring, Real.rpow_add (nrm_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h g) this
theorem int_of_wt {μ : Measure (UC S)} {m : UC S → ℂ} (mc : Continuous m) {r : ℝ} (r0 : 0 ≤ r)
    (h : Integrable (fun g => ‖m g‖ * nrm g ^ r) μ) : Integrable m μ :=
  h.mono' mc.aestronglyMeasurable (.of_forall fun g =>
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow (one_le_nrm g) r0))
section anti
variable {D D' W : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup D'] [Module ℂ D'] [AddCommGroup W] [Module ℂ W]
theorem anti_pow (T : D' →ₛₗ[starRingEnd ℂ] D →ₗ[ℂ] W) {M : Matrix ι ι (Module.End ℂ D)}
    {N : Matrix ι ι (Module.End ℂ D')} (h : ∀ i j u x, T u (M i j x) = T (N j i u) x) (k : ℕ) :
    ∀ i j u x, T u ((M ^ k) i j x) = T ((N ^ k) j i u) x := by
  induction k with
  | zero =>
    intro i j u x
    simp only [pow_zero, Matrix.one_apply, eq_comm (a := j)]; split_ifs <;> simp
  | succ k ih =>
    intro i j u x
    rw [pow_succ, pow_succ']
    simp only [Matrix.mul_apply, LinearMap.sum_apply, map_sum, Module.End.mul_apply, ih, h]
theorem tr_conj (hS : IsHermitianInvolution S) {A : Type} [Ring A] [Algebra ℂ A] (L : Matrix ι ι ℂ →ₗ[ℂ] A) (k : ℕ) :
    (ElementaryImageMatrix (L ∘ₗ LinearMap.mulLeftRight ℂ (S, S)) ^ k).trace = (ElementaryImageMatrix L ^ k).trace := by
  let P : Matrix ι ι A := Sᵀ.map (algebraMap ℂ A)
  have PP : P * P = 1 := by
    rw [← Matrix.map_mul, ← transpose_mul, hS.2]; simp
  have e : ElementaryImageMatrix (L ∘ₗ LinearMap.mulLeftRight ℂ (S, S)) = P * ElementaryImageMatrix L * P := by
    ext1 i j
    have : S * single i j 1 * S = ∑ b, ∑ a, (S a i * S j b) • single a b (1 : ℂ) := by
      ext a b
      simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
    simp only [ElementaryImageMatrix, of_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, this, map_sum, map_smul,
      Matrix.mul_apply, P, map_apply, transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← Algebra.commutes, ← mul_assoc, ← map_mul, Algebra.smul_def]
  have e2 : (P * ElementaryImageMatrix L * P) ^ k = P * ElementaryImageMatrix L ^ k * P := by
    induction k with
    | zero => simp [PP]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P, PP, Matrix.one_mul]
  have e3 : ∀ X : Matrix ι ι A, (X * P).trace = (P * X).trace := fun X => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, map_apply, Algebra.commutes]
    exact Finset.sum_comm
  rw [e, e2, e3, ← Matrix.mul_assoc, PP, Matrix.one_mul]
end anti
theorem conj_pp_of_real (lam : ι → ℝ) (k : ℕ) : starRingEnd ℂ (pp (fun i => lam i) k) = pp (fun i => lam i) k := by
  have : ∀ a : ℂ, PowerSeries.map (starRingEnd ℂ) (PP.g a) = PP.g (starRingEnd ℂ a) := fun a => by
    ext n; simp [PP.g]
  rw [PP.pp_eq_neg_coeff_prod, map_neg, ← PowerSeries.coeff_map, map_prod]
  simp only [map_sub, map_mul, map_one, PowerSeries.map_X, this, map_add, Complex.conj_ofReal, map_div₀, map_natCast,
    map_ofNat]
end UnitaryWhittaker
end
end
section
open MeasureTheory Matrix Topology Set
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
def cc (σ : URep (UC S)) (u u' : σ.E) (g : UC S) : ℂ := starRingEnd ℂ (σ.co u u' g)
theorem cc_cont (σ : URep (UC S)) (u u' : σ.E) : Continuous (cc σ u u') := Complex.continuous_conj.comp (WhittakerFunctionals.co_cont σ _ _)
theorem cc_norm (σ : URep (UC S)) (u u' : σ.E) (g) : ‖cc σ u u' g‖ = ‖σ.co u u' g‖ := RCLike.norm_conj _
theorem op_ap (π : UnitaryContinuousRep (UC S)) (μ : Measure (UC S)) {m : UC S → ℂ} (hm : Integrable m μ) (x : π.E) :
    π.op μ hm x = ∫ g, m g • π.ρ g x ∂μ := rfl
theorem op_inf (hS : IsHermitianInvolution S) (μ : Measure (UC S)) [μ.IsHaarMeasure] {π : UnitaryContinuousRep (UC S)} (d : Diff π) {σ : URep (UC S)}
    (e : Diff (ur σ)) {lam : ι → ℝ} (he : e.Inf fun i => lam i) {u' : σ.E}
    (hm : ∀ u : e.D, Integrable (cc σ u.1 u') μ) (u : e.D) (k : ℕ) (x : d.D) :
    π.op μ (hm u) ((ElementaryImageMatrix d.L ^ k).trace x).1 = pp (fun i => lam i) k • π.op μ (hm u) x.1 := by
  have := unimod hS μ
  let T : e.D →ₛₗ[starRingEnd ℂ] d.D →ₗ[ℂ] π.E :=
    { toFun := fun u => (π.op μ (hm u)).toLinearMap ∘ₗ d.D.subtype
      map_add' := fun a b => LinearMap.ext fun x => by
        show π.op μ (hm (a + b)) x.1 = π.op μ (hm a) x.1 + π.op μ (hm b) x.1
        rw [op_ap, op_ap, op_ap, ← integral_add (π.op_int (hm a) _) (π.op_int (hm b) _)]
        simp [cc, URep.co, inner_add_right, add_smul]
      map_smul' := fun c a => LinearMap.ext fun x => by
        show π.op μ (hm (c • a)) x.1 = starRingEnd ℂ c • π.op μ (hm a) x.1
        rw [op_ap, op_ap, ← integral_smul]
        simp [cc, URep.co, smul_smul] }
  have h1 : ∀ X u x, T u (d.L X x) = T (e.L (stS S X) u) x := gl_ind hS (fun X hX u x => by
    obtain ⟨γ, h⟩ := exists_isOneParameterSubgroup hS hX
    have i1 := π.op_int (hm u) (d.L X x).1
    have i2 := π.op_int (hm (e.L X u)) x.1
    have := ibp μ (h.cont hS) h.add (f := fun g => cc σ u.1 u' g • π.ρ g x.1)
      (((cc_cont _ _ _).smul (π.cont _)).add ((cc_cont _ _ _).smul (π.cont _))) (π.op_int (hm u) _) (i1.add i2) fun g => by
        have := ((der_clm (innerSL ℂ u') (e.der' h u g)).star).smul (d.der' h x g)
        simp only [h.zero, mul_one] at this
        exact this
    rw [(inUnitaryLieAlgebra_iff hS).1 hX, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, eq_neg_iff_add_eq_zero]
    exact (integral_add i1 i2).symm.trans this) fun X Y _ _ a b u x => by
      simp only [stS_add, stS_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, a, b,
        LinearMap.map_smulₛₗ]
      simp
  have h2 := anti_pow T (M := ElementaryImageMatrix d.L) (N := ElementaryImageMatrix (e.L ∘ₗ LinearMap.mulLeftRight ℂ (S, S))) (fun i j u x => by
    simp [ElementaryImageMatrix, h1, stS, conjTranspose_single]) k
  have h3 : T u ((ElementaryImageMatrix d.L ^ k).trace x) = T ((ElementaryImageMatrix (e.L ∘ₗ LinearMap.mulLeftRight ℂ (S, S)) ^ k).trace u) x := by
    simp only [Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum, h2]
  rw [tr_conj hS, he, Module.algebraMap_end_apply, LinearMap.map_smulₛₗ, conj_pp_of_real] at h3
  exact h3
theorem op_inner (π : UnitaryContinuousRep (UC S)) {μ : Measure (UC S)} {m : UC S → ℂ} (hm : Integrable m μ) {r K : ℝ}
    (hw : Integrable (fun g => ‖m g‖ * nrm g ^ r) μ) {x y : π.E} (h : ∀ g, ‖⟪y, π.ρ g x⟫_ℂ‖ ≤ nrm g ^ r * K) :
    ‖⟪y, π.op μ hm x⟫_ℂ‖ ≤ (∫ g, ‖m g‖ * nrm g ^ r ∂μ) * K := by
  rw [op_ap, ← integral_inner (π.op_int hm x), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.mul_const _) (.of_forall fun g => ?_)
  rw [inner_smul_right, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg _)
theorem int_smul {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {μ : Measure (UC S)} {m : UC S → ℂ}
    (mc : Continuous m) {r K : ℝ} (hw : Integrable (fun g => ‖m g‖ * nrm g ^ r) μ) {F : UC S → B}
    (Fm : StronglyMeasurable F) (h : ∀ g, ‖F g‖ ≤ nrm g ^ r * K) :
    Integrable (fun g => m g • F g) μ ∧ ‖∫ g, m g • F g ∂μ‖ ≤ (∫ g, ‖m g‖ * nrm g ^ r ∂μ) * K := by
  have b : ∀ᵐ g ∂μ, ‖m g • F g‖ ≤ ‖m g‖ * nrm g ^ r * K := .of_forall fun g => by
    rw [norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg _)
  refine ⟨(hw.mul_const K).mono' (mc.stronglyMeasurable.smul Fm).aestronglyMeasurable b, ?_⟩
  rw [← integral_mul_const]; exact norm_integral_le_of_norm_le (hw.mul_const _) b
theorem gen_abs (hS : IsHermitianInvolution S) (σ : URep (UC S)) {x : σ.E} (hx : IsKFiniteVector₃ (ur σ) x) (x0 : x ≠ 0) {C K κ r : ℝ} (r0 : 0 ≤ r)
    (hd : ∀ g, ‖σ.co x x g‖ ≤ C * nrm g ^ (-κ)) (hκ : r + 4 * (Fintype.card ι : ℝ) ^ 2 + 1 ≤ κ)
    {B E : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (j : B →L[ℂ] E) (hj : Function.Injective j) (J : σ.E →L[ℂ] E) {Φ : UC S → B}
    (Φm : StronglyMeasurable Φ) (Φb : ∀ g, ‖Φ g‖ ≤ nrm g ^ r * K) (jΦ : ∀ g, j (Φ g) = J (σ.ρ g x))
    (l : B →L[ℂ] ℂ) (l0 : l (Φ 1) ≠ 0) {N : Subgroup (UC S)} {χ : UC S → ℂ} (hN : IsClosed (N : Set (UC S)))
    (lN : ∀ n ∈ N, ∀ g, l (Φ (n * g)) = (χ n)⁻¹ * l (Φ g)) : Gen σ N χ := by
  let μ : Measure (UC S) := Measure.haar
  have := unimod hS μ
  have mc := cc_cont σ x x
  have hw := int_decay hS μ mc (fun g => (cc_norm σ x x g).trans_le (hd g)) hκ
  have hm := int_of_wt mc r0 hw
  have L2 : MemLp (σ.co x x) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (WhittakerFunctionals.co_cont σ _ _).aestronglyMeasurable).2
      ((hm.norm.mul_const (‖x‖ * ‖x‖)).mono' ((WhittakerFunctionals.co_cont σ _ _).norm.pow 2).aestronglyMeasurable (.of_forall fun g => ?_))
    rw [Real.norm_of_nonneg (by positivity), sq, cc_norm]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map]))
      (norm_nonneg _)
  obtain ⟨d, d0, ho⟩ := WhittakerFunctionals.orth σ μ ⟨x, x0, L2⟩
  have z : ∫ g, cc σ x x g • σ.ρ g x ∂μ = ((d : ℂ)⁻¹ * ⟪x, x⟫_ℂ) • x := ext_inner_left ℂ fun y => by
    rw [← integral_inner ((ur σ).op_int hm x), inner_smul_right, ← (ho x x x y).2]
    exact integral_congr_ae (.of_forall fun g => by simp only [inner_smul_right]; exact mul_comm _ _)
  have i1 := (int_smul mc hw Φm Φb).1
  have z2 : ∫ g, cc σ x x g • Φ g ∂μ = ((d : ℂ)⁻¹ * ⟪x, x⟫_ℂ) • Φ 1 := hj (by
    rw [← j.integral_comp_comm i1, map_smul, jΦ, ← map_smul, map_one, LinearIsometryEquiv.coe_one, id, ← z,
      ← J.integral_comp_comm ((ur σ).op_int hm x)]
    simp only [map_smul, jΦ])
  refine ⟨x, x, hx, hx, ?_⟩
  by_contra H
  push Not at H
  have := locallyCompactSpace_closed_subgroup hN
  let ν : Measure N := Measure.haar
  have := unfold1 hS μ hN ν (f := fun g => l (cc σ x x g • Φ g))
    (l.continuous.comp_stronglyMeasurable (mc.stronglyMeasurable.smul Φm)) (l.integrable_comp i1) fun g => by
      obtain ⟨ν', h', e⟩ := H g
      have e2 : ∫ n : N, cc σ x x (n.1 * g) * (χ n.1)⁻¹ ∂ν = 0 := by
        rw [Measure.isMulLeftInvariant_eq_smul ν ν', integral_smul_nnreal_measure]
        exact smul_eq_zero_of_right _ e
      have : ∀ n : N, l (cc σ x x (n.1 * g) • Φ (n.1 * g)) = cc σ x x (n.1 * g) * (χ n.1)⁻¹ * l (Φ g) := fun n => by
        rw [map_smul, lN _ n.2, smul_eq_mul, mul_assoc]
      simp only [this]
      rw [integral_mul_const, e2, zero_mul]
  rw [l.integral_comp_comm i1, z2, map_smul, smul_eq_mul] at this
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (by exact_mod_cast d0.ne')) (inner_self_ne_zero.2 x0)) l0 this
end UnitaryWhittaker
end
end
section
open MeasureTheory Matrix Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
theorem det_norm (hS : IsHermitianInvolution S) (g : UC S) : ‖(mat g).det‖ = 1 := by
  have h := congrArg (fun M => ‖M.det‖) (mat_mem g)
  have h2 := congrArg (fun M => ‖M.det‖) hS.2
  simp only [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at h h2
  have : ‖(mat g).det‖ ^ 2 = 1 := by linear_combination ‖S.det‖ * h - (‖(mat g).det‖ ^ 2 - 1) * h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
theorem det_der {X γ} (h : IsOneParameterSubgroup₂ (S := S) X γ) : HasDerivAt (fun t => (mat (γ t)).det) X.trace 0 := by
  let f : ContinuousMultilinearMap ℂ (fun _ : ι => ι → ℂ) ℂ :=
    ⟨detRowAlternating.toMultilinearMap, (continuous_id (X := Matrix ι ι ℂ)).matrix_det⟩
  have h1 : HasDerivAt (fun t => fun a b => mat (γ t) a b) (fun a b => X a b) 0 :=
    hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by simpa [h.zero] using h.deriv 0 a b
  have h2 := ((f.hasFDerivAt (fun a b => mat (γ 0) a b)).restrictScalars ℝ).comp_hasDerivAt 0 h1
  refine h2.congr_deriv ?_
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousMultilinearMap.linearDeriv_apply, h.zero, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ((1 : Matrix ι ι ℂ).updateRow i (X i)).det = _
  rw [← cramer_transpose_apply]; simp
def twρ (σ : URep (UC S)) (χ : UC S →* ℂ) (h : ∀ g, ‖χ g‖ = 1) : UC S →* (σ.E ≃ₗᵢ[ℂ] σ.E) where
  toFun g := ⟨(σ.ρ g).toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ σ.E (χ g) fun e => by simpa [e] using h g),
    fun x => by
      show ‖χ g • σ.ρ g x‖ = _
      rw [norm_smul, h, one_mul, LinearIsometryEquiv.norm_map]⟩
  map_one' := LinearIsometryEquiv.ext fun x => by
    show χ 1 • σ.ρ 1 x = x
    simp
  map_mul' a b := LinearIsometryEquiv.ext fun x => by
    show χ (a * b) • σ.ρ (a * b) x = χ a • σ.ρ a (χ b • σ.ρ b x)
    simp [smul_smul]
theorem tw_alg {A : Type} [Ring A] [Algebra ℂ A] (L : Matrix ι ι ℂ →ₗ[ℂ] A)
    (br : ∀ X Y, L (X * Y - Y * X) = L X * L Y - L Y * L X) (c : ℂ) : ∃ L' : Matrix ι ι ℂ →ₗ[ℂ] A,
    (∀ X, L' X = L X + (c * X.trace) • 1) ∧ (∀ X Y, L' (X * Y - Y * X) = L' X * L' Y - L' Y * L' X) ∧
    ElementaryImageMatrix L' = ElementaryImageMatrix L + algebraMap ℂ _ c := by
  let L' : Matrix ι ι ℂ →ₗ[ℂ] A := L + c • (traceLinearMap ι ℂ ℂ).smulRight 1
  have hL : ∀ X, L' X = L X + (c * X.trace) • 1 := fun X => by simp [L', smul_smul]
  refine ⟨L', hL, fun X Y => ?_, ?_⟩
  · simp only [hL, br, trace_sub, trace_mul_comm X Y, sub_self, mul_zero, zero_smul, add_zero, mul_add, add_mul,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · ext1 i j
    simp only [ElementaryImageMatrix, of_apply, hL, Matrix.add_apply, Matrix.algebraMap_matrix_apply]
    split_ifs with e
    · simp [e, Algebra.algebraMap_eq_smul_one]
    · simp [trace_single_eq_of_ne _ _ _ e]
theorem stTwist : StTwist := by
  intro ι _ _ S hS σ c
  let χ : UC S →* ℂ := ⟨⟨fun g => (mat g).det ^ c, by simp⟩, fun a b => by simp [mul_zpow]⟩
  have hχ : ∀ g, χ g = (mat g).det ^ c := fun _ => rfl
  have n1 : ∀ g, ‖χ g‖ = 1 := fun g => by rw [hχ, norm_zpow, det_norm hS, _root_.one_zpow]
  have ct : Continuous χ := continuous_unitary_mat.matrix_det.zpow₀ c fun g => .inl fun e => by simpa [e] using det_norm hS g
  have h3 : ∀ X γ, IsOneParameterSubgroup₂ X γ → HasDerivAt (fun t => χ (γ t)) (c * X.trace) 0 := fun X γ h => by
    have := (hasDerivAt_zpow c (mat (γ 0)).det (.inl (by simp [h.zero]))).comp_of_eq (0 : ℝ) (det_der h) rfl
    exact HasDerivAt.congr_deriv this (by simp [h.zero])
  clear_value χ
  have n0 : ∀ g, χ g ≠ 0 := fun g e => by simpa [e] using n1 g
  let σ' : URep (UC S) :=
    { E := σ.E, ρ := twρ σ χ n1, cont := fun x => ct.smul (σ.cont x), nontriv := σ.nontriv
      irr := fun W a b => σ.irr W a fun g x hx => (W.smul_mem_iff (n0 g)).1 (b g x hx) }
  have kf : ∀ u : σ.E, IsKFiniteVector₃ (ur σ') u ↔ IsKFiniteVector₃ (ur σ) u := fun u => by
    have : Submodule.span ℂ ((fun k => χ k • σ.ρ k u) '' (RealUnitaryMaximalCompact S : Set (UC S))) =
        Submodule.span ℂ ((fun k => σ.ρ k u) '' (RealUnitaryMaximalCompact S : Set (UC S))) := by
      apply le_antisymm <;> refine Submodule.span_le.2 ?_ <;> rintro _ ⟨k, hk, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
      · exact (Submodule.smul_mem_iff _ (n0 k)).1 (Submodule.subset_span ⟨k, hk, rfl⟩)
    exact Iff.of_eq (congrArg (fun W : Submodule ℂ σ.E => FiniteDimensional ℂ W) this)
  have co : ∀ (u u' : σ.E) g, σ'.co u u' g = χ g * σ.co u u' g := fun u u' g => inner_smul_right _ _ _
  refine ⟨σ', fun lam ⟨d, h1, h2⟩ => ?_, fun κ h u u' a b => ?_, fun N ψ hN ⟨u, u', a, b, g, h⟩ =>
    ⟨u, u', (kf _).2 a, (kf _).2 b, g, fun ν hν => ?_⟩⟩
  · obtain ⟨L, hL, br, hE⟩ := tw_alg d.L d.br c
    refine ⟨⟨d.D, L, br, fun X γ h u => ?_, fun k hk u hu => d.D.smul_mem _ (d.compact_stable k hk u hu),
      fun u hu => (kf u).2 (d.kf u hu)⟩, fun u hu => h1 u ((kf u).1 hu), fun k => ?_⟩
    · refine ((h3 X γ h).smul (d.der X γ h u)).congr_deriv ?_
      rw [hL, h.zero, map_one, map_one, one_smul]; rfl
    · have := tr_shift h2 c k
      rw [← hE] at this
      exact this
  · obtain ⟨C, hC⟩ := h u u' ((kf _).1 a) ((kf _).1 b)
    exact ⟨C, fun g => by rw [co, norm_mul, n1, one_mul]; exact hC g⟩
  · have : ∀ n : N, χ (n.1 * g) = χ g := fun n => by rw [map_mul, hχ n.1, hN _ n.2, _root_.one_zpow, one_mul]
    have e : ∀ n : N, starRingEnd ℂ (σ'.co u u' (n.1 * g)) * (ψ n.1)⁻¹ =
        starRingEnd ℂ (χ g) * (starRingEnd ℂ (σ.co u u' (n.1 * g)) * (ψ n.1)⁻¹) := fun n => by
      rw [co, this, map_mul (starRingEnd ℂ), mul_assoc]
    rw [funext e, integral_const_mul]
    exact mul_ne_zero (by simpa using n0 g) (h ν hν)
end UnitaryWhittaker
end
end
section
open MeasureTheory Matrix Topology Set
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer LocalHarmonicAnalysis
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {S : Matrix ι ι ℂ} {S' : Matrix ι' ι' ℂ} {N' : Subgroup (UC S')} {χ' : UC S' → ℂ} {r : ℝ}
theorem lr_mul (ω : UnitaryContinuousRep (UC S × UC S')) (g h x) : (restrictLeftFactor ω).ρ g ((restrictRightFactor ω).ρ h x) = ω.ρ (g, h) x := by
  show ω.ρ (g, 1) (ω.ρ (1, h) x) = _
  rw [← ω.mul]; simp
theorem op_comm (ω : UnitaryContinuousRep (UC S × UC S')) {μ : Measure (UC S)} {m : UC S → ℂ} (hm : Integrable m μ) (h x) :
    (restrictLeftFactor ω).op μ hm ((restrictRightFactor ω).ρ h x) = (restrictRightFactor ω).ρ h ((restrictLeftFactor ω).op μ hm x) := by
  rw [op_ap, op_ap]
  refine Eq.trans ?_ (((restrictRightFactor ω).ρ h).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    ((restrictLeftFactor ω).op_int hm x))
  refine integral_congr_ae (.of_forall fun g => ?_)
  show m g • _ = ω.ρ (1, h) (m g • ω.ρ (g, 1) x)
  rw [lr_mul, map_smul, ← ω.mul]; simp
theorem apriori (hS : IsHermitianInvolution S) (P : Pair S S' N' χ' r) (r0 : 0 ≤ r) {μ : Measure (UC S)} {m : UC S → ℂ}
    (hm : Integrable m μ) (hw : Integrable (fun g => ‖m g‖ * nrm g ^ r) μ) (φ φ' : P.d.D) : ∃ C, ∀ h,
    ‖⟪(restrictLeftFactor P.ω).op μ hm φ'.1, (restrictRightFactor P.ω).ρ h ((restrictLeftFactor P.ω).op μ hm φ.1)⟫_ℂ‖ ≤
      C * hgt h ^ (-(Fintype.card ι : ℝ) / 2) := by
  obtain ⟨C, hC⟩ := P.co_le φ φ'
  set I := ∫ g, ‖m g‖ * nrm g ^ r ∂μ
  refine ⟨I * (I * (cS S ^ r * C)), fun h => ?_⟩
  set b := hgt h ^ (-(Fintype.card ι : ℝ) / 2)
  rw [← op_comm]
  refine (op_inner _ hm hw (K := I * (cS S ^ r * C) * b) fun g => ?_).trans_eq (by ring)
  rw [norm_inner_symm]
  refine (op_inner _ hm hw (K := nrm g ^ r * (cS S ^ r * (C * b))) fun g' => ?_).trans_eq (by ring)
  have h1 := hC (g'⁻¹ * g, h)
  have e : P.ω.ρ (g, h) φ.1 = P.ω.ρ (g', 1) (P.ω.ρ (g'⁻¹ * g, h) φ.1) := by rw [← P.ω.mul]; simp
  rw [lr_mul, norm_inner_symm, e]
  refine (congrArg norm (LinearIsometryEquiv.inner_map_map (P.ω.ρ (g', 1)) _ _)).trans_le (h1.trans ?_)
  have p := Real.rpow_pos_of_pos (nrm_pos (g'⁻¹ * g)) r
  have h2 : 0 ≤ C * b := by
    refine nonneg_of_mul_nonneg_right (a := nrm (g'⁻¹ * g) ^ r) ?_ p
    exact ((norm_nonneg _).trans h1).trans_eq (by ring)
  have c0 := zero_le_one.trans (one_le_cS (S := S))
  have h3 : nrm (g'⁻¹ * g) ^ r ≤ cS S ^ r * nrm g' ^ r * nrm g ^ r := by
    rw [← Real.mul_rpow c0 (nrm_pos _).le, ← Real.mul_rpow (mul_nonneg c0 (nrm_pos _).le) (nrm_pos _).le]
    exact Real.rpow_le_rpow (nrm_pos _).le ((nrm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (nrm_inv hS _) (nrm_pos _).le)) r0
  calc _ = nrm (g'⁻¹ * g) ^ r * (C * b) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h3 h2).trans_eq (by ring)
theorem lift (P : Pair S S' N' χ' r) {μ : Measure (UC S)} [SFinite μ] {m : UC S → ℂ} (mc : Continuous m)
    (hm : Integrable m μ) (hw : Integrable (fun g => ‖m g‖ * nrm g ^ r) μ) (φ : P.d.D) : ∃ Φ : UC S' → P.B,
    StronglyMeasurable Φ ∧ (∃ K, ∀ h, ‖Φ h‖ ≤ nrm h ^ r * K) ∧
    (∀ h, P.j (Φ h) = (restrictRightFactor P.ω).ρ h ((restrictLeftFactor P.ω).op μ hm φ.1)) ∧
    ∀ h, P.lam (Φ h) = ∫ g, m g * P.lam (P.F φ (g, h)) ∂μ := by
  obtain ⟨C, hC⟩ := P.F_le φ
  have ct := P.F_cont φ
  have i := fun h => int_smul mc hw (F := fun g => P.F φ (g, h)) (K := C * nrm h ^ r)
    (ct.comp (by fun_prop)).stronglyMeasurable fun g => (hC (g, h)).trans_eq (by ring)
  refine ⟨fun h => ∫ g, m g • P.F φ (g, h) ∂μ,
    ((mc.comp continuous_fst).smul ct).stronglyMeasurable.integral_prod_left',
    ⟨(∫ g, ‖m g‖ * nrm g ^ r ∂μ) * C, fun h => (i h).2.trans_eq (by ring)⟩, fun h => ?_, fun h => ?_⟩
  · rw [← op_comm, op_ap, ← P.j.integral_comp_comm (i h).1]
    exact integral_congr_ae (.of_forall fun g => by
      show P.j _ = m g • _
      rw [map_smul, P.embeddingActionEq, lr_mul])
  · rw [← P.lam.integral_comp_comm (i h).1]
    simp only [map_smul, smul_eq_mul]
theorem stStep : StVol → CoefficientDecayImprovement → StAdm → StStep := by
  intro _ HS AD ι ι' _ _ _ _ S S' hS hS' e N' χ' r P hχ r0 σ lam lam' κ κ' k ⟨dσ, kσ, iσ⟩ hD h1 h0 inj spr hk hκ hk2
    ⟨u, u', φ0, hu, hu', nz⟩
  let μ : Measure (UC S) := Measure.haar
  have hw : ∀ u : dσ.D, Integrable (fun g => ‖cc σ u.1 u' g‖ * nrm g ^ r) μ := fun u =>
    let ⟨_, hC⟩ := hD u.1 u' (dσ.kf _ u.2) hu'
    int_decay hS μ (cc_cont _ _ _) (fun g => (cc_norm _ _ _ g).trans_le (hC g)) hκ
  have hm := fun u => int_of_wt (cc_cont _ _ _) r0 (hw u)
  let u0 : dσ.D := ⟨u, kσ u hu⟩
  obtain ⟨d2, q, sq, qA, qL⟩ := P.d'.push hS' ((restrictLeftFactor P.ω).op μ (hm u0)) (op_comm P.ω (hm u0))
  have sq' : ∀ y : d2.D, ∃ φ : P.d.D, y.1 = (restrictLeftFactor P.ω).op μ (hm u0) φ.1 := fun y =>
    let ⟨x, hx⟩ := sq y; ⟨⟨x.1, P.eqD.ge x.2⟩, hx ▸ qA x⟩
  obtain ⟨s, s1, s2⟩ := trace_pow_eq_pp_dual e (lam := fun i => lam i) (lam' := fun i => lam' i)
    (fun i => by rw [h1]; push_cast; rfl) (by rw [h0]; push_cast; rfl) fun i j h => inj (Complex.ofReal_injective h)
  have I2 : d2.Inf fun i => lam' i := s2 _ _ fun n => LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := sq y
    rw [← IntertwinesOperatorMatrices.sh (q := q) (M := ElementaryImageMatrix P.d'.L) (N := ElementaryImageMatrix d2.L) (fun i j x => qL _ x), Module.algebraMap_end_apply]
    let φ : P.d.D := ⟨x.1, P.eqD.ge x.2⟩
    refine Subtype.ext ((qA _).trans ?_)
    have := s1 _ _ (((restrictLeftFactor P.ω).op μ (hm u0)).toLinearMap ∘ₗ P.d.D.subtype ∘ₗ LinearMap.applyₗ φ) _ (ElementaryImageMatrix P.d.L)
      (fun k => op_inf hS μ P.d dσ iσ hm u0 k φ) n
    rw [Submodule.coe_smul, qA]
    exact (congrArg ((restrictLeftFactor P.ω).op μ (hm u0)) (P.dual n φ x rfl)).trans this
  have cd : (Fintype.card ι' : ℝ) - 1 = Fintype.card ι := by
    rw [← Fintype.card_congr e, Fintype.card_option]; push_cast; ring
  have dec := HS ι' S' hS' _ d2 lam' k I2 inj spr fun v hv v' hv' => by
    obtain ⟨φ, e1⟩ := sq' ⟨v, hv⟩
    obtain ⟨φ', e2⟩ := sq' ⟨v', hv'⟩
    rw [cd, show v = _ from e1, show v' = _ from e2]
    exact apriori hS P r0 (hm u0) (hw u0) φ φ'
  obtain ⟨i, hi⟩ := P.j.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inj)
  let ℓ : d2.D →ₗ[ℂ] ℂ := P.lam.toLinearMap ∘ₗ i ∘ₗ d2.D.subtype
  have hℓ : ∀ (y : d2.D) b, P.j b = (restrictRightFactor P.ω).ρ 1 y.1 → ℓ y = P.lam b := fun y b h => by
    rw [(restrictRightFactor P.ω).one] at h
    show P.lam (i y.1) = _
    rw [← h]; exact congrArg P.lam (LinearMap.congr_fun hi b)
  have l0 : ℓ ≠ 0 := fun z => by
    obtain ⟨Φ, -, -, a, b⟩ := lift P (cc_cont _ _ _) (hm u0) (hw u0) φ0
    have := hℓ (q ⟨φ0.1, P.eqD.le φ0.2⟩) (Φ 1) (by rw [qA]; exact a 1)
    rw [z, b] at this
    exact nz μ inferInstance this.symm
  obtain ⟨W, ⟨ci, n0, irr⟩, kW, x, xW, lx⟩ := AD ι' S' hS' _ d2 (fun k => ⟨_, I2 k⟩) ℓ l0
  let σ' : URep (UC S') := ((restrictRightFactor P.ω).sub ci).toURep (Submodule.nontrivial_iff_ne_bot.2 n0) fun V hV => by
    have : IsClosed (V.map W.subtype : Set P.ω.E) := ci.1.isClosedEmbedding_subtypeVal.isClosedMap _ hV.1
    rcases irr (V.map W.subtype) (Submodule.map_subtype_le _ _) ⟨this, by
      rintro g _ ⟨y, hy, rfl⟩; exact ⟨_, hV.2 g y hy, rfl⟩⟩ with h | h
    · exact .inl (Submodule.map_injective_of_injective W.injective_subtype (h.trans (Submodule.map_bot _).symm))
    · exact .inr (Submodule.map_injective_of_injective W.injective_subtype (h.trans (Submodule.map_subtype_top _).symm))
  have kf : ∀ y : W, IsKFiniteVector₃ (ur σ') y → y.1 ∈ d2.D := fun y hy =>
    kW _ y.2 (IsKFiniteVector₃.map (π := ur σ') (π' := restrictRightFactor P.ω) W.subtype (fun _ _ => rfl) hy)
  refine ⟨σ', ?_, fun y y' hy hy' => dec κ' hk _ (kf _ hy) _ (kf _ hy'), ?_⟩
  · obtain ⟨d3, p, ip, m3, pL⟩ := d2.sub hS' ci
    refine ⟨d3, fun y hy => m3 y (kf y hy), fun n => LinearMap.ext fun y => ip ?_⟩
    have := (IntertwinesOperatorMatrices.pow (q := p) (M := ElementaryImageMatrix d3.L) (N := ElementaryImageMatrix d2.L) (fun i j x => pL _ x) n).tr y
    rw [I2 n, Module.algebraMap_end_apply, ← map_smul] at this
    exact this
  · obtain ⟨φ, e1⟩ := sq' x
    obtain ⟨Φ, a, ⟨K, b⟩, c, d⟩ := lift P (cc_cont _ _ _) (hm u0) (hw u0) φ
    rw [← e1] at c
    obtain ⟨κ2, k1, k2⟩ := exists_between hk2
    obtain ⟨C, hC⟩ := dec κ2 k2 _ x.2 _ x.2
    refine gen_abs hS' σ' (x := ⟨x.1, xW⟩) (IsKFiniteVector₃.of_map (π := ur σ') (π' := restrictRightFactor P.ω) W.subtype (fun _ _ => rfl)
      W.injective_subtype (d2.kf _ x.2)) (fun z => lx ?_) r0 hC k1.le P.j P.inj W.subtypeL a b c P.lam
      (hℓ x _ (c 1) ▸ lx) hχ.1 fun n hn g => ?_
    · rw [show x = 0 from Subtype.ext (congrArg (fun w : W => w.1) z), map_zero]
    · rw [d, d, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by simp only [P.lam_N _ _ _ n hn]; ring)
end UnitaryWhittaker
end
end
