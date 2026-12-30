import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SphericalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.IdealEigenvectors
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.PureTensors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.SectionLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.ProductIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.GenericComponents
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
section
open NumberField Matrix Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SeparationOfConstants
open UnitaryLift SymplecticTransfer.LocalZetaIntegrals
open SymplecticTransfer (NonzeroOnDiagonalLines rt IsRightInvariantSpace qv)
theorem separation_of_constants_on_lines {ι : Type} [Fintype ι] {σ : ι → Type} [∀ v, Fintype (σ v)] {q : ι → ℝ} (hq : ∀ v, 1 < q v)
    {A B : ∀ v, (σ v → ℂ) → ℂ} (hA : ∀ v, Laurent (q v) (A v)) (hB : ∀ v, Laurent (q v) (B v))
    (h0 : ∀ v, B v ≠ 0) {Y : Set (∀ v, σ v → ℂ)} (hY : ∀ P : MvPolynomial (Σ v, σ v) ℂ,
      (∀ y ∈ Y, ∀ s : ℂ, MvPolynomial.eval (fun j => (q j.1 : ℂ) ^ (y j.1 j.2 + s)) P = 0) → P = 0)
    (hn : ∀ y ∈ Y, ∀ v, ∃ s : ℂ, B v (fun i => y v i + s) ≠ 0)
    (h : ∀ y ∈ Y, ∀ s : ℂ, ∏ v, A v (fun i => y v i + s) = ∏ v, B v fun i => y v i + s) :
    ∃ c : ι → ℂ, (∀ v z, A v z = c v * B v z) ∧ ∏ v, c v = 1 := by
  choose P N hP using hA
  have hB' := hB
  choose Q N' hQ using hB'
  let π : ∀ v, MvPolynomial (σ v) ℂ := fun v => ∏ i, MvPolynomial.X i
  let u : ∀ v, (σ v → ℂ) → ℂ := fun v z => (∏ i, powerPoint (q v) z i) ^ N v * (∏ i, powerPoint (q v) z i) ^ N' v
  have pn : ∀ v (z : σ v → ℂ), ∏ i, powerPoint (q v) z i ≠ 0 := fun v z => Finset.prod_ne_zero_iff.2 fun i _ => by
    have : (q v : ℂ) ≠ 0 := by exact_mod_cast (one_pos.trans (hq v)).ne'
    simp [powerPoint, Complex.cpow_eq_zero_iff, this]
  have u0 : ∀ v z, u v z ≠ 0 := fun v z => mul_ne_zero (pow_ne_zero _ (pn v z)) (pow_ne_zero _ (pn v z))
  have hπ : ∀ v z, MvPolynomial.eval (powerPoint (q v) z) (π v) = ∏ i, powerPoint (q v) z i := fun v z => by simp [π]
  have ea : ∀ v z, MvPolynomial.eval (powerPoint (q v) z) (P v * π v ^ N' v) = A v z * u v z := fun v z => by
    rw [map_mul, map_pow, hπ, ← hP]; ring
  have eb : ∀ v z, MvPolynomial.eval (powerPoint (q v) z) (Q v * π v ^ N v) = B v z * u v z := fun v z => by
    rw [map_mul, map_pow, hπ, ← hQ]; ring
  obtain ⟨c, h1, h2⟩ := sepConst ι σ q hq (fun v => P v * π v ^ N' v) (fun v => Q v * π v ^ N v)
    (fun v e => by
      obtain ⟨z0, hs⟩ := Function.ne_iff.1 (h0 v)
      exact mul_ne_zero hs (u0 v _) (by rw [← eb, e, map_zero])) Y hY fun y hy =>
    (Set.countable_iUnion fun v => SymplecticTransfer.GlobalIntertwining.zeros_count (ldiff (hq v) (hB v) (y v))
      (Function.ne_iff.2 (hn y hy v))).mono fun s hs => by_contra fun hc => hs (by
        simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq] at hc
        refine ⟨fun v => A v (fun i => y v i + s) / B v fun i => y v i + s, fun v => ⟨_, _, rfl, ?_, ?_⟩, ?_⟩
        · rw [eb]; exact mul_ne_zero (hc v) (u0 v _)
        · rw [ea, eb, mul_div_mul_right _ _ (u0 v _)]
        · rw [Finset.prod_div_distrib, h y hy, div_self (Finset.prod_ne_zero_iff.2 fun v _ => hc v)])
  refine ⟨c, fun v z => mul_right_cancel₀ (u0 v z) ?_, h2⟩
  rw [← ea, h1 v, map_mul, MvPolynomial.eval_C, eb, mul_assoc]
section loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {𝔉 : FamilyOverPlaces n v} {l : LTv n v}
theorem hq' (v : V E) : 1 < residueCardAbove v := one_lt_placeResidueCard v
theorem laurent_residueCard_cpow_affine (j : FamilyBlockIndex 𝔉) (k : ℤ) (c : ℂ) {g : ZZ 𝔉 → ℂ} (h : ∀ z, g z = k * z j + c) :
    Laurent (residueCardAbove v) fun z => (qv j.1.1 : ℂ) ^ g z := by
  rw [qv_placeOver_eq_qE j.1]; exact SymplecticTransfer.SphericalLaurentFactors.lq (hq' v) j k c h
theorem laurent_epsilon_shift_half₂ : Laurent (residueCardAbove v) fun z : ZZ 𝔉 => eps 𝔉 l fun j => z j + 1 / 2 :=
  SymplecticTransfer.LC.laurent_finset_prod₂ _ fun j _ => (Laurent.const _).mul (laurent_residueCard_cpow_affine j (-(lf 𝔉 l j).k) (-((lf 𝔉 l j).k * (1 / 2)))
    (g := fun z => -((lf 𝔉 l j).k * (z j + 1 / 2))) fun z => by push_cast; ring)
theorem liL : Laurent (residueCardAbove v) fun z : ZZ 𝔉 => iL 𝔉 l fun j => z j + 1 / 2 :=
  SymplecticTransfer.LC.laurent_finset_prod₂ _ fun j _ => SymplecticTransfer.SphericalLaurentFactors.lpoly (laurent_residueCard_cpow_affine j (-1) (-(1 / 2)) (g := fun z => -(z j + 1 / 2)) fun z => by push_cast; ring) _
theorem lgN : Laurent (residueCardAbove v) (gN 𝔉 l) := laurent_epsilon_shift_half₂.mul liL
theorem lgD : Laurent (residueCardAbove v) (gD 𝔉 l) :=
  SymplecticTransfer.LC.laurent_finset_prod₂ _ fun j _ => SymplecticTransfer.SphericalLaurentFactors.lpoly (laurent_residueCard_cpow_affine j 1 (-(1 / 2)) (g := fun z => -(1 / 2 - z j)) fun z => by push_cast; ring) _
variable (𝔉 l) in
def LocalFactorNormalised : Prop := ∀ j : FamilyBlockIndex 𝔉, (lf 𝔉 l j).c ≠ 0 ∧ (lf 𝔉 l j).P.eval 0 = 1 ∧ (lf 𝔉 l j).Pd.eval 0 = 1
theorem nzN (h : LocalFactorNormalised 𝔉 l) : NonzeroOnDiagonalLines (gN 𝔉 l) := by
  have hq := hq' v
  refine nonzeroOnDiagonalLines_mul hq laurent_epsilon_shift_half₂ liL (fun z₀ => ⟨0, Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (h j).1 ?_⟩) ?_
  · have : (qv j.1.1 : ℂ) ≠ 0 := by exact_mod_cast (one_pos.trans (SymplecticTransfer.one_lt_residueCard₇ j.1.1)).ne'
    simp [Complex.cpow_eq_zero_iff, this]
  · refine nonzeroOnDiagonalLines_prod hq _ (fun j => SymplecticTransfer.SphericalLaurentFactors.lpoly (laurent_residueCard_cpow_affine j (-1) (-(1 / 2)) (g := fun z => -(z j + 1 / 2)) fun z => by push_cast; ring) _) fun j _ => ?_
    rw [qv_placeOver_eq_qE j.1]
    exact SymplecticTransfer.SphericalLaurentFactors.nonzeroOnDiagonalLines_polynomial_eval hq (h j).2.1 (g := fun z : ZZ 𝔉 => -(z j + 1 / 2))
      fun z₀ w => ⟨-w - z₀ j - 1 / 2, by ring⟩
theorem nzD (h : LocalFactorNormalised 𝔉 l) : NonzeroOnDiagonalLines (gD 𝔉 l) := by
  have hq := hq' v
  refine nonzeroOnDiagonalLines_prod hq _ (fun j => SymplecticTransfer.SphericalLaurentFactors.lpoly (laurent_residueCard_cpow_affine j 1 (-(1 / 2)) (g := fun z => -(1 / 2 - z j)) fun z => by push_cast; ring) _) fun j _ => ?_
  rw [qv_placeOver_eq_qE j.1]
  exact SymplecticTransfer.SphericalLaurentFactors.nonzeroOnDiagonalLines_polynomial_eval hq (h j).2.2 (g := fun z : ZZ 𝔉 => -(1 / 2 - z j))
    fun z₀ w => ⟨w + 1 / 2 - z₀ j, by ring⟩
theorem lAs {y : ZZ 𝔉 → Ov v → Fin n → ℂ} (h : ∀ w i, Laurent (residueCardAbove v) fun z => y z w i) :
    Laurent (residueCardAbove v) fun z => invAsaiLValueAtOne (y z) := by
  unfold invAsaiLValueAtOne
  by_cases hs : Split v
  · simp only [if_pos hs]
    refine SymplecticTransfer.LC.laurent_finset_prod₂ _ fun i _ => SymplecticTransfer.LC.laurent_finset_prod₂ _ fun j _ => lsub (Laurent.const 1) ?_
    simpa only [div_eq_mul_inv] using ((h _ i).mul (h _ j)).mul (Laurent.const _)
  · simp only [if_neg hs]
    refine (SymplecticTransfer.LC.laurent_finset_prod₂ _ fun i _ => lsub (Laurent.const 1) ((h _ i).mul (Laurent.const _))).mul
      (SymplecticTransfer.LC.laurent_finset_prod₂ _ fun i _ => SymplecticTransfer.LC.laurent_finset_prod₂ _ fun j _ => lsub (Laurent.const 1) ?_)
    simpa only [div_eq_mul_inv] using ((h _ i).mul (h _ j)).mul (Laurent.const _)
theorem as_ne {y : Ov v → Fin n → ℂ} (h : ∀ w i, ‖y w i‖ < 1) : invAsaiLValueAtOne y ≠ 0 := by
  have hq := hq' v
  have q0 : 0 < residueCardAbove v := by linarith
  have e1 : ∀ w w' i j, ‖y w i * y w' j / residueCardAbove v‖ < 1 := fun w w' i j => by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg q0.le, div_lt_one q0]
    have := mul_lt_mul'' (h w i) (h w' j) (norm_nonneg _) (norm_nonneg _)
    linarith
  have e2 : ∀ w i, ‖y w i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)‖ < 1 := fun w i => by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0]
    have : (residueCardAbove v) ^ ((-1 / 2 : ℂ).re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (by norm_num)
    calc _ ≤ ‖y w i‖ * 1 := by gcongr
      _ < 1 := by simpa using h w i
  unfold invAsaiLValueAtOne
  split_ifs with hs
  · exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => SymplecticTransfer.SphericalLaurentFactors.one_sub_ne (e1 _ _ _ _)
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => SymplecticTransfer.SphericalLaurentFactors.one_sub_ne (e2 _ _))
      (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => SymplecticTransfer.SphericalLaurentFactors.one_sub_ne (e1 _ _ _ _))
theorem yD_yV_apply (χ z : ZZ 𝔉) (w : Ov v) (i : Fin n) : yD (yV 𝔉 χ z) w i =
    (χ ⟨cO w, (𝔉 (cO w)).β.blk i⟩)⁻¹ * (qv (cO w).1 : ℂ) ^ (z ⟨cO w, (𝔉 (cO w)).β.blk i⟩) := by
  simp [yD, yV, SymplecticTransfer.Fam.y, zc, Complex.cpow_neg, mul_comm]
theorem lI (χ : ZZ 𝔉) : Laurent (residueCardAbove v) fun z => invAsaiLValueAtOne (yD (yV 𝔉 χ z)) := by
  refine lAs fun w i => ?_
  simp only [yD_yV_apply]
  exact (Laurent.const _).mul (laurent_residueCard_cpow_affine (𝔉 := 𝔉) ⟨cO w, (𝔉 (cO w)).β.blk i⟩ 1 0
    (g := fun z => z ⟨cO w, (𝔉 (cO w)).β.blk i⟩) fun z => by simp)
theorem nI {χ : ZZ 𝔉} (h : ∀ j, ‖χ j‖ = 1) : (fun z => invAsaiLValueAtOne (yD (yV 𝔉 χ z))) ≠ 0 := fun e => by
  refine as_ne (y := yD (yV 𝔉 χ fun _ => -1)) (fun w i => ?_) (congrFun e _)
  have hq := SymplecticTransfer.one_lt_residueCard₇ (cO w).1
  rw [yD_yV_apply, norm_mul, norm_inv, h, inv_one, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simpa using Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num : (-1 : ℝ) < 0)
end loc
end UnitaryWhittaker.SeparationOfConstants
end
end
section
open NumberField Matrix Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SeparationOfConstants
open UnitaryLift SymplecticTransfer.LocalZetaIntegrals
open SymplecticTransfer (NonzeroOnDiagonalLines rt IsRightInvariantSpace qv)
section dt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
structure JacquetGammaData (𝔉 : FamilyOverPlaces n v) where
  Λ : FunctionalsOverPlaces 𝔉
  a : ZZ 𝔉 → ℂ
  b : ZZ 𝔉 → ℂ
  a' : ZZ 𝔉 → ℂ
  b' : ZZ 𝔉 → ℂ
instance (𝔉 : FamilyOverPlaces n v) : Inhabited (JacquetGammaData 𝔉) := ⟨⟨0, 0, 0, 0, 0⟩⟩
variable {𝔉 𝔊 : FamilyOverPlaces n v} (ψ : Psi v) (P P' : Submodule ℂ (LocalOddUnitary n v → ℂ)) (l l' : LTv n v)
def JacquetGammaData.Ok (d : JacquetGammaData 𝔉) : Prop := IsJacquetFunctionalOverPlaces 𝔉 ψ d.Λ ∧ IsGamma 𝔉 d.Λ P d.a d.b ∧ IsGamma 𝔉 d.Λ P' d.a' d.b'
def JacquetGammaData.A (d : JacquetGammaData 𝔉) (z : ZZ 𝔉) : ℂ := d.a z * gN 𝔉 l z * (d.b' z * gD 𝔉 l' z)
def JacquetGammaData.B (d : JacquetGammaData 𝔉) (z : ZZ 𝔉) : ℂ := d.a' z * gN 𝔉 l' z * (d.b z * gD 𝔉 l z)
variable {ψ P P' l l'} {d : JacquetGammaData 𝔉}
theorem JacquetGammaData.Ok.lA (h : d.Ok ψ P P') : Laurent (residueCardAbove v) (d.A l l') := (h.2.1.1.mul lgN).mul (h.2.2.2.1.mul lgD)
theorem JacquetGammaData.Ok.lB (h : d.Ok ψ P P') : Laurent (residueCardAbove v) (d.B l l') := (h.2.2.1.mul lgN).mul (h.2.1.2.1.mul lgD)
theorem JacquetGammaData.Ok.nzB (h : d.Ok ψ P P') (hl : LocalFactorNormalised 𝔉 l) (hl' : LocalFactorNormalised 𝔉 l') {z : ZZ 𝔉} (ha : NonzeroOnDiagonalLineThrough z d.a') : NonzeroOnDiagonalLineThrough z (d.B l l') :=
  have hq := hq' v
  NonzeroOnDiagonalLineThrough.mul hq (h.2.2.1.mul lgN) (h.2.1.2.1.mul lgD) (NonzeroOnDiagonalLineThrough.mul hq h.2.2.1 lgN ha (nzN hl' z))
    (NonzeroOnDiagonalLineThrough.mul hq h.2.1.2.1 lgD (h.2.1.2.2.1 z) (nzD hl z))
theorem transfer {e : JacquetGammaData 𝔊} (hd : d.Ok ψ P P') (he : e.Ok ψ P P') (hl : LocalFactorNormalised 𝔊 l) (hl' : LocalFactorNormalised 𝔊 l') {z : ZZ 𝔉}
    {z' : ZZ 𝔊} {c : ℂ}
    (L1 : ∀ s : ℂ, d.a (fun j => z j + s) * e.b (fun j => z' j + s) = e.a (fun j => z' j + s) * d.b fun j => z j + s)
    (L2 : ∀ s : ℂ, d.a' (fun j => z j + s) * e.b' (fun j => z' j + s) = e.a' (fun j => z' j + s) * d.b' fun j => z j + s)
    (M1 : ∀ s : ℂ, gN 𝔉 l (fun j => z j + s) * gD 𝔊 l (fun j => z' j + s) =
      gN 𝔊 l (fun j => z' j + s) * gD 𝔉 l fun j => z j + s)
    (M2 : ∀ s : ℂ, gN 𝔉 l' (fun j => z j + s) * gD 𝔊 l' (fun j => z' j + s) =
      gN 𝔊 l' (fun j => z' j + s) * gD 𝔉 l' fun j => z j + s)
    (h : ∀ t, e.A l l' t = c * e.B l l' t) (s : ℂ) :
    d.A l l' (fun j => z j + s) = c * d.B l l' fun j => z j + s := by
  have hq := hq' v
  have lK := ((he.2.1.2.1.mul he.2.2.2.1).mul (lgD (𝔉 := 𝔊) (l := l))).mul (lgN (𝔉 := 𝔊) (l := l'))
  have nK := nonzeroOnDiagonalLines_mul hq ((he.2.1.2.1.mul he.2.2.2.1).mul (lgD (𝔉 := 𝔊) (l := l))) (lgN (𝔉 := 𝔊) (l := l'))
    (nonzeroOnDiagonalLines_mul hq (he.2.1.2.1.mul he.2.2.2.1) (lgD (𝔉 := 𝔊) (l := l))
      (nonzeroOnDiagonalLines_mul hq he.2.1.2.1 he.2.2.2.1 he.2.1.2.2.1 he.2.2.2.2.1) (nzD hl)) (nzN hl')
  refine SymplecticTransfer.E1.cancel1 (ldiff hq lK z') (nK z') (ldiff hq hd.lA z) ((ldiff hq hd.lB z).const_mul c) (fun s => ?_) s
  have H := h fun j => z' j + s
  simp only [JacquetGammaData.A, JacquetGammaData.B] at H ⊢
  linear_combination (e.b' (fun j => z' j + s) * gD 𝔊 l (fun j => z' j + s) * gN 𝔊 l' (fun j => z' j + s) *
      gN 𝔉 l (fun j => z j + s) * d.b' (fun j => z j + s) * gD 𝔉 l' (fun j => z j + s)) * L1 s +
    (e.a (fun j => z' j + s) * d.b (fun j => z j + s) * e.b' (fun j => z' j + s) * gN 𝔊 l' (fun j => z' j + s) *
      d.b' (fun j => z j + s) * gD 𝔉 l' (fun j => z j + s)) * M1 s -
    (e.a (fun j => z' j + s) * d.b (fun j => z j + s) * e.b' (fun j => z' j + s) * gN 𝔊 l (fun j => z' j + s) *
      gD 𝔉 l (fun j => z j + s) * d.b' (fun j => z j + s)) * M2 s +
    (d.b (fun j => z j + s) * gD 𝔉 l (fun j => z j + s) * d.b' (fun j => z j + s) * gN 𝔉 l' (fun j => z j + s)) * H -
    (c * e.b (fun j => z' j + s) * gD 𝔊 l (fun j => z' j + s) * gN 𝔊 l' (fun j => z' j + s) *
      gN 𝔉 l' (fun j => z j + s) * d.b (fun j => z j + s) * gD 𝔉 l (fun j => z j + s)) * L2 s
theorem unr_one (hU : StUnr ψ 𝔉) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) {χ : ZZ 𝔉} (hχ : IsSat 𝔉 χ) (h1 : ∀ j, ‖χ j‖ = 1)
    {θ θ' : ℝ} (t1 : θ < 1 / 2) (t2 : θ' < 1 / 2) (w1 : IsUnitaryWhittakerModel ψ P) (w2 : IsUnitaryWhittakerModel ψ P') (x1 : OddUnitaryExponentBound P θ) (x2 : OddUnitaryExponentBound P' θ')
    (g1 : ∃ W ∈ P, ∃ t, IsNormalizedSphericalOddUnitary W ∧ UnitaryCasselmanShalikaFormula t W ∧ IsUnramifiedLocalFactor l t) (g2 : ∃ W ∈ P', ∃ t, IsNormalizedSphericalOddUnitary W ∧ UnitaryCasselmanShalikaFormula t W ∧ IsUnramifiedLocalFactor l' t)
    (hd : d.Ok ψ P P') (z : ZZ 𝔉) : d.A l l' z = d.B l l' z := by
  have hq := hq' v
  obtain ⟨mn, md, lmn, lmd, mn0, md0, -, key⟩ := hU ho hu χ hχ
  have e1 := key P l d.Λ d.a d.b θ t1 w1 x1 g1 hd.1 hd.2.1
  have e2 := key P' l' d.Λ d.a' d.b' θ' t2 w2 x2 g2 hd.1 hd.2.2
  refine laurent_mul_left_cancel₂ hq (A := fun z => md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) (lmd.mul (lI χ)) (lne hq lmd (lI χ) md0 (nI h1))
    hd.lA hd.lB (fun z => ?_) z
  simp only [JacquetGammaData.A, JacquetGammaData.B]
  linear_combination (d.b' z * gD 𝔉 l' z) * e1 z - (d.b z * gD 𝔉 l z) * e2 z
theorem tr {y : ZZ 𝔉} {y' : ZZ 𝔊}
    (e : ∀ w, (⟨𝔉 w, zc y w⟩ : Σ f : SymplecticTransfer.Fam n w.1, f.Z) = ⟨𝔊 w, zc y' w⟩) (d : JacquetGammaData 𝔊) :
    ∃ d' : JacquetGammaData 𝔉, (d.Ok ψ P P' → d'.Ok ψ P P') ∧ (NonzeroOnDiagonalLineThrough y d'.a → NonzeroOnDiagonalLineThrough y' d.a) ∧ (NonzeroOnDiagonalLineThrough y d'.a' → NonzeroOnDiagonalLineThrough y' d.a') ∧
      ∀ s : ℂ, d'.A l l' (fun j => y j + s) = d.A l l' (fun j => y' j + s) ∧
        d'.B l l' (fun j => y j + s) = d.B l l' fun j => y' j + s := by
  obtain rfl : 𝔉 = 𝔊 := funext fun w => congrArg Sigma.fst (e w)
  obtain rfl : y = y' := funext fun ⟨w, i⟩ => congrFun (eq_of_heq (Sigma.mk.inj (e w)).2) i
  exact ⟨d, id, id, id, fun _ => ⟨rfl, rfl⟩⟩
theorem trF (e : 𝔉 = 𝔊) (d : JacquetGammaData 𝔉) : ∃ d' : JacquetGammaData 𝔊, (d.Ok ψ P P' → d'.Ok ψ P P') ∧
    (∀ c, (∀ z, d'.A l l' z = c * d'.B l l' z) → ∀ z, d.A l l' z = c * d.B l l' z) ∧
    ((∃ z, d'.B l l' z ≠ 0) → ∃ z, d.B l l' z ≠ 0) := by
  subst e
  exact ⟨d, id, fun _ => id, id⟩
end dt
section pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (hn : 1 ≤ n) (ψ : UnramifiedTraceCharacter E)
  (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (w : AdelicSymplecticBasics.Pl E)
open SymplecticTransfer (Fam)
open UnitaryWhittaker.AdelicProductDensity
include hn
theorem supp : SymplecticTransfer.InSupp n (ψ.loc w) := LocalHarmonicAnalysis.inSupp hn (LocalHarmonicAnalysis.GelfandKazhdan.inWhAll E n LocalHarmonicAnalysis.inIrrAdm LocalHarmonicAnalysis.casselmanCriterionGL_holds) _ (ψ.loc_cont w) (ψ.loc_ne w)
theorem gen : SymplecticTransfer.InGen n (ψ.loc w) := WhittakerFunctionals.inGen n (ψ.loc_cont w)
theorem loc_T : ∃ T, Eqv (π.loc w) T ∧ T ≠ 0 ∧ ∀ y, T y ∈ AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w) := by
  obtain ⟨W, ⟨Λ, hΛ, y, rfl⟩, h0⟩ := gen_chi (by omega) ψ.ps (ψ.loc_eq w) (locF E n π w).1
  refine ⟨{ toFun := fun y g => Λ ((π.loc w).π g y)
            map_add' := fun a b => funext fun g => by simp
            map_smul' := fun c a => funext fun g => by simp }, fun g y => funext fun a => by
      simp [rt, map_mul, Module.End.mul_apply], fun e => h0 ?_, fun y => ⟨Λ, hΛ, y, rfl⟩⟩
  exact LinearMap.congr_fun e y
theorem exists_local_whittaker_ne_zero : ∃ W ∈ AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w), W ≠ 0 := gen_chi (by omega) ψ.ps (ψ.loc_eq w) (locF E n π w).1
theorem sc_of : ∃ 𝔤 : Fam n w, 𝔤.IsSupercuspidalFamily₂ ∧ ∃ z, AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w) ⊆ 𝔤.FamilyWhittakerModel (ψ.loc w) z := by
  have g := (locF E n π w).1.1
  have ha := (locF E n π w).2.1
  obtain ⟨T, hT, h0, -⟩ := loc_T hn ψ π w
  obtain ⟨𝔤, sc, z, sq⟩ := (supp hn ψ w).1 _ (irr_range g ha hT h0)
  exact ⟨𝔤, sc, z, whittaker_subset_of_subquotient g ha (gen hn ψ w) hT h0 sq⟩
theorem unr_of (hs : (π.loc w).Sph) : ∃ 𝔤 : Fam n w, 𝔤.Unr ∧ ∃ z, AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w) ⊆ 𝔤.FamilyWhittakerModel (ψ.loc w) z := by
  have g := (locF E n π w).1.1
  have ha := (locF E n π w).2.1
  obtain ⟨T, hT, h0, -⟩ := loc_T hn ψ π w
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨𝔤, sc, z, sq⟩ := (supp hn ψ w).2.1 _ (irr_range g ha hT h0) ⟨T y, ⟨y, rfl⟩, fun e =>
    y0 (eqv_inj g hT h0 (e.trans (map_zero T).symm)), fun k hk => by rw [← hT, hy k hk]⟩
  exact ⟨𝔤, sc, z, whittaker_subset_of_subquotient g ha (gen hn ψ w) hT h0 sq⟩
theorem inf_ne {A B : Submodule ℂ (SymplecticTransfer.FnL n w)} (h : AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w) ⊆ A)
    (h' : AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w) ⊆ B) : A ⊓ B ≠ ⊥ := fun e => by
  obtain ⟨W, hW, h0⟩ := exists_local_whittaker_ne_zero hn ψ π w
  exact h0 ((Submodule.mem_bot ℂ).1 (e ▸ Submodule.mem_inf.2 ⟨h hW, h' hW⟩))
theorem through (𝔣 : Fam n w) (z) : ∃ 𝔤 : Fam n w, 𝔤.IsSupercuspidalFamily₂ ∧ ∃ z', 𝔣.FamilyWhittakerModel (ψ.loc w) z ⊓ 𝔤.FamilyWhittakerModel (ψ.loc w) z' ≠ ⊥ := by
  obtain ⟨𝒱, a, b⟩ := (supp hn ψ w).2.2.1 𝔣 z
  obtain ⟨𝔤, sc, z', sq⟩ := (supp hn ψ w).1 𝒱 a
  have le := gen hn ψ w 𝔤 z' 𝒱 a (fun W hW => SymplecticTransfer.Fam.isWhittakerFunctionGL_of_mem_WM (b hW)) sq
  exact ⟨𝔤, sc, z', fun e => a.2.1 (le_bot_iff.1 (e ▸ le_inf b le))⟩
omit ψ in
theorem sc_r1 (ψ : UnramifiedTraceCharacter E) : ∃ 𝔤 : Fam n w, 𝔤.IsSupercuspidalFamily₂ ∧ 𝔤.β.r = 1 := (supp hn ψ w).2.2.2
end pl
end UnitaryWhittaker.SeparationOfConstants
end
end
section
open NumberField Matrix Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SeparationOfConstants
open UnitaryLift SymplecticTransfer.LocalZetaIntegrals
open SymplecticTransfer (NonzeroOnDiagonalLines rt IsRightInvariantSpace qv Fam)
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {σ σ' : Rep E n} {𝒲 𝒲' : WMs E n} {ζ ζ' : Pl E → ℂ}
theorem exists_prod_localFactor_eq (h32 : GammaRatioProductOne m σ0 ℒ) (h1 : InT m σ0 σ 𝒲 ζ) (h1' : InT m σ0 σ' 𝒲' ζ') {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
    (hc : AutomorphicRepresentationsGL.Cen π.1 0) (τ : ∀ w : Pl E, Σ f : Fam n w, f.Z)
    (hle : ∀ w, AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w) ⊆ (τ w).1.FamilyWhittakerModel (ψ.loc w) (τ w).2) (T : Finset (V E))
    (hoff : ∀ v ∉ T, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v ∧ (∀ w : Ov v, (τ w.1).1.Unr) ∧ ∀ w : Ov v, (π.loc w.1).Sph)
    (𝔉 : ∀ v, FamilyOverPlaces n v) (y : ∀ v, ZZ (𝔉 v)) (hF : ∀ v ∈ T, ∀ w : Ov v, τ w.1 = ⟨𝔉 v w, zc (y v) w⟩)
    (d : ∀ v, JacquetGammaData (𝔉 v)) (hd : ∀ v ∈ T, (d v).Ok (ψ.at v) (𝒲 v) (𝒲' v)) :
    (∀ v ∈ T, NonzeroOnDiagonalLineThrough (y v) (d v).a ∧ NonzeroOnDiagonalLineThrough (y v) (d v).a') ∧ ∀ s : ℂ,
      ∏ v ∈ T, (d v).A (ℒ.at σ v) (ℒ.at σ' v) (fun j => y v j + s) =
      ∏ v ∈ T, (d v).B (ℒ.at σ v) (ℒ.at σ' v) fun j => y v j + s := by
  classical
  let p : CuspLocalWhittakerData ψ π := ⟨fun w => (τ w).1, fun w => (τ w).2, hle⟩
  have ex : ∀ v, ∃ d' : JacquetGammaData (p.F v), v ∈ T → d'.Ok (ψ.at v) (𝒲 v) (𝒲' v) ∧ (NonzeroOnDiagonalLineThrough (p.Z v) d'.a → NonzeroOnDiagonalLineThrough (y v) (d v).a) ∧
      (NonzeroOnDiagonalLineThrough (p.Z v) d'.a' → NonzeroOnDiagonalLineThrough (y v) (d v).a') ∧ ∀ s : ℂ,
      d'.A (ℒ.at σ v) (ℒ.at σ' v) (fun j => p.Z v j + s) = (d v).A (ℒ.at σ v) (ℒ.at σ' v) (fun j => y v j + s) ∧
      d'.B (ℒ.at σ v) (ℒ.at σ' v) (fun j => p.Z v j + s) = (d v).B (ℒ.at σ v) (ℒ.at σ' v) fun j => y v j + s := fun v => by
    by_cases hv : v ∈ T
    · obtain ⟨d', a, b, c, e⟩ := tr (𝔉 := p.F v) (y := p.Z v) (y' := y v) (ψ := ψ.at v) (P := 𝒲 v) (P' := 𝒲' v)
        (l := ℒ.at σ v) (l' := ℒ.at σ' v) (fun w => hF v hv w) (d v)
      exact ⟨d', fun _ => ⟨a (hd v hv), b, c, e⟩⟩
    · exact ⟨default, fun h => absurd h hv⟩
  choose d' hd' using ex
  obtain ⟨n1, n2⟩ := h32 σ 𝒲 ζ σ' 𝒲' ζ' π h1 h1' hc p T
    (fun v hv => ⟨(hoff v hv).1, fun w => (hoff v hv).2.2.1 w, (hoff v hv).2.2.2⟩)
    (fun v hv => ⟨(hoff v hv).2.1, fun w => (hoff v hv).2.2.1 w, (hoff v hv).2.2.2⟩)
    (fun v => (d' v).Λ) (fun v => (d' v).a) (fun v => (d' v).b) (fun v => (d' v).a') (fun v => (d' v).b')
    (fun v hv => ⟨(hd' v hv).1.1, (hd' v hv).1.2.1, (hd' v hv).1.2.2⟩)
  refine ⟨fun v hv => ⟨(hd' v hv).2.1 (n1 v hv).1, (hd' v hv).2.2.1 (n1 v hv).2⟩, fun s => ?_⟩
  refine (Finset.prod_congr rfl fun v hv => ((hd' v hv).2.2.2 s).1.symm).trans
    (Eq.trans ?_ (Finset.prod_congr rfl fun v hv => ((hd' v hv).2.2.2 s).2))
  exact n2 s
theorem lb (L : Lift m σ0 ℒ) (h1 : InT m σ0 σ 𝒲 ζ) (v : V E) (𝔉 : FamilyOverPlaces n v) : LocalFactorNormalised 𝔉 (ℒ.at σ v) := fun j =>
  have b := L.basic σ 𝒲 ζ h1 j.1.1 (𝔉 j.1).β j.2 ((𝔉 j.1).δ j.2)
  ⟨b.1, (b.2 _ (Or.inl rfl)).1, (b.2 _ (Or.inr rfl)).1⟩
theorem glue (u : ∀ v : V E, FamilyOverPlaces n v) (v : V E) (w : Ov v) : u v w = u (orb w.1) (atO w.1) := by
  have : ∀ v' (h : v = v') (hw : w.1 ∈ v'.1), u v w = u v' ⟨w.1, hw⟩ := by rintro _ rfl _; rfl
  exact this _ (orb_val w).symm _
variable (m σ0 ℒ σ 𝒲 ζ σ' 𝒲' ζ') in
structure Cx : Prop where
  hn : 1 ≤ n
  hE : Unr E
  h1 : InT m σ0 σ 𝒲 ζ
  h1' : InT m σ0 σ' 𝒲' ζ'
  L : Lift m σ0 ℒ
  h31 : CuspidalDensityOnTori₂
  h32 : GammaRatioProductOne m σ0 ℒ
  fl : FlatFamiliesAll
  cs : CasselmanShalikaFamiliesAll
  t24 : UnitaryLift.ExistsGammaFactorAll
  ln : UnitaryLift.LineRestrictionAll
  un : UnramifiedComputationAll
variable (C : Cx m σ0 ℒ σ σ' 𝒲 𝒲' ζ ζ')
include C
theorem Cx.ok (v : V E) : IsUnramifiedAdditiveDatum (ψ.at v) := tOK E ψ C.hE v
theorem Cx.dat {v : V E} (𝔉 : FamilyOverPlaces n v) : ∃ d : JacquetGammaData 𝔉, d.Ok (ψ.at v) (𝒲 v) (𝒲' v) := by
  obtain ⟨Λ, hΛ⟩ := (C.fl E n v (ψ.at v) C.hn (C.ok v) 𝔉 (𝒲 v)).1
  obtain ⟨θ, t, x⟩ := C.L.exp σ 𝒲 ζ C.h1 v
  obtain ⟨θ', t', x'⟩ := C.L.exp σ' 𝒲' ζ' C.h1' v
  obtain ⟨a, b, h⟩ := C.t24 E n v (ψ.at v) C.hn (C.ok v) 𝔉 (𝒲 v) θ t (C.h1.2.2.1.1 v) x Λ hΛ
  obtain ⟨a', b', h'⟩ := C.t24 E n v (ψ.at v) C.hn (C.ok v) 𝔉 (𝒲' v) θ' t' (C.h1'.2.2.1.1 v) x' Λ hΛ
  exact ⟨⟨Λ, a, b, a', b'⟩, hΛ, h, h'⟩
theorem Cx.move {v : V E} {𝔉 𝔊 : FamilyOverPlaces n v} {d : JacquetGammaData 𝔉} {e : JacquetGammaData 𝔊} (hd : d.Ok (ψ.at v) (𝒲 v) (𝒲' v))
    (he : e.Ok (ψ.at v) (𝒲 v) (𝒲' v)) {z : ZZ 𝔉} {z' : ZZ 𝔊}
    (h0 : ∀ w, (𝔉 w).FamilyWhittakerModel (ψ.loc w.1) (zc z w) ⊓ (𝔊 w).FamilyWhittakerModel (ψ.loc w.1) (zc z' w) ≠ ⊥) {c : ℂ}
    (h : ∀ t, e.A (ℒ.at σ v) (ℒ.at σ' v) t = c * e.B (ℒ.at σ v) (ℒ.at σ' v) t) (s : ℂ) :
    d.A (ℒ.at σ v) (ℒ.at σ' v) (fun j => z j + s) = c * d.B (ℒ.at σ v) (ℒ.at σ' v) fun j => z j + s := by
  obtain ⟨θ, t, x⟩ := C.L.exp σ 𝒲 ζ C.h1 v
  obtain ⟨θ', t', x'⟩ := C.L.exp σ' 𝒲' ζ' C.h1' v
  exact transfer hd he (lb C.L C.h1 v 𝔊) (lb C.L C.h1' v 𝔊)
    (C.ln E n v (ψ.at v) C.hn (C.ok v) 𝔉 (𝒲 v) θ t (C.h1.2.2.1.1 v) x 𝔊 z z' d.Λ e.Λ d.a d.b e.a e.b h0 hd.1 he.1
      hd.2.1 he.2.1)
    (C.ln E n v (ψ.at v) C.hn (C.ok v) 𝔉 (𝒲' v) θ' t' (C.h1'.2.2.1.1 v) x' 𝔊 z z' d.Λ e.Λ d.a' d.b' e.a' e.b' h0 hd.1
      he.1 hd.2.2 he.2.2)
    (C.L.mul σ 𝒲 ζ C.h1 v 𝔉 𝔊 z z' h0) (C.L.mul σ' 𝒲' ζ' C.h1' v 𝔉 𝔊 z z' h0) h s
theorem Cx.nz {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (hc : AutomorphicRepresentationsGL.Cen π.1 0) (R : Finset (V E))
    (hR : ∀ v ∉ R, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v) (hS : ∀ v ∉ R, ∀ w : Ov v, (π.loc w.1).Sph) {v : V E}
    (hv : v ∈ R) {𝔉 : FamilyOverPlaces n v} {z : ZZ 𝔉}
    (hle : ∀ w : Ov v, AutomorphicRepresentationsGL.Wh (π.loc w.1) (ψ.loc w.1) ⊆ (𝔉 w).FamilyWhittakerModel (ψ.loc w.1) (zc z w)) {d : JacquetGammaData 𝔉}
    (hd : d.Ok (ψ.at v) (𝒲 v) (𝒲' v)) : NonzeroOnDiagonalLineThrough z d.a ∧ NonzeroOnDiagonalLineThrough z d.a' := by
  classical
  have ex : ∀ w : Pl E, ∃ t : Σ f : Fam n w, f.Z, AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w) ⊆ t.1.FamilyWhittakerModel (ψ.loc w) t.2 ∧
      (∀ h : w ∈ v.1, t = ⟨𝔉 ⟨w, h⟩, zc z ⟨w, h⟩⟩) ∧ (w ∉ v.1 → (π.loc w).Sph → t.1.Unr) := fun w => by
    by_cases h : w ∈ v.1
    · exact ⟨⟨_, _⟩, hle ⟨w, h⟩, fun _ => rfl, fun h' => absurd h h'⟩
    · by_cases hs : (π.loc w).Sph
      · obtain ⟨𝔤, u, z', l⟩ := unr_of C.hn ψ π w hs
        exact ⟨⟨𝔤, z'⟩, l, fun h' => absurd h' h, fun _ _ => u⟩
      · obtain ⟨𝔤, u, z', l⟩ := sc_of C.hn ψ π w
        exact ⟨⟨𝔤, z'⟩, l, fun h' => absurd h' h, fun _ h' => absurd h' hs⟩
  choose τ t1 t2 t3 using ex
  let 𝔊 : ∀ v', FamilyOverPlaces n v' := fun v' w => (τ w.1).1
  let y : ∀ v', ZZ (𝔊 v') := fun v' j => (τ j.1.1).2 j.2
  have ex2 : ∀ v', ∃ d' : JacquetGammaData (𝔊 v'), d'.Ok (ψ.at v') (𝒲 v') (𝒲' v') ∧ (v' = v → (NonzeroOnDiagonalLineThrough (y v') d'.a → NonzeroOnDiagonalLineThrough z d.a) ∧
      (NonzeroOnDiagonalLineThrough (y v') d'.a' → NonzeroOnDiagonalLineThrough z d.a')) := fun v' => by
    by_cases e : v' = v
    · subst e
      obtain ⟨d', a, b, c, -⟩ := tr (𝔉 := 𝔊 v') (y := y v') (y' := z) (ψ := ψ.at v') (P := 𝒲 v') (P' := 𝒲' v')
        (l := ℒ.at σ v') (l' := ℒ.at σ' v') (fun w => t2 w.1 w.2) d
      exact ⟨d', a hd, fun _ => ⟨b, c⟩⟩
    · obtain ⟨d', h⟩ := C.dat (𝔊 v')
      exact ⟨d', h, fun h' => absurd h' e⟩
  choose d' hd1 hd2 using ex2
  obtain ⟨n1, -⟩ := exists_prod_localFactor_eq C.h32 C.h1 C.h1' hc τ t1 R (fun v' hv' => ⟨(hR v' hv').1, (hR v' hv').2, fun w =>
    t3 w.1 (fun h => hv' (by rw [← orb_val w, mem_iff_orb.1 h]; exact hv)) (hS v' hv' w), hS v' hv'⟩) 𝔊 y
    (fun _ _ _ => rfl) d' (fun v' _ => hd1 v')
  exact ⟨(hd2 v rfl).1 (n1 v hv).1, (hd2 v rfl).2 (n1 v hv).2⟩
end UnitaryWhittaker.SeparationOfConstants
end
end
section
open NumberField Matrix Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SeparationOfConstants
open UnitaryLift SymplecticTransfer.LocalZetaIntegrals
open SymplecticTransfer (NonzeroOnDiagonalLines rt IsRightInvariantSpace qv Fam)
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {σ σ' : Rep E n} {𝒲 𝒲' : WMs E n} {ζ ζ' : Pl E → ℂ}
variable (C : Cx m σ0 ℒ σ σ' 𝒲 𝒲' ζ ζ')
include C
theorem Cx.exists_local_constants_prod_eq_one (g : ∀ w, Fam n w) (hg : ∀ w, (g w).IsSupercuspidalFamily₂) (T : Finset (V E))
    (hT : ∀ v ∉ T, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v) (d : ∀ v, JacquetGammaData (fun w : Ov v => g w.1))
    (hd : ∀ v, (d v).Ok (ψ.at v) (𝒲 v) (𝒲' v)) (hu : ∃ u ∈ T, ∃ w : Ov u, (g w.1).β.r = 1) :
    (∃ π : AutomorphicRepresentationsGL.Cusp E (Fin n), AutomorphicRepresentationsGL.Cen π.1 0 ∧ ∀ v ∉ T, ∀ w : Ov v, (π.loc w.1).Sph) ∧
    ∃ c : V E → ℂ, (∀ v ∈ T, (∀ z, (d v).A (ℒ.at σ v) (ℒ.at σ' v) z = c v * (d v).B (ℒ.at σ v) (ℒ.at σ' v) z) ∧
      ∃ z, (d v).B (ℒ.at σ v) (ℒ.at σ' v) z ≠ 0) ∧ ∏ v ∈ T, c v = 1 := by
  classical
  let S' : Finset (Pl E) := T.biUnion fun v => v.1
  have mS : ∀ {w}, w ∈ S' ↔ orb w ∈ T := fun {w} => by
    simp only [S', Finset.mem_biUnion]
    exact ⟨fun ⟨v, h, h'⟩ => (mem_iff_orb.1 h') ▸ h, fun h => ⟨_, h, mem_iff_orb.2 rfl⟩⟩
  have mT : ∀ (v : T) (w : Ov v.1), w.1 ∈ S' := fun v w => mS.2 ((orb_val w).symm ▸ v.2)
  let Y : Set (∀ v : T, ZZ (fun w : Ov v.1 => g w.1)) := {y | ∃ π : AutomorphicRepresentationsGL.Cusp E (Fin n), AutomorphicRepresentationsGL.Cen π.1 0 ∧
    (∀ w ∉ S', (π.loc w).Sph) ∧ ∀ (v : T) (w : Ov v.1), AutomorphicRepresentationsGL.Generic (π.loc w.1) (ψ.loc w.1) ∧
      AutomorphicRepresentationsGL.Wh (π.loc w.1) (ψ.loc w.1) ⊆ (g w.1).FamilyWhittakerModel (ψ.loc w.1) (zc (y v) w)}
  have hY : ∀ Q : MvPolynomial (Σ v : T, FamilyBlockIndex (fun w : Ov v.1 => g w.1)) ℂ,
      (∀ y ∈ Y, ∀ s : ℂ, MvPolynomial.eval (fun j => (residueCardAbove j.1.1 : ℂ) ^ (y j.1 j.2 + s)) Q = 0) → Q = 0 := by
    intro Q hQ
    let e : (Σ v : T, FamilyBlockIndex (fun w : Ov v.1 => g w.1)) → (Σ w : S', Fin (g w.1).β.r) :=
      fun j => ⟨⟨j.2.1.1, mT j.1 j.2.1⟩, j.2.2⟩
    have ei : Function.Injective e := by
      rintro ⟨v, w, i⟩ ⟨v', w', i'⟩ h
      have e1 : w.1 = w'.1 := congrArg (fun x => x.1.1) h
      obtain rfl : v = v' := Subtype.ext ((orb_val w).symm.trans ((congrArg orb e1).trans (orb_val w')))
      obtain rfl : w = w' := Subtype.ext e1
      obtain rfl : i = i' := eq_of_heq (Sigma.mk.inj h).2
      rfl
    obtain ⟨u, hu, w, hw⟩ := hu
    have := C.h31 E n C.hn ψ.loc (fun w => ⟨ψ.loc_cont w, ψ.loc_ne w⟩) ⟨ψ.χ, ψ.ps, ψ.loc_eq⟩ S' (fun w => g w.1)
      (fun w => hg w.1) ⟨⟨w.1, mT ⟨u, hu⟩ w⟩, hw⟩ (MvPolynomial.rename e Q) (fun π hc hs y hy s => by
        rw [MvPolynomial.eval_rename]
        have := hQ (fun v j => y ⟨j.1.1, mT v j.1⟩ j.2) ⟨π, hc, hs, fun v w => hy ⟨w.1, mT v w⟩⟩ s
        refine Eq.trans (congrArg (fun f => MvPolynomial.eval f Q) (funext fun j => ?_)) this
        show ((qv j.2.1.1 : ℝ) : ℂ) ^ _ = _
        rw [qv_placeOver_eq_qE j.2.1])
    exact MvPolynomial.rename_injective e ei (this.trans (map_zero _).symm)
  obtain ⟨y0, hy0⟩ : Y.Nonempty := by
    by_contra h
    exact one_ne_zero (hY 1 fun y hy => absurd ⟨y, hy⟩ h)
  have key : ∀ y ∈ Y, (∀ v : T, NonzeroOnDiagonalLineThrough (y v) (d v.1).a') ∧ ∀ s : ℂ,
      ∏ v : T, (d v.1).A (ℒ.at σ v.1) (ℒ.at σ' v.1) (fun j => y v j + s) =
      ∏ v : T, (d v.1).B (ℒ.at σ v.1) (ℒ.at σ' v.1) fun j => y v j + s := by
    rintro y ⟨π, hc, hs, hy⟩
    have ex : ∀ w, ∃ t : Σ f : Fam n w, f.Z, AutomorphicRepresentationsGL.Wh (π.loc w) (ψ.loc w) ⊆ t.1.FamilyWhittakerModel (ψ.loc w) t.2 ∧
        (∀ (v : T) (h : w ∈ v.1.1), t = ⟨g w, zc (y v) ⟨w, h⟩⟩) ∧ (w ∉ S' → t.1.Unr) := fun w => by
      by_cases h : w ∈ S'
      · have hw : w ∈ (orb w).1 := mem_iff_orb.2 rfl
        refine ⟨⟨g w, zc (y ⟨orb w, mS.1 h⟩) ⟨w, hw⟩⟩, (hy ⟨orb w, mS.1 h⟩ ⟨w, hw⟩).2, fun v h' => ?_,
          fun h' => absurd h h'⟩
        obtain rfl : v = ⟨orb w, mS.1 h⟩ := Subtype.ext (mem_iff_orb.1 h').symm
        rfl
      · obtain ⟨𝔤, u, z, l⟩ := unr_of C.hn ψ π w (hs w h)
        exact ⟨⟨𝔤, z⟩, l, fun v h' => absurd (mT v ⟨w, h'⟩) h, fun _ => u⟩
    choose τ t1 t2 t3 using ex
    let y1 : ∀ v, ZZ (fun w : Ov v => g w.1) := fun v => if h : v ∈ T then y ⟨v, h⟩ else 0
    have e0 : ∀ v : T, y1 v.1 = y v := fun v => dif_pos v.2
    have nS : ∀ v ∉ T, ∀ w : Ov v, w.1 ∉ S' := fun v hv w h => hv ((orb_val w) ▸ mS.1 h)
    have U := exists_prod_localFactor_eq C.h32 C.h1 C.h1' hc τ t1 T (fun v hv => ⟨(hT v hv).1, (hT v hv).2, fun w => t3 _ (nS v hv w),
      fun w => hs _ (nS v hv w)⟩) (fun v w => g w.1) y1 (fun v hv w => by
        have := e0 ⟨v, hv⟩
        simp only at this
        rw [this]; exact t2 w.1 ⟨v, hv⟩ w.2) d (fun v _ => hd v)
    refine ⟨fun v => by rw [← e0 v]; exact (U.1 v.1 v.2).2, fun s => ?_⟩
    have h2 := U.2 s
    rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort T] at h2
    simpa only [e0] using h2
  have hB : ∀ y ∈ Y, ∀ v : T, NonzeroOnDiagonalLineThrough (y v) ((d v.1).B (ℒ.at σ v.1) (ℒ.at σ' v.1)) := fun y hy v =>
    (hd v.1).nzB (lb C.L C.h1 v.1 _) (lb C.L C.h1' v.1 _) ((key y hy).1 v)
  obtain ⟨c, e1, e2⟩ := separation_of_constants_on_lines (ι := T) (σ := fun v => FamilyBlockIndex (fun w : Ov v.1 => g w.1)) (q := fun v => residueCardAbove v.1)
    (A := fun v => (d v.1).A (ℒ.at σ v.1) (ℒ.at σ' v.1)) (B := fun v => (d v.1).B (ℒ.at σ v.1) (ℒ.at σ' v.1))
    (fun v => hq' v.1) (fun v => (hd v.1).lA) (fun v => (hd v.1).lB)
    (fun v e => by obtain ⟨s, hs⟩ := hB y0 hy0 v; exact hs (congrFun e _)) hY hB fun y hy => (key y hy).2
  refine ⟨?_, fun v => if h : v ∈ T then c ⟨v, h⟩ else 1, fun v hv => ⟨fun z => ?_, ?_⟩, ?_⟩
  · obtain ⟨π, hc, hs, -⟩ := hy0
    exact ⟨π, hc, fun v hv w => hs _ fun h => hv ((orb_val w) ▸ mS.1 h)⟩
  · simp only [dif_pos hv]; exact e1 ⟨v, hv⟩ z
  · obtain ⟨s, hs⟩ := hB y0 hy0 ⟨v, hv⟩
    exact ⟨_, hs⟩
  · rw [← Finset.prod_coe_sort, ← e2]; exact Finset.prod_congr rfl fun v _ => dif_pos v.2
theorem Cx.exists_local_constants_prod_eq_one_supercuspidal (d : ∀ v, Σ 𝔉 : FamilyOverPlaces n v, JacquetGammaData 𝔉) (hs : ∀ v w, ((d v).1 w).IsSupercuspidalFamily₂)
    (hd : ∀ v, (d v).2.Ok (ψ.at v) (𝒲 v) (𝒲' v)) (T : Finset (V E))
    (hT : ∀ v ∉ T, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v) (hu : ∃ u ∈ T, ∃ w : Ov u, ((d u).1 w).β.r = 1) :
    (∃ π : AutomorphicRepresentationsGL.Cusp E (Fin n), AutomorphicRepresentationsGL.Cen π.1 0 ∧ ∀ v ∉ T, ∀ w : Ov v, (π.loc w.1).Sph) ∧
    ∃ c : V E → ℂ, (∀ v ∈ T, (∀ z, (d v).2.A (ℒ.at σ v) (ℒ.at σ' v) z = c v * (d v).2.B (ℒ.at σ v) (ℒ.at σ' v) z) ∧
      ∃ z, (d v).2.B (ℒ.at σ v) (ℒ.at σ' v) z ≠ 0) ∧ ∏ v ∈ T, c v = 1 := by
  let g : ∀ w, Fam n w := fun w => (d (orb w)).1 (atO w)
  have e : ∀ v, (d v).1 = fun w : Ov v => g w.1 := fun v => funext fun w => glue (fun v => (d v).1) v w
  have ex := fun v => trF (ψ := ψ.at v) (P := 𝒲 v) (P' := 𝒲' v) (l := ℒ.at σ v) (l' := ℒ.at σ' v) (e v) (d v).2
  choose d' a b c using ex
  obtain ⟨u, hu, w, hw⟩ := hu
  obtain ⟨p, k, h1, h2⟩ := C.exists_local_constants_prod_eq_one g (fun w => hs _ _) T hT d' (fun v => a v (hd v))
    ⟨u, hu, w, by rw [← hw]; exact congrArg (fun f : Fam n w.1 => f.β.r) (congrFun (e u) w).symm⟩
  exact ⟨p, k, fun v hv => ⟨b v _ (h1 v hv).1, c v (h1 v hv).2⟩, h2⟩
end UnitaryWhittaker.SeparationOfConstants
end
end
section
open NumberField Matrix Filter Topology LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace SeparationOfConstants
open UnitaryLift SymplecticTransfer.LocalZetaIntegrals
open SymplecticTransfer (NonzeroOnDiagonalLines rt IsRightInvariantSpace qv Fam)
open AdelicSymplecticBasics (Pl)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {σ σ' : Rep E n} {𝒲 𝒲' : WMs E n} {ζ ζ' : Pl E → ℂ}
theorem exists_gamma_ratio_constants (C : Cx m σ0 ℒ σ σ' 𝒲 𝒲' ζ ζ') : ∃ c : V E → ℂ, (∀ v, c v ≠ 0) ∧
    (∀ v, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v → IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v → c v = 1) ∧ ∏ᶠ v, c v = 1 ∧
    ∀ v (𝔉 : FamilyOverPlaces n v) Λ a b a' b', IsJacquetFunctionalOverPlaces 𝔉 (ψ.at v) Λ → IsGamma 𝔉 Λ (𝒲 v) a b → IsGamma 𝔉 Λ (𝒲' v) a' b' →
    ∀ y, a y * gN 𝔉 (ℒ.at σ v) y * (b' y * gD 𝔉 (ℒ.at σ' v) y) =
      c v * (a' y * gN 𝔉 (ℒ.at σ' v) y) * (b y * gD 𝔉 (ℒ.at σ v) y) := by
  classical
  have ev := (C.L.good σ 𝒲 ζ C.h1).and (C.L.good σ' 𝒲' ζ' C.h1')
  let S := (eventually_cofinite.1 ev).toFinset
  have hS : ∀ v, v ∉ S ↔ IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v := fun v => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not]
  have ok : ∀ T, S ⊆ T → ∀ v ∉ T, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v := fun T hT v hv =>
    (hS v).1 fun h => hv (hT h)
  let D := fun v : V E => Σ 𝔉 : FamilyOverPlaces n v, JacquetGammaData 𝔉
  let OkS := fun (v : V E) (d : D v) => d.2.Ok (ψ.at v) (𝒲 v) (𝒲' v) ∧ ∀ w, (d.1 w).IsSupercuspidalFamily₂
  let Cn := fun (v : V E) (d : D v) (c : ℂ) => ∀ z, d.2.A (ℒ.at σ v) (ℒ.at σ' v) z = c * d.2.B (ℒ.at σ v) (ℒ.at σ' v) z
  let Nz := fun (v : V E) (d : D v) => ∃ z, d.2.B (ℒ.at σ v) (ℒ.at σ' v) z ≠ 0
  have hb : ∀ v, ∃ d : D v, OkS v d ∧ ∀ w, (d.1 w).β.r = 1 := fun v => by
    choose 𝔤 g1 g2 using fun w : Ov v => sc_r1 C.hn w.1 ψ
    obtain ⟨d, hd⟩ := C.dat 𝔤
    exact ⟨⟨𝔤, d⟩, ⟨hd, g1⟩, g2⟩
  choose b b1 b2 using hb
  have ex : ∀ v (d : D v), OkS v d → ∃ c, Cn v d c ∧ Nz v d := fun v d hd => by
    obtain ⟨u, hu⟩ := exists_ne v
    have hup : ∀ w, OkS w (Function.update b v d w) := fun w => by
      by_cases h : w = v
      · subst h; rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact b1 w
    obtain ⟨-, c, hc, -⟩ := C.exists_local_constants_prod_eq_one_supercuspidal (Function.update b v d) (fun w => (hup w).2) (fun w => (hup w).1)
      (insert v (insert u S)) (ok _ fun x h => by simp [h])
      ⟨u, by simp, chosenPlaceAbove₂ u, by rw [Function.update_of_ne hu]; exact b2 u _⟩
    have := hc v (by simp)
    rw [Function.update_self] at this
    exact ⟨_, this⟩
  have sc : ∀ (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) v, ∃ d : D v, OkS v d ∧ ∃ z : ZZ d.1, ∀ w : Ov v,
      AutomorphicRepresentationsGL.Wh (π.loc w.1) (ψ.loc w.1) ⊆ (d.1 w).FamilyWhittakerModel (ψ.loc w.1) (zc z w) := fun π v => by
    choose 𝔤 g1 z' g2 using fun w : Ov v => sc_of C.hn ψ π w.1
    obtain ⟨d, hd⟩ := C.dat 𝔤
    exact ⟨⟨𝔤, d⟩, ⟨hd, g1⟩, fun j => z' j.1 j.2, g2⟩
  obtain ⟨c, c1, c2, c3⟩ := LocalFactorsTheory.compIndep (V E) (fun v => {x : ℂ × Prop // ∃ d : D v,
      OkS v d ∧ Cn v d x.1 ∧ Nz v d ∧ (x.2 → ∀ w, (d.1 w).β.r = 1)})
    (fun _ x => x.1.2) (fun _ x => x.1.1) S
    (fun v => by
      obtain ⟨c, hc, hz⟩ := ex v _ (b1 v)
      exact ⟨⟨(c, True), b v, b1 v, hc, hz, fun _ => b2 v⟩, trivial⟩)
    (fun v hv => by
      obtain ⟨u, hu⟩ := exists_ne v
      have hv' : v ∉ insert u S := by simp [hv, hu.symm]
      obtain ⟨⟨π, hc, hs⟩, -⟩ := C.exists_local_constants_prod_eq_one_supercuspidal b (fun v => (b1 v).2) (fun v => (b1 v).1) (insert u S)
        (ok _ fun x h => by simp [h]) ⟨u, by simp, chosenPlaceAbove₂ u, b2 u _⟩
      choose 𝔤 g z g' using fun w : Ov v => unr_of C.hn ψ π w.1 (hs v hv' w)
      obtain ⟨e, he⟩ := C.dat 𝔤
      obtain ⟨d, hd, z', hz'⟩ := sc π v
      obtain ⟨k, hk, hB⟩ := ex v d hd
      have good := (hS v).1 hv
      obtain ⟨θ, t, x⟩ := C.L.exp σ 𝒲 ζ C.h1 v
      obtain ⟨θ', t', x'⟩ := C.L.exp σ' 𝒲' ζ' C.h1' v
      obtain ⟨χ, s1, s2⟩ := ((C.cs E n v (ψ.at v) C.hn (C.ok v) 𝔤 (𝒲 v)) good.1.1).2 g |>.1
      have A1 := unr_one (l := ℒ.at σ v) (l' := ℒ.at σ' v) (C.un E n v (ψ.at v) C.hn (C.ok v) 𝔤 (𝒲 v)) good.1.1 g s1 s2 t t'
        (C.h1.2.2.1.1 v) (C.h1'.2.2.1.1 v) x x' good.1.2 good.2.2 he
      have A2 := C.move he hd.1 (z := fun j => z j.1 j.2) (z' := z')
        (fun w => inf_ne C.hn ψ π w.1 (g' w) (hz' w)) hk
      have nz := C.nz hc (insert v (insert u S)) (ok _ fun x h => by simp [h])
        (fun v' h' => hs v' fun h => h' (Finset.mem_insert_of_mem h)) (by simp)
        (z := fun j => z j.1 j.2) g' he
      obtain ⟨s, h0⟩ := he.nzB (lb C.L C.h1 v 𝔤) (lb C.L C.h1' v 𝔤) nz.2
      have k1 : k = 1 := by
        have := A2 s
        rw [A1] at this
        exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact this)).symm
      exact ⟨⟨(k, False), d, hd, hk, hB, False.elim⟩, k1⟩)
    (fun T hT x ⟨u, hu, hx⟩ => by
      choose d d1 d2 d3 d4 using fun v => (x v).2
      obtain ⟨-, c, e1, e2⟩ := C.exists_local_constants_prod_eq_one_supercuspidal d (fun v => (d1 v).2) (fun v => (d1 v).1) T (ok T hT)
        ⟨u, hu, chosenPlaceAbove₂ u, d4 u hx _⟩
      rw [← e2]
      refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨z, hz⟩ := (e1 v hv).2
      exact mul_right_cancel₀ hz ((d2 v z).symm.trans ((e1 v hv).1 z)))
  refine ⟨c, fun v => ?_, fun v a b' => c2 v ((hS v).2 ⟨a, b'⟩), ?_, fun v 𝔣 Λ a b' a' b'' hΛ hG hG' y => ?_⟩
  · by_cases hv : v ∈ S
    · exact Finset.prod_ne_zero_iff.1 (c3 ▸ one_ne_zero) v hv
    · rw [c2 v hv]; exact one_ne_zero
  · rw [← c3]
    exact finprod_eq_prod_of_mulSupport_subset _ fun v hv => by_contra fun h => hv (c2 v h)
  · choose 𝔤 g1 z' g2 using fun w : Ov v => through C.hn ψ w.1 (𝔣 w) (zc y w)
    obtain ⟨e, he⟩ := C.dat 𝔤
    obtain ⟨k, hk, hB⟩ := ex v ⟨𝔤, e⟩ ⟨he, g1⟩
    have := C.move (d := ⟨Λ, a, b', a', b''⟩) ⟨hΛ, hG, hG'⟩ he (z := y) (z' := fun j => z' j.1 j.2) g2 hk 0
    have hcv : c v = k := (c1 v ⟨(k, False), ⟨𝔤, e⟩, ⟨he, g1⟩, hk, hB, False.elim⟩).symm
    rw [hcv, mul_assoc k]
    simpa [JacquetGammaData.A, JacquetGammaData.B] using this
end SeparationOfConstants
theorem tEq : TEq := by
  intro hB hL hJ E _ _ _ n κ ψ m σ0 ℒ hE hn hG hLift h31 h32 σ 𝒲 ζ σ' 𝒲' ζ' h1 h1'
  obtain ⟨-, -, -, -, fl, cs, -, -, -, -, -, -, -, t24, ln, un, -, -⟩ := hL
  exact SeparationOfConstants.exists_gamma_ratio_constants ⟨hn, hE, h1, h1', hLift, h31, h32, fl, cs, t24, ln, un⟩
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open UnitaryLift SeparationOfConstants
theorem exists_isGamma_ne_zero {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
    {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {σ : Rep E n} {𝒲 : WMs E n} {ζ} (C : Cx m σ0 ℒ σ σ 𝒲 𝒲 ζ ζ) (v : V E) :
    ∃ (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) (a b : ZZ 𝔉 → ℂ), IsJacquetFunctionalOverPlaces 𝔉 (ψ.at v) Λ ∧ IsGamma 𝔉 Λ (𝒲 v) a b ∧ a ≠ 0 := by
  classical
  have ev := C.L.good σ 𝒲 ζ C.h1
  let S := (eventually_cofinite.1 ev).toFinset
  have hS : ∀ v, v ∉ S → IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v := fun v => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not]; exact id
  have hb : ∀ v, ∃ d : Σ 𝔉 : FamilyOverPlaces n v, JacquetGammaData 𝔉, (d.2.Ok (ψ.at v) (𝒲 v) (𝒲 v) ∧ ∀ w, (d.1 w).IsSupercuspidalFamily₂) ∧
      ∀ w, (d.1 w).β.r = 1 := fun v => by
    choose 𝔤 g1 g2 using fun w : Ov v => sc_r1 C.hn w.1 ψ
    obtain ⟨d, hd⟩ := C.dat 𝔤
    exact ⟨⟨𝔤, d⟩, ⟨hd, g1⟩, g2⟩
  choose b b1 b2 using hb
  obtain ⟨-, c, hc, -⟩ := C.exists_local_constants_prod_eq_one_supercuspidal b (fun w => (b1 w).2) (fun w => (b1 w).1) (insert v S)
    (fun x h => have := hS x fun h' => h (Finset.mem_insert_of_mem h'); ⟨this, this⟩) ⟨v, by simp, chosenPlaceAbove₂ v, b2 v _⟩
  obtain ⟨z, hz⟩ := (hc v (by simp)).2
  exact ⟨_, _, _, _, (b1 v).1.1, (b1 v).1.2.2, fun e => hz (by simp [JacquetGammaData.B, e])⟩
theorem nonvanishing_of_gammaRatioProductOneAll (B : Base) (G : EndGlob) (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) (a : PlaceByPlaceStatementAll) (b : GammaRatioProductOneAll) (d : CuspidalDensityOnTori₂) : NonvanishingStatement := by
  intro E _ _ _ n κ ψ m σ0 ℒ hu hn hL σ 𝒲 z h v
  have g := (G E n ψ hu hn).2 m
  have h32 := b B l js E n κ ψ m σ0 ℒ hu hn g hL (a B l js E n κ ψ m σ0 ℒ hu hn g hL)
  obtain ⟨-, -, -, -, fl, cs, -, -, -, -, -, -, -, t24, ln, un, -, -⟩ := l
  exact exists_isGamma_ne_zero ⟨hn, hu, h, h, hL, d, h32, fl, cs, t24, ln, un⟩ v
end UnitaryWhittaker
end
end
