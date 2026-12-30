import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
def Avg' : Prop := ∀ (D : ℕ) (c : ℝ), 1 ≤ c → ∃ L0 : ℕ, ∀ (ι : Type) (p : ι → Prop) (l : ℕ) (q : ι → ℝ) (y : ι → Fin D → ℂ)
  (z : ι → ℂ), l.Prime → L0 ≤ l → (∀ v, 2 ≤ q v) → (∀ v i, ‖y v i‖ = 1) → (∀ v, z v ^ l = 1) → {v | p v ∧ z v ≠ 1}.Infinite →
  (∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)) →
  (∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v, q v ^ (-s) ≤ c * Real.log (s - 1)⁻¹ + C) →
  (∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : {v // z v = 1}, q v ^ (-s) ≤ c / l * Real.log (s - 1)⁻¹ + C) →
  ∃ r : ℕ, {v | p v ∧ ∀ i, z v ^ (2 * r) * y v i ≠ 1}.Infinite ∧ ∀ (T : Finset ι), ∀ δ > (0 : ℝ), ∃ᶠ s : ℝ in 𝓝[>] 1,
    s - 1 ≤ δ * ‖∏' v : {v // v ∉ T}, (∏ i, (1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))))⁻¹‖
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)}
def qF (v : UnitaryLift.V k) : ℝ := if UnitaryLift.Split v then UnitaryLift.residueCardAbove v else √(UnitaryLift.residueCardAbove v)
def ChrEx : Prop := ForallUnramifiedCM fun k _ _ => ∃ c : ℝ, 1 ≤ c ∧ ∀ L0 : ℕ, ∃ (l : ℕ) (ξ : Hecke k) (z : UnitaryLift.V k → ℂ) (B : Finset (UnitaryLift.V k)),
  l.Prime ∧ L0 ≤ l ∧ (∀ r : ℕ, Fin0 (ξ.pow r)) ∧ (∀ v, 2 ≤ qF v ∧ z v ^ l = 1) ∧
  (∀ v ∉ B, (∀ (w : UnitaryLift.Ov v) (x : (AdelicSymplecticBasics.Fv k w.1)ˣ), ‖x.val‖ = 1 → lch ξ w.1 x = 1) ∧
    ∏ w : UnitaryLift.Ov v, (lch ξ w.1 (SymplecticTransfer.unif w.1) : ℂ) = z v ^ 2) ∧
  {v | UnitaryLift.Split v ∧ z v ≠ 1}.Infinite ∧ (∀ s : ℝ, 1 < s → Summable fun v : UnitaryLift.V k => qF v ^ (-s)) ∧
  (∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : UnitaryLift.V k, qF v ^ (-s) ≤ c * Real.log (s - 1)⁻¹ + C) ∧
  ∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : {v // z v = 1}, qF v.1 ^ (-s) ≤ c / l * Real.log (s - 1)⁻¹ + C
def IsUnitaryCharacterDatum (φ : AutomorphicTensorProduct.Datum S n 0) (c : ∀ v : SymplecticTransfer.Pf k S, Fin n → Chr (ptV k v.1)) : Prop := ∀ v, φ.z v = 0 ∧
  Function.Injective (φ.fam v).β.blk ∧ ∀ (a : Fin n) (g : GL ((φ.fam v).β.B ((φ.fam v).β.blk a)) (AdelicSymplecticBasics.Fv k v.1)) y,
    ((φ.fam v).δ _).π g y = (c v a (Matrix.GeneralLinearGroup.det g) : ℂ) • y
def cz (χ : Hecke k) (ζ : SymplecticTransfer.Pf k S → Fin n → ℂ) (v : SymplecticTransfer.Pf k S) (i : Fin n) : Chr (ptV k v.1) := nu _ (ζ v i) * lch χ v.1
def CharacterDatumExists : Prop := ForallUnramifiedCM fun k _ _ => ∀ (n : ℕ) (S : Finset (AutomorphicTensorProduct.Pl k)) (χ : Hecke k) (ζ : SymplecticTransfer.Pf k S → Fin n → ℂ), Fin0 χ →
  (∀ v i, (ζ v i).re = 0) → ∃ φ : AutomorphicTensorProduct.Datum S n 0, IsUnitaryCharacterDatum φ (cz χ ζ)
def ExistsSuitableTwist : Prop := ForallUnramifiedCM fun k _ _ => ∀ (n : ℕ) (S : Finset (AutomorphicTensorProduct.Pl k)) (ζ : SymplecticTransfer.Pf k S → Fin n → ℂ), 1 ≤ n → CSt S →
  (∀ v i, (ζ v i).re = 0) → ∃ χ : Hecke k, Fin0 χ ∧ ∀ φ : AutomorphicTensorProduct.Datum S n 0, IsUnitaryCharacterDatum φ (cz χ ζ) →
    ∀ ψ : UnitaryLift.UnramifiedTraceCharacter k, UnitaryLift.InfGood ψ (UnitaryLift.ofIsobaricDatum φ) ∧ UnitaryLift.AsaiLFunctionLowerBound ψ (UnitaryLift.ofIsobaricDatum φ)
def NiceTwistedSumAndLValues : Prop := ForallUnramifiedCM fun k _ _ => ∀ (n : ℕ) (T : Types k (2 * n + 1)) (Y : Isob k) (l : ArithProgressionWeights k) (χ : Hecke k)
  (ζ : SymplecticTransfer.Pf k T.S → Fin n → ℂ) (φ : AutomorphicTensorProduct.Datum T.S n 0), 1 ≤ n → Unit Y → rank Y ≤ n → Fin0 χ → (∀ v ∉ T.S, SphI Y v) →
  (∀ v i, (ζ v i).re = 0) → (∀ v, satI Y v.1 + Multiset.replicate (n - rank Y) 1 = ms fun i => (SymplecticTransfer.qv v.1 : ℂ) ^ (-ζ v i)) →
  IsUnitaryCharacterDatum φ (cz χ ζ) → (∀ φ', 2 * (2 * n + 1) < l.st φ') → Nice T l φ ∧ ∀ τ z, TwZ T l τ z → (∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0) →
    ∀ ρ ∈ Y, ∀ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors τ (ρ.f.tw χ) P Pd ε → Differentiable ℂ f → RankinSelbergTheory.HasEulerProductFarRight P 1 f → f (1 / 2) ≠ 0
def CharacterExistenceImplication : Prop := In → Fl → UnitaryLift.UnramifiedCMComparison → ChrEx
def NonvanishingPartA : Prop := UnitaryLift.UnramifiedCMComparison → Avg' → ChrEx → ExistsSuitableTwist
def NonvanishingPartB : Prop := In → GenericClassSegments → SegmentPairLFactors → IrreducibleProductProperties → NiceTwistedSumAndLValues
def NonvanishingReduction : Prop := In → UnitaryLift.UnramifiedCMComparison → UnitaryLift.NonVan0 → CharacterDatumExists → ExistsSuitableTwist → NiceTwistedSumAndLValues → NonVan
end UnitaryConverseTheorem.N
end
end
section
open Filter Topology
noncomputable section
namespace UnitaryConverseTheorem.N
open RankinSelbergTheory
theorem exists_twist_frequently_eulerProduct_bound_empty (D : ℕ) (c : ℝ) (hc1 : 1 ≤ c) (ι : Type) (p : ι → Prop) (l : ℕ) (q : ι → ℝ) (y : ι → Fin D → ℂ)
    (z : ι → ℂ) (hl : l.Prime) (hD : c * (D + 2) ^ 2 < l) (hq : ∀ v, 2 ≤ q v) (hy : ∀ v i, ‖y v i‖ = 1) (hz : ∀ v, z v ^ l = 1)
    (hi : {v | p v ∧ z v ≠ 1}.Infinite) (hs : ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)) {C₁ C₂ : ℝ}
    (h1 : ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v, q v ^ (-s) ≤ c * Real.log (s - 1)⁻¹ + C₁)
    (h2 : ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : {v // z v = 1}, q v ^ (-s) ≤ c / l * Real.log (s - 1)⁻¹ + C₂) :
    ∃ r : ℕ, {v | p v ∧ ∀ i, z v ^ (2 * r) * y v i ≠ 1}.Infinite ∧ ∀ δ > (0 : ℝ), ∃ᶠ s : ℝ in 𝓝[>] 1,
      s - 1 ≤ δ * ‖∏' v, (∏ i, (1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))))⁻¹‖ := by
  classical
  have l2 : l ≠ 2 := by
    rintro rfl; push_cast at hD; nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D), sq_nonneg (D : ℝ)]
  have nz : ∀ v, ‖z v‖ = 1 := fun v => Complex.norm_eq_one_of_pow_eq_one (hz v) hl.ne_zero
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq v]
  have nx : ∀ (s : ℝ) v i, ‖y v i * (q v : ℂ) ^ (-(s : ℂ))‖ = q v ^ (-s) := fun s v i => by
    rw [norm_mul, hy, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (q0 v)]; simp
  have na : ∀ (s : ℝ) r v i, ‖z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))‖ = q v ^ (-s) := fun s r v i => by
    rw [mul_assoc, norm_mul, nx]; simp [nz]
  have x1 : ∀ s : ℝ, 1 < s → ∀ v, q v ^ (-s) ≤ (q v)⁻¹ := fun s h v => by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) (by linarith)
  have hx : ∀ s : ℝ, 1 < s → ∀ v, q v ^ (-s) ≤ 1 / 2 := fun s h v =>
    (x1 s h v).trans (by rw [one_div]; exact inv_anti₀ two_pos (hq v))
  have xp : ∀ (s : ℝ) v, 0 < q v ^ (-s) := fun s v => Real.rpow_pos_of_pos (q0 v) _
  have x2 : ∀ s : ℝ, 1 < s → ∀ v, (q v ^ (-s)) ^ 2 ≤ q v ^ (-(2 : ℝ)) := fun s h v => by
    rw [Real.rpow_neg (q0 v).le 2, Real.rpow_two, ← inv_pow]
    exact pow_le_pow_left₀ (xp s v).le (x1 s h v) 2
  let F : ℕ → ℝ → ι → ℝ := fun r s v => ∑ i, -Real.log ‖1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))‖
  have Fu : ∀ r s, 1 < s → ∀ v, F r s v ≤ D * (q v ^ (-s) + 2 * q v ^ (-(2 : ℝ))) := fun r s h v => by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (neg_log_norm_one_sub_bounds (na s r v i) (hx s h v)).2.2.1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this.trans (by gcongr; exact x2 s h v)
  have Fl : ∀ r s, 1 < s → ∀ v, -(D * (q v ^ (-s) + 2 * q v ^ (-(2 : ℝ)))) ≤ F r s v := fun r s h v => by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (neg_log_norm_one_sub_bounds (na s r v i) (hx s h v)).2.1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine le_trans ?_ this
    nlinarith [xp 2 v, (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have sM : ∀ s : ℝ, 1 < s → Summable fun v => D * (q v ^ (-s) + 2 * q v ^ (-(2 : ℝ))) := fun s h =>
    ((hs s h).add ((hs 2 one_lt_two).mul_left 2)).mul_left _
  have Fs : ∀ r s, 1 < s → Summable (F r s) := fun r s h =>
    (sM s h).of_norm_bounded fun v => abs_le.2 ⟨Fl r s h v, Fu r s h v⟩
  have nP : ∀ r (s : ℝ), 1 < s → ‖∏' v, (∏ i, (1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))))⁻¹‖ =
      Real.exp (∑' v, F r s v) := fun r s h => by
    have m : Multipliable fun v => (∏ i, (1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))))⁻¹ := by
      simp only [← Finset.prod_inv_distrib]
      refine multipliable_prod fun i _ => ?_
      have := multipliable_one_add_of_summable (((hs s h).mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun v => (neg_log_norm_one_sub_bounds (na s r v i) (hx s h v)).2.2.2)
      simpa using this
    refine m.hasProd.norm.unique ?_
    convert (Fs r s h).hasSum.rexp using 2 with v
    simp only [Function.comp, F, Real.exp_sum, norm_inv, norm_prod, Real.exp_neg, Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (norm_pos_iff.2 (neg_log_norm_one_sub_bounds (na s r v i) (hx s h v)).1)).symm
  set B := ∑' v, q v ^ (-(2 : ℝ))
  have low : ∀ s : ℝ, 1 < s → -(D * (l * ∑' v : {v // z v = 1}, q v ^ (-s) + B)) ≤
      ∑ r ∈ Finset.range l, ∑' v, F r s v := fun s h => by
    rw [← Summable.tsum_finsetSum fun r _ => Fs r s h]
    have a : HasSum (fun v => if z v = 1 then q v ^ (-s) else 0) (∑' v : {v // z v = 1}, q v ^ (-s)) :=
      (hasSum_subtype_iff_indicator (s := {v | z v = 1}) (f := fun v => q v ^ (-s))).1 ((hs s h).subtype _).hasSum
    refine hasSum_le (fun v => ?_) (((a.mul_left (l : ℝ)).add (hs 2 one_lt_two).hasSum).mul_left (D : ℝ)).neg
      (summable_sum fun r _ => Fs r s h).hasSum
    rw [Finset.sum_comm]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => le_sum_neg_log_norm_one_sub_rootOfUnity hl l2 (hz v) (nx s v i) (hx s h v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at this
    refine le_trans ?_ this
    rw [mul_neg, neg_le_neg_iff, mul_ite, mul_zero]
    gcongr; exact x2 s h v
  by_contra hc
  push Not at hc
  let Bad := (Finset.range l).filter fun r => {v | p v ∧ ∀ i, z v ^ (2 * r) * y v i ≠ 1}.Finite
  have cB : Bad.card ≤ D := bad_le (ι := {v // p v}) (y := fun v => y v.1) (z := fun v => z v.1) hl l2 (fun v => hz v.1)
    (fun f => hi ((f.image Subtype.val).subset fun v h => ⟨⟨v, h.1⟩, h.2, rfl⟩)) Bad fun r hr => by
      simp only [Bad, Finset.mem_filter, Finset.mem_range] at hr
      exact ⟨hr.1, (hr.2.preimage Subtype.val_injective.injOn).subset fun v h => ⟨v.2, h⟩⟩
  have s1 : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  have up : ∀ r, ∃ c', r < l → ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v, F r s v ≤
      ((if r ∈ Bad then (D * c + 1 : ℝ) else 0) - 1) * Real.log (s - 1)⁻¹ + c' := fun r => by
    split_ifs with b
    · refine ⟨D * (C₁ + 2 * B), fun _ => ?_⟩
      filter_upwards [s1, h1] with s h e
      have := hasSum_le (Fu r s h) (Fs r s h).hasSum
        (((hs s h).hasSum.add ((hs 2 one_lt_two).hasSum.mul_left 2)).mul_left (D : ℝ))
      refine this.trans ?_
      nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    · by_cases hr : r < l
      · obtain ⟨δ, d0, e⟩ := hc r (by simpa [Bad, hr] using b)
        refine ⟨-Real.log δ, fun _ => ?_⟩
        filter_upwards [s1, e] with s h e
        rw [nP r s h] at e
        have := Real.log_lt_log (by positivity) e
        rw [Real.log_mul d0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
        rw [Real.log_inv]; linarith
      · exact ⟨0, fun h => (hr h).elim⟩
  choose c' hc using up
  have tl : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1 : ℝ)))).sub_const 1,
        s1.mono fun s h => sub_pos.2 h⟩))
  obtain ⟨s, ⟨⟨⟨h, e2⟩, e3⟩, e4⟩, e5⟩ := ((((s1.and h2).and ((eventually_all_finset (Finset.range l)).2 fun r hr =>
    hc r (Finset.mem_range.1 hr))).and (tl.eventually_gt_atTop
      (∑ r ∈ Finset.range l, c' r + D * (l * C₂ + B)))).and (tl.eventually_ge_atTop 0)).exists
  have a := (low s h).trans (Finset.sum_le_sum e3)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (Finset.filter_subset _ _)] at a
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at a
  generalize Real.log (s - 1)⁻¹ = Λ at *
  have lp : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have e2' : l * ∑' v : {v // z v = 1}, q v ^ (-s) ≤ c * Λ + l * C₂ := by
    refine (mul_le_mul_of_nonneg_left e2 lp.le).trans (le_of_eq ?_); field_simp
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have k : (Bad.card : ℝ) * (D * c + 1) - l ≤ -(D * c) - 1 := by
    have : (Bad.card : ℝ) ≤ D := by exact_mod_cast cB
    have : (Bad.card : ℝ) * (D * c + 1) ≤ D * (D * c + 1) := by gcongr
    nlinarith [mul_nonneg d0 (sub_nonneg.2 hc1)]
  nlinarith [mul_le_mul_of_nonneg_right k e5, mul_le_mul_of_nonneg_left e2' d0]
theorem avg' : Avg' := fun D c hc => ⟨⌈c * (D + 2) ^ 2⌉₊ + 1, fun ι p l q y z hl hL hq hy hz hi hs ⟨C₁, h1⟩ ⟨C₂, h2⟩ => by
  classical
  have hD : c * (D + 2) ^ 2 < l := (Nat.le_ceil _).trans_lt (by exact_mod_cast hL)
  obtain ⟨r, a, b⟩ := exists_twist_frequently_eulerProduct_bound_empty D c hc ι p l q y z hl hD hq hy hz hi hs h1 h2
  refine ⟨r, a, fun T δ hδ => ?_⟩
  have nz : ∀ v, ‖z v‖ = 1 := fun v => Complex.norm_eq_one_of_pow_eq_one (hz v) hl.ne_zero
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq v]
  refine ((b (δ / (2 ^ D) ^ T.card) (by positivity)).and_eventually self_mem_nhdsWithin).mono fun s ⟨e, h⟩ => e.trans ?_
  have h : 1 < s := h
  have na : ∀ v i, ‖z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))‖ = q v ^ (-s) := fun v i => by
    rw [norm_mul, norm_mul, hy, Complex.norm_cpow_eq_rpow_re_of_pos (q0 v)]; simp [nz]
  have hx : ∀ v, q v ^ (-s) ≤ 1 / 2 := fun v =>
    (Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) (by linarith : -s ≤ -1)).trans
      (by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos (hq v))
  obtain ⟨f, hf⟩ : ∃ f : ι → ℂ, f = fun v => (∏ i, (1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))))⁻¹ := ⟨_, rfl⟩
  have hf' : ∀ v, (∏ i, (1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))))⁻¹ = f v := fun v => by rw [hf]
  simp only [hf']
  have m : Multipliable fun v : {v // v ∉ T} => f v := by
    simp only [hf, ← Finset.prod_inv_distrib]
    refine multipliable_prod fun i _ => ?_
    have s1 : Summable fun v : {v // v ∉ T} => 2 * q v.1 ^ (-s) := ((hs s h).mul_left 2).subtype {v | v ∉ T}
    have s2 : Summable fun v : {v // v ∉ T} => ‖(1 - z v.1 ^ (2 * r) * y v.1 i * (q v.1 : ℂ) ^ (-(s : ℂ)))⁻¹ - 1‖ :=
      s1.of_nonneg_of_le (fun _ => norm_nonneg _) fun v => (neg_log_norm_one_sub_bounds (na v.1 i) (hx v.1)).2.2.2
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable s2
  have e1 : ∏' v, f v = (∏ v ∈ T, f v) * ∏' v : {v // v ∉ T}, f v :=
    ((T.hasProd f).mul_compl (s := (T : Set ι)) m.hasProd).tprod_eq
  have e2 : ‖∏ v ∈ T, f v‖ ≤ (2 ^ D) ^ T.card := by
    rw [norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    simp only [hf, ← Finset.prod_inv_distrib, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => (2 : ℝ)) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans (by simp)
    have := (neg_log_norm_one_sub_bounds (na v i) (hx v)).2.2.2
    have t := norm_add_le ((1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ)))⁻¹ - 1) 1
    rw [sub_add_cancel, norm_one] at t
    linarith [hx v]
  rw [e1, norm_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc _ ≤ δ * ((2 ^ D) ^ T.card * ‖∏' v : {v // v ∉ T}, f v‖) := by gcongr
    _ = _ := by ring⟩
end UnitaryConverseTheorem.N
end
end
