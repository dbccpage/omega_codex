import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.FamiliesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConesExist

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri n2)
namespace Y
variable {b : Base} {K : Type} [Field K] [NumberField K]
theorem smallF (b : Base) (K : Type) [Field K] [NumberField K] : SmallF b (cF K) := by
  let c : ℝ := ∑ x : B K × (K →+* ℂ), ‖x.2 (integralBasis K x.1)‖ + Module.finrank ℚ K
  have p : 0 ≤ ∑ x : B K × (K →+* ℂ), ‖x.2 (integralBasis K x.1)‖ := by positivity
  have q : (0 : ℝ) ≤ Module.finrank ℚ K := by positivity
  refine ⟨c, .of_forall fun j => ?_⟩
  have l : c ≤ c * b.H₀ j := le_mul_of_one_le_right (add_nonneg p q) (b.ge j)
  refine ⟨⟨RingOfIntegers.basis K, by simpa only [← integralBasis_apply] using (integralBasis K).linearIndependent, fun i σ => ?_⟩,
    (Real.log_le_self q).trans (by linarith)⟩
  have := Finset.single_le_sum (f := fun x : B K × (K →+* ℂ) => ‖x.2 (integralBasis K x.1)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, σ))
  rw [integralBasis_apply] at this
  linarith [Real.add_one_le_exp (c * b.H₀ j)]
theorem places {σ : K →+* ℂ} (h : Complex.I ∈ σ.range) : Places fun _ : Unit => σ :=
  ⟨fun _ r => by
    obtain ⟨x, e⟩ := h
    have := DFunLike.congr_fun (ComplexEmbedding.isReal_iff.1 r) x
    rw [ComplexEmbedding.conjugate_coe_eq, e, Complex.conj_I] at this
    exact absurd (congrArg Complex.im this) (by norm_num), fun _ _ _ => rfl⟩
abbrev Q4 := CyclotomicField 4 ℚ
theorem quad : Module.finrank ℚ Q4 = 2 ∧ ∃ σ : Q4 →+* ℂ, Places fun _ : Unit => σ := by
  haveI : IsCyclotomicExtension {4} ℚ Q4 := CyclotomicField.isCyclotomicExtension 4 ℚ
  refine ⟨IsCyclotomicExtension.finrank Q4 (n := 4) (Polynomial.cyclotomic.irreducible_rat (by norm_num)), Classical.arbitrary _, fun _ => ?_, fun _ _ _ => rfl⟩
  haveI := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) Q4 (by norm_num)
  exact IsTotallyComplex.complexEmbedding_not_isReal _
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
theorem corank_ratMatrix_le (θ : Matrix κ ι K) : (card (ι × B K) : ℝ) - (ratM θ).rank ≤ (card ι - θ.rank) * card (B K) := by
  obtain ⟨g, -, l⟩ := ginv θ
  obtain ⟨a, c, e⟩ := rank_fac (1 - g * θ)
  have o : (1 : Matrix (ι × B K) (ι × B K) ℚ) = ratM g * ratM θ + ratM a * ratM c := by
    rw [← ratM_mul, ← ratM_mul, ← e, ← (chartLaws K).rat_add, add_sub_cancel, ← FieldMatrixRepresentation.nf_m]
    convert (FieldMatrixRepresentation.m_one (FieldMatrixRepresentation.nf K)).symm
  have k := MumfordTateTateForms.N.rk_add (ratM g * ratM θ) (ratM a * ratM c)
  rw [← o, rank_one] at k
  have k₁ := rank_mul_le_right (ratM g) (ratM θ)
  have k₂ := (rank_mul_le_left (ratM a) (ratM c)).trans (rank_le_card_width _)
  rw [card_prod, Fintype.card_fin] at k₂
  have : card (ι × B K) + θ.rank * card (B K) ≤ card ι * card (B K) + (ratM θ).rank := by nlinarith [Nat.mul_le_mul_right (card (B K)) l]
  have := (Nat.cast_le (α := ℝ)).2 this
  push_cast at this; linarith
abbrev du (K : Type) [Field K] [NumberField K] := (integralBasis K).traceDual
theorem repr_eq (x : K) (i) : (integralBasis K).repr x i = Algebra.trace ℚ K (x * du K i) := by
  conv_lhs => rw [← (integralBasis K).traceDual_traceDual]
  exact Module.Basis.traceDual_repr_apply _ _ _
omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem abs_ratMatrix_le_exp_house : ∃ c : ℝ, ∀ {ι κ : Type} (θ : Matrix κ ι (𝓞 K)) h, HasEntriesOfHouseLe h θ → ∀ x y, |(ratM (up θ) x y : ℝ)| ≤ Real.exp (h + c) := by
  refine ⟨∑ x : (B K × B K) × (K →ₐ[ℚ] ℂ), ‖x.2 (integralBasis K x.1.1 * du K x.1.2)‖, fun θ h a x y => ?_⟩
  have e := trace_eq_sum_embeddings ℂ (K := ℚ) (L := K) (x := up θ x.1 y.1 * integralBasis K y.2 * du K x.2)
  rw [ratM, repr_eq, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), e, Real.exp_add]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun τ => Real.exp h * ‖τ (integralBasis K y.2 * du K x.2)‖) fun τ _ => ?_).trans ?_)
  · rw [mul_assoc, map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (a _ _ τ.toRingHom) (norm_nonneg _)
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun x : B K × B K => ∑ τ : K →ₐ[ℚ] ℂ, ‖τ (integralBasis K x.1 * du K x.2)‖)
    (fun _ _ => by positivity) (Finset.mem_univ (y.2, x.2))).trans ?_) (Real.exp_pos _).le
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
theorem lo_place (σ : K →+* ℂ) (θ : Matrix κ ι K) {E h : ℝ} (a : Lo E h ((ratM θ).map (Rat.cast : ℚ → ℂ))) : Lo E h (θ.map σ) := by
  obtain ⟨V, d, l⟩ := a.mul (of fun x i => if x.1 = i then σ (du K x.2) else 0 : Matrix (ι × B K) ι ℂ)
  refine ⟨V, d, fun v m => ?_⟩
  have p : 0 < n2 fun i => σ (du K i) := Finset.sum_pos (fun i _ => pow_pos (norm_pos_iff.2 ((map_ne_zero σ).2 ((du K).ne_zero i))) 2) Finset.univ_nonempty
  have n : ∀ {J : Type} [Fintype J] (w : J → ℂ), n2 (fun x : J × B K => w x.1 * σ (du K x.2)) = n2 w * n2 fun i => σ (du K i) := fun w => by
    simp only [n2, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]
  have k := l v m
  have e : (of fun x i => if x.1 = i then σ (du K x.2) else 0 : Matrix (ι × B K) ι ℂ) *ᵥ v = fun x => v x.1 * σ (du K x.2) := by
    ext x; simp [mulVec, dotProduct, mul_comm]
  have e' : (ratM θ).map (Rat.cast : ℚ → ℂ) *ᵥ (fun x => v x.1 * σ (du K x.2)) = fun x => (θ.map σ *ᵥ v) x.1 * σ (du K x.2) := by
    ext x
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul, map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← map_mul, ← (du K).sum_repr (θ x.1 i * du K x.2), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ratM, repr_eq, Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_right_comm (θ _ _), Rat.smul_def, map_mul σ, map_ratCast σ]
    ring
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, one_mulVec, e', n, n, ← mul_assoc] at k
  rw [one_mulVec]
  exact le_of_mul_le_mul_right k p
end
theorem tame_low {F : Fld} {S : Sight b F} {ι κ : ExponentialSizeIndexSets b} (σ : K →+* ℂ) (θ : Mat (fun _ => 𝓞 K) κ ι) {H : ℕ → ℝ} (bd : Bud b H) (o : Lil b H S.et)
    (q : IsQuasiIsomorphism₂ (k := fun _ => K) (ι := ι) (κ := κ) fun j => up (θ j)) (h : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (H j) (θ j)) :
    Sight.Tame (S := S) (ι := ι) (κ := κ) fun j _ => (up (θ j)).map σ := by
  let β : ExponentialSizeIndexSets b := { ι := fun _ => B K, dec := fun _ => Classical.decEq _, small := ⟨card (B K), .of_forall fun j =>
    (Real.log_le_self (by positivity)).trans (le_mul_of_one_le_right (by positivity) (b.ge j))⟩ }
  choose t ht using fun j => (chartLaws K).rat_int (θ j)
  obtain ⟨c, hc⟩ := abs_ratMatrix_le_exp_house (K := K)
  have g : ∀ j, b.H₀ j ≤ H j ∧ 1 ≤ H j := fun j => by have := bd j; have := b.ge j; constructor <;> nlinarith
  have q' : IsQuasiIsomorphism₂ (k := fun _ => ℚ) (ι := ι.mul β) (κ := κ.mul β) fun j => intCastMatrix₂ ℚ (t j) := IsQuasiIsomorphism₂.iff.2 ⟨q.sim.mul (.refl β),
    ((IsQuasiIsomorphism₂.iff.1 q).2.mul β).1.of_le (.of_forall fun j => ⟨sub_nonneg.2 (Nat.cast_le.2 (rank_le_card_width _)), ht j ▸ corank_ratMatrix_le _⟩)⟩
  obtain ⟨⟨-, C, hC⟩, -⟩ := Sight.Tame.int (S := S) (ι := ι.mul β) (κ := κ.mul β) t (fun j => (1 + |c|) * H j) q' (h.mono fun j a =>
    have l : H j + |c| ≤ (1 + |c|) * H j := by nlinarith [(g j).2, abs_nonneg c]
    ⟨by linarith [(g j).1, abs_nonneg c], fun x y => by
      have := hc (θ j) _ a x y
      rw [show ratM (up (θ j)) = _ from ht j] at this
      exact le_trans (by simpa [intCastMatrix₂] using this) (Real.exp_le_exp.2 (by linarith [le_abs_self c]))⟩) (by simpa [mul_div_assoc] using o.const_mul (1 + |c|))
  obtain ⟨c₁, h₁⟩ := S.log_le ι
  obtain ⟨c₂, h₂⟩ := S.log_le κ
  refine Sight.tame_iff.2 ⟨q.sim, ⟨1 + c₁ + c₂, fun ε e => ?_⟩, C, fun ε e => ?_⟩
  · filter_upwards [h, h₁, h₂, o.eventually (gt_mem_nhds one_pos)] with j a a₁ a₂ l _
    rw [div_lt_one (Ga.et_pos j)] at l
    exact (MumfordTateTateForms.N.up_of_entries (h := H j) fun x y => a x y σ).mono (mul_pos e (ι.pos j)).le (by linarith)
  · filter_upwards [hC _ (div_pos e (β.pos 0))] with j a p
    have k : intCastMatrix₂ ℂ (t j) = (ratM (up (θ j))).map Rat.cast := by
      rw [show ratM (up (θ j)) = _ from ht j]; ext; simp [intCastMatrix₂]
    refine (lo_place σ _ (by convert k ▸ (a p).2)).mono (le_of_eq ?_) (by simp)
    rw [card_prod, Nat.cast_mul, mul_comm (card (ι.ι j) : ℝ), ← mul_assoc]
    exact congrArg (· * _) (div_mul_cancel₀ ε (β.pos 0).ne')
end Y

end TranscendenceDegreeOne.E
