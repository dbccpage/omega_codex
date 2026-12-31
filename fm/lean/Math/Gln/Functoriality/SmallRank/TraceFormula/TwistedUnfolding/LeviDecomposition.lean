import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviCovering
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding
variable {N : ℕ}
section mat
variable {R : Type} [CommRing R] {I : Finset ℕ}
def dgM (I : Finset ℕ) (x : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  of fun a b => if bk I a = bk I b then x a b else 0
theorem leviPart_mul₂ {x y : Matrix (Fin N) (Fin N) R} (hx : isBlockUpperTriangularFor I x) (hy : isBlockUpperTriangularFor I y) : dgM I (x * y) = dgM I x * dgM I y := by
  ext a b
  simp only [dgM, of_apply, Matrix.mul_apply]
  by_cases e : bk I a = bk I b
  · rw [if_pos e]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases e1 : bk I a = bk I c
    · by_cases e2 : bk I c = bk I b
      · rw [if_pos e1, if_pos e2]
      · rw [if_pos e1, if_neg e2, mul_zero]
        exact mul_eq_zero_of_right _ (hy c b (by omega))
    · rw [if_neg e1, zero_mul]
      by_cases l : bk I c < bk I a
      · rw [hx a c l, zero_mul]
      · exact mul_eq_zero_of_right _ (hy c b (by omega))
  · rw [if_neg e]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases e1 : bk I a = bk I c
    · have e2 : bk I c ≠ bk I b := fun h => e (e1.trans h)
      rw [if_neg e2, mul_zero]
    · rw [if_neg e1, zero_mul]
theorem leviPart_one₂ : dgM I (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  ext a b
  simp only [dgM, of_apply]
  by_cases e : a = b
  · subst e; simp
  · by_cases e' : bk I a = bk I b
    · rw [if_pos e']
    · rw [if_neg e', Matrix.one_apply_ne e]
theorem blockDiagonal_leviPart (x : Matrix (Fin N) (Fin N) R) : isBlockDiagonalFor I (dgM I x) := fun a b e => by simp [dgM, e]
theorem leviPart_of_blockDiagonal {x : Matrix (Fin N) (Fin N) R} (h : isBlockDiagonalFor I x) : dgM I x = x := by
  ext a b
  simp only [dgM, of_apply]
  by_cases e : bk I a = bk I b
  · rw [if_pos e]
  · rw [if_neg e, h a b e]
theorem blockDiagonal_leviPart_of_blockDiagonal {I₀ : Finset ℕ} {x : Matrix (Fin N) (Fin N) R} (h : isBlockDiagonalFor I₀ x) : isBlockDiagonalFor I₀ (dgM I x) := fun a b e => by
  simp only [dgM, of_apply, h a b e, ite_self]
theorem blockTriangular_of_blockDiagonal {x : Matrix (Fin N) (Fin N) R} (h : isBlockDiagonalFor I x) : isBlockUpperTriangularFor I x := fun a b e => h a b e.ne'
def dG (I : Finset ℕ) (g : GL (Fin N) R) (h : isBlockUpperTriangularFor I g.val) : GL (Fin N) R :=
  ⟨dgM I g.val, dgM I (g⁻¹).val, by rw [← leviPart_mul₂ h (blockTriangular_inv h), Units.mul_inv, leviPart_one₂],
    by rw [← leviPart_mul₂ (blockTriangular_inv h) h, Units.inv_mul, leviPart_one₂]⟩
theorem blockUnipotent_iff_leviPart_eq_one {x : Matrix (Fin N) (Fin N) R} : isBlockUnipotentFor I x ↔ isBlockUpperTriangularFor I x ∧ dgM I x = 1 := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    ext a b
    simp only [dgM, of_apply]
    by_cases e : bk I a = bk I b
    · rw [if_pos e, h' a b e, Matrix.one_apply]
    · rw [if_neg e, Matrix.one_apply_ne (fun c => e (by rw [c]))]
  · rintro ⟨h, h'⟩
    refine ⟨h, fun a b e => ?_⟩
    have := congrFun (congrFun h' a) b
    simp only [dgM, of_apply, if_pos e] at this
    rw [this, Matrix.one_apply]
theorem blockUnipotent_mul₃ {x y : Matrix (Fin N) (Fin N) R} (hx : isBlockUnipotentFor I x) (hy : isBlockUnipotentFor I y) : isBlockUnipotentFor I (x * y) := by
  rw [blockUnipotent_iff_leviPart_eq_one] at *
  exact ⟨blockTriangular_mul₂ hx.1 hy.1, by rw [leviPart_mul₂ hx.1 hy.1, hx.2, hy.2, one_mul]⟩
theorem blockUnipotent_one : isBlockUnipotentFor I (1 : Matrix (Fin N) (Fin N) R) := blockUnipotent_iff_leviPart_eq_one.2 ⟨blockTriangular_one₂, leviPart_one₂⟩
theorem blockUnipotent_inv₄ {g : GL (Fin N) R} (h : isBlockUnipotentFor I g.val) : isBlockUnipotentFor I (g⁻¹).val := by
  rw [blockUnipotent_iff_leviPart_eq_one] at *
  refine ⟨blockTriangular_inv h.1, ?_⟩
  have := leviPart_mul₂ (blockTriangular_inv h.1) h.1
  rwa [Units.inv_mul, leviPart_one₂, h.2, mul_one, eq_comm] at this
theorem n_left {g : GL (Fin N) R} (h : isBlockUpperTriangularFor I g.val) : isBlockUnipotentFor I (g * (dG I g h)⁻¹).val := by
  have hD : isBlockDiagonalFor I (dG I g h).val := blockDiagonal_leviPart _
  have hi := blockDiagonal_inv₂ hD
  rw [blockUnipotent_iff_leviPart_eq_one]
  refine ⟨blockTriangular_mul₂ h (blockTriangular_of_blockDiagonal hi), ?_⟩
  rw [Units.val_mul, leviPart_mul₂ h (blockTriangular_of_blockDiagonal hi), leviPart_of_blockDiagonal hi]
  show (dG I g h).val * _ = 1
  rw [Units.mul_inv]
theorem n_right {g : GL (Fin N) R} (h : isBlockUpperTriangularFor I g.val) : isBlockUnipotentFor I ((dG I g h)⁻¹ * g).val := by
  have hD : isBlockDiagonalFor I (dG I g h).val := blockDiagonal_leviPart _
  have hi := blockDiagonal_inv₂ hD
  rw [blockUnipotent_iff_leviPart_eq_one]
  refine ⟨blockTriangular_mul₂ (blockTriangular_of_blockDiagonal hi) h, ?_⟩
  rw [Units.val_mul, leviPart_mul₂ (blockTriangular_of_blockDiagonal hi) h, leviPart_of_blockDiagonal hi]
  show _ * (dG I g h).val = 1
  rw [Units.inv_mul]
end mat
variable {E : Type} [Field E] [NumberField E] {I : Finset ℕ}
variable (E) in
def NAs (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) where
  carrier := {x | HoldsAtAllPlaces (fun x => isBlockUnipotentFor I x) x}
  mul_mem' {x y} hx hy := ⟨fun w => blockUnipotent_mul₃ (hx.1 w) (hy.1 w), fun w => blockUnipotent_mul₃ (hx.2.1 w) (hy.2.1 w), blockUnipotent_mul₃ hx.2.2 hy.2.2⟩
  one_mem' := ⟨fun w => blockUnipotent_one, fun w => blockUnipotent_one, blockUnipotent_one⟩
  inv_mem' {x} hx := ⟨fun w => blockUnipotent_inv₄ (hx.1 w), fun w => blockUnipotent_inv₄ (hx.2.1 w), blockUnipotent_inv₄ hx.2.2⟩
theorem mem_adelicUnipotentRadical₂ {x : AdelicGeneralLinear E N} : x ∈ AdelicUnipotentRadical₂ E I ↔ HoldsAtAllPlaces (fun x => isBlockUnipotentFor I x) x := by
  have : AdelicUnipotentRadical₂ E (N := N) I = NAs E I := Subgroup.closure_eq (NAs E I)
  rw [this]; rfl
variable (E) in
def NEs (I : Finset ℕ) : Subgroup (GL (Fin N) E) where
  carrier := {γ | isBlockUnipotentFor I γ.val}
  mul_mem' {x y} hx hy := blockUnipotent_mul₃ hx hy
  one_mem' := blockUnipotent_one
  inv_mem' {x} hx := blockUnipotent_inv₄ hx
theorem mem_NE {γ : GL (Fin N) E} : γ ∈ RationalUnipotentRadical E I ↔ isBlockUnipotentFor I γ.val := by
  have : RationalUnipotentRadical E (N := N) I = NEs E I := Subgroup.closure_eq (NEs E I)
  rw [this]; rfl
def adelicLeviPart (I : Finset ℕ) (x : AdelicGeneralLinear E N) (h : HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x) : AdelicGeneralLinear E N :=
  ((fun w => dG I (x.1.1 w) (h.1 w), fun w => dG I (x.1.2 w) (h.2.1 w)), dG I x.2 h.2.2)
theorem adelicLeviPart_mem {x : AdelicGeneralLinear E N} (h : HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x) : adelicLeviPart I x h ∈ AdelicLevi₂ E (N := N) I :=
  mem_adelicLevi.2 ⟨fun w => blockDiagonal_leviPart _, fun w => blockDiagonal_leviPart _, blockDiagonal_leviPart _⟩
theorem adelicLeviPart_mem_of_mem_adelicLevi {I₀ : Finset ℕ} {x : AdelicGeneralLinear E N} (h : HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x) (h0 : x ∈ AdelicLevi₂ E (N := N) I₀) : adelicLeviPart I x h ∈ AdelicLevi₂ E (N := N) I₀ := by
  obtain ⟨a, b, c⟩ := mem_adelicLevi.1 h0
  exact mem_adelicLevi.2 ⟨fun w => blockDiagonal_leviPart_of_blockDiagonal (a w), fun w => blockDiagonal_leviPart_of_blockDiagonal (b w), blockDiagonal_leviPart_of_blockDiagonal c⟩
theorem mul_adelicLeviPart_inv_mem {x : AdelicGeneralLinear E N} (h : HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x) : x * (adelicLeviPart I x h)⁻¹ ∈ AdelicUnipotentRadical₂ E (N := N) I :=
  mem_adelicUnipotentRadical₂.2 ⟨fun w => n_left (h.1 w), fun w => n_left (h.2.1 w), n_left h.2.2⟩
end WeightedUnfolding
theorem lev : ParabolicLeviDecomposition := by
  intro E _ _ N I I' i st
  refine ⟨fun x hx => ?_, fun δ hδ => ?_⟩
  · have hq := FundamentalDomainFolding.mem_adelicParabolic.1 hx.1
    refine ⟨x * (WeightedUnfolding.adelicLeviPart I' x hq)⁻¹, ⟨WeightedUnfolding.mul_adelicLeviPart_inv_mem hq, (AdelicLevi₂ E (N := N) I).mul_mem hx.2 ((AdelicLevi₂ E (N := N) I).inv_mem (WeightedUnfolding.adelicLeviPart_mem_of_mem_adelicLevi hq hx.2))⟩, WeightedUnfolding.adelicLeviPart I' x hq, WeightedUnfolding.adelicLeviPart_mem hq, by simp⟩
  · have hq := FundamentalDomainFolding.mem_rationalParabolic.1 hδ.1
    have hm := FundamentalDomainFolding.mem_rationalLevi.1 hδ.2
    have h1 : WeightedUnfolding.dG I' δ hq ∈ RationalLevi E (N := N) I := FundamentalDomainFolding.mem_rationalLevi.2 (WeightedUnfolding.blockDiagonal_leviPart_of_blockDiagonal hm)
    refine ⟨(WeightedUnfolding.dG I' δ hq)⁻¹ * δ, ⟨WeightedUnfolding.mem_NE.2 (WeightedUnfolding.n_right hq), (RationalLevi E (N := N) I).mul_mem ((RationalLevi E (N := N) I).inv_mem h1) hδ.2⟩, WeightedUnfolding.dG I' δ hq, FundamentalDomainFolding.mem_rationalLevi.2 (WeightedUnfolding.blockDiagonal_leviPart _), by simp⟩
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
theorem meas_tsum {X ι : Type} [MeasurableSpace X] [Countable ι] {f : ι → X → ℂ} (hf : ∀ i, Measurable (f i))
    (hs : ∀ x, Summable fun i => f i x) : Measurable fun x => ∑' i, f i x := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let s : ℕ → Finset ι := fun n => (Set.Finite.preimage (f := e) he.injOn (Set.finite_Iio n)).toFinset
  have hm : Monotone s := fun a b h i hi => by
    simp only [s, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_Iio] at hi ⊢
    omega
  have ht : Tendsto s atTop atTop := tendsto_atTop_finset_of_monotone hm fun i => ⟨e i + 1, by simp [s]⟩
  refine measurable_of_tendsto_metrizable (f := fun n x => ∑ i ∈ s n, f i x) (fun n => ?_) ?_
  · exact Finset.measurable_sum _ fun i _ => hf i
  · rw [tendsto_pi_nhds]
    exact fun x => (hs x).hasSum.comp ht
variable {N : ℕ}
theorem bk_rev_add_bk_eq_card {I : Finset ℕ} (hI : IsThetaStableBreakSet N I) (a : Fin N) : bk I a.rev + bk I a = I.card := by
  have e : bk I a.rev = (I.filter fun i => ¬ i ≤ (a : ℕ)).card := by
    refine Finset.card_nbij' (fun i => N - i) (fun i => N - i) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' := Finset.mem_coe.1 hi
      simp only [Finset.mem_filter, Fin.val_rev] at hi'
      have := hI.1 i hi'.1; have := a.2
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨hI.2 i hi'.1, by omega⟩
    · intro i hi
      have hi' := Finset.mem_coe.1 hi
      simp only [Finset.mem_filter] at hi'
      have := hI.1 i hi'.1; have := a.2
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Fin.val_rev]
      exact ⟨hI.2 i hi'.1, by omega⟩
    · intro i hi
      have hi' := Finset.mem_coe.1 hi
      simp only [Finset.mem_filter] at hi'
      have := hI.1 i hi'.1; show N - (N - i) = i; omega
    · intro i hi
      have hi' := Finset.mem_coe.1 hi
      simp only [Finset.mem_filter] at hi'
      have := hI.1 i hi'.1; show N - (N - i) = i; omega
  rw [e, add_comm]
  exact Finset.card_filter_add_card_filter_not _
section mat
variable {A : Type} [CommRing A] {I : Finset ℕ}
theorem blockUnipotent_conj {m n : GL (Fin N) A} (hm : isBlockDiagonalFor I m.val) (hn : isBlockUnipotentFor I n.val) : isBlockUnipotentFor I (m⁻¹ * n * m).val := by
  have hi := blockDiagonal_inv₂ hm
  have q := blockUnipotent_iff_leviPart_eq_one.1 hn
  rw [blockUnipotent_iff_leviPart_eq_one]
  have h1 : isBlockUpperTriangularFor I ((m⁻¹).val * n.val) := blockTriangular_mul₂ (blockTriangular_of_blockDiagonal hi) q.1
  refine ⟨blockTriangular_mul₂ h1 (blockTriangular_of_blockDiagonal hm), ?_⟩
  show dgM I ((m⁻¹).val * n.val * m.val) = 1
  rw [leviPart_mul₂ h1 (blockTriangular_of_blockDiagonal hm), leviPart_mul₂ (blockTriangular_of_blockDiagonal hi) q.1, q.2, leviPart_of_blockDiagonal hi, leviPart_of_blockDiagonal hm, mul_one]
  have := m.inv_mul
  exact this
theorem eq_one_of_blockDiagonal_of_blockUnipotent {n : GL (Fin N) A} (hm : isBlockDiagonalFor I n.val) (hn : isBlockUnipotentFor I n.val) : n = 1 := by
  apply Units.ext
  have := (blockUnipotent_iff_leviPart_eq_one.1 hn).2
  rwa [leviPart_of_blockDiagonal hm] at this
variable [StarRing A]
theorem blockTriangular_revStarInv (hI : IsThetaStableBreakSet N I) {g : GL (Fin N) A} (h : isBlockUpperTriangularFor I g.val) : isBlockUpperTriangularFor I (stU g).val := fun a b e => by
  have := bk_rev_add_bk_eq_card hI a; have := bk_rev_add_bk_eq_card hI b
  rw [outerInvolution_apply, blockTriangular_inv h b.rev a.rev (by omega), star_zero]
theorem blockUnipotent_revStarInv (hI : IsThetaStableBreakSet N I) {g : GL (Fin N) A} (h : isBlockUnipotentFor I g.val) : isBlockUnipotentFor I (stU g).val := by
  refine ⟨blockTriangular_revStarInv hI h.1, fun a b e => ?_⟩
  have hi := blockUnipotent_inv₄ h
  rw [outerInvolution_apply, hi.2 b.rev a.rev (blockIndex_rev_eq hI e.symm)]
  by_cases c : a = b
  · subst c; simp
  · have c' : b.rev ≠ a.rev := fun d => c (Fin.rev_injective d).symm
    simp [c, c']
end mat
variable {E : Type} [Field E] [NumberField E] {I : Finset ℕ}
theorem conj_mem_adelicUnipotentRadical {x n : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I) : x⁻¹ * n * x ∈ AdelicUnipotentRadical₂ E (N := N) I := by
  obtain ⟨a, b, c⟩ := mem_adelicLevi.1 hx
  obtain ⟨a', b', c'⟩ := mem_adelicUnipotentRadical₂.1 hn
  exact mem_adelicUnipotentRadical₂.2 ⟨fun w => blockUnipotent_conj (a w) (a' w), fun w => blockUnipotent_conj (b w) (b' w), blockUnipotent_conj c c'⟩
theorem adelicInvolution_mem_unipotentRadical [IsCMField E] (hI : IsThetaStableBreakSet N I) {n : AdelicGeneralLinear E N} (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I) : thJ n ∈ AdelicUnipotentRadical₂ E (N := N) I := by
  obtain ⟨a', b', c'⟩ := mem_adelicUnipotentRadical₂.1 hn
  rw [adelicInvolution_eq_revStarInv]
  exact mem_adelicUnipotentRadical₂.2 ⟨fun w => blockUnipotent_revStarInv hI (a' w), fun w => blockUnipotent_revStarInv hI (b' w), blockUnipotent_revStarInv hI c'⟩
theorem mem_rationalParabolic_of_unipotentRadical {γ : GL (Fin N) E} (h : γ ∈ RationalUnipotentRadical E (N := N) I) : γ ∈ RationalParabolic₃ E (N := N) I := mem_rationalParabolic.2 (mem_NE.1 h).1
theorem mem_QE_of_mem_ME {γ : GL (Fin N) E} (h : γ ∈ RationalLevi E (N := N) I) : γ ∈ RationalParabolic₃ E (N := N) I := mem_rationalParabolic.2 (blockTriangular_of_blockDiagonal (mem_rationalLevi.1 h))
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
