import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.NeatLatticeStabilisers
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh.Par

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

omit [Fact p.Prime] in
theorem tri_pow {X : Side p K} {B : Blk n M K} {b : GA K n} {g : GA K M} {t : Fin n → (Af K)ˣ} (h : B.IsTri X b g t) (k : ℕ) :
    B.IsTri X (b ^ k) (g ^ k) (t ^ k) := by
  induction k with
  | zero => simpa using (tri_one : B.IsTri X (1 : GA K n) (1 : GA K M) 1)
  | succ k ih => rw [pow_succ, pow_succ, pow_succ]; exact tri_mul ih h

theorem localComponent_eq_one_of_mem_congruence_of_pow_eq_one (odd : p ≠ 2) {v : Pl K} (hv : v ∈ wild p K) {g : GA K M} (m : g ∈ cong p K M) {k : ℕ}
    (hk : g ^ k = 1) (k0 : k ≠ 0) : evG v g = 1 := by
  let ι := algebraMap K (v.adicCompletion K)
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap ι.injective
  obtain ⟨t, ht⟩ : ∃ t : Matrix (Fin M) (Fin M) (v.adicCompletionIntegers K),
      (v.adicCompletionIntegers K).subtype.mapMatrix (1 + (p : Matrix (Fin M) (Fin M) (v.adicCompletionIntegers K)) * t) =
        (evG v g).val := by
    choose t ht e using fun i j => exists_eq_mul.2 ((mem_cong.1 m).2 i j)
    have : g.val - 1 = p • Matrix.of t := Matrix.ext fun i j => (e i j).trans (nsmul_eq_mul _ _).symm
    refine ⟨Matrix.of fun i j => ⟨ev v (t i j), ht i j v⟩, ?_⟩
    rw [val_evalGL, ← RingHom.mapMatrix_apply, eq_add_of_sub_eq' this, nsmul_eq_mul]
    simp only [map_add, map_one, map_mul, map_natCast]; rfl
  have nu : ¬ IsUnit (p : v.adicCompletionIntegers K) := fun u => (mem_wild.1 hv).ne (by
    rw [← ArtinSoluble.Z.K.Ad.v_alg, map_natCast]
    exact (Valuation.valuationSubring.integers Valued.v).one_of_isUnit u)
  have pw (x : Fin M → v.adicCompletion K) : Matrix.mulVec ((v.adicCompletionIntegers K).subtype.mapMatrix (1 + (p : Matrix (Fin M) (Fin M) _) * t) ^ k) x = x := by
    rw [ht, ← Units.val_pow_eq_pow_val, ← map_pow, hk, map_one, Units.val_one, Matrix.one_mulVec]
  have fx (x) := EpsilonCharacter.fixed_of_pow odd nu _ t k0 (pw x)
  rw [ht] at fx
  refine Units.ext (Matrix.ext_of_mulVec_single fun i => ?_)
  rw [fx, Units.val_one, Matrix.one_mulVec]

omit [Fact p.Prime] in
theorem free_pow {Q : ℕ} {F : Type} [CommMonoid F] (free : ∀ a : F, (a ^ Q) ^ p = 1 → a ^ Q = 1) {a : F} {m : ℕ}
    (h : (a ^ Q) ^ p ^ m = 1) : a ^ Q = 1 := by
  induction m generalizing a with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    have e : ((a ^ p ^ m) ^ Q) ^ p = (a ^ Q) ^ p ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have := free (a ^ p ^ m) (e.trans h)
    calc (a ^ Q) ^ p ^ m = (a ^ p ^ m) ^ Q := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = 1 := this

omit [Fact p.Prime] in
theorem eq_one_of_unitri {F : Type} [Field F] [CharZero F] {A : Matrix (Fin n) (Fin n) F} (tri : A.BlockTriangular id)
    (d : ∀ i, A i i = 1) {k : ℕ} (hk : A ^ k = 1) (k0 : k ≠ 0) : A = 1 := by
  have U (j : ℕ) : (A ^ j).BlockTriangular id ∧ ∀ i, (A ^ j) i i = 1 := by
    induction j with
    | zero => exact ⟨by simpa using Matrix.blockTriangular_one, fun i => by simp⟩
    | succ j ih =>
      refine ⟨by rw [pow_succ]; exact ih.1.mul tri, fun i => ?_⟩
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_single i fun l hl => ?_, ih.2 i, d i, mul_one]
      rcases lt_or_gt_of_ne hl with h | h
      · exact mul_eq_zero_of_left (ih.1 h) _
      · exact mul_eq_zero_of_right _ (tri h)
  have un : IsUnit (∑ j ∈ Finset.range k, A ^ j) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp only [Matrix.sum_apply, fun j i => (U j).2 i, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact IsUnit.prod_univ_iff.2 fun _ => (Nat.cast_ne_zero.2 k0).isUnit
    · exact fun i j l => (Matrix.sum_apply ..).trans (Finset.sum_eq_zero fun j _ => (U j).1 l)
  exact sub_eq_zero.1 ((un.mul_right_eq_zero).1 ((geom_sum_mul A k).trans (by rw [hk, sub_self])))

theorem localComponent_eq_one_of_mem_fine_of_pow_eq_one (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} {v : Pl K} (hvS : v ∈ S) (hv : v ∈ wild p K)
    {g : GA K n} {m : ℕ} (hg : g ^ p ^ m = 1) (h : g ∈ 𝔫.fine X S) : evG v g = 1 := by
  obtain ⟨x, ⟨hk, s, hs⟩, ht⟩ := h
  have e1 := tri_unique (tri_pow ht (p ^ m)) (by rw [← map_pow, hg, map_one]; exact tri_one)
  obtain ⟨tri, blk, dg⟩ := isTri_iff.1 ht v
  rw [evalGL_part, if_pos hvS] at tri blk dg
  set A := (evG v g).val with hA
  have k0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have bl1 : bl B v A = 1 := by
    rw [← blk]
    by_cases hB : v ∈ B.V
    · have mk : x.1 ∈ 𝔫.𝕂 := by simpa [cut, ht.at_] using hk
      have mc : x.1 ∈ cong p K M := cong_anti (Dvd.intro _ rfl) (𝔫.le mk)
      rw [localComponent_eq_one_of_mem_congruence_of_pow_eq_one X.odd (𝔫.wild hB) mc e1.1 k0, Units.val_one]
    · have := ht.at_
      rw [← this, evalGL_part, if_neg hB, Units.val_one]
  have dg1 (i : Fin n) (hi : ¬ B.Has v i) : A i i = 1 := by
    have e := dg i
    rw [dl, if_neg hi] at e
    rw [← e, ← localValue_one (X := X) (v := v), localValue_eq_iff]
    have si := congrFun hs i
    simp only [cut, Pi.pow_apply] at si
    have hx := congrArg (evU v) si
    rw [evalUnits_part, if_pos ⟨hvS, hi⟩, map_pow] at hx
    have tp : (evU v (x.2 i)) ^ p ^ m = 1 := by
      have := congrFun e1.2 i
      simp only [Pi.pow_apply, Pi.one_apply] at this
      rw [← map_pow, this, map_one]
    rw [hx, ← pow_mul] at tp
    have hq := free_pow (p := p) (𝔫.free v hv) (a := ((evU v (s i) : (v.adicCompletion K)ˣ) : v.adicCompletion K)) (m := m)
      (by rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, tp, Units.val_one])
    rw [map_one]
    exact Units.ext (by rw [hx, Units.val_pow_eq_pow_val, hq, Units.val_one])
  have hBT : A.BlockTriangular id := fun i j (l : j < i) => by
    by_cases hl : lab B v j < lab B v i
    · exact tri hl
    · have hh : B.Has v i ∧ B.Has v j := by
        by_contra hn
        exact hl (lab_lt_lab_iff.2 ⟨l, hn⟩)
      obtain ⟨a, rfl⟩ := exists_idx hh.1
      obtain ⟨b, rfl⟩ := exists_idx hh.2
      have := congrFun₂ bl1 a b
      rw [bl, if_pos hh.1.1] at this
      simp only [Matrix.submatrix_apply] at this
      rw [this, Matrix.one_apply_ne]
      exact fun e => l.ne (by rw [e])
  have hd (i : Fin n) : A i i = 1 := by
    by_cases hi : B.Has v i
    · obtain ⟨a, rfl⟩ := exists_idx hi
      have := congrFun₂ bl1 a a
      rw [bl, if_pos hi.1] at this
      simpa using this
    · exact dg1 i hi
  have hp : A ^ p ^ m = 1 := by rw [hA, ← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one]
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  exact Units.ext ((eq_one_of_unitri hBT hd hp k0).trans Units.val_one.symm)

theorem part_eq_one_of_conj (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S Z : Set (Pl K)} (hZ : Z ⊆ S ∩ wild p K)
    {g a : GA K n} {m : ℕ} (hg : g ^ p ^ m = 1) (h : a⁻¹ * g * a ∈ 𝔫.fine X S) : part Z g = 1 := ga_ext fun v => by
  rw [evalGL_part, map_one]
  split_ifs with hv
  · have hc : (a⁻¹ * g * a) ^ p ^ m = 1 := by simpa [hg] using conj_pow (a := a⁻¹) (b := g) (i := p ^ m)
    have := localComponent_eq_one_of_mem_fine_of_pow_eq_one X 𝔫 (hZ hv).1 (hZ hv).2 hc h
    rw [map_mul, map_mul, map_inv] at this
    calc evG v g = evG v a * ((evG v a)⁻¹ * evG v g * evG v a) * (evG v a)⁻¹ := by group
      _ = 1 := by rw [this]; group
  · rfl

end ArtinAllFieldsProofs.FineGroupModule
