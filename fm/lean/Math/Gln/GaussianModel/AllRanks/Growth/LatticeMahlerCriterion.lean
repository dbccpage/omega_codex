import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Field.ZMod

noncomputable section

namespace Grand.Growth

open Matrix Finset MeasureTheory Filter

variable {n p : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {l R : ℝ}

abbrev cast (A : Type) [CommRing A] : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) A := (Int.castRingHom A).mapMatrix

theorem det_cast {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) ℤ) : (cast A M).det = M.det := (RingHom.map_det ..).symm

theorem cast_mulVec {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) ℤ) (t : Fin n → ℤ) : cast A M *ᵥ (t ·) = fun i => ((M *ᵥ t) i : A) := by
  ext; simp [mulVec, dotProduct]

theorem abs_dotProduct_le {a b : Fin n → ℝ} {A B : ℝ} (h : ∀ i, |a i| ≤ A) (k : ∀ i, |b i| ≤ B) : |a ⬝ᵥ b| ≤ n * (A * B) :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => (abs_mul ..).trans_le (mul_le_mul (h i) (k i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))).trans (by simp))

theorem abs_inv_le (h : ∀ i j, |G i j| ≤ R) (i j) : |G⁻¹ i j| ≤ (n - 1).factorial * R ^ (n - 1) / |G.det| := by
  obtain _ | n := n
  · exact i.elim0
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, smul_eq_mul, inv_mul_eq_div, abs_div]
  gcongr
  simpa using det_le (abv := AbsoluteValue.abs) (A := G.submatrix j.succAbove i.succAbove) fun _ _ => h _ _

theorem exists_basis_in_box {V : Matrix (Fin n) (Fin n) ℤ} (d : V.det ≠ 0) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (H : _), IsUnit U.det ∧ cast ℝ U = cast ℝ V * H ∧ ∀ i j, |H i j| ≤ 1 := by
  let S := {U : Matrix (Fin n) (Fin n) ℤ | ∃ H, cast ℝ U = cast ℝ V * H ∧ H.BlockTriangular id ∧ (∀ i, 0 < H i i) ∧ ∀ i j, |H i j| ≤ 1}
  have ne : S.Nonempty := ⟨V, 1, by simp, blockTriangular_one, by simp, fun i j => by rw [one_apply]; split <;> simp⟩
  obtain ⟨U, ⟨H, e, tri, pos, le⟩, min⟩ := (measure fun U : Matrix (Fin n) (Fin n) ℤ => U.det.natAbs).wf.has_min S ne
  refine ⟨U, H, ?_, e, le⟩
  have det {U : Matrix (Fin n) (Fin n) ℤ} {H : Matrix (Fin n) (Fin n) ℝ} (e : cast ℝ U = cast ℝ V * H) (tri : H.BlockTriangular id) (pos : ∀ i, 0 < H i i) : (U.det.natAbs : ℝ) = |(V.det : ℝ)| * ∏ i, H i i := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← det_cast, e, det_mul, det_of_isUpperTriangular tri, det_cast, abs_mul, abs_of_pos (prod_pos fun i _ => pos i)]
  refine (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun z => ?_)
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det (cast ℝ U)).2 (Ne.isUnit (by
    rw [e, det_mul, det_of_isUpperTriangular tri, det_cast]; exact mul_ne_zero (mod_cast d) (prod_pos fun i _ => pos i).ne'))) (z ·)
  have fract {M : Matrix (Fin n) (Fin n) ℤ} {c : Fin n → ℝ} {z : Fin n → ℤ} (h : cast ℝ M *ᵥ c = fun i => (z i : ℝ)) :
      cast ℝ M *ᵥ (Int.fract <| c ·) = fun i => ((z - M *ᵥ (⌊c ·⌋)) i : ℝ) := by
    rw [show (Int.fract <| c ·) = c - fun i => (⌊c i⌋ : ℝ) from rfl, mulVec_sub, h, cast_mulVec]; ext; simp
  replace hc := fract hc
  set f := (Int.fract <| c ·)
  by_cases zero : f = 0
  · exact ⟨(⌊c ·⌋), (sub_eq_zero.1 (funext fun i => Int.cast_injective (α := ℝ) (by simpa [zero] using (congrFun hc i).symm))).symm⟩
  obtain ⟨k, nz, max⟩ := Set.exists_max_image {k | f k ≠ 0} id (Set.toFinite _) (Function.ne_iff.1 zero)
  have top (i) (l : k ≤ i) : (H *ᵥ f) i = H i k * f k := sum_eq_single (s := univ) (f := fun j => H i j * f j) k (fun j _ ne => by
    by_cases h : f j = 0
    · simp [h]
    · simp [tri (((max j h).lt_of_ne ne).trans_le l)]) (by simp)
  have lo : 0 < H k k * f k := mul_pos (pos k) ((Int.fract_nonneg _).lt_of_ne' nz)
  have hi : H k k * f k < H k k := mul_lt_of_lt_one_right (pos k) (Int.fract_lt_one _)
  have corner : Int.fract ((H *ᵥ f) k) = H k k * f k := by rw [top k le_rfl, Int.fract_eq_self]; exact ⟨lo.le, hi.trans_le (abs_le.1 (le k k)).2⟩
  rw [e, ← mulVec_mulVec] at hc
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℤ, cast ℝ V *ᵥ (Int.fract <| (H *ᵥ f) ·) = fun i => (y i : ℝ) := ⟨_, fract hc⟩
  let H' := H.updateCol k (Int.fract <| (H *ᵥ f) ·)
  have e' : cast ℝ (U.updateCol k y) = cast ℝ V * H' := by rw [mul_updateCol, hy, ← e]; exact map_updateCol ..
  have tri' : H'.BlockTriangular id := fun i j l => by
    simp only [H', updateCol_apply]; split_ifs with h
    · subst h; simp [top i l.le, tri l]
    · exact tri l
  have diag (i) : 0 < H' i i ∧ H' i i ≤ H i i := by
    simp only [H', updateCol_apply]; split_ifs with h
    · rw [h, corner]; exact ⟨lo, hi.le⟩
    · exact ⟨pos i, le_rfl⟩
  refine (min _ ⟨H', e', tri', fun i => (diag i).1, fun i j => ?_⟩ ((Nat.cast_lt (α := ℝ)).1 ?_)).elim
  · simp only [H', updateCol_apply]; split_ifs
    exacts [Int.abs_fract.trans_le (Int.fract_lt_one _).le, le i j]
  · rw [det e tri pos, det e' tri' fun i => (diag i).1]
    exact mul_lt_mul_of_pos_left (prod_lt_prod₀ (fun i _ => (diag i).1) (fun i _ => (diag i).2) ⟨k, mem_univ k, by simpa [H', corner]⟩) (by positivity)

theorem volume_box (d : G.det ≠ 0) {b : Fin n → ℝ} (z : ∀ i, 0 ≤ b i) :
    volume (toLin' G ⁻¹' Set.univ.pi fun i => Set.Ioo (-b i) (b i)) = .ofReal (2 ^ n * (∏ i, b i) / |G.det|) := by
  rw [Measure.addHaar_preimage_linearMap _ (by simpa), Real.volume_pi_Ioo, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by linarith [z i],
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp only [sub_neg_eq_add, ← two_mul, prod_mul_distrib]; congr 1; simp [inv_mul_eq_div]

theorem exists_mem_box (d : G.det ≠ 0) {b : Fin n → ℝ} (z : ∀ i, 0 ≤ b i) (big : |G.det| < ∏ i, b i) : ∃ t : Fin n → ℤ, t ≠ 0 ∧ ∀ i, |(G *ᵥ (t ·)) i| < b i := by
  let e := Pi.basisFun ℝ (Fin n)
  have : Countable (Submodule.span ℤ (Set.range e)).toAddSubgroup := inferInstanceAs (Countable (Submodule.span ℤ (Set.range e)))
  obtain ⟨⟨x, m⟩, ne, h⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (s := toLin' G ⁻¹' Set.univ.pi fun i => Set.Ioo (-b i) (b i))
    (ZSpan.isAddFundamentalDomain' e volume) (fun x h i m => by simpa [mulVec_neg, neg_lt, and_comm] using h i m)
    ((convex_pi fun _ _ => convex_Ioo _ _).linear_preimage _) <| by
      rw [volume_box d z, ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico, ENNReal.lt_ofReal_iff_toReal_lt (by simp), lt_div_iff₀ (abs_pos.2 d)]
      simpa
  choose t ht using (e.mem_span_iff_repr_mem ℤ x).1 m
  obtain rfl : (fun i => (t i : ℝ)) = x := funext fun i => by simpa [e] using ht i
  exact ⟨t, fun z => ne (by ext; simp [z]), fun i => abs_lt.2 (h i trivial)⟩

theorem exists_short_basis (d : G.det ≠ 0) (pos : 0 < l) (long : ∀ t : Fin n → ℤ, (∀ i, |(G *ᵥ (t ·)) i| < l) → t = 0) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ ∀ i j, |(G * cast ℝ U) i j| ≤ 2 * n ^ n * |G.det| / l ^ (n - 1) := by
  obtain _ | n := n
  · exact ⟨1, by simp, nofun⟩
  obtain ⟨b, b0, rfl⟩ : ∃ b > 0, l = (n + 1) * b := ⟨l / (n + 1), by positivity, by field_simp⟩
  have all (k : Fin (n + 1)) := exists_mem_box d (b := Function.update (fun _ => b) k (2 * |G.det| / b ^ n)) (fun i => by rw [Function.update_apply]; split <;> positivity)
    (by simpa [prod_update_of_mem, card_sdiff, b0.ne', two_mul])
  choose v ne box using all
  have side (k i) (h : i ≠ k) : |(G *ᵥ (v k ·)) i| < b := by simpa [h] using box k i
  have nb : 0 ≤ n * b := by positivity
  have diag (k) : (n + 1) * b ≤ |(G *ᵥ (v k ·)) k| := not_lt.1 fun h => ne k (long _ fun i => by
    obtain rfl | h := eq_or_ne i k
    exacts [h, by linarith [side k i h]])
  obtain ⟨U, H, u, e, le⟩ := exists_basis_in_box (V := (of v)ᵀ) fun z => det_ne_zero_of_sum_col_lt_diag (A := G * cast ℝ (of v)ᵀ)
    (fun k => (sum_le_sum fun i m => (side k i (ne_of_mem_erase m)).le).trans_lt ((diag k).trans_lt' (by simp; linarith))) (by simp only [det_mul, det_cast, z]; simp)
  refine ⟨U, u, fun i j => ?_⟩
  rw [e, ← Matrix.mul_assoc]
  refine (abs_dotProduct_le (A := 2 * |G.det| / b ^ n) (fun k => ?_) (le · j)).trans_eq (by simp only [mul_pow, Nat.add_sub_cancel]; push_cast; field_simp; ring)
  have := box k k
  rw [Function.update_self] at this
  obtain rfl | h := eq_or_ne i k
  exacts [this.le, (side k i h).le.trans (by linarith [diag k])]

variable [prime : Fact p.Prime]

structure Dual (A B : Matrix (Fin n) (Fin n) ℤ) (α π : Fin n → ZMod p) : Prop where
  det_eq : B.det.natAbs = p
  mul_eq : A * B = (p : ℤ) • 1
  mul_eq' : B * A = (p : ℤ) • 1
  cast_eq : cast (ZMod p) A = vecMulVec π α
  left : α ≠ 0
  right : π ≠ 0

namespace Dual

variable {A B : Matrix (Fin n) (Fin n) ℤ} {α π : Fin n → ZMod p} (h : Dual A B α π)
include h

theorem transpose : Dual Aᵀ Bᵀ π α := ⟨by simpa using h.det_eq, by rw [← transpose_mul, h.mul_eq', transpose_smul, transpose_one],
  by rw [← transpose_mul, h.mul_eq, transpose_smul, transpose_one], by rw [← transpose_vecMulVec, ← h.cast_eq]; rfl, h.right, h.left⟩

theorem vecMul_eq : α ᵥ* cast (ZMod p) B = 0 := by
  have := congr(cast (ZMod p) $h.mul_eq)
  rw [map_mul, h.cast_eq, vecMulVec_mul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p)] at this
  simpa [h.right] using this

theorem mulVec_eq : cast (ZMod p) B *ᵥ π = 0 := (vecMul_transpose ..).symm.trans h.transpose.vecMul_eq

theorem det_mul : A.det.natAbs * p = p ^ n := by
  have := congr(($h.mul_eq).det.natAbs)
  rw [Matrix.det_mul, det_smul] at this; simpa [Int.natAbs_mul, h.det_eq] using this

theorem bijOn (j : ZMod p) : Set.BijOn (A *ᵥ ·) {t | α ⬝ᵥ (t ·) = j} {z | (fun i => (z i : ZMod p)) = j • π} := by
  have e (t : Fin n → ℤ) : (fun i => ((A *ᵥ t) i : ZMod p)) = (α ⬝ᵥ (t ·)) • π := by rw [← cast_mulVec, h.cast_eq, vecMulVec_mulVec, op_smul_eq_smul]
  have ne : (p : ℤ) ≠ 0 := mod_cast prime.out.ne_zero
  refine ⟨fun t m => (e t).trans congr($m • π), fun s _ t _ eq => smul_right_injective _ ne ?_, fun z m => ?_⟩
  · simpa only [mulVec_mulVec, h.mul_eq', smul_mulVec, one_mulVec] using congr(B *ᵥ $eq)
  have zero := congr(cast (ZMod p) B *ᵥ $m)
  rw [mulVec_smul, h.mulVec_eq, smul_zero, cast_mulVec] at zero
  choose t ht using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun zero i)
  obtain rfl : A *ᵥ t = z := smul_right_injective _ ne <| by
    simpa only [mulVec_mulVec, h.mul_eq, smul_mulVec, one_mulVec, mulVec_smul] using congr(A *ᵥ $(show B *ᵥ z = (p : ℤ) • t from funext ht)).symm
  exact ⟨t, smul_left_injective _ h.right ((e t).symm.trans m), rfl⟩

end Dual

theorem exists_dual (d : G.det ≠ 0) (pos : 0 < l) {α : Fin n → ZMod p} (ne : α ≠ 0) (long : ∀ t : Fin n → ℤ, (∀ i, |(G *ᵥ (t ·)) i| < l) → α ⬝ᵥ (t ·) = 0 → t = 0) :
    ∃ A B π, Dual A B α π ∧ ∀ i j, |(G * cast ℝ B) i j| ≤ 2 * n ^ n * (p * |G.det|) / l ^ (n - 1) := by
  obtain ⟨A, B, π, h⟩ : ∃ A B π, Dual A B α π := by
    obtain ⟨k, nz⟩ : ∃ k, α k ≠ 0 := Function.ne_iff.1 ne
    let a (j) : ℤ := (α j / α k).val
    have dot : a ⬝ᵥ Pi.single k 1 = 1 := by simp only [dotProduct_single, a, div_self nz, ZMod.val_one]; rfl
    refine ⟨(p : ℤ) • 1 - (p - 1 : ℤ) • vecMulVec (Pi.single k 1) a, 1 + (p - 1 : ℤ) • vecMulVec (Pi.single k 1) a, Pi.single k (α k)⁻¹, ?_, ?_, ?_, ?_, ne, by simpa⟩
    · rw [← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, dot]; simp
    iterate 2 simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, dot, one_smul, one_mul, mul_one]; module
    ext i j; by_cases h : i = k <;> simp [vecMulVec, h, a, div_eq_inv_mul, -zsmul_eq_mul, Matrix.natCast_apply]
  have det : |(G * cast ℝ B).det| = p * |G.det| := by rw [det_mul, det_cast, abs_mul, ← Int.cast_abs, ← Nat.cast_natAbs, h.det_eq, mul_comm]
  obtain ⟨U, u, le⟩ := exists_short_basis (G := G * cast ℝ B) (abs_pos.1 (det ▸ by have := prime.out.pos; positivity)) pos fun t s =>
    eq_zero_of_mulVec_eq_zero (Int.natAbs_ne_zero.1 (h.det_eq.trans_ne prime.out.ne_zero)) <| long (B *ᵥ t) (by rwa [← cast_mulVec, mulVec_mulVec])
      (by rw [← cast_mulVec, dotProduct_mulVec, h.vecMul_eq, zero_dotProduct])
  refine ⟨U⁻¹ * A, B * U, cast (ZMod p) U⁻¹ *ᵥ π, ⟨by simp [Int.natAbs_mul, h.det_eq, Int.natAbs_of_isUnit u], ?_, ?_, by rw [map_mul, h.cast_eq, mul_vecMulVec], ne,
    fun z => h.right ?_⟩, by rwa [map_mul, ← Matrix.mul_assoc, ← det]⟩
  · rw [mul_assoc, ← mul_assoc A, h.mul_eq, smul_one_mul, mul_smul_comm, nonsing_inv_mul _ u]
  · rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, h.mul_eq']
  · simpa only [mulVec_mulVec, ← map_mul, mul_nonsing_inv _ u, _root_.map_one, one_mulVec, mulVec_zero] using congr(cast (ZMod p) U *ᵥ $z)

theorem eventually_card_le (d : G.det ≠ 0) : ∀ᶠ l in atTop, ∀ T : Finset (Fin n → ℤ), (∀ t ∈ T, ∀ i, |(G *ᵥ (t ·)) i| < l) → #T ≤ (4 * l) ^ n / |G.det| := by
  obtain ⟨R, r⟩ := Finite.exists_le fun x : Fin n × Fin n => |G x.1 x.2|
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (n * (R * 1))] with l z big T h
  have key := measure_mono (μ := volume) (s := ⋃ t ∈ T, Set.univ.pi fun i => Set.Ico (t i : ℝ) (t i + 1))
    (t := toLin' G ⁻¹' Set.univ.pi fun _ => Set.Ioo (-(2 * l)) (2 * l)) <| Set.iUnion₂_subset fun t m x c i _ => abs_lt.1 <| by
      have := abs_dotProduct_le (b := x - fun i => (t i : ℝ)) (B := 1) (fun j => r (i, j)) fun j => by have := c j trivial; simp [abs_le] at this ⊢; constructor <;> linarith
      rw [dotProduct_sub] at this
      linarith [h t m i, abs_sub_abs_le_abs_sub (toLin' G x i) ((G *ᵥ (t ·)) i), show |toLin' G x i - (G *ᵥ (t ·)) i| ≤ _ from this]
  rw [volume_box d fun _ => by positivity, measure_biUnion_finset (f := fun t : Fin n → ℤ => Set.univ.pi fun i => Set.Ico (t i : ℝ) (t i + 1)) (fun s _ t _ ne => Set.disjoint_left.2 fun x a b =>
    ne (funext fun i => (Int.floor_eq_iff.2 (a i trivial)).symm.trans (Int.floor_eq_iff.2 (b i trivial)))) fun _ _ => .univ_pi fun _ => measurableSet_Ico,
    ENNReal.le_ofReal_iff_toReal_le (by simp [Real.volume_pi_Ico]) (by positivity)] at key
  simpa [Real.volume_pi_Ico, ← mul_pow, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using key

theorem exists_avoiding [NeZero n] {T : Finset (Fin n → ZMod p)} (z : 0 ∉ T) (l : #T < p) : ∃ e, ∀ t ∈ T, e ⬝ᵥ t ≠ 0 := by
  induction T using Finset.induction with
  | empty => simp
  | insert a T m ih =>
    rw [card_insert_of_notMem m] at l
    obtain ⟨e, h⟩ := ih (by simp_all) (by omega)
    obtain ⟨k, nz⟩ : ∃ k, a k ≠ 0 := Function.ne_iff.1 fun h : a = 0 => z (by simp [h])
    obtain ⟨c, -, no⟩ := exists_mem_notMem_of_card_lt_card (s := (insert a T).image fun t => -(e ⬝ᵥ t) / t k) (t := univ)
      (card_image_le.trans_lt (by simpa [m]))
    refine ⟨e + Pi.single k c, fun t mem eq => ?_⟩
    rw [add_dotProduct, single_dotProduct] at eq
    by_cases zero : t k = 0
    · exact h t ((mem_insert.1 mem).resolve_left fun h => nz (h ▸ zero)) (by simpa [zero] using eq)
    · exact no (mem_image.2 ⟨t, mem, by rw [div_eq_iff zero]; linear_combination -eq⟩)

end Grand.Growth
