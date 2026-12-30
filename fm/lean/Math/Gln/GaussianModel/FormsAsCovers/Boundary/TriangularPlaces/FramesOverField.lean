import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FlagReduction
import Gln.GaussianModel.FormsAsCovers.Boundary.InductionStages

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
open scoped Matrix
open GaussianFoundations.Ideles (Adele)
open RamanujanBound.Cusp (GA)
variable {n k j : ℕ} {L L' : Fin n → Fin n → 𝔸}

def Rel (k : ℕ) (L L' : Fin n → Fin n → 𝔸) : Prop := ∀ i : Fin n, k ≤ i → L' i - L i ∈ tailSpan L (i + 1)

theorem Rel.symm (h : Rel k L L') : Rel k L' L := by
  have span (j : Fin n) : k ≤ j → L j ∈ tailSpan L' j := by
    induction j using WellFoundedGT.induction with | _ j ih
    refine fun le => sub_sub_cancel (L' j) (L j) ▸ sub_mem (mem_tailSpan le_rfl) (Submodule.span_le.2 ?_ (h j le))
    exact image_subset_iff.2 fun i lt => tailSpan_antitone L' (Nat.le_of_succ_le lt) (ih i lt (by grind))
  refine fun j le => sub_mem_comm_iff.1 ((show tailSpan L (j + 1) ≤ tailSpan L' (j + 1) from Submodule.span_le.2 ?_) (h j le))
  exact image_subset_iff.2 fun i lt => tailSpan_antitone L' lt (span i (by grind))

theorem Rel.eventually {Q : (Fin n → Fin n → 𝔸) → Prop} (h : Rel k L L') (q : ∀ᶠ M in 𝓝 L, Q M) : ∀ᶠ M' in 𝓝 L', ∃ M, Q M ∧ Rel k M M' := by
  choose! c z e using fun i le => exists_sum_smul_of_mem_tailSpan (h.symm i le)
  let f (M : Fin n → Fin n → 𝔸) (i : Fin n) := if k ≤ i then M i + ∑ m, c i m • M m else L i
  have cont : Continuous f := continuous_pi fun i => .if_const _ (by fun_prop) continuous_const
  refine ((cont.tendsto' L' L (funext fun i => by by_cases le : k ≤ i <;> simp [f, le, e])).eventually q).mono fun M q => ⟨_, q, .symm fun i le => ?_⟩
  simp only [f, le, ↓reduceIte, add_sub_cancel_left]
  exact sum_mem fun m _ => (lt_or_ge m.1 (i + 1)).elim (by simp [z i le m ·]) fun le => Submodule.smul_mem _ _ (mem_tailSpan le)

variable [HasField n]

abbrev block (i : Fin n) : Fin (frank n) := ((restrictionIndexEquiv n).symm i).1

theorem block_eq (i : Fin n) : (block i).1 = i / fdeg n := by simp [block, restrictionIndexEquiv]

theorem le_block {i : Fin n} : k ≤ block i ↔ k * fdeg n ≤ i := by rw [block_eq, Nat.le_div_iff_mul_le (fieldDegree_pos n)]

theorem block_lt {i : Fin n} : block i < k ↔ i < k * fdeg n := lt_iff_lt_of_le_iff_le le_block

structure Split (m : GL (Fin n) ℚ) where
  (α β : Fin n → (Fld n)ˣ)
  row (y i) : ((ratGL m).1 *ᵥ adelicCoordinates n y) i = adelicLinearForm₂ n (algebraMap (Fld n) _ (β i) * y (block i))
  col (i) : (ratGL m).1 *ᵥ adelicCoordinates n (Pi.single (block i) (algebraMap (Fld n) _ (α i))) = Pi.single i 1

theorem nonempty_split {m : GL (Fin n) ℚ} (h : ∀ i j, block i ≠ block j → m i j = 0) : Nonempty (Split m) := by
  have row (i) : ∃ β : Fld n, ∀ y, ((ratGL m).1 *ᵥ adelicCoordinates n y) i = adelicLinearForm₂ n (algebraMap (Fld n) _ β * y (block i)) := by
    obtain ⟨x, e⟩ := (restrictionCoordinates n).surjective fun j => m i j * restrictionCoordinateSign n j
    refine ⟨x (block i), fun y => .trans ?_ (congrArg (adelicLinearForm₂ n) (Finset.sum_eq_single_of_mem (f := fun b => algebraMap (Fld n) _ (x b) * y b) _ (Finset.mem_univ _) fun b _ ne => ?_))⟩
    · rw [← dotProduct, adelicLinearForm₂_dot, adelicCoordinates_rat, e, twist_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by rw [rat_apply, map_mul, map_intCast, mul_assoc, ← mul_assoc (restrictionCoordinateSign n j : 𝔸), restrictionCoordinateSign_mul_self, one_mul]; rfl
    rw [← (restrictionCoordinates n).symm_apply_apply x, e, restrictionCoordinates_symm_apply, Finset.sum_eq_zero fun a _ => by simp [h i (restrictionIndexEquiv n (b, a)) (by simpa [block] using ne.symm)]]; simp
  choose β row using row
  have col (i) : ∃ α : Fld n, (ratGL m).1 *ᵥ adelicCoordinates n (Pi.single (block i) (algebraMap (Fld n) _ α)) = Pi.single i 1 := by
    obtain ⟨x, e⟩ := (restrictionCoordinates n).surjective (m⁻¹.1 *ᵥ Pi.single i 1)
    refine ⟨x (block i), funext fun j => ?_⟩
    by_cases same : block j = block i
    · rw [row, ← same, Pi.single_eq_same, ← row j (fun b => algebraMap (Fld n) _ (x b)), adelicCoordinates_rat, e]
      refine ((algebraMap ℚ 𝔸).map_mulVec m.1 _ j).symm.trans ?_
      rw [Matrix.mulVec_mulVec, m.mul_inv, Matrix.one_mulVec]; by_cases e : j = i <;> simp [e]
    · simp [row, same, show j ≠ i by rintro rfl; exact same rfl]
  choose α col using col
  have ne (i) : α i ≠ 0 ∧ β i ≠ 0 := by have := congrFun (col i) i; constructor <;> intro z <;> simp [row, z] at this
  exact ⟨fun i => .mk0 _ (ne i).1, fun i => .mk0 _ (ne i).2, fun y i => row i y, col⟩

theorem multGL_acoord (a : (Fld n)ˣ) (x) : (multGL n a).1 *ᵥ adelicCoordinates n x = adelicCoordinates n (algebraMap (Fld n) (Adele (Fld n)) a • x) := by
  rw [val_multGL, ← adeleMulMatrix_algebraMap, adeleMulMatrix_adelicCoordinates]

theorem dual_dot (h : GL (Fin n) 𝔸) (x y) : (dualGL h).1 *ᵥ x ⬝ᵥ y = x ⬝ᵥ h⁻¹.1 *ᵥ y := by rw [val_dualGL, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

def covec (h : GL (Fin n) 𝔸) : AdelicVector n →+ Fin n → 𝔸 := .mk' (fun x => (dualGL (h * twist n)).1 *ᵥ adelicCoordinates n x) fun _ _ => by rw [map_add, Matrix.mulVec_add]

theorem covec_dot (h : GL (Fin n) 𝔸) (x y) : covec h x ⬝ᵥ h.1 *ᵥ adelicCoordinates n y = adelicLinearForm₂ n (x ⬝ᵥ y) := by
  rw [covec, AddMonoidHom.mk'_apply, dual_dot, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_rev, inv_mul_cancel_right, twist_inv, adelicLinearForm₂_dot]

theorem covec_eq {h : GL (Fin n) 𝔸} {x u} (e : ∀ y, adelicLinearForm₂ n (x ⬝ᵥ y) = u ⬝ᵥ h.1 *ᵥ adelicCoordinates n y) : covec h x = u := _root_.dotProduct_eq _ _ fun y => by
  simpa using (covec_dot h x _).trans (e ((adelicCoordinates n).symm (h⁻¹.1 *ᵥ y)))

def rowAt (k : ℕ) (Λ : Frame n j) (b : ℕ) : AdelicVector n := if h : b - k < j then Λ ⟨b - k, h⟩ else 0

theorem rowAt_eq (Λ : Frame n j) {b} {i : Fin j} (e : b = k + i) : rowAt k Λ b = Λ i := by simp [rowAt, e]

theorem exists_row (e : k + j = frank n) {i : Fin n} (le : k * fdeg n ≤ i) : ∃ b : Fin j, block i = k + b :=
  ⟨⟨block i - k, by have := le_block.2 le; omega⟩, (Nat.add_sub_cancel' (le_block.2 le)).symm⟩

namespace Split
variable {m : GL (Fin n) ℚ} (B : Split m) (h : GL (Fin n) 𝔸)

theorem pair {i i'} (e : block i' = block i) : adelicLinearForm₂ n (algebraMap (Fld n) _ (B.β i') * algebraMap (Fld n) _ (B.α i)) = if i' = i then 1 else 0 := by
  rw [← Pi.single_apply, ← B.col, B.row, e, Pi.single_eq_same]

theorem expand (b) (z : Adele (Fld n)) : z = ∑ i with block i = b, adeleInclusion n (adelicLinearForm₂ n (algebraMap (Fld n) _ (B.β i) * z)) * algebraMap (Fld n) _ (B.α i) := by
  have (y : AdelicVector n) : y = ∑ i, adeleInclusion n (((ratGL m).1 *ᵥ adelicCoordinates n y) i) • (Pi.single (block i) (algebraMap (Fld n) _ (B.α i)) : AdelicVector n) := by
    refine (adelicCoordinates n).injective (Matrix.mulVec_injective_of_isUnit (ratGL m).isUnit ?_)
    simp only [map_sum, Matrix.mulVec_sum, adelicCoordinates_smul, Matrix.mulVec_smul, B.col]
    exact pi_eq_sum_univ' _
  refine Eq.trans (by simp) ((congrFun (this (Pi.single b z)) b).trans ?_)
  rw [Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases e : block i = b <;> simp [B.row, e]

def vecs (i : Fin n) : GL (Fin n) 𝔸 := h * multGL n (B.α i)

def covectorFrame (i : Fin n) : GL (Fin n) 𝔸 := dualGL (h * twist n) * multGL n (B.β i)

def list (k : ℕ) (Λ : Frame n j) (i : Fin n) : Fin n → 𝔸 := (B.covectorFrame h i).1 *ᵥ adelicCoordinates n (rowAt k Λ (block i))

theorem list_eq (k) (Λ : Frame n j) (i) : B.list h k Λ i = covec h (algebraMap (Fld n) (Adele (Fld n)) (B.β i) • rowAt k Λ (block i)) := by
  rw [list, covectorFrame, Units.val_mul, ← Matrix.mulVec_mulVec, multGL_acoord]; rfl

theorem vecs_eq (i v) : (B.vecs h i).1 *ᵥ adelicCoordinates n v = h.1 *ᵥ adelicCoordinates n (algebraMap (Fld n) (Adele (Fld n)) (B.α i) • v) := by
  rw [vecs, Units.val_mul, ← Matrix.mulVec_mulVec, multGL_acoord]

theorem continuous_list (k) : Continuous (B.list h k (j := j)) := continuous_pi fun i =>
  (continuous_mulVec _).comp ((continuous_adelicCoordinates₃ n).comp (by unfold rowAt; split_ifs <;> fun_prop))

theorem list_tail (e : k + (j + 1) = frank n) (Λ : Frame n (j + 1)) {i : Fin n} (le : (k + 1) * fdeg n ≤ i) : B.list h k Λ i = B.list h (k + 1) (Fin.tail Λ) i := by
  obtain ⟨b, eq⟩ := exists_row (j := j) (by omega) le
  rw [list, list, rowAt_eq _ eq, rowAt_eq Λ (i := b.succ) (by simp; omega)]; rfl

theorem list_dot (e : k + (j + 1) = frank n) {Λ : Frame n (j + 1)} {v} (hv : (fun i => Λ i ⬝ᵥ v) = Pi.single 0 1) (i : Fin n) (le : k * fdeg n ≤ i)
    (lt : i < (k + 1) * fdeg n) (i') (ge : i' ≥ i) : B.list h k Λ i' ⬝ᵥ (B.vecs h i).1 *ᵥ adelicCoordinates n v = if i' = i then 1 else 0 := by
  obtain ⟨b, eq⟩ := exists_row e (le.trans ge)
  have := le_block.2 le
  have := block_lt.2 lt
  rw [list_eq, vecs_eq, covec_dot, rowAt_eq _ eq, smul_dotProduct, dotProduct_smul, congrFun hv b]
  obtain rfl | ne := eq_or_ne b 0
  · rw [Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, B.pair (by rw [Fin.val_zero] at eq; omega)]
  · simp [ne, show i' ≠ i by rintro rfl; exact ne (Fin.ext (by rw [Fin.val_zero]; omega))]

theorem rel (e : k + j = frank n) {Λ Λ' : Frame n j} (s : SameFlag Λ Λ') : Rel (k * fdeg n) (B.list h k Λ) (B.list h k Λ') := fun i le => by
  obtain ⟨b, eq⟩ := exists_row e le
  obtain ⟨x, z, s⟩ := s b
  rw [list_eq, list_eq, rowAt_eq _ eq, rowAt_eq _ eq, ← map_sub, ← smul_sub, s, add_sub_cancel_left, Finset.smul_sum, map_sum]
  refine sum_mem fun b' _ => (le_or_gt b' b).elim (by simp [z b' ·]) fun lt => ?_
  rw [smul_smul]
  generalize _ * x b' = a
  rw [covec_eq (u := ∑ i with block i = ⟨k + b', by omega⟩, adelicLinearForm₂ n (a * algebraMap (Fld n) _ (B.α i)) • B.list h k Λ i) fun y => ?_]
  · refine sum_mem fun i' m => Submodule.smul_mem _ _ (mem_tailSpan ((block_lt (k := k + b')).1 (by omega) |>.trans_le (le_block.1 ?_)))
    rw [(Finset.mem_filter.1 m).2]
  rw [smul_dotProduct, B.expand ⟨k + b', by omega⟩ (Λ b' ⬝ᵥ y), Finset.smul_sum, map_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i' m => ?_
  rw [smul_dotProduct, list_eq, covec_dot, rowAt_eq (i := b') _ (congrArg Fin.val (Finset.mem_filter.1 m).2), smul_dotProduct]
  simp only [smul_eq_mul]
  rw [mul_left_comm, adelicLinearForm₂_adeleInclusion_mul, mul_comm]

theorem move_eq (m : GL (Fin n) ℚ) (g : GA (frank n) (Fld n)) (y) : (ratGL m * resGL n g).1 *ᵥ adelicCoordinates n y = (ratGL m).1 *ᵥ adelicCoordinates n (g.1 *ᵥ y) := by
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, restrictScalarsGL_adelicCoordinates]

theorem list_rows {g : GA (frank n) (Fld n)} {Λ : Frame n j} {i : Fin n} (e : rowAt k Λ (block i) = g.1 (block i)) :
    B.list (ratGL m * resGL n g) k Λ i = Pi.single i 1 := by
  rw [list_eq, e]
  exact covec_eq fun y => by rw [single_one_dotProduct, move_eq, B.row, smul_dotProduct]; rfl

theorem vecs_first {g : GA (frank n) (Fld n)} {t} (e : g.1 *ᵥ t = fun i => if i.1 = 0 then 1 else 0) {i : Fin n} (lt : i < fdeg n) :
    (B.vecs (ratGL m * resGL n g) i).1 *ᵥ adelicCoordinates n t = Pi.single i 1 := by
  rw [vecs_eq, move_eq, Matrix.mulVec_smul, e, ← B.col]
  congr 2; ext1 b
  have : b = block i ↔ b.1 = 0 := by rw [Fin.ext_iff, block_eq, Nat.div_eq_of_lt lt]
  simp only [Pi.single_apply, this, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

end Split

theorem exists_psi_ne {z : Adele (Fld n)} (no : z ∉ range (algebraMap (Fld n) _)) : ∃ a : (Fld n)ˣ, psi (adelicLinearForm₂ n (algebraMap (Fld n) _ a * z)) ≠ 1 := by
  contrapose! no
  obtain ⟨B⟩ := nonempty_split (n := n) (m := 1) fun i j ne => by
    rw [Units.val_one, Matrix.one_apply_ne]; rintro rfl; exact ne rfl
  have ex (i) : ∃ q, algebraMap ℚ 𝔸 q = adelicLinearForm₂ n (algebraMap (Fld n) _ (B.β i) * z) := by
    refine exists_rat_of_psi fun q => ?_
    obtain rfl | ne := eq_or_ne q 0
    · simp
    rw [Algebra.smul_def, ← adelicLinearForm₂_adeleInclusion_mul, adeleInclusion_rat, ← mul_assoc, ← map_mul]
    simpa only [Units.val_mul, Units.val_mk0] using no (.mk0 (q : Fld n) (Rat.cast_ne_zero.2 ne) * B.β i)
  choose q e using ex
  rw [B.expand ⟨0, fieldRank_pos n⟩ z]
  simp only [← e, adeleInclusion_rat, ← map_mul, ← map_sum, mem_range_self]

end FormsAsCovers.Boundary.Bars
