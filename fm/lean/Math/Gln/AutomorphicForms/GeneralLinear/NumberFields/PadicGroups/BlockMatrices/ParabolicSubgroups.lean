import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties transposeInverse₃ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n k : ℕ} {g g' u y : GLv v n} {t : kv v}

theorem uni_apply (z : Blk n k → kv v) (a b : Fin n) : (uni z : GLv v n).val a b = if h : a.val < k ∧ k ≤ b.val then z ⟨(a, b), h⟩ else if a = b then 1 else 0 := by
  simp only [uni, Matrix.add_apply, blk, of_apply, one_apply]
  split_ifs with h h'
  · subst h; omega
  all_goals simp
theorem uni_add (z z' : Blk n k → kv v) : (uni (z + z') : GLv v n) = uni z * uni z' := Units.ext (by
  have : blk (z + z') = blk z + blk z' := Matrix.ext fun a b => by simp only [blk, Matrix.add_apply, of_apply]; split_ifs <;> simp
  simp [uni, this, add_mul, mul_add, blk_mul, add_assoc])
theorem uni_zero : (uni (0 : Blk n k → kv v) : GLv v n) = 1 := by simpa using uni_add (0 : Blk n k → kv v) 0
theorem uni_neg (z : Blk n k → kv v) : (uni (-z) : GLv v n) = (uni z)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← uni_add, neg_add_cancel, uni_zero])
theorem uni_injective : Function.Injective (uni : (Blk n k → kv v) → GLv v n) := fun z z' h => funext fun p => by
  simpa [uni_apply, p.2] using congrArg (fun g : GLv v n => g.val p.1.1 p.1.2) h
theorem continuous_uni : Continuous (uni : (Blk n k → kv v) → GLv v n) := by
  have c : Continuous fun z : Blk n k → kv v => (uni z : GLv v n).val := continuous_matrix fun a b => by
    simp only [uni_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨c, by simp only [← uni_neg]; exact c.comp continuous_neg⟩
theorem card_Blk (h : k ≤ n) : Fintype.card (Blk n k) = k * (n - k) := by
  rw [← Fintype.card_fin (k * (n - k)), ← Fintype.card_congr finProdFinEquiv]
  refine Fintype.card_congr ⟨fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2 - k, by have := p.1.2.2; have := p.2.2; omega⟩),
    fun x => ⟨(⟨x.1, by omega⟩, ⟨k + x.2, by omega⟩), x.1.2, Nat.le_add_right _ _⟩, fun p => ?_, fun x => by simp⟩
  have := p.2.2
  ext <;> simp [this]
theorem continuous_transposeInv : Continuous (transposeInverse₃ : GLv v n → GLv v n) := Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
theorem continuous_entry (a b : Fin n) : Continuous fun g : GLv v n => g.val a b := Units.continuous_val.matrix_elem a b

theorem mem_upper : u ∈ upper k ↔ ∀ a b : Fin n, ¬ (a.val < k ∧ k ≤ b.val) → u.val a b = if a = b then 1 else 0 := ⟨by rintro ⟨z, rfl⟩ a b h; rw [uni_apply, dite_eq_right h],
  fun h => ⟨fun p => u.val p.1.1 p.1.2, Units.ext (Matrix.ext fun a b => by rw [uni_apply]; split <;> [rfl; exact (h a b ‹_›).symm])⟩⟩
theorem mem_lower : u ∈ lower k ↔ ∀ a b : Fin n, ¬ (b.val < k ∧ k ≤ a.val) → u.val a b = if a = b then 1 else 0 := by
  have (g : GLv v n) : g ∈ upper k → g⁻¹ ∈ upper k := by rintro ⟨z, rfl⟩; exact ⟨-z, uni_neg z⟩
  refine ⟨?_, fun h => ⟨transposeInverse₃ u, this (transposeInverse₃ u)⁻¹ (mem_upper.2 fun a b c => (h b a c).trans (by simp only [eq_comm])), rfl⟩⟩
  rintro ⟨g, hg, rfl⟩ a b c
  exact (mem_upper.1 (this g hg) b a c).trans (by simp only [eq_comm])
theorem transposeInv_mem_lower_iff : transposeInverse₃ u ∈ lower k ↔ u ∈ upper k := ⟨fun ⟨g, hg, h⟩ => (show g = u from congrArg transposeInverse₃ h) ▸ hg, fun h => ⟨u, h, rfl⟩⟩
theorem transposeInv_mem_upper_iff : transposeInverse₃ u ∈ upper k ↔ u ∈ lower k := transposeInv_mem_lower_iff.symm
def triangular (f : Fin n → ℤ) : Subgroup (GLv v n) where
  carrier := {g | g.val.BlockTriangular f}
  mul_mem' := BlockTriangular.mul
  one_mem' := blockTriangular_one
  inv_mem' {g} h := by
    have := g.invertible
    simpa using blockTriangular_inv_of_blockTriangular h
def parab (k : ℕ) : Subgroup (GLv v n) := triangular fun a => if a.val < k then 0 else 1
def parabBar (k : ℕ) : Subgroup (GLv v n) := triangular fun a => if a.val < k then 1 else 0
def upperTri : Subgroup (GLv v n) := triangular fun a => a.val
def lowerTri : Subgroup (GLv v n) := triangular fun a => -a.val
theorem mem_parab : g ∈ parab k ↔ ∀ a b : Fin n, b.val < k → k ≤ a.val → g.val a b = 0 := ⟨fun h a b c d => h (by simp [c, d.not_gt]), fun h a b c => h a b (by beta_reduce at c; split_ifs at c <;> omega) (by beta_reduce at c; split_ifs at c <;> omega)⟩
theorem mem_parabBar : g ∈ parabBar k ↔ ∀ a b : Fin n, a.val < k → k ≤ b.val → g.val a b = 0 := ⟨fun h a b c d => h (by simp [c, d.not_gt]), fun h a b c => h a b (by beta_reduce at c; split_ifs at c <;> omega) (by beta_reduce at c; split_ifs at c <;> omega)⟩
theorem mem_upperTri : g ∈ upperTri ↔ ∀ a b : Fin n, b < a → g.val a b = 0 := ⟨fun h a b c => h (by simpa using c), fun h a b c => h a b (by simpa using c)⟩
theorem mem_lowerTri : g ∈ lowerTri ↔ ∀ a b : Fin n, a < b → g.val a b = 0 := ⟨fun h a b c => h (by simpa using c), fun h a b c => h a b (by simpa using c)⟩
theorem mem_diagBlocks : y ∈ diagBlocks k ↔ y ∈ parab k ∧ y ∈ parabBar k := ⟨fun h => ⟨mem_parab.2 fun a b c d => (h b a c d).2, mem_parabBar.2 fun a b c d => (h a b c d).1⟩,
  fun h a b c d => ⟨mem_parabBar.1 h.2 a b c d, mem_parab.1 h.1 b a c d⟩⟩
theorem transposeInv_mem_parabBar_iff : transposeInverse₃ g ∈ parabBar k ↔ g ∈ parab k := by rw [← inv_mem_iff, mem_parabBar, mem_parab]; exact forall_comm
theorem transposeInv_mem_parab_iff : transposeInverse₃ g ∈ parab k ↔ g ∈ parabBar k := transposeInv_mem_parabBar_iff.symm
theorem transposeInv_mem_diagBlocks_iff : transposeInverse₃ g ∈ diagBlocks k ↔ g ∈ diagBlocks k := by simp only [mem_diagBlocks, transposeInv_mem_parab_iff, transposeInv_mem_parabBar_iff, and_comm]
def upperGrp (k : ℕ) : Subgroup (GLv v n) where
  carrier := upper k
  mul_mem' := by rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩; exact ⟨z + z', uni_add z z'⟩
  one_mem' := ⟨0, uni_zero⟩
  inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨-z, uni_neg z⟩
def lowerGrp (k : ℕ) : Subgroup (GLv v n) where
  carrier := lower k
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, (upperGrp k).mul_mem ha hb, transposeInv_mul a b⟩
  one_mem' := ⟨1, (upperGrp k).one_mem, transposeInv_one⟩
  inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, (upperGrp k).inv_mem ha, rfl⟩
def leviGrp (k : ℕ) : Subgroup (GLv v n) where
  carrier := diagBlocks k
  mul_mem' a b := mem_diagBlocks.2 ((parab k ⊓ parabBar k).mul_mem (mem_diagBlocks.1 a) (mem_diagBlocks.1 b))
  one_mem' := mem_diagBlocks.2 (parab k ⊓ parabBar k).one_mem
  inv_mem' a := mem_diagBlocks.2 ((parab k ⊓ parabBar k).inv_mem (mem_diagBlocks.1 a))
def uniGrp : Subgroup (GLv v n) where
  carrier := {u | Uni u}
  mul_mem' := uni_mul
  one_mem' := uni_one
  inv_mem' := uni_inv
theorem mem_upperGrp : u ∈ upperGrp k ↔ u ∈ upper k := Iff.rfl
theorem mem_lowerGrp : u ∈ lowerGrp k ↔ u ∈ lower k := Iff.rfl
theorem mem_leviGrp : y ∈ leviGrp k ↔ y ∈ diagBlocks k := Iff.rfl
theorem mem_uniGrp : u ∈ uniGrp ↔ Uni u := Iff.rfl
theorem uni_mem_upper (z : Blk n k → kv v) : (uni z : GLv v n) ∈ upper k := ⟨z, rfl⟩
theorem uni_of_upper (h : u ∈ upper k) : Uni u := fun a b c => mem_upper.1 h a b (by omega)
theorem upperTri_of_uni (h : Uni u) : u ∈ upperTri := mem_upperTri.2 fun a b c => (h a b c.le).trans (ite_eq_right c.ne')
theorem parab_of_upperTri (k : ℕ) (h : g ∈ upperTri) : g ∈ parab k := mem_parab.2 fun a b c d => mem_upperTri.1 h a b (by omega)
theorem parabBar_of_lowerTri (k : ℕ) (h : g ∈ lowerTri) : g ∈ parabBar k := mem_parabBar.2 fun a b c d => mem_lowerTri.1 h a b (by omega)
theorem parab_of_upper (k' : ℕ) (h : u ∈ upper k) : u ∈ parab k' := parab_of_upperTri k' (upperTri_of_uni (uni_of_upper h))
theorem lowerTri_of_lower (h : u ∈ lower k) : u ∈ lowerTri := mem_lowerTri.2 fun a b c => (mem_lower.1 h a b (by omega)).trans (ite_eq_right c.ne)
theorem parabBar_of_lower (k' : ℕ) (h : u ∈ lower k) : u ∈ parabBar k' := parabBar_of_lowerTri k' (lowerTri_of_lower h)
theorem eq_one_of_upper (h : u ∈ upper k) (h' : u ∈ parabBar k) : u = 1 := Units.ext (Matrix.ext fun a b => by
  by_cases c : a.val < k ∧ k ≤ b.val
  · rw [mem_parabBar.1 h' a b c.1 c.2, Units.val_one, one_apply_ne (by omega)]
  · exact mem_upper.1 h a b c)
theorem upper_trivial (h : k = 0 ∨ n ≤ k) : (upper k : Set (GLv v n)) = {1} := Set.eq_singleton_iff_unique_mem.2 ⟨(upperGrp k).one_mem, fun u c => eq_one_of_upper c (mem_parabBar.2 fun a b _ _ => by omega)⟩
theorem lower_trivial (h : k = 0 ∨ n ≤ k) : (lower k : Set (GLv v n)) = {1} := by rw [lower, upper_trivial h, Set.image_singleton, transposeInv_one]
theorem diagBlocks_trivial (h : k = 0 ∨ n ≤ k) : (diagBlocks k : Set (GLv v n)) = Set.univ := Set.eq_univ_of_forall fun g a b _ _ => by omega
theorem upper_comm {u' : GLv v n} (h : u ∈ upper k) (h' : u' ∈ upper k) : u * u' = u' * u := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  simp only [← uni_add, add_comm]
theorem upper_conj (hg : g ∈ parab k) (h : u ∈ upper k) : g * u * g⁻¹ ∈ upper k := mem_upper.2 fun a b c => by
  rw [← one_apply, ← sub_eq_zero, ← Matrix.sub_apply, conj_sub, mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases d : i.val < k ∧ k ≤ j.val
  · by_cases e : a.val < k
    · rw [mem_parab.1 (inv_mem hg) j b (by omega) d.2, mul_zero]
    · rw [mem_parab.1 hg a i d.1 (by omega), zero_mul, zero_mul]
  · rw [Matrix.sub_apply, mem_upper.1 h i j d, one_apply, sub_self, mul_zero, zero_mul]
theorem lower_conj (hg : g ∈ parabBar k) (h : u ∈ lower k) : g * u * g⁻¹ ∈ lower k := transposeInv_mem_upper_iff.1 (by rw [transposeInv_mul, transposeInv_mul]; exact upper_conj (transposeInv_mem_parab_iff.2 hg) (transposeInv_mem_upper_iff.2 h))
theorem isClosed_entries (P : Fin n → Fin n → Prop) (c : Fin n → Fin n → kv v) : IsClosed {g : GLv v n | ∀ a b, P a b → g.val a b = c a b} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq (continuous_entry a b) continuous_const
theorem isClosed_upper : IsClosed (upper k : Set (GLv v n)) := by
  simpa only [← mem_upper, Set.ofPred_mem_eq] using isClosed_entries (fun a b : Fin n => ¬ (a.val < k ∧ k ≤ b.val)) fun a b => if a = b then (1 : kv v) else 0
theorem isClosed_lower : IsClosed (lower k : Set (GLv v n)) := by
  simpa only [← mem_lower, Set.ofPred_mem_eq] using isClosed_entries (fun a b : Fin n => ¬ (b.val < k ∧ k ≤ a.val)) fun a b => if a = b then (1 : kv v) else 0
theorem isClosed_triangular (f : Fin n → ℤ) : IsClosed ((triangular f : Subgroup (GLv v n)) : Set (GLv v n)) := isClosed_entries (fun a b => f b < f a) fun _ _ => 0
theorem isClosed_diagBlocks : IsClosed (diagBlocks k : Set (GLv v n)) := by
  convert (isClosed_triangular _ : IsClosed ((parab k : Subgroup (GLv v n)) : Set (GLv v n))).inter (isClosed_triangular _ : IsClosed ((parabBar k : Subgroup (GLv v n)) : Set (GLv v n))) using 1
  exact Set.ext fun _ => mem_diagBlocks
theorem isClosed_uni : IsClosed {u : GLv v n | Uni u} := isClosed_entries (fun a b => b ≤ a) fun a b => if a = b then 1 else 0

def Level.sub (e : Level v) (n : ℕ) : Subgroup (GLv v n) := congr v n e.1
def Level.opn (e : Level v) (n : ℕ) : OpenSubgroup (GLv v n) := ⟨e.sub n, isOpen_Kl e.2.1⟩
section
variable {e e' : Level v}
theorem Level.coe_sub : (e.sub n : Set (GLv v n)) = e.grp n := rfl
theorem Level.coe_opn_eq_grp : (e.opn n : Set (GLv v n)) = e.grp n := rfl
theorem Level.mem_grp : g ∈ e.grp n ↔ ∀ a b, ‖(g.val - 1) a b‖ ≤ ‖e.1‖ := mem_Kl e.2.2
theorem Level.one_mem : (1 : GLv v n) ∈ e.grp n := (e.sub n).one_mem
theorem Level.mul_mem (h : g ∈ e.grp n) (h' : g' ∈ e.grp n) : g * g' ∈ e.grp n := (e.sub n).mul_mem h h'
theorem Level.inv_mem (h : g ∈ e.grp n) : g⁻¹ ∈ e.grp n := (e.sub n).inv_mem h
theorem Level.mem_maximalCompact₃ (h : g ∈ e.grp n) : g ∈ KO v n := h.1
theorem Level.isOpen (e : Level v) (n : ℕ) : IsOpen (e.grp n) := isOpen_Kl e.2.1
theorem Level.isCompact (e : Level v) (n : ℕ) : IsCompact (e.grp n) := isCompact_integralGL₇.of_isClosed_subset (e.opn n).isClosed fun _ h => h.1
theorem Level.mono (h : ‖e.1‖ ≤ ‖e'.1‖) : e.grp n ⊆ e'.grp n := Kl_mono h
theorem Level.exists_lt {ε : ℝ} (h : 0 < ε) : ∃ e : Level v, ‖e.1‖ < ε := by
  obtain ⟨s, a, b⟩ := Pairs.exists_lt (v := v) (lt_min h one_pos)
  exact ⟨⟨s, a, (lt_min_iff.1 b).2⟩, (lt_min_iff.1 b).1⟩
theorem Level.exists_le (e e' : Level v) : ∃ e'' : Level v, ‖e''.1‖ ≤ ‖e.1‖ ∧ ‖e''.1‖ ≤ ‖e'.1‖ := (le_total ‖e.1‖ ‖e'.1‖).elim (fun h => ⟨e, le_rfl, h⟩) fun h => ⟨e', h, le_rfl⟩
theorem Level.exists_subset {U : Set (GLv v n)} (h : U ∈ nhds (1 : GLv v n)) : ∃ ε > (0 : ℝ), ∀ e : Level v, ‖e.1‖ < ε → e.grp n ⊆ U := by
  have : Nonempty (Level v) := (Level.exists_lt one_pos).nonempty
  obtain ⟨e, he⟩ := exists_subset_nhds_of_isCompact' (V := fun e : Level v => e.grp n) (fun a b => (a.exists_le b).imp fun c h => ⟨Level.mono h.1, Level.mono h.2⟩)
    (fun e => e.isCompact n) (fun e => (e.opn n).isClosed) (U := U) <| mem_nhdsSet_iff_forall.2 fun g hg => by
      have : g = 1 := Units.ext (sub_eq_zero.1 (Matrix.ext fun a b => norm_le_zero_iff.1 (le_of_forall_gt fun ε hε => by
        obtain ⟨e, he⟩ := Level.exists_lt (v := v) hε
        exact ((Set.mem_iInter.1 hg e).2 a b).trans_lt he)))
      exact this ▸ h
  exact ⟨_, norm_pos_iff.2 e.2.1, fun e' h' => (Level.mono h'.le).trans he⟩
theorem Level.cover (e : Level v) {Ω : Set (GLv v n)} (h : IsCompact Ω) : ∃ S : Finset (GLv v n), ↑S ⊆ Ω ∧ ∀ g ∈ Ω, ∃ s ∈ S, s⁻¹ * g ∈ e.grp n ∧ g * s⁻¹ ∈ e.grp n := by
  obtain ⟨S, a, b⟩ := h.elim_nhds_subcover (fun s => {g | s⁻¹ * g ∈ e.grp n} ∩ {g | g * s⁻¹ ∈ e.grp n}) fun s _ =>
    (((e.isOpen n).preimage (by fun_prop)).inter ((e.isOpen n).preimage (by fun_prop))).mem_nhds (by simp [Level.one_mem])
  exact ⟨S, a, fun g hg => by simpa [and_left_comm] using b hg⟩
theorem blk_le {z : Blk n k → kv v} {r : ℝ} (hr : 0 ≤ r) : (∀ a b, ‖blk z a b‖ ≤ r) ↔ ‖z‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  refine ⟨fun h p => by simpa [blk, p.2] using h p.1.1 p.1.2, fun h a b => ?_⟩
  rw [blk, of_apply]; split_ifs
  exacts [h _, by simpa using hr]
theorem uni_mem_grp {z : Blk n k → kv v} : (uni z : GLv v n) ∈ e.grp n ↔ ‖z‖ ≤ ‖e.1‖ := Level.mem_grp.trans (by simpa [uni] using blk_le (z := z) (norm_nonneg e.1))
theorem unipotentBlock_mem_maximalCompact_iff {z : Blk n k → kv v} : (uni z : GLv v n) ∈ KO v n ↔ ‖z‖ ≤ 1 := by
  rw [mem_integralGL_iff_norm_det_eq_one, uni_det (uni_of_upper (uni_mem_upper z)), norm_one, and_iff_left rfl, ← blk_le zero_le_one]
  refine forall₂_congr fun a b => ?_
  simp only [uni_apply, blk, of_apply]
  split_ifs <;> simp
theorem transposeInv_mem_grp_iff : transposeInverse₃ g ∈ e.grp n ↔ g ∈ e.grp n := ⟨transposeInv_mem_congruenceSubgroup, transposeInv_mem_congruenceSubgroup⟩
end

end GeneralLinearForms.LocalBijection
