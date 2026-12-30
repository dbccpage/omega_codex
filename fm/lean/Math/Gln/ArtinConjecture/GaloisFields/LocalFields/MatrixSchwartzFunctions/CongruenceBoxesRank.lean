import Gln.ArtinConjecture.GaloisFields.Statements.MatrixSchwartzFunctions.EquivariantMap
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
set_option autoImplicit false
open Matrix WithZero IsDedekindDomain
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.CongruenceBoxRanks
variable {x : LocalCorrespondence.LF} {n : ℕ}

def ValuationLeExpNeg (k : ℕ) (a : x.K) : Prop := Valued.v a ≤ exp (-(k : ℤ))

theorem ValuationLeExpNeg.zero {k : ℕ} : ValuationLeExpNeg k (0 : x.K) := by simp [ValuationLeExpNeg]
theorem ValuationLeExpNeg.add {k : ℕ} {a b : x.K} (ha : ValuationLeExpNeg k a) (hb : ValuationLeExpNeg k b) : ValuationLeExpNeg k (a + b) := Valuation.map_add_le _ ha hb
theorem ValuationLeExpNeg.neg {k : ℕ} {a : x.K} (ha : ValuationLeExpNeg k a) : ValuationLeExpNeg k (-a) := by rwa [ValuationLeExpNeg, Valuation.map_neg]
theorem ValuationLeExpNeg.sub {k : ℕ} {a b : x.K} (ha : ValuationLeExpNeg k a) (hb : ValuationLeExpNeg k b) : ValuationLeExpNeg k (a - b) := Valuation.map_sub_le _ ha hb
theorem ValuationLeExpNeg.mono {k l : ℕ} (h : k ≤ l) {a : x.K} (ha : ValuationLeExpNeg l a) : ValuationLeExpNeg k a :=
  le_trans ha (exp_le_exp.2 (by omega))
theorem ValuationLeExpNeg.mul {k l : ℕ} {a b : x.K} (ha : ValuationLeExpNeg k a) (hb : ValuationLeExpNeg l b) : ValuationLeExpNeg (k + l) (a * b) := by
  rw [ValuationLeExpNeg, map_mul]
  exact (mul_le_mul' ha hb).trans (le_of_eq (by rw [← exp_add]; congr 1; omega))
theorem ValuationLeExpNeg.sum {k : ℕ} {ι : Type} (s : Finset ι) (f : ι → x.K) (h : ∀ i ∈ s, ValuationLeExpNeg k (f i)) : ValuationLeExpNeg k (∑ i ∈ s, f i) :=
  Valuation.map_sum_le _ h
theorem congruent_inv_uniformizer_mul_iff {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (k : ℕ) (a : x.K) :
    ValuationLeExpNeg k ((ϖ : x.K)⁻¹ * a) ↔ ValuationLeExpNeg (k + 1) a := by
  have hv : Valued.v (ϖ : x.K) = exp (-1 : ℤ) := h
  rw [ValuationLeExpNeg, ValuationLeExpNeg, map_mul, map_inv₀, hv, inv_mul_le_iff₀ (zero_lt_iff.2 exp_ne_zero), ← exp_add]
  congr! 2
  omega
theorem exists_unif (x : LocalCorrespondence.LF) : ∃ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ := by
  obtain ⟨a, ha⟩ := x.v.valuedAdicCompletion_surjective x.F (exp (-1 : ℤ))
  have h0 : a ≠ 0 := by
    intro h; rw [h, map_zero] at ha; exact exp_ne_zero ha.symm
  exact ⟨Units.mk0 a h0, ha⟩
theorem isOpen_congruenceClass (k : ℕ) (b : x.K) : IsOpen {a : x.K | ValuationLeExpNeg k (a - b)} :=
  (WeilDeligneTheory.F.open_le x.v _).preimage (continuous_id.sub continuous_const)
theorem isClosed_congruenceClass (k : ℕ) (b : x.K) : IsClosed {a : x.K | ValuationLeExpNeg k (a - b)} :=
  (WeilDeligneTheory.F.closed_le x.v _).preimage (continuous_id.sub continuous_const)

theorem exists_reps (x : LocalCorrespondence.LF) : ∃ R0 : Finset x.K, (∀ c ∈ R0, ValuationLeExpNeg 0 c) ∧
    ∀ a : x.K, ValuationLeExpNeg 0 a → ∃! c, c ∈ R0 ∧ ValuationLeExpNeg 1 (a - c) := by
  have hc : IsCompact {a : x.K | ValuationLeExpNeg 0 a} := by
    have := WeilDeligneTheory.F.compact_O x.v
    simpa [ValuationLeExpNeg] using this
  obtain ⟨t, ht, hcov⟩ := hc.elim_nhds_subcover (fun b => {a : x.K | ValuationLeExpNeg 1 (a - b)})
    (fun b _ => (isOpen_congruenceClass 1 b).mem_nhds (by simp [ValuationLeExpNeg.zero]))
  let p : x.K → x.K := fun a => Classical.epsilon fun c => c ∈ t ∧ ValuationLeExpNeg 1 (a - c)
  have hp : ∀ a, ValuationLeExpNeg 0 a → p a ∈ t ∧ ValuationLeExpNeg 1 (a - p a) := by
    intro a ha
    obtain ⟨c, hct, hac⟩ := Set.mem_iUnion₂.1 (hcov ha)
    exact Classical.epsilon_spec (p := fun c => c ∈ t ∧ ValuationLeExpNeg 1 (a - c)) ⟨c, hct, hac⟩
  have heq : ∀ a b, ValuationLeExpNeg 1 (a - b) → p a = p b := by
    intro a b h
    have : (fun c => c ∈ t ∧ ValuationLeExpNeg 1 (a - c)) = fun c => c ∈ t ∧ ValuationLeExpNeg 1 (b - c) := by
      funext c
      refine propext (and_congr_right fun _ => ⟨fun h' => ?_, fun h' => ?_⟩)
      · simpa using h'.sub h
      · simpa using h'.add h
    simp only [p, this]
  refine ⟨t.filter (fun c => p c = c), fun c hc => ht c (Finset.mem_filter.1 hc).1, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := hp a ha
  refine ⟨p a, ⟨Finset.mem_filter.2 ⟨h1, (heq _ _ h2).symm⟩, h2⟩, ?_⟩
  rintro c ⟨hc, hac⟩
  rw [heq a c hac, (Finset.mem_filter.1 hc).2]

def E (x : LocalCorrespondence.LF) (n r : ℕ) : Matrix (Fin n) (Fin n) x.K := diagonal fun i => if i.val < r then 1 else 0

theorem E_bot {r : ℕ} {i : Fin n} (hi : r ≤ i.val) (j : Fin n) : E x n r i j = 0 := by
  rw [E, diagonal_apply]; split_ifs <;> first | omega | rfl

def V (r k : ℕ) (l : Matrix (Fin n) (Fin n) x.K) : Prop :=
  ∀ i j, ValuationLeExpNeg (if i.val < r then 1 else k) (l i j - E x n r i j)

theorem V.top {r k : ℕ} {l : Matrix (Fin n) (Fin n) x.K} (h : V r k l) {i : Fin n} (hi : i.val < r) (j) :
    ValuationLeExpNeg 1 (l i j - E x n r i j) := by simpa [hi] using h i j
theorem V.bot {r k : ℕ} {l : Matrix (Fin n) (Fin n) x.K} (h : V r k l) {i : Fin n} (hi : r ≤ i.val) (j) :
    ValuationLeExpNeg k (l i j) := by simpa [not_lt.2 hi, E_bot hi] using h i j
theorem V.mono {r k k' : ℕ} (hk : k ≤ k') {l : Matrix (Fin n) (Fin n) x.K} (h : V r k' l) : V r k l := by
  intro i j
  have := h i j
  split_ifs at this ⊢ with hi
  · exact this
  · exact this.mono hk

def Per (m : ℕ) (f : Matrix (Fin n) (Fin n) x.K → ℂ) : Prop :=
  ∀ l h, (∀ i j, ValuationLeExpNeg m (h i j)) → f (l + h) = f l
theorem Per.mono {m m' : ℕ} (hm : m ≤ m') {f : Matrix (Fin n) (Fin n) x.K → ℂ} (h : Per m f) : Per m' f :=
  fun l a ha => h l a fun i j => (ha i j).mono hm

theorem V.add {r k m : ℕ} (hk : k ≤ m) (h1 : 1 ≤ m) {l a : Matrix (Fin n) (Fin n) x.K}
    (ha : ∀ i j, ValuationLeExpNeg m (a i j)) : V r k (l + a) ↔ V r k l := by
  constructor <;> intro h i j
  · have := (h i j).sub ((ha i j).mono (show (if i.val < r then 1 else k) ≤ m by split_ifs <;> omega))
    convert this using 1
    simp; abel
  · have := (h i j).add ((ha i j).mono (show (if i.val < r then 1 else k) ≤ m by split_ifs <;> omega))
    convert this using 1
    simp; abel

theorem box_open (k : ℕ) (b : Matrix (Fin n) (Fin n) x.K) : IsOpen {l : Matrix (Fin n) (Fin n) x.K | ∀ i j, ValuationLeExpNeg k (l i j - b i j)} := by
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_congruenceClass k (b i j)).preimage (f := fun l : Matrix (Fin n) (Fin n) x.K => l i j) (continuous_id.matrix_elem i j)
theorem box_compact : IsCompact {l : Matrix (Fin n) (Fin n) x.K | ∀ i j, ValuationLeExpNeg 0 (l i j)} := by
  have hc : IsCompact {a : x.K | ValuationLeExpNeg 0 a} := by simpa [ValuationLeExpNeg] using WeilDeligneTheory.F.compact_O x.v
  have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => hc
  have e : {l : Matrix (Fin n) (Fin n) x.K | ∀ i j, ValuationLeExpNeg 0 (l i j)} =
      Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => {a : x.K | ValuationLeExpNeg 0 a} := by
    apply Set.ext; intro l; exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
  rw [e]; exact h
theorem V.box {r k : ℕ} {l : Matrix (Fin n) (Fin n) x.K} (h : V r k l) (i j) : ValuationLeExpNeg 0 (l i j) := by
  have he : ValuationLeExpNeg 0 (E x n r i j) := by
    rw [E, diagonal_apply]; split_ifs <;> simp [ValuationLeExpNeg]
  simpa using ((h i j).mono (Nat.zero_le _)).add he

theorem mem_schwartz_of_periodic {r k m : ℕ} {f : Matrix (Fin n) (Fin n) x.K → ℂ} (hp : Per m f)
    (hs : ∀ l, f l ≠ 0 → V r k l) : f ∈ ArtinGalois.SchwartzMatrixEquivariantMap.MatrixSchwartzSpace x n := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun l => ?_, ?_⟩
  · filter_upwards [(box_open m l).mem_nhds (fun i j => by simp [ValuationLeExpNeg.zero])] with l' hl'
    have := hp l (l' - l) hl'
    rwa [add_sub_cancel] at this
  · exact HasCompactSupport.intro box_compact fun l hl => by_contra fun h => hl (hs l h).box

theorem det_ne {q : ℕ} (M : Matrix (Fin q) (Fin q) x.K) (h0 : ∀ a, M a a ≠ 0)
    (hlo : ∀ a b, b < a → Valued.v (M a b) ≤ Valued.v (M a a))
    (hup : ∀ a b, a < b → Valued.v (M a b) < Valued.v (M a a)) : M.det ≠ 0 := by
  intro hd
  obtain ⟨w, hw, hMw⟩ := exists_mulVec_eq_zero_iff.2 hd
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hw
  obtain ⟨a0, -, ha0⟩ := Finset.exists_max_image Finset.univ (fun a => Valued.v (w a)) ⟨b, Finset.mem_univ _⟩
  let S := Finset.univ.filter fun a => Valued.v (w a) = Valued.v (w a0)
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image id ⟨a0, by simp [S]⟩
  have hva : Valued.v (w a) = Valued.v (w a0) := (Finset.mem_filter.1 ha).2
  have hwa : Valued.v (w a) ≠ 0 := by
    intro h
    have := ha0 b (Finset.mem_univ _)
    rw [← hva, h, le_zero_iff, Valuation.zero_iff] at this
    exact hb this
  have hg : Valued.v (M a a * w a) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero ((Valuation.ne_zero_iff _).2 (h0 a)) hwa
  have hlt : ∀ c ∈ Finset.univ.erase a, Valued.v (M a c * w c) < Valued.v (M a a * w a) := by
    intro c hc
    rw [map_mul, map_mul]
    have hle : Valued.v (w c) ≤ Valued.v (w a) := hva ▸ ha0 c (Finset.mem_univ _)
    have hMa : 0 < Valued.v (M a a) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h0 a))
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with h | h
    · have hlt' : Valued.v (w c) < Valued.v (w a) := lt_of_le_of_ne hle fun e =>
        (not_le.2 h) (hmin c (by simp [S, e, hva]))
      exact (mul_le_mul' (hlo a c h) le_rfl).trans_lt (mul_lt_mul_of_pos_left hlt' hMa)
    · exact (mul_le_mul' le_rfl hle).trans_lt (mul_lt_mul_of_pos_right (hup a c h) (zero_lt_iff.2 hwa))
  have hs := Valuation.map_sum_lt Valued.v hg hlt
  have he : ∑ c ∈ Finset.univ.erase a, M a c * w c = -(M a a * w a) := by
    have := congrFun hMw a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at this
    linear_combination this
  rw [he, Valuation.map_neg] at hs
  exact lt_irrefl _ hs

theorem le_rank_of_det {q : ℕ} (l : Matrix (Fin n) (Fin n) x.K) (f g : Fin q → Fin n)
    (h : (l.submatrix f g).det ≠ 0) : q ≤ l.rank := by
  have h1 := Matrix.rank_of_isUnit (l.submatrix f g) ((isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ h))
  have h2 := Matrix.rank_submatrix_le l f g
  rw [h1, Fintype.card_fin] at h2
  exact h2

theorem diag_v {r : ℕ} {i : Fin n} (hi : i.val < r) {k : ℕ} {l : Matrix (Fin n) (Fin n) x.K} (h : V r k l) :
    Valued.v (l i i) = 1 := by
  have h1 : Valued.v (l i i - 1) < 1 := by
    have := h.top hi i
    rw [E, diagonal_apply_eq, if_pos hi] at this
    refine this.trans_lt ?_
    rw [← exp_zero, exp_lt_exp]; norm_num
  simpa using Valuation.map_one_add_of_lt _ h1

theorem off_v {r : ℕ} {i j : Fin n} (hi : i.val < r) (hij : i ≠ j) {k : ℕ} {l : Matrix (Fin n) (Fin n) x.K}
    (h : V r k l) : Valued.v (l i j) < 1 := by
  have := h.top hi j
  rw [E, diagonal_apply_ne _ hij, sub_zero] at this
  refine this.trans_lt ?_
  rw [← exp_zero, exp_lt_exp]; norm_num

theorem V.rank_ge {r k : ℕ} (hr : r ≤ n) {l : Matrix (Fin n) (Fin n) x.K} (h : V r k l) : r ≤ l.rank := by
  refine le_rank_of_det l (Fin.castLE hr) (Fin.castLE hr) (det_ne _ (fun a e => ?_) (fun a b hab => ?_)
    (fun a b hab => ?_))
  · have := diag_v (i := Fin.castLE hr a) a.isLt h
    simp only [submatrix_apply] at e
    rw [e, map_zero] at this
    exact zero_ne_one this
  all_goals
    simp only [submatrix_apply]
    rw [diag_v (i := Fin.castLE hr a) a.isLt h]
  · exact (off_v (i := Fin.castLE hr a) (j := Fin.castLE hr b) a.isLt (fun e => hab.ne' (Fin.castLE_injective hr e)) h).le
  · exact off_v (i := Fin.castLE hr a) (j := Fin.castLE hr b) a.isLt (fun e => hab.ne (Fin.castLE_injective hr e)) h

def LowerRightBlockDivisible (r k : ℕ) (l : Matrix (Fin n) (Fin n) x.K) : Prop :=
  ∀ i j : Fin n, r ≤ i.val → r ≤ j.val → ValuationLeExpNeg (k + 1) (l i j)

theorem V.rank_succ {r k : ℕ} {l : Matrix (Fin n) (Fin n) x.K} (h : V r k l) (hc : ¬ LowerRightBlockDivisible r k l) :
    r + 1 ≤ l.rank := by
  simp only [LowerRightBlockDivisible, not_forall] at hc
  obtain ⟨i, j, hi, hj, hij⟩ := hc
  have hr : r ≤ n := hi.trans i.isLt.le
  have norms_le_uniformBound : exp (-(k : ℤ)) ≤ Valued.v (l i j) := by
    have hne : Valued.v (l i j) ≠ 0 := fun e => hij (by simp [ValuationLeExpNeg, e])
    rw [← exp_log hne, exp_le_exp]
    by_contra hlt
    exact hij (by rw [ValuationLeExpNeg, ← exp_log hne, exp_le_exp]; omega)
  let f : Fin (r + 1) → Fin n := Fin.lastCases i (Fin.castLE hr)
  let g : Fin (r + 1) → Fin n := Fin.lastCases j (Fin.castLE hr)
  refine le_rank_of_det l f g (det_ne _ (fun a => ?_) (fun a b hab => ?_) (fun a b hab => ?_))
  · induction a using Fin.lastCases with
    | last => intro e; simp [f, g] at e; exact hij (by rw [e]; exact ValuationLeExpNeg.zero)
    | cast a =>
      intro e; simp [f, g] at e
      have := diag_v (i := Fin.castLE hr a) a.isLt h
      rw [e, map_zero] at this
      exact zero_ne_one this
  · induction a using Fin.lastCases with
    | last =>
      simp only [submatrix_apply, f, g, Fin.lastCases_last]
      exact (h.bot hi _).trans norms_le_uniformBound
    | cast a =>
      induction b using Fin.lastCases with
      | last => exact absurd hab (not_lt.2 (Fin.le_last _))
      | cast b =>
        simp only [submatrix_apply, f, g, Fin.lastCases_castSucc]
        rw [diag_v (i := Fin.castLE hr a) a.isLt h]
        exact (off_v (i := Fin.castLE hr a) (j := Fin.castLE hr b) a.isLt
          (fun e => (Fin.castSucc_lt_castSucc_iff.1 hab).ne' (Fin.castLE_injective hr e)) h).le
  · induction a using Fin.lastCases with
    | last => exact absurd hab (not_lt.2 (Fin.le_last _))
    | cast a =>
      simp only [submatrix_apply, f, g, Fin.lastCases_castSucc]
      rw [diag_v (i := Fin.castLE hr a) a.isLt h]
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        refine off_v (i := Fin.castLE hr a) (j := j) a.isLt (fun e => ?_) h
        have := congrArg Fin.val e; simp at this; omega
      | cast b =>
        simp only [Fin.lastCases_castSucc]
        exact off_v (i := Fin.castLE hr a) (j := Fin.castLE hr b) a.isLt
          (fun e => (Fin.castSucc_lt_castSucc_iff.1 hab).ne (Fin.castLE_injective hr e)) h

end ArtinGaloisProofs.CongruenceBoxRanks
