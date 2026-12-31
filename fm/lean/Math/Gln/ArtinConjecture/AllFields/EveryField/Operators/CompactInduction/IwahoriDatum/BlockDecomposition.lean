import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.IwahoriDecomposition
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Th.BlockIwahoriDecomposition
open _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.EF.Sh.Par _root_.ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory Topology Filter
open ArtinSoluble.Z.K.Ad (val val_eq)
variable {p N M m : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {B : Blk N M K} {a c : GA K N} {v : Pl K} {i j : Fin N}

theorem conj_cong (ha : a ∈ cong 1 K N) (hc : c ∈ cong m K N) : a⁻¹ * c * a ∈ cong m K N := by
  obtain ⟨a, -, rfl⟩ := ha
  obtain ⟨c, h, rfl⟩ := hc
  exact ⟨a⁻¹ * c * a, (MonoidHom.normal_ker _).conj_mem' c h a, by simp only [map_mul, map_inv]⟩

theorem conj_on (h : part T c = c) (a : GA K N) : part T (a⁻¹ * c * a) = a⁻¹ * c * a := by
  rw [← h]; exact ga_ext fun v => by by_cases k : v ∈ T <;> simp [k]

variable (T) in
def IntOn (a : GA K N) : Prop := ∀ v ∈ T, ∀ i j, val v (a.val i j) ≤ 1

theorem intOn_of (h : part T a ∈ cong m K N) : IntOn T a := fun v k i j => by
  have : val v _ ≤ 1 := entry_mem_integers_of_mem_cong h i j v
  rwa [val_eq, ev_part_apply, if_pos k] at this

theorem mem_max : part T a ∈ cong 1 K N ↔ IntOn T a ∧ IntOn T a⁻¹ :=
  ⟨fun h => ⟨intOn_of h, intOn_of (m := 1) (by rw [map_inv]; exact inv_mem h)⟩,
    fun h => mem_cong_one.2 ⟨part_entry_mem_ints h.1, by rw [← map_inv]; exact part_entry_mem_ints h.2⟩⟩

theorem part_mem_parabolic_iff : part T a ∈ blockParabolicSubgroup₃ B ↔ ∀ v ∈ T, (evG v a).val.BlockTriangular (lab B v) :=
  forall_congr' fun v => by by_cases k : v ∈ T <;> simp [k, Matrix.blockTriangular_one]

theorem blockIndex_mono₄ (h : i ≤ j) : lab B v i ≤ lab B v j := not_lt.1 fun l => (lab_lt_lab_iff.1 l).1.not_ge h

variable (T B m) in
structure Opp (l : GA K N) : Prop where
  at_ : part T l = l
  mem : part T l ∈ cong m K N
  low : ∀ v ∈ T, ∀ i j, lab B v i ≤ lab B v j → val v ((l.val - 1) i j) = 0

theorem exists_opp (B : Blk N M K) (fin : T.Finite) (lt : ∀ v ∈ T, v.valuation K m < 1) (h : part T a ∈ cong m K N) :
    ∃ l, Opp m T B l ∧ part T (l * a) ∈ blockParabolicSubgroup₃ B := by
  obtain ⟨l, lo, ml, b⟩ := iwahori fin lt h
  have tri : l.val.BlockTriangular OrderDual.toDual := fun i j (c : i < j) => (lo i j c.le).trans (Matrix.one_apply_ne c.ne)
  have tri' : l⁻¹.val.BlockTriangular OrderDual.toDual := by
    have := l.invertible
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular tri
  obtain ⟨d, hd⟩ : ∃ d : GA K N, ∀ v i j, ev v (d.val i j) = if lab B v i = lab B v j then ev v (l.val i j) else 0 := by
    obtain ⟨d, e⟩ : IsUnit (Matrix.of fun i j => idem {v | lab B v i = lab B v j} * l.val i j) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_lowerTriangular]
      · simp [idem_univ, lo _ _ le_rfl]
      · exact fun i j c => mul_eq_zero_of_right _ (tri c)
    exact ⟨d, fun v i j => by simp [e, ArtinSoluble.Z.K.Ad.ev_idem]⟩
  refine ⟨part T (d * l⁻¹), ⟨part_idem, ?_, fun v k i j c => ?_⟩, ?_⟩
  · rw [part_idem, map_mul, map_inv]
    refine mul_mem ((part_mem lt).2 fun v k i j => ?_) (inv_mem ml)
    have := (part_mem lt).1 ml v k i j
    rw [val_eq, Matrix.sub_apply, map_sub] at this ⊢
    rw [hd]; split_ifs with e
    · exact this
    · rw [Matrix.one_apply_ne (ne_of_apply_ne _ e)]; simp
  · rw [val_eq, map_eq_zero, Matrix.sub_apply, map_sub, ev_part_apply, if_pos k, sub_eq_zero, ← l.mul_inv, Units.val_mul, Matrix.mul_apply,
      Matrix.mul_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_or_ge x j with u | u
    · rw [@tri' x j u, mul_zero, mul_zero]
    rw [map_mul, map_mul, hd]
    rcases lt_or_ge i x with w | w
    · rw [@tri i x w, map_zero, ite_self]
    · rw [if_pos ((c.trans (blockIndex_mono₄ u)).antisymm (blockIndex_mono₄ w))]
  · rw [map_mul, part_idem, ← map_mul, mul_assoc, map_mul]
    exact mul_mem (part_mem_parabolic_iff.2 fun v _ i j c => (hd v i j).trans (if_neg c.ne')) (borel_le_parabolic b)

variable (B v) in
def ex (i : Fin N) : ℤ := if v ∈ B.V then if i.1 < B.o v then (i.1 : ℤ) - B.o v else if i.1 < B.o v + M then 0 else (i.1 : ℤ) + 1 - B.o v - M else i.1 + 1

theorem ex_has (h : B.Has v i) : ex B v i = 0 := by rw [ex, if_pos h.1, if_neg h.2.1.not_gt, if_pos h.2.2]
theorem ex_lt (h : lab B v j < lab B v i) : ex B v j < ex B v i := by unfold lab Blk.Has at h; unfold ex; grind (splits := 30)
theorem ex_eq (h : lab B v j = lab B v i) : ex B v j = ex B v i := by
  rcases blockIndex_eq_iff.1 h with rfl | h
  exacts [rfl, (ex_has h.2).trans (ex_has h.1).symm]

theorem ex_unit (h : ¬ B.Has v i) : ∃ j, IsUnit (ex B v j) := by
  have := B.le v
  simp only [Int.isUnit_iff, ex]
  by_cases k : v ∈ B.V
  · simp only [Blk.Has, k, true_and, if_true] at h ⊢
    by_cases z : B.o v = 0
    · exact ⟨⟨M, by omega⟩, by simp [z]⟩
    · exact ⟨⟨B.o v - 1, by omega⟩, by dsimp only; omega⟩
  · exact ⟨⟨0, i.pos⟩, by simp [k]⟩

variable (T B) in
structure IsTau (t : Fin N → (Af K)ˣ) : Prop where
  size : ∀ v ∈ T, ∀ i, val v (t i).val = WithZero.exp (ex B v i)
  one : ∀ v ∈ T, ∀ i : Fin N, B.Has v i → ev v (t i).val = 1

theorem exists_tau (B : Blk N M K) (fin : T.Finite) : ∃ t, IsTau T B t := by
  obtain ⟨t, e⟩ : ∃ t : Fin N → (Af K)ˣ, ∀ v ∈ T, ∀ i, ev v (t i).val = ev v (unif v).val ^ (-ex B v i) :=
    ⟨fun i => ∏ v ∈ fin.toFinset, unif v ^ (-ex B v i), fun v k i => by
      rw [← val_evalUnits, map_prod, Finset.prod_eq_single v (fun w _ n => by rw [map_zpow, unif, evalUnits_part, if_neg (Set.notMem_singleton_iff.2 n.symm), one_zpow]) (by simp [k]), map_zpow,
        Units.val_zpow_eq_zpow_val, val_evalUnits]⟩
  refine ⟨t, fun v k i => ?_, fun v k i h => by rw [e v k, ex_has h, neg_zero, zpow_zero]⟩
  rw [val_eq, e v k, map_zpow₀, ← val_eq, valuation_unif, if_pos rfl, ← WithZero.exp_zsmul]; simp

theorem far (x : WithZero (Multiplicative ℤ)) {y} (z : y ≠ 0) : ∀ᶠ n : ℕ in atTop, WithZero.exp (-n : ℤ) * x ≤ y := by
  by_cases o : x = 0
  · simp [o]
  filter_upwards [eventually_ge_atTop (x.log - y.log).toNat] with n le
  rw [← WithZero.exp_log o, ← WithZero.exp_log z, ← WithZero.exp_add, WithZero.exp_le_exp]; omega

theorem shrink (n : ℕ) (x : WithZero (Multiplicative ℤ)) : WithZero.exp (-n : ℤ) * x ≤ x :=
  mul_le_of_le_one_left' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)

namespace IsTau
variable {t : Fin N → (Af K)ˣ} (h : IsTau T B t)
include h

theorem conj (k : v ∈ T) (r : ℤ) (x : Matrix (Fin N) (Fin N) (Af K)) (i j) :
    val v (((Cx.diag t ^ r).val * x * (Cx.diag t ^ r)⁻¹.val) i j) = WithZero.exp (r * (ex B v i - ex B v j)) * val v (x i j) := by
  have e (r : ℤ) (i) : val v ((t ^ r) i).val = WithZero.exp (r * ex B v i) :=
    (map_zpow ((val v).toMonoidHom.comp (Units.coeHom _)) (t i) r).trans ((congrArg (· ^ r) (h.size v k i)).trans (WithZero.exp_zsmul ..).symm)
  rw [← zpow_neg, ← map_zpow, ← map_zpow, val_diag, val_diag, Matrix.mul_diagonal, Matrix.diagonal_mul, map_mul, map_mul, e, e, mul_right_comm,
    ← WithZero.exp_add]
  congr 2; ring

theorem down (o : Opp m T B a) (k : v ∈ T) (n : ℕ) (i j) :
    val v ((((Cx.diag t ^ n)⁻¹ * a * Cx.diag t ^ n).val - 1) i j) ≤ WithZero.exp (-n : ℤ) * val v ((a.val - 1) i j) := by
  have := h.conj k (-n) (a.val - 1) i j
  rw [mul_sub, sub_mul, mul_one, Units.mul_inv, zpow_neg, inv_inv, zpow_natCast] at this
  rw [Units.val_mul, Units.val_mul, this]
  rcases le_or_gt (lab B v i) (lab B v j) with c | c
  · rw [o.low v k i j c, mul_zero, mul_zero]
  · have := ex_lt c
    exact mul_le_mul' (WithZero.exp_le_exp.2 (by nlinarith)) le_rfl

theorem up (b : part T a ∈ blockParabolicSubgroup₃ B) (n : ℕ) (d : ∀ v ∈ T, ∀ i j, lab B v i = lab B v j → val v (a.val i j) ≤ 1)
    (u : ∀ v ∈ T, ∀ i j, WithZero.exp (-n : ℤ) * val v (a.val i j) ≤ 1) : IntOn T (Cx.diag t ^ n * a * (Cx.diag t ^ n)⁻¹) := fun v k i j => by
  rw [← zpow_natCast, Units.val_mul, Units.val_mul, h.conj k]
  rcases lt_trichotomy (lab B v i) (lab B v j) with c | c | c
  · have := ex_lt c
    exact (mul_le_mul' (WithZero.exp_le_exp.2 (by nlinarith)) le_rfl).trans (u v k i j)
  · rw [ex_eq c, sub_self, mul_zero, WithZero.exp_zero, one_mul]; exact d v k i j c
  · rw [val_eq, show ev v (a.val i j) = 0 from part_mem_parabolic_iff.1 b v k c]; simp

theorem up_max (b : part T a ∈ blockParabolicSubgroup₃ B) (u : part T a ∈ cong 1 K N) : part T (Cx.diag t * a * (Cx.diag t)⁻¹) ∈ cong 1 K N := by
  have key {a} (b : part T a ∈ blockParabolicSubgroup₃ B) (u : IntOn T a) := h.up b 1 (fun v k i j _ => u v k i j) fun v k i j => (shrink ..).trans (u v k i j)
  rw [pow_one] at key
  rw [mem_max] at u ⊢
  rw [conj_inv]
  exact ⟨key b u.1, key (by rw [map_inv]; exact inv_mem b) u.2⟩

theorem down_opp (lt : ∀ v ∈ T, v.valuation K m < 1) (o : Opp m T B a) : Opp m T B ((Cx.diag t)⁻¹ * a * Cx.diag t) := by
  have key (v) (k : v ∈ T) (i j) := (h.down o k 1 i j).trans (shrink ..)
  rw [pow_one] at key
  exact ⟨conj_on o.at_ _, (part_mem lt).2 fun v k i j => (key v k i j).trans ((part_mem lt).1 o.mem v k i j),
    fun v k i j c => le_zero_iff.1 ((key v k i j).trans_eq (o.low v k i j c))⟩

theorem small (fin : T.Finite) (lt : ∀ v ∈ T, v.valuation K m < 1) {V} (hV : V ∈ 𝓝 (1 : GA K N)) :
    ∃ n : ℕ, ∀ l, Opp m T B l → ∀ u, part T u ∈ cong 1 K N → u⁻¹ * ((Cx.diag t ^ n)⁻¹ * l * Cx.diag t ^ n) * u ∈ V := by
  obtain ⟨q, z, lt', sub⟩ := exists_deep fin hV
  obtain ⟨n, le⟩ := (fin.eventually_all.2 fun v _ => far (v.valuation K m) (y := v.valuation K q) (by simpa)).exists
  refine ⟨n, fun l o u hu => sub _ ?_⟩
  rw [← conj_on (conj_on o.at_ _), map_mul, map_mul, map_inv]
  exact conj_cong hu ((part_mem lt').2 fun v k i j => (h.down o k n i j).trans ((mul_le_mul' le_rfl ((part_mem lt).1 o.mem v k i j)).trans (le v k)))

theorem tri (X : Side p K) (fin : T.Finite) (le : B.V ⊆ T) : ∃ s, B.IsTri X (part T (Cx.diag t)) 1 s := by
  obtain ⟨g, s, k⟩ := exists_tri X (fin.subset le) (borel_le_parabolic (B := B) (BorelIwasawa.part_mem_borel (diag_mem_bor t) T))
  suffices g = 1 from ⟨s, this ▸ k⟩
  refine ga_ext fun v => Units.ext ?_
  rw [(Par.isTri_iff.1 k v).2.1, map_one, Units.val_one, bl, ite_eq_right_iff]
  intro m
  rw [evalGL_part, if_pos (le m), val_evalGL, map_diag, Matrix.submatrix_diagonal _ _ (idx_mono B v).injective, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun i => h.one v (le m) _ (has_idx m i))

end IsTau
end ArtinAllFields.EF.Op.Th.BlockIwahoriDecomposition
