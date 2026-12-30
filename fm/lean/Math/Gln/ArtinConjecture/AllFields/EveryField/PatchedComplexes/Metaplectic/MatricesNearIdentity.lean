import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.DiagonalMatrices
noncomputable section
namespace ArtinAllFields.EF.Sh.Meta.MetaplecticWeights
open Filter Topology Function Matrix IsUltrametricDist
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] {q n N : ℕ}

theorem sq_le : ‖(q : F)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_natCast_le_one F q)

section
variable {R : Type} [NormedRing R] [IsUltrametricDist R] {r : ℝ} {x y : R}

theorem add_le (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (norm_add_le_max _ _).trans (max_le a b)
theorem add_lt (a : ‖x‖ < r) (b : ‖y‖ < r) : ‖x + y‖ < r := (norm_add_le_max _ _).trans_lt (max_lt a b)

variable (R) in
def cg (r : ℝ) (pos : 0 < r) (le : r ≤ 1) : Subgroup Rˣ where
  carrier := {g | ‖g.val - 1‖ < r}
  one_mem' := by simpa
  mul_mem' {g h} a b := by
    rw [Set.mem_setOf, Units.val_mul, show g.val * h.val - 1 = (g.val - 1) + (h.val - 1) + (g.val - 1) * (h.val - 1) by noncomm_ring]
    exact add_lt (add_lt a b) ((norm_mul_le_of_le le_rfl (le_trans (le_of_lt b) le)).trans_lt (by rwa [mul_one]))
  inv_mem' {g} (a : _ < r) := by
    have := norm_add_le_max (g.val - 1) ((g⁻¹.val - 1) * (g.val - 1))
    rw [show g.val - 1 + (g⁻¹.val - 1) * (g.val - 1) = g⁻¹.val * g.val - g⁻¹.val by noncomm_ring, g.inv_mul, norm_sub_rev] at this
    rcases le_max_iff.1 this with h | h
    · exact h.trans_lt a
    · exact not_le.1 fun k : r ≤ ‖g⁻¹.val - 1‖ => (h.trans (norm_mul_le _ _)).not_gt (mul_lt_of_lt_one_right (pos.trans_le k) (a.trans_le le))

theorem isOpen_cg {pos le} : IsOpen (cg R r pos le : Set Rˣ) := isOpen_lt (f := fun g : Rˣ => ‖g.val - 1‖) (by fun_prop) continuous_const

theorem exists_root [NormedAlgebra F R] [CompleteSpace R] {u t : Rˣ} (h : ‖u.val - 1‖ < ‖(q : F)‖ ^ 2) (c : Commute t u) : ∃ y, y ^ q = u ∧ Commute t y := by
  have q0 : (q : F) ≠ 0 := fun e => (norm_nonneg (u.val - 1)).not_gt (by simpa [e] using h)
  have pos := norm_pos_iff.2 q0
  obtain ⟨r, r0, lt, er⟩ : ∃ r, 0 ≤ r ∧ r < ‖(q : F)‖ ∧ ‖u.val - 1‖ = ‖(q : F)‖ * r :=
    ⟨‖u.val - 1‖ / ‖(q : F)‖, by positivity, by rwa [div_lt_iff₀ pos, ← sq], by field_simp⟩
  have r1 := lt.le.trans (norm_natCast_le_one F q)
  let P (k : ℕ) (y : R) := (1 + y) ^ k - 1 - k • y
  have P0 (k) : P k 0 = 0 := by simp [P]
  have lip (k) : ∀ x y : R, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖P k x - P k y‖ ≤ r * ‖x - y‖ := by
    induction k with intro x y a b
    | zero => simp [P]; positivity
    | succ k ih =>
      have b' : ‖P k y‖ ≤ r := le_trans (by simpa [P0] using ih y 0 b (by simpa)) (mul_le_of_le_one_right r0 (b.trans r1))
      rw [show P (k + 1) x - P (k + 1) y = (P k x - P k y) + (P k x - P k y) * x + P k y * (x - y) + k • (x * (x - y) + (x - y) * y) by
        simp only [P, pow_succ, nsmul_eq_mul, Nat.cast_succ]; generalize (1 + x) ^ k = a, (1 + y) ^ k = b, (k : R) = k; noncomm_ring]
      exact add_le (add_le (add_le (ih x y a b) ((norm_mul_le_of_le (ih x y a b) (a.trans r1)).trans (mul_one _).le)) (norm_mul_le_of_le b' le_rfl))
        ((IsUltrametricDist.norm_nsmul_le _ _).trans (add_le (norm_mul_le_of_le a le_rfl) ((norm_mul_le_of_le le_rfl b).trans (mul_comm _ _).le)))
  let s : Set R := {y | ‖y‖ ≤ r ∧ Commute t.val y}
  have cl : IsClosed s := (isClosed_le continuous_norm continuous_const).inter (isClosed_eq (continuous_const_mul _) (continuous_mul_const _))
  have mp : s.MapsTo (fun y => (q : F)⁻¹ • (u.val - 1 - P q y)) s := fun y ⟨a, b⟩ => by
    have o := Commute.one_right t.val
    refine ⟨?_, ((c.units_val.sub_right o).sub_right ((((o.add_right b).pow_right q).sub_right o).sub_right (b.smul_right q))).smul_right _⟩
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ pos, sub_eq_add_neg]
    exact add_le er.le (le_trans (by simpa [P0] using lip q y 0 a (by simpa)) (mul_le_mul lt.le a (norm_nonneg _) pos.le))
  obtain ⟨y, m, e, -⟩ := ContractingWith.exists_fixedPoint' (K := ⟨‖(q : F)‖⁻¹ * r, by positivity⟩) cl.isComplete mp
    ⟨(inv_mul_lt_one₀ pos).2 lt, .of_dist_le_mul fun x y => by
      change dist ((q : F)⁻¹ • (u.val - 1 - P q x)) ((q : F)⁻¹ • (u.val - 1 - P q y)) ≤ ‖(q : F)‖⁻¹ * r * dist x.1 y.1
      rw [dist_smul₀, dist_sub_left, norm_inv, mul_assoc, dist_eq_norm, dist_eq_norm]
      gcongr; exact lip q _ _ x.2.1 y.2.1⟩ (x := 0) ⟨by simpa, .zero_right _⟩ (edist_ne_top _ _)
  have : (1 + y) ^ q = u := by
    have := (inv_smul_eq_iff₀ q0).1 e.eq
    simp only [Nat.cast_smul_eq_nsmul, P] at this
    linear_combination (norm := abel) -this
  obtain ⟨w, hw⟩ := (isUnit_pow_iff (a := 1 + y) (n := q) (by rintro rfl; simp at q0)).1 ⟨u, this.symm⟩
  exact ⟨w, Units.ext (by simpa [hw]), .units_of_val (hw ▸ (Commute.one_right _).add_right m.2)⟩
end

theorem dense_units {ι B : Type} [Finite ι] [Ring B] {R : ι → Type} [∀ v, NormedRing (R v)] [∀ v, CompleteSpace (R v)] (f : ∀ v, B →+* R v)
    (d : DenseRange fun x v => f v x) (h : ∀ x, (∀ v, IsUnit (f v x)) → IsUnit x) : DenseRange fun (x : Bˣ) v => Units.map (f v).toMonoidHom x := by
  refine (Dense.preimage d (IsOpenEmbedding.piMap fun v => Units.isOpenEmbedding_val (R := R v)).isOpenMap).mono ?_
  exact fun u ⟨x, e⟩ => ⟨(h x fun v => ⟨u v, (congrFun e v).symm⟩).unit, funext fun v => Units.ext (congrFun e v)⟩

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
scoped instance instNormedRingMatrixFin : NormedRing (Matrix (Fin N) (Fin N) F) where
  __ := (inferInstance : Ring (Matrix (Fin N) (Fin N) F))
  __ := (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix (Fin N) (Fin N) F))
  norm_mul_le a b := (Matrix.norm_le_iff (by positivity)).2 fun i j => norm_sum_le_of_forall_le_of_nonneg (s := .univ) (f := fun k => a i k * b k j) (by positivity) fun _ _ =>
    norm_mul_le_of_le (norm_entry_le_entrywise_sup_norm a) (norm_entry_le_entrywise_sup_norm b)

scoped instance instNormedAlgebraMatrixFin : NormedAlgebra F (Matrix (Fin N) (Fin N) F) := { norm_smul_le := fun a b => norm_smul_le (β := Fin N → Fin N → F) a b }
scoped instance instIsUltrametricDistMatrixFin : IsUltrametricDist (Matrix (Fin N) (Fin N) F) := inferInstanceAs (IsUltrametricDist (Fin N → Fin N → F))
scoped instance instCompleteSpaceMatrixFin_artinConjecture [CompleteSpace F] : @CompleteSpace (Matrix (Fin N) (Fin N) F) PseudoMetricSpace.toUniformSpace := (inferInstance : CompleteSpace (Fin N → Fin N → F))

theorem mat_lt {r : ℝ} (pos : 0 < r) {a : Matrix (Fin N) (Fin N) F} : ‖a‖ < r ↔ ∀ i j, ‖a i j‖ < r := Matrix.norm_lt_iff pos
end

omit [IsUltrametricDist F] in
theorem conj_diagonalGL_pow_apply (z : Fin N → Fˣ) (k : ℕ) (x : GL (Fin N) F) (i j) : (MulAut.conj (dg z ^ k) x).val i j = ((z i).val / z j) ^ k * x.val i j := by
  simp only [MulAut.conj_apply, ← dg.map_pow, ← dg.map_inv, Units.val_mul, val_diagonalGL, diagonal_mul, mul_diagonal]
  simp; ring

theorem conj_lt {z : Fin N → Fˣ} {x l : GL (Fin N) F} (t : Tendsto (fun k : ℕ => MulAut.conj (dg z ^ k) x) atTop (𝓝 l)) {r} (h : ‖x.val - 1‖ < r) (k : ℕ) :
    ‖(MulAut.conj (dg z ^ k) x).val - 1‖ < r := by
  have pos := (norm_nonneg _).trans_lt h
  refine (mat_lt pos).2 fun i j => lt_of_le_of_lt ?_ ((mat_lt pos).1 h i j)
  have := (((Units.continuous_val.matrix_elem i j).tendsto l).comp t).norm
  simp only [Function.comp_apply, Matrix.sub_apply, conj_diagonalGL_pow_apply] at this ⊢
  by_cases e : i = j; · simp [e]
  by_cases x0 : x.val i j = 0; · simp [x0]
  simp only [one_apply_ne e, sub_zero, norm_mul, norm_pow] at this ⊢
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (not_lt.1 fun lt =>
    not_tendsto_atTop_of_tendsto_nhds this ((tendsto_pow_atTop_atTop_of_one_lt lt).atTop_mul_const (norm_pos_iff.2 x0))))

structure InJ (q : ℕ) (w : Fin (n + 1) → ℤ) (t : Fin (n + 1) → Fˣ) (y : Matrix (Fin (n + 1)) (Fin (n + 1)) F) : Prop where
  const : ∀ i j, w i = w j → t i = t j
  pow : ∀ i : Fin n, ∃ s, s ^ q = t i.castSucc
  tri : ∀ i j, w j < w i → y i j = 0
  near : ∀ i j, w i = w j → ‖y i j / t i - if i = j then 1 else 0‖ < ‖(q : F)‖ ^ 2

variable {w : Fin (n + 1) → ℤ} {t : Fin (n + 1) → Fˣ}

omit [IsUltrametricDist F] in
theorem InJ.transpose {y} (h : InJ q w t y) : InJ q (-w) t yᵀ :=
  ⟨fun i j e => h.const i j (neg_injective e), h.pow, fun i j l => h.tri j i (by simpa using l), fun i j e => by
    simpa only [h.const i j (neg_injective e), eq_comm (a := i), transpose_apply] using h.near j i (neg_injective e.symm)⟩

theorem emb_gl [CompleteSpace F] : IsOpenEmbedding (Units.val : GL (Fin N) F → _) := Units.isOpenEmbedding_val (R := Matrix (Fin N) (Fin N) F)

theorem tendsto_gl [CompleteSpace F] {f : ℕ → GL (Fin N) F} {l : GL (Fin N) F} (h : ∀ i j, Tendsto (fun k => (f k).val i j) atTop (𝓝 (l.val i j))) :
    Tendsto f atTop (𝓝 l) := emb_gl.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (h i))

theorem InJ.tendsto [CompleteSpace F] {y : GL (Fin (n + 1)) F} (h : InJ q w t y.val) {ρ : Fˣ} (big : 1 < ‖ρ.val‖) : ∃ u : GL (Fin (n + 1)) F,
    ‖u.val - 1‖ < ‖(q : F)‖ ^ 2 ∧ (∀ s, (∀ i j, w i = w j → s i = s j) → Commute (dg s) u) ∧
      Tendsto (fun k : ℕ => MulAut.conj (dg (ρ ^ w ·) ^ k) y) atTop (𝓝 (dg t * u)) := by
  have pos := (norm_nonneg _).trans_lt (h.near 0 0 rfl)
  have lt : ‖(of fun i j => if w i = w j then y.val i j / t i else 0) - 1‖ < ‖(q : F)‖ ^ 2 := (mat_lt pos).2 fun i j => by
    by_cases e : w i = w j
    · simpa [e, one_apply] using h.near i j e
    · simpa [e, ne_of_apply_ne w e] using pos
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (((norm_sub_rev _ _).trans_lt lt).trans_le sq_le)
  rw [sub_sub_cancel] at hu
  refine ⟨u, by rwa [hu], fun s c => Units.ext (Matrix.ext fun i j => ?_),
    tendsto_gl fun i j => ?_⟩ <;>
    simp only [Function.comp_apply, conj_diagonalGL_pow_apply, Units.val_mul, val_diagonalGL, diagonal_mul, mul_diagonal, hu, of_apply] <;> split_ifs with e
  · rw [c i j e, mul_comm]
  · simp
  · simp [e, mul_div_cancel₀, zpow_ne_zero]
  · rcases lt_or_gt_of_ne e with l | l
    · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ρ.val ^ w i / ρ.val ^ w j) (by
        rw [← zpow_sub₀ ρ.ne_zero, norm_zpow]; exact zpow_lt_one_of_neg₀ big (by omega))).mul_const (y.val i j)
    · simp [h.tri i j l]

end ArtinAllFields.EF.Sh.Meta.MetaplecticWeights
