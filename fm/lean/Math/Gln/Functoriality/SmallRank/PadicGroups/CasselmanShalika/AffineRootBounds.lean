import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.AffineRootMatrices
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.Rb
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n}
theorem mul_single_apply_ite (A : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) (i j : OddUnitaryIndex n) (c : Fv F v) (r s : OddUnitaryIndex n) :
    (A * single i j c) r s = if j = s then A r i * c else 0 := by
  rw [mul_apply, Finset.sum_eq_single i]
  · by_cases e : j = s <;> simp [single_apply, e]
  · intro d _ h; simp [single_apply, Ne.symm h]
  · simp
theorem col_a (g : OddUnitaryAtPlace n v) (x b : Fv F v) (h) (i : OddUnitaryIndex n) : mat (g * rankOneRootElement a x b h) i (l a) = mat g i (l a) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne3 a
  rw [mat_mul, mat_rankOneUnipotent, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, mul_single_apply_ite, mul_single_apply_ite, mul_single_apply_ite, Matrix.mul_one]
  simp [n2, n4]
theorem col_o (g : OddUnitaryAtPlace n v) (x b : Fv F v) (h) (i : OddUnitaryIndex n) :
    mat (g * rankOneRootElement a x b h) i o = mat g i o - mat g i (l a) * star x := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne3 a
  rw [mat_mul, mat_rankOneUnipotent, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, mul_single_apply_ite, mul_single_apply_ite, mul_single_apply_ite, Matrix.mul_one]
  simp [n5]; ring
theorem col_s (g : OddUnitaryAtPlace n v) (x b : Fv F v) (h) (i : OddUnitaryIndex n) :
    mat (g * rankOneRootElement a x b h) i (l a.swap) = mat g i (l a.swap) + mat g i (l a) * b + mat g i o * x := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne3 a
  rw [mat_mul, mat_rankOneUnipotent, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, mul_single_apply_ite, mul_single_apply_ite, mul_single_apply_ite, Matrix.mul_one]
  simp [n6]
theorem skew (h2 : ‖(2 : Fv F v)‖ = 1) {A B : Fv F v} (hA : ‖A‖ = 1) :
    ∃ t, star t = -t ∧ ‖t‖ ≤ ‖B‖ ∧ ‖B + A * t‖ = ‖A * star B + B * star A‖ := by
  have A0 : A ≠ 0 := fun z => by simp [z] at hA
  have A1 : star A ≠ 0 := by simpa using A0
  have t0 : (2 : Fv F v) ≠ 0 := two_ne_zero
  refine ⟨-(B / A - star B / star A) / 2, ?_, ?_, ?_⟩
  · simp only [star_div₀, star_neg, star_sub, star_star, star_ofNat]; ring
  · rw [norm_div, h2, div_one, norm_neg]
    exact completion_norm_sub_le₂ (by rw [norm_div, hA, div_one]) (by rw [norm_div, norm_star, norm_star, hA, div_one])
  · rw [show B + A * (-(B / A - star B / star A) / 2) = (A * star B + B * star A) / (2 * star A) by
      field_simp; ring, norm_div, norm_mul, h2, norm_star, hA]; simp
theorem conj_mem_unitaryIwahori_of_entries_le_inv (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1) {k : OddUnitaryAtPlace n v} (hk : k ∈ UnitaryIwahori n v)
    (e1 : ‖mat k (l a) o‖ ≤ (qv v)⁻¹) (e2 : ‖mat k (l a) (l a.swap)‖ ≤ (qv v)⁻¹)
    (e3 : ‖mat k o (l a.swap)‖ ≤ (qv v)⁻¹) : mA a u hu * k * (mA a u hu)⁻¹ ∈ UnitaryIwahori n v := by
  have r : IsSimpleAffineRoot₂ a a.swap 0 := .inr (.inl ⟨rfl, rfl, hw⟩)
  have M := monomial_monomialElement a (u := star u) (by simpa using hu) (k := 0) (by simp [u1])
  obtain ⟨p0, p1, p2⟩ := positions_of_weight_eq_one hw
  have hK : wtB n a - wtB n a.swap + (2 * n + 1) * 0 = 2 := by rw [borelWeight_swap_eq_neg, hw]; ring
  have hn := borelWeight_bounds a
  have B : Bd (Pg (τG r.ne) (fun i => (0 : ℤ) * εG a a.swap i)) k := by
    rw [r.reflection_action_point, hK]
    refine bd_root r hk (fun i j hl hx => ?_) (fun i j hl hx => ?_) |> fun z => by rwa [hK] at z
    all_goals
      rw [hK] at hx
      have f1 := εG_eq r.ne i; have f2 := εG_eq r.ne j; have := neg_le_position_and_le i; have := neg_le_position_and_le j
      rw [borelWeight_swap_eq_neg, hw] at f1 f2
    · have c : (pp i = 1 ∧ pp j = 0) ∨ (pp i = 1 ∧ pp j = -1) ∨ (pp i = 0 ∧ pp j = -1) := by
        split_ifs at f1 f2 <;> omega
      rcases c with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
      · obtain rfl : i = l a := eq_iff_position_eq.2 (x.trans p0.symm)
        obtain rfl : j = o := eq_iff_position_eq.2 (y.trans p1.symm)
        exact e1
      · obtain rfl : i = l a := eq_iff_position_eq.2 (x.trans p0.symm)
        obtain rfl : j = l a.swap := eq_iff_position_eq.2 (y.trans p2.symm)
        exact e2
      · obtain rfl : i = o := eq_iff_position_eq.2 (x.trans p1.symm)
        obtain rfl : j = l a.swap := eq_iff_position_eq.2 (y.trans p2.symm)
        exact e3
    · exfalso; split_ifs at f1 f2 <;> omega
  have := M.bd B
  rwa [← monomialElement_inv a hu, inv_inv] at this
theorem conj_mem_unitaryIwahori_of_entry_le_inv_sq (hw : wtB n a = -n) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = (qv v)⁻¹) {k : OddUnitaryAtPlace n v} (hk : k ∈ UnitaryIwahori n v)
    (e : ‖mat k (l a) (l a.swap)‖ ≤ (qv v)⁻¹ ^ 2) : mA a u hu * k * (mA a u hu)⁻¹ ∈ UnitaryIwahori n v := by
  have r : IsSimpleAffineRoot₂ a a.swap 1 := .inr (.inr ⟨rfl, rfl, hw⟩)
  have M := monomial_monomialElement a (u := star u) (by simpa using hu) (k := 1) (by simp [u1])
  obtain ⟨p0, p1, p2, p3⟩ := pos1 hw
  have hK : wtB n a - wtB n a.swap + (2 * n + 1) * 1 = 1 := by rw [borelWeight_swap_eq_neg, hw]; ring
  have B : Bd (Pg (τG r.ne) (fun i => (1 : ℤ) * εG a a.swap i)) k := by
    rw [r.reflection_action_point, hK]
    refine bd_root r hk (fun i j hl hx => ?_) (fun i j hl hx => ?_) |> fun z => by rwa [hK] at z
    all_goals
      rw [hK] at hx
      have f1 := εG_eq r.ne i; have f2 := εG_eq r.ne j; have := neg_le_position_and_le i; have := neg_le_position_and_le j
      rw [borelWeight_swap_eq_neg, hw] at f1 f2
    · exfalso; split_ifs at f1 f2 <;> omega
    · have c : pp i = -n ∧ pp j = n := by split_ifs at f1 f2 <;> omega
      obtain rfl : i = l a := eq_iff_position_eq.2 (c.1.trans p0.symm)
      obtain rfl : j = l a.swap := eq_iff_position_eq.2 (c.2.trans p2.symm)
      exact e
  have := M.bd B
  rwa [← monomialElement_inv a hu, inv_inv] at this
end UnitaryLift.UnitaryCasselmanShalika₂.Rb
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.Rb
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n}
def bb (x d : Fv F v) : Fv F v := -(x * star x) / 2 + d
theorem hbb (x : Fv F v) {d : Fv F v} (hd : star d = -d) : bb x d + star (bb x d) + star x * x = 0 := by
  have t0 : (2 : Fv F v) ≠ 0 := two_ne_zero
  simp only [bb, star_add, star_div₀, star_neg, star_mul', star_star, star_ofNat, hd]
  field_simp; ring
theorem hz {t : Fv F v} (ht : star t = -t) : t + star t + star (0 : Fv F v) * 0 = 0 := by simp [ht]
theorem exists_skew_conj_mul_mem_unitaryIwahori (h2 : ‖(2 : Fv F v)‖ = 1) (hw : wtB n a = -n) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = (qv v)⁻¹)
    {j : OddUnitaryAtPlace n v} (hj : j ∈ UnitaryIwahori n v) : ∃ (t : Fv F v) (ht : star t = -t), ‖t‖ ≤ (qv v)⁻¹ ∧
      mA a u hu * (j * rankOneRootElement a 0 t (hz ht)) * (mA a u hu)⁻¹ ∈ UnitaryIwahori n v := by
  obtain ⟨p0, p1, p2, p3⟩ := pos1 hw
  have I2 := (mem_I.1 hj).2
  obtain ⟨t, ts, tn, te⟩ := skew h2 (B := mat j (l a) (l a.swap)) (I_diag hj (l a))
  have hi : ‖mat j (l a) (l a) * star (mat j (l a) (l a.swap)) + mat j (l a) (l a.swap) * star (mat j (l a) (l a))‖ ≤
      (qv v)⁻¹ ^ 2 := iso j (l a) (ne3 a).2.2.1 (sq_nonneg _) fun c c1 c2 => by
    have x1 : pp c ≠ -n := fun e => c1 (eq_iff_position_eq.2 (e.trans p0.symm))
    have x2 : pp c ≠ n := fun e => c2 (eq_iff_position_eq.2 (e.trans p2.symm))
    have := neg_le_position_and_le c; have := pp_sw c
    rw [sq]; exact mul_le_mul (I2 _ _ (by omega)) (I2 _ _ (by omega)) (norm_nonneg _) q0
  have tq := tn.trans (I2 (l a) (l a.swap) (by omega))
  refine ⟨t, ts, tq, conj_mem_unitaryIwahori_of_entry_le_inv_sq hw hu u1 (mul_mem hj (xB_mem_iwahori_of_weight_neg hw _ (by simp [(residueCard_pos₃ v).le]) tq)) ?_⟩
  rw [col_s, mul_zero, add_zero, te]; exact hi
theorem exists_integral_conj_mul_mem_unitaryIwahori (h2 : ‖(2 : Fv F v)‖ = 1) (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1)
    {j : OddUnitaryAtPlace n v} (hj : j ∈ UnitaryIwahori n v) : ∃ (x b : Fv F v) (h : b + star b + star x * x = 0), ‖x‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧
      mA a u hu * (j * rankOneRootElement a x b h) * (mA a u hu)⁻¹ ∈ UnitaryIwahori n v := by
  obtain ⟨p0, p1, p2⟩ := positions_of_weight_eq_one hw
  have hA := I_diag hj (l a)
  have A0 : mat j (l a) (l a) ≠ 0 := fun z => by simp [z] at hA
  obtain ⟨x, hx⟩ : ∃ x, x = star (mat j (l a) o / mat j (l a) (l a)) := ⟨_, rfl⟩
  have x1 : ‖x‖ ≤ 1 := by rw [hx, norm_star, norm_div, hA, div_one]; exact (mem_I.1 hj).1 _ _
  have b1 : ‖bb x 0‖ ≤ 1 := by
    simp only [bb, add_zero, norm_div, norm_neg, norm_mul, norm_star, h2, div_one]
    exact mul_le_one₀ x1 (norm_nonneg _) x1
  have y0 := xB_mem_iwahori_of_weight_one hw (hbb x (d := 0) (by simp)) x1 b1
  obtain ⟨k, hk⟩ : ∃ k, k = j * rankOneRootElement a x (bb x 0) (hbb x (by simp)) := ⟨_, rfl⟩
  have kI : k ∈ UnitaryIwahori n v := hk ▸ mul_mem hj y0
  have ko : mat k (l a) o = 0 := by
    rw [hk, col_o, hx, star_star]; field_simp; ring
  have I1 := (mem_I.1 kI).1; have I2 := (mem_I.1 kI).2
  obtain ⟨t, ts, tn, te⟩ := skew h2 (B := mat k (l a) (l a.swap)) (I_diag kI (l a))
  have hi : ‖mat k (l a) (l a) * star (mat k (l a) (l a.swap)) + mat k (l a) (l a.swap) * star (mat k (l a) (l a))‖ ≤
      (qv v)⁻¹ := iso k (l a) (ne3 a).2.2.1 q0 fun c c1 c2 => by
    have x1 : pp c ≠ 1 := fun e => c1 (eq_iff_position_eq.2 (e.trans p0.symm))
    have x2 : pp c ≠ -1 := fun e => c2 (eq_iff_position_eq.2 (e.trans p2.symm))
    have := pp_sw c
    by_cases c0 : c = o
    · subst c0; rw [show sw (o : OddUnitaryIndex n) = o from rfl, ko]; simp [(residueCard_pos₃ v).le]
    have x3 : pp c ≠ 0 := fun e => c0 (eq_iff_position_eq.2 (e.trans p1.symm))
    by_cases g : 1 < pp c
    · exact ml1 (I2 _ _ (by omega)) (I1 _ _) (norm_nonneg _)
    · rw [mul_comm]; exact ml1 (I2 _ _ (by omega)) (I1 _ _) (norm_nonneg _)
  have t1 := tn.trans (I1 _ _)
  have y1 := xB_mem_iwahori_of_weight_one hw (hz ts) (by simp) t1
  obtain ⟨k', hk'⟩ : ∃ k', k' = k * rankOneRootElement a 0 t (hz ts) := ⟨_, rfl⟩
  have k'I : k' ∈ UnitaryIwahori n v := hk' ▸ mul_mem kI y1
  have e1 : mat k' (l a) o = 0 := by rw [hk', col_o, ko]; simp
  have e2 : ‖mat k' (l a) (l a.swap)‖ ≤ (qv v)⁻¹ := by
    rw [hk', col_s, mul_zero, add_zero, te]; exact hi
  have e3 : ‖mat k' o (l a.swap)‖ ≤ (qv v)⁻¹ := twin k'I (i := l a) (j := o) (by omega) (by simp [e1, (residueCard_pos₃ v).le])
  have R := conj_mem_unitaryIwahori_of_entries_le_inv hw hu u1 k'I (by simp [e1, (residueCard_pos₃ v).le]) e2 e3
  rw [hk', hk, mul_assoc j, heisenbergElement_mul] at R
  refine ⟨_, _, _, ?_, ?_, R⟩
  · simpa using x1
  · rw [mul_zero, sub_zero]; exact norm_add_le_of_le_local b1 t1
theorem mat_mA_mul_xB_mul_inv_conj {u x b : Fv F v} (hu : u ≠ 0) (hb : b ≠ 0) (h : b + star b + star x * x = 0) :
    mat (mA a u hu * rankOneRootElement a x b h * (mA a u hu * rankOneRootElement a (u * x / star b) (u * star u / b) (hy hb h) * (mA a u hu)⁻¹)⁻¹) =
      Φ (f3 a) (RankOneUpperMatrix u x b) := by
  have e : mat (mA a u hu * rankOneRootElement a x b h) = Φ (f3 a) (RankOneUpperMatrix u x b) *
      mat (mA a u hu * rankOneRootElement a (u * x / star b) (u * star u / b) (hy hb h) * (mA a u hu)⁻¹) := by
    rw [mat_reflectionConjRootElem, ← Φ_mul (f3_inj a), ← monomial_mul_rootMatrix_eq_upper_mul_lower hu hb h, Φ_mul (f3_inj a)]; rfl
  rw [mat_mul, e, Matrix.mul_assoc, ← mat_mul, mul_inv_cancel, mat_one, Matrix.mul_one]
theorem norm_rankOneUpperMatrix_le_one {u x b : Fv F v} (e1 : ‖u / star b‖ ≤ 1) (e2 : ‖u * star x / b‖ ≤ 1) (e3 : ‖u‖ ≤ 1)
    (e4 : ‖-star b / b‖ ≤ 1) (e5 : ‖x‖ ≤ 1) (e6 : ‖b / star u‖ ≤ 1) : ∀ p q, ‖RankOneUpperMatrix u x b p q‖ ≤ 1 := fun p q => by
  fin_cases p <;> fin_cases q <;> first | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | simp [RankOneUpperMatrix]
theorem un0 (hw : wtB n a = 1) {u x b : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1) (hb : ‖b‖ = 1) (hx : ‖x‖ ≤ 1)
    (h : b + star b + star x * x = 0) (b0 : b ≠ 0) :
    mA a u hu * rankOneRootElement a x b h * (mA a u hu * rankOneRootElement a (u * x / star b) (u * star u / b) (hy b0 h) * (mA a u hu)⁻¹)⁻¹ ∈ UnitaryIwahori n v := by
  refine mem_unitaryIwahori_of_lower_entries_small hw (mat_mA_mul_xB_mul_inv_conj hu b0 h) (norm_rankOneUpperMatrix_le_one ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_
  any_goals simp [RankOneUpperMatrix, norm_div, norm_mul, norm_star, u1, hb, hx, (residueCard_pos₃ v).le]
theorem un1 (hw : wtB n a = -n) {u x b : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = (qv v)⁻¹) (hb : ‖b‖ = (qv v)⁻¹)
    (hx : ‖x‖ ≤ (qv v)⁻¹) (h : b + star b + star x * x = 0) (b0 : b ≠ 0) :
    mA a u hu * rankOneRootElement a x b h * (mA a u hu * rankOneRootElement a (u * x / star b) (u * star u / b) (hy b0 h) * (mA a u hu)⁻¹)⁻¹ ∈ UnitaryIwahori n v := by
  have qq := qp (v := v)
  have q1 := qle (v := v)
  have q' : (qv v)⁻¹ ≠ 0 := by positivity
  have e1 : ‖u * star x / b‖ ≤ (qv v)⁻¹ := by
    rw [norm_div, norm_mul, norm_star, u1, hb, mul_div_cancel_left₀ _ q']; exact hx
  refine mem_unitaryIwahori_of_upper_entries_small hw (mat_mA_mul_xB_mul_inv_conj hu b0 h) (norm_rankOneUpperMatrix_le_one ?_ (e1.trans q1) ?_ ?_ (hx.trans q1) ?_) e1 ?_ hx
  · rw [norm_div, norm_star, u1, hb, div_self q']
  · rw [u1]; exact q1
  · rw [norm_div, norm_neg, norm_star, hb, div_self q']
  · rw [norm_div, norm_star, u1, hb, div_self q']
  · exact u1.le
end UnitaryLift.UnitaryCasselmanShalika₂.Rb
end
end
