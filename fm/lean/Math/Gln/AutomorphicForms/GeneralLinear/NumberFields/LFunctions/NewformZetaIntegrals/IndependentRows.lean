import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation TA)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od)
namespace Rows
open GeneralLinearForms.Proofs₂.HermiteNormalFormExistence (Res det_le)
open IsUltrametricDist
variable {n : ℕ}

theorem rowReplacementMatrix_mul {F : Type} [Field F] (π : F) (i : Fin n) {b : Fin n → F} (hb : b i = 0) (y : Matrix (Fin n) (Fin n) F) :
    rowReplacementMatrix π i b * y = y.updateRow i (π • y i + b ᵥ* y) := by
  have : (fun h => if h = i then π else b h) = Pi.single i π + b := by
    funext h; by_cases e : h = i <;> simp [e, hb]
  rw [rowReplacementMatrix, updateRow_mul, Matrix.one_mul, this, add_vecMul, single_vecMul]; rfl

theorem vecMul_updateRow_of_eq_zero {F : Type} [Field F] {i : Fin n} {b : Fin n → F} (hb : b i = 0) (y : Matrix (Fin n) (Fin n) F) (z : Fin n → F) :
    b ᵥ* y.updateRow i z = b ᵥ* y := by
  funext a
  simp only [vecMul, dotProduct]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases e : h = i <;> simp [e, hb]

theorem rowReplacementMatrix_mul_rowReplacementMatrix {F : Type} [Field F] (π π' : F) (i : Fin n) {b : Fin n → F} (hb : b i = 0) (b' : Fin n → F) :
    rowReplacementMatrix π i b * rowReplacementMatrix π' i b' = rowReplacementMatrix (π * π') i (π • b' + b) := by
  rw [rowReplacementMatrix_mul π i hb]
  simp only [rowReplacementMatrix, vecMul_updateRow_of_eq_zero hb, vecMul_one, updateRow_idem, updateRow_self]
  congr 1; funext h; by_cases e : h = i <;> simp [e, hb]

theorem rowReplacementMatrix_one {F : Type} [Field F] (i : Fin n) : rowReplacementMatrix (1 : F) i 0 = 1 := by
  rw [rowReplacementMatrix]; convert updateRow_eq_self _ i using 2; funext h; simp [one_apply, eq_comm]

def gM {F : Type} [Field F] (π : Fˣ) (i : Fin n) (b : Fin n → F) (hb : b i = 0) : GL (Fin n) F :=
  ⟨rowReplacementMatrix π i b, rowReplacementMatrix π⁻¹.val i (-π⁻¹.val • b), by rw [rowReplacementMatrix_mul_rowReplacementMatrix _ _ _ hb]; simp [rowReplacementMatrix_one],
    by rw [rowReplacementMatrix_mul_rowReplacementMatrix _ _ _ (by simp [hb])]; simp [rowReplacementMatrix_one]⟩

theorem rowReplacementMatrix_inv_mul {F : Type} [Field F] (π : Fˣ) (i : Fin n) {b : Fin n → F} (hb : b i = 0) (x : Matrix (Fin n) (Fin n) F) :
    (rowReplacementMatrix π.val i b)⁻¹ * x = x.updateRow i (π.val⁻¹ • (x i - b ᵥ* x)) := by
  have : (rowReplacementMatrix π.val i b)⁻¹ = rowReplacementMatrix _ i _ := inv_eq_right_inv (gM π i b hb).val_inv
  rw [this, rowReplacementMatrix_mul _ _ (by simp [hb]), smul_vecMul, smul_sub, sub_eq_add_neg]; simp

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem ultrametric_norm_sub_le_max₁₄ {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] (a b : E) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact norm_add_le_max _ _

def Ind (i : ℕ) (x : Mx n F) : Prop := ∀ b : Fin n → F, ‖b‖ = 1 → (∀ h, h.val < i → b h = 0) → ‖b ᵥ* of x‖ = 1

theorem norm_vecMul_le₂ (b : Fin n → F) (x : Mx n F) : ‖b ᵥ* of x‖ ≤ ‖b‖ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  simp only [vecMul, dotProduct]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun h _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm b h) ((norm_le_pi_norm (x h) a).trans (norm_le_pi_norm x h)) (norm_nonneg _) (norm_nonneg _)

theorem norm_vecMul_le_of_norm_le_one (b : Fin n → F) {x : Mx n F} (hx : ‖x‖ ≤ 1) : ‖b ᵥ* of x‖ ≤ ‖b‖ :=
  (norm_vecMul_le₂ b x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

theorem Ind.iso {i : ℕ} {x : Mx n F} (h : Ind i x) (b : Fin n → F) (hb : ∀ a, a.val < i → b a = 0) : ‖b ᵥ* of x‖ = ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | b0
  · simp
  have p := norm_pos_iff.2 b0
  obtain ⟨a, ha⟩ : ∃ a, ‖b a‖ = ‖b‖ := by
    by_contra c
    exact ((pi_norm_lt_iff p).2 fun a => (norm_le_pi_norm b a).lt_of_ne fun e => c ⟨a, e⟩).false
  have := h ((b a)⁻¹ • b) (by rw [norm_smul, norm_inv, ha, inv_mul_cancel₀ p.ne']) fun a' h' => by simp [hb a' h']
  rw [smul_vecMul, norm_smul, norm_inv, ha] at this
  field_simp at this; exact this

theorem Ind.near {i : ℕ} {x x' : Mx n F} (h : Ind i x) (d : ‖x' - x‖ < 1) : Ind i x' := fun b hb h0 => by
  have e : b ᵥ* of x' = b ᵥ* of x + b ᵥ* of (x' - x) := by rw [← vecMul_add]; congr 1; ext; simp
  have l : ‖b ᵥ* of (x' - x)‖ < ‖b ᵥ* of x‖ := by rw [h b hb h0]; exact (norm_vecMul_le₂ _ _).trans_lt (by rwa [hb, one_mul])
  rw [e, norm_add_eq_max_of_norm_ne_norm l.ne', max_eq_left l.le, h b hb h0]

theorem ind_zero {x : Mx n F} (hx : ‖x‖ ≤ 1) : Ind 0 x ↔ ‖(of x).det‖ = 1 := by
  have en : ∀ a b, ‖of x a b‖ ≤ 1 := fun a b => ((norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)).trans hx
  have o1 : ∀ a b, ‖(1 : Matrix (Fin n) (Fin n) F) a b‖ ≤ 1 := fun a b => by rw [one_apply]; split_ifs <;> simp
  refine ⟨fun h => ?_, fun h b hb _ => ((norm_vecMul_le_of_norm_le_one b hx).trans hb.le).antisymm ?_⟩
  · have d0 : (of x).det ≠ 0 := fun e => by
      obtain ⟨b, b0, hb⟩ := exists_vecMul_eq_zero_iff.2 e
      have := h.iso b (by simp)
      rw [hb, norm_zero] at this
      exact b0 (norm_eq_zero.1 this.symm)
    have : ‖(of x)⁻¹.det‖ ≤ 1 := det_le fun a b => (norm_le_pi_norm _ b).trans <| by
      rw [← h.iso _ (by simp), ← mul_apply_eq_vecMul, nonsing_inv_mul _ d0.isUnit]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (o1 a)
    rw [det_nonsing_inv, Ring.inverse_eq_inv', norm_inv] at this
    exact (det_le en).antisymm ((inv_le_one₀ (norm_pos_iff.2 d0)).1 this)
  · have := norm_vecMul_le_of_norm_le_one (x := of.symm (of x).adjugate) (b ᵥ* of x) <| (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => by
        rw [of_symm_apply, adjugate_apply]
        refine det_le fun r s => ?_
        rw [updateRow_apply]; split_ifs
        · rw [Pi.single_apply]; split_ifs <;> simp
        · exact en r s
    rwa [Equiv.apply_symm_apply, vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, norm_smul, h, hb, one_mul] at this

def ResidueListsAfter (T : Finset F) (i : Fin n) : Finset (Fin n → F) := Fintype.piFinset fun h => if i < h then T else {0}

variable {π : F} {Q : ℝ} {T : Finset F} {i : Fin n} {x : Mx n F} {b b' : Fin n → F}

theorem eq_zero_of_mem_rowReps (hb : b ∈ ResidueListsAfter T i) (h : Fin n) (l : h ≤ i) : b h = 0 := by
  simpa [l.not_gt] using Fintype.mem_piFinset.1 hb h

theorem norm_le_one_of_mem_rowReps (hT : Res π 1 Q T) (hb : b ∈ ResidueListsAfter T i) : ‖b‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun h => by
  rcases le_or_gt h i with l | l
  · simp [eq_zero_of_mem_rowReps hb h l]
  · exact hT.2.1 _ (by simpa [l] using Fintype.mem_piFinset.1 hb h)

theorem card_rowReps (hT : Res π 1 Q T) : ((ResidueListsAfter T i).card : ℝ) = Q ^ (n - 1 - i.val) := by
  simp [ResidueListsAfter, Fintype.card_piFinset, apply_ite Finset.card, Finset.prod_ite, Finset.filter_lt_eq_Ioi, hT.1]

theorem rowReps_unique (hT : Res π 1 Q T) (h : Ind (i + 1) x) (hb : b ∈ ResidueListsAfter T i) (hb' : b' ∈ ResidueListsAfter T i)
    (c : ‖x i - b ᵥ* of x‖ ≤ ‖π‖) (c' : ‖x i - b' ᵥ* of x‖ ≤ ‖π‖) : b = b' := by
  have : ‖b - b'‖ ≤ ‖π‖ := by
    rw [← h.iso _ fun a l => by simp [eq_zero_of_mem_rowReps hb a (Nat.lt_succ_iff.1 l), eq_zero_of_mem_rowReps hb' a (Nat.lt_succ_iff.1 l)], sub_vecMul,
      ← sub_sub_sub_cancel_left _ _ (x i)]
    exact (ultrametric_norm_sub_le_max₁₄ _ _).trans (max_le c' c)
  funext a
  rcases le_or_gt a i with l | l
  · rw [eq_zero_of_mem_rowReps hb a l, eq_zero_of_mem_rowReps hb' a l]
  · have t : b a ∈ T := by simpa [l] using Fintype.mem_piFinset.1 hb a
    exact (hT.2.2 _ (hT.2.1 _ t)).unique ⟨t, by simp⟩
      ⟨by simpa [l] using Fintype.mem_piFinset.1 hb' a, by simpa using (norm_le_pi_norm (b - b') a).trans this⟩

theorem ind_step (hT : Res π 1 Q T) (p1 : ‖π‖ < 1) (pd : ∀ s : F, ‖s‖ < 1 → ‖s‖ ≤ ‖π‖) (hx : ‖x‖ ≤ 1) (h : Ind (i + 1) x) :
    ¬ Ind i x ↔ ∃ b ∈ ResidueListsAfter T i, ‖x i - b ᵥ* of x‖ ≤ ‖π‖ := by
  constructor
  · intro hn
    simp only [Ind, not_forall] at hn
    obtain ⟨c, c1, c0, cx⟩ := hn
    have cx' := ((norm_vecMul_le_of_norm_le_one c hx).trans c1.le).lt_of_ne cx
    have z : ∀ a, a ≤ i → (c - Pi.single i (c i) : Fin n → F) a = 0 := fun a l => by
      rcases l.eq_or_lt with rfl | l
      · simp
      · simp [c0 a l, l.ne]
    have ns : ‖(Pi.single i (c i) : Fin n → F)‖ = ‖c i‖ := Pi.norm_single _
    have ci : ‖c i‖ = 1 := ((norm_le_pi_norm c i).trans c1.le).eq_or_lt.resolve_right fun l => by
      have := h.iso _ fun a l => z a (Nat.lt_succ_iff.1 l)
      rw [sub_vecMul] at this
      have l2 := this ▸ (ultrametric_norm_sub_le_max₁₄ _ _).trans_lt (max_lt cx' ((norm_vecMul_le_of_norm_le_one _ hx).trans_lt (ns ▸ l)))
      have := (norm_add_le_max _ _).trans_lt (max_lt l2 (ns ▸ l))
      rw [sub_add_cancel] at this
      exact this.ne c1
    have i0 : c i ≠ 0 := norm_ne_zero_iff.1 (ci ▸ one_ne_zero)
    set d := -(c i)⁻¹ • (c - Pi.single i (c i) : Fin n → F) with hd
    have d1 : ‖d‖ ≤ 1 := by
      rw [hd, norm_smul, norm_neg, norm_inv, ci, inv_one, one_mul]
      exact (ultrametric_norm_sub_le_max₁₄ _ _).trans (max_le c1.le (ns.trans ci).le)
    choose t ht using fun a => (hT.2.2 _ ((norm_le_pi_norm d a).trans d1)).exists
    refine ⟨fun a => if i < a then t a else 0, Fintype.mem_piFinset.2 fun a => by split_ifs <;> simp [ht], ?_⟩
    have e : x i - (fun a => if i < a then t a else 0) ᵥ* of x = (c i)⁻¹ • c ᵥ* of x + (d - fun a => if i < a then t a else 0) ᵥ* of x := by
      rw [sub_vecMul, hd, smul_vecMul, sub_vecMul, single_vecMul, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ i0]
      ext; simp; ring
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ((norm_vecMul_le_of_norm_le_one _ hx).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)))
    · rw [norm_smul, norm_inv, ci, inv_one, one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => pd _ ((norm_le_pi_norm _ a).trans_lt cx')
    · rcases le_or_gt a i with l | l
      · rw [Pi.sub_apply, ite_eq_right l.not_gt, hd, Pi.smul_apply, z a l]; simp
      · simpa [l] using (ht a).2
  · rintro ⟨b, hb, c⟩ hi
    have := hi.iso (Pi.single i 1 - b) fun a l => by simp [eq_zero_of_mem_rowReps hb a l.le, (Fin.lt_def.2 l).ne]
    rw [sub_vecMul, single_one_vecMul] at this
    have l := ((norm_le_pi_norm _ i).trans (this.symm.le.trans c)).trans_lt p1
    simp [eq_zero_of_mem_rowReps hb i le_rfl] at l

theorem norm_rowReplacementMatrix_inv_mul_le_one_iff (π : Fˣ) (p1 : ‖π.val‖ ≤ 1) (b1 : ‖b‖ ≤ 1) (hb : b i = 0) :
    ‖of.symm ((rowReplacementMatrix π.val i b)⁻¹ * of x)‖ ≤ 1 ↔ ‖x‖ ≤ 1 ∧ ‖x i - b ᵥ* of x‖ ≤ ‖π.val‖ := by
  rw [rowReplacementMatrix_inv_mul π i hb]
  have e : ‖π.val⁻¹ • (x i - b ᵥ* of x)‖ ≤ 1 ↔ ‖x i - b ᵥ* of x‖ ≤ ‖π.val‖ := by
    rw [norm_smul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 π.ne_zero)]
  have u : ∀ a, of.symm ((of x).updateRow i (π.val⁻¹ • (x i - b ᵥ* of x))) a = if a = i then π.val⁻¹ • (x i - b ᵥ* of x) else x a :=
    fun a => by funext c; rw [of_symm_apply, updateRow_apply]; split_ifs <;> rfl
  constructor
  · intro h
    have r := fun a => u a ▸ (norm_le_pi_norm _ a).trans h
    have c := e.1 (by simpa using r i)
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_, c⟩
    rcases eq_or_ne a i with rfl | l
    · have := (norm_vecMul_le_of_norm_le_one b h).trans b1
      rw [Equiv.apply_symm_apply, vecMul_updateRow_of_eq_zero hb] at this
      rw [← sub_add_cancel (x a) (b ᵥ* of x)]
      exact (norm_add_le_max _ _).trans (max_le (c.trans p1) this)
    · simpa [l] using r a
  · refine fun ⟨h, c⟩ => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (congrArg norm (u a)).trans_le ?_
    split_ifs
    exacts [e.2 c, (norm_le_pi_norm x a).trans h]

theorem independent_rowReplacementMatrix_inv_mul_iff (π : Fˣ) (hb : b i = 0) : Ind (i + 1) (of.symm ((rowReplacementMatrix π.val i b)⁻¹ * of x)) ↔ Ind (i + 1) x := by
  refine forall_congr' fun c => forall_congr' fun _ => forall_congr' fun h => ?_
  rw [Equiv.apply_symm_apply, rowReplacementMatrix_inv_mul π i hb, vecMul_updateRow_of_eq_zero (h i (Nat.lt_succ_self _))]

end Rows
end GeneralLinearForms.Newforms
