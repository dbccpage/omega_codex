import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Matrices
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {k : ℕ}

theorem up_one : Lo.Up (1 : GL (Fin k) K) := fun a b _ => by simp [one_apply]
theorem up_mul {n m : GL (Fin k) K} (hn : Lo.Up n) (hm : Lo.Up m) : Lo.Up (n * m) := fun a b hab => by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single a, hn a a le_rfl, hm a b hab]
  · simp
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h | h
    · rw [hn a c h.le, if_neg hc.symm, zero_mul]
    · rw [hm c b (hab.trans h.le), if_neg (hab.trans_lt h).ne', mul_zero]
  · simp
theorem up_inv {n : GL (Fin k) K} (hn : Lo.Up n) : Lo.Up n⁻¹ := by
  have h1 : n.val.BlockTriangular id := fun a b h => by rw [hn a b (le_of_lt h), if_neg (show ¬ a = b from ne_of_gt h)]
  let _ := n.invertible
  have h2 : (n⁻¹).val.BlockTriangular id := by
    rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h1
  intro a b hab
  rcases hab.lt_or_eq with h | rfl
  · rw [h2 h, if_neg h.ne']
  · have : (n⁻¹ * n).val b b = 1 := by simp
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single b, hn b b le_rfl] at this
    · simpa using this
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h | h
      · rw [h2 h, zero_mul]
      · rw [hn c b h.le, if_neg hc, mul_zero]
    · simp
def UpG (k : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin k) K) where
  carrier := {n | Lo.Up n}
  one_mem' := up_one
  mul_mem' := up_mul
  inv_mem' := up_inv
theorem up_det {n : GL (Fin k) K} (hn : Lo.Up n) : n.val.det = 1 := by
  rw [det_of_isUpperTriangular (fun a b h => by rw [hn a b (le_of_lt h), if_neg (show ¬ a = b from ne_of_gt h)])]
  exact Finset.prod_eq_one fun a _ => by rw [hn a a le_rfl, if_pos rfl]
theorem mul_sub_one (h h' : Matrix (Fin k) (Fin k) K) (a b : Fin k) :
    (h * h' - 1) a b = (h - 1) a b + (h' - 1) a b + ∑ c, (h - 1) a c * (h' - 1) c b := by
  have : h * h' - 1 = (h - 1) + (h' - 1) + (h - 1) * (h' - 1) := by noncomm_ring
  rw [this, Matrix.add_apply, Matrix.add_apply, mul_apply]
theorem sd_eq (h : GL (Fin (k + 1)) K) : Lo.sd h = ∑ i : Fin k, (h.val - 1) i.castSucc i.succ :=
  Finset.sum_congr rfl fun i _ => by rw [Matrix.sub_apply, one_apply_ne (Fin.castSucc_lt_succ).ne, sub_zero]
theorem up_sub {n : GL (Fin k) K} (hn : Lo.Up n) {a b : Fin k} (h : b ≤ a) : (n.val - 1) a b = 0 := by
  rw [Matrix.sub_apply, hn a b h, one_apply, sub_self]
theorem sd_mul {n m : GL (Fin (k + 1)) K} (hn : Lo.Up n) (hm : Lo.Up m) : Lo.sd (n * m) = Lo.sd n + Lo.sd m := by
  simp only [sd_eq, Units.val_mul, mul_sub_one, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_zero, add_zero]
  intro c _
  by_cases h : c ≤ i.castSucc
  · rw [up_sub hn h, zero_mul]
  · rw [up_sub hm (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h)), mul_zero]
theorem sd_one : Lo.sd (1 : GL (Fin (k + 1)) K) = 0 := by simp [sd_eq]

theorem uniformizerDiagonal_add (a b : Fin k → ℤ) : Lo.pw π (a + b) = Lo.pw π a * Lo.pw π b :=
  Units.ext (by simp [Lo.pw, diagonal_mul_diagonal, zpow_add₀])
theorem uniformizerDiagonal_zero₂ : Lo.pw π (0 : Fin k → ℤ) = 1 := Units.ext (by simp [Lo.pw])
theorem pw_inv_eq_pw_neg (a : Fin k → ℤ) : (Lo.pw π a)⁻¹ = Lo.pw π (-a) := by
  rw [inv_eq_iff_mul_eq_one, ← uniformizerDiagonal_add, add_neg_cancel, uniformizerDiagonal_zero₂]
theorem uniformizerDiagonal_val₃ (a : Fin k → ℤ) : (Lo.pw π a).val = diagonal fun i => (π : K) ^ a i := rfl
theorem pw_mul_mul_pw_apply (a b : Fin k → ℤ) (h : GL (Fin k) K) (i j : Fin k) :
    (Lo.pw π a * h * Lo.pw π b).val i j = (π : K) ^ (a i + b j) * h.val i j := by
  rw [Units.val_mul, Units.val_mul, uniformizerDiagonal_val₃, uniformizerDiagonal_val₃, mul_diagonal, diagonal_mul, zpow_add₀ π.ne_zero]; ring
theorem up_conj (a : Fin k → ℤ) {n : GL (Fin k) K} (hn : Lo.Up n) : Lo.Up (Lo.pw π a * n * Lo.pw π (-a)) := fun i j h => by
  rw [pw_mul_mul_pw_apply, hn i j h]; split_ifs with e
  · simp [e]
  · simp
theorem pw_const_mul_eq_mul_pw_const (c : ℤ) (h : GL (Fin k) K) : Lo.pw π (fun _ => c) * h = h * Lo.pw π (fun _ => c) :=
  Units.ext (by ext i j; simp [uniformizerDiagonal_val₃, mul_comm])
theorem det_pw_eq_zpow_sum (a : Fin k → ℤ) : (Lo.pw π a).val.det = (π : K) ^ ∑ i, a i := by
  rw [uniformizerDiagonal_val₃, det_diagonal]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ π.ne_zero]

theorem mem_Kg_iff_integral_and_inv_integral {h : GL (Fin k) K} : h ∈ Lo.IntegralGeneralLinearSubgroup O k ↔ Lo.Int O h ∧ Lo.Int O h⁻¹ := by
  constructor
  · have : ∀ h ∈ Lo.IntegralGeneralLinearSubgroup O k, Lo.Int O h := by
      rintro _ ⟨u, rfl⟩ a b; exact (u.val a b).2
    exact fun hh => ⟨this _ hh, this _ (inv_mem hh)⟩
  · rintro ⟨h1, h2⟩
    have inj : Function.Injective (O.subtype.mapMatrix : Matrix (Fin k) (Fin k) O → _) :=
      fun x y e => by ext i j; exact congrFun (congrFun e i) j
    refine ⟨⟨of fun a b => ⟨_, h1 a b⟩, of fun a b => ⟨_, h2 a b⟩, inj ?_, inj ?_⟩, Units.ext rfl⟩
    · rw [map_mul, map_one]; exact h.mul_inv
    · rw [map_mul, map_one]; exact h.inv_mul
theorem valuation_det_eq_one_of_mem_Kg {h : GL (Fin k) K} (hh : h ∈ Lo.IntegralGeneralLinearSubgroup O k) : O.valuation h.val.det = 1 := by
  obtain ⟨u, rfl⟩ := hh
  have : (GeneralLinearGroup.map O.subtype u).val.det = ((GeneralLinearGroup.det u : Oˣ) : O) :=
    (O.subtype.map_det u.val).symm
  rw [this]; exact O.valuation_unit _

variable (O π) in
def IsUniformizerOfValuationSubring : Prop := ∀ x : K, x / π ∈ O ↔ O.valuation x < 1
theorem IsUniformizerOfValuationSubring.zpow (hu : IsUniformizerOfValuationSubring O π) (n : ℤ) : (π : K) ^ n ∈ O ↔ 0 ≤ n := by
  have h1 : O.valuation π < 1 := (hu π).1 (by simp [O.one_mem])
  have h0 : 0 < O.valuation π := by simp [zero_lt_iff]
  rw [← O.valuation_le_one_iff, map_zpow₀, zpow_le_one_iff_right_of_lt_one₀ h0 h1]
theorem IsUniformizerOfValuationSubring.torus (hu : IsUniformizerOfValuationSubring O π) {a b : Fin k → ℤ} {n h : GL (Fin k) K} (hn : Lo.Up n) (hh : h ∈ Lo.IntegralGeneralLinearSubgroup O k)
    (e : Lo.pw π a = n * Lo.pw π b * h) : a = b := by
  have e1 : h = Lo.pw π (-b) * n⁻¹ * Lo.pw π a := by rw [e, ← pw_inv_eq_pw_neg]; group
  have e2 : h⁻¹ = Lo.pw π (-a) * n * Lo.pw π b := by rw [← pw_inv_eq_pw_neg, e]; group
  funext i
  have h1 := (mem_Kg_iff_integral_and_inv_integral.1 hh).1 i i
  have h2 := (mem_Kg_iff_integral_and_inv_integral.1 hh).2 i i
  rw [e2, pw_mul_mul_pw_apply, hn i i le_rfl, if_pos rfl, mul_one, hu.zpow] at h2
  rw [e1, pw_mul_mul_pw_apply, up_inv hn i i le_rfl, if_pos rfl, mul_one, hu.zpow] at h1
  simp only [Pi.neg_apply] at h1 h2; omega
theorem iwahori_iff_exists_residue_up (hu : IsUniformizerOfValuationSubring O π) {h : GL (Fin k) K} : Lo.InProUnipotentIwahori O π h ↔ ∃ u : GL (Fin k) O, GeneralLinearGroup.map O.subtype u = h ∧
    Lo.Up (GeneralLinearGroup.map (IsLocalRing.residue O) u) := by
  have key : ∀ (M : Matrix (Fin k) (Fin k) O) a b, (M.map O.subtype - 1) a b / π ∈ O ↔
      M.map (IsLocalRing.residue O) a b = if a = b then 1 else 0 := by
    intro M a b
    have : (M.map O.subtype - 1) a b = ((M - 1) a b : O) := by
      simp only [Matrix.sub_apply, one_apply, map_apply]; split_ifs <;> simp
    rw [hu, this, ← O.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff, Matrix.sub_apply, map_sub, sub_eq_zero, one_apply, map_apply]
    split_ifs <;> simp
  constructor
  · intro hh
    have h1 : ∀ a b, h.val a b ∈ O := by
      intro a b
      have h2 : (h.val - 1) a b ∈ O := by
        have := hh a b
        unfold Lo.IsDivisibleByUniformizerPow at this
        split_ifs at this
        · simpa using this
        · rw [zpow_one, hu] at this; exact (O.valuation_le_one_iff _).1 this.le
      have h3 : (1 : Matrix (Fin k) (Fin k) K) a b ∈ O := by rw [one_apply]; split_ifs; exacts [O.one_mem, O.zero_mem]
      simpa using O.add_mem _ _ h2 h3
    let M : Matrix (Fin k) (Fin k) O := of fun a b => ⟨_, h1 a b⟩
    have hM : ∀ a b, b ≤ a → M.map (IsLocalRing.residue O) a b = if a = b then 1 else 0 := fun a b hab => by
      have := hh a b
      rw [if_neg (not_lt.2 hab), Lo.IsDivisibleByUniformizerPow, zpow_one] at this
      exact (key M a b).1 this
    have hd : IsLocalRing.residue O M.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, det_of_isUpperTriangular (fun a b h => by rw [hM a b (le_of_lt h), if_neg (show ¬ a = b from ne_of_gt h)])]
      exact Finset.prod_eq_one fun a _ => by rw [hM a a le_rfl, if_pos rfl]
    have hU : IsUnit M := (isUnit_iff_isUnit_det M).2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [hd]; exact one_ne_zero))
    exact ⟨hU.unit, Units.ext rfl, hM⟩
  · rintro ⟨u, rfl, hU⟩ a b
    unfold Lo.IsDivisibleByUniformizerPow
    split_ifs with hab
    · rw [zpow_zero, div_one, Matrix.sub_apply, one_apply_ne hab.ne, sub_zero]; exact (u.val a b).2
    · rw [zpow_one]; exact (key u.val a b).2 (hU a b (not_lt.1 hab))
def IwahoriSubgroup₇ (hu : IsUniformizerOfValuationSubring O π) (k : ℕ) : Subgroup (GL (Fin k) K) where
  carrier := {h | Lo.InProUnipotentIwahori O π h}
  one_mem' := (iwahori_iff_exists_residue_up hu).2 ⟨1, map_one _, by rw [map_one]; exact up_one⟩
  mul_mem' := fun ha hb => by
    obtain ⟨u, rfl, h⟩ := (iwahori_iff_exists_residue_up hu).1 ha
    obtain ⟨u', rfl, h'⟩ := (iwahori_iff_exists_residue_up hu).1 hb
    exact (iwahori_iff_exists_residue_up hu).2 ⟨u * u', map_mul _ _ _, by rw [map_mul]; exact up_mul h h'⟩
  inv_mem' := fun ha => by
    obtain ⟨u, rfl, h⟩ := (iwahori_iff_exists_residue_up hu).1 ha
    exact (iwahori_iff_exists_residue_up hu).2 ⟨u⁻¹, map_inv _ _, by rw [map_inv]; exact up_inv h⟩
theorem mem_Kg_of_iwahori (hu : IsUniformizerOfValuationSubring O π) {h : GL (Fin k) K} (hh : Lo.InProUnipotentIwahori O π h) : h ∈ Lo.IntegralGeneralLinearSubgroup O k := by
  obtain ⟨u, rfl, _⟩ := (iwahori_iff_exists_residue_up hu).1 hh; exact ⟨u, rfl⟩
theorem iwahori_of_up_of_int {h : GL (Fin k) K} (h1 : Lo.Up h) (h2 : Lo.Int O h) : Lo.InProUnipotentIwahori O π h := fun a b => by
  unfold Lo.IsDivisibleByUniformizerPow
  split_ifs with hab
  · rw [zpow_zero, div_one, Matrix.sub_apply, one_apply_ne hab.ne, sub_zero]; exact h2 a b
  · rw [up_sub h1 (not_lt.1 hab), zero_div]; exact O.zero_mem
variable (π) in
def ell (h : GL (Fin (k + 1)) K) : K := Lo.sd h / π + (h.val - 1) (Fin.last k) 0 / π ^ 2
theorem ell_mul (hu : IsUniformizerOfValuationSubring O π) {h h' : GL (Fin (k + 1)) K} (hh : Lo.InProUnipotentIwahori O π h) (hh' : Lo.InProUnipotentIwahori O π h') :
    ∃ o ∈ O, ell π (h * h') = ell π h + ell π h' + o := by
  have p0 : ∀ {h : GL (Fin (k + 1)) K}, Lo.InProUnipotentIwahori O π h → ∀ a b, b ≤ a → (h.val - 1) a b / π ∈ O := fun hh a b hab => by
    have := hh a b
    rwa [if_neg (not_lt.2 hab), Lo.IsDivisibleByUniformizerPow, zpow_one] at this
  have p1 : ∀ {h : GL (Fin (k + 1)) K}, Lo.InProUnipotentIwahori O π h → ∀ a b, (h.val - 1) a b ∈ O := fun hh a b => by
    by_cases hab : a < b
    · simpa [Lo.IsDivisibleByUniformizerPow, hab] using hh a b
    · exact (O.valuation_le_one_iff _).1 ((hu _).1 (p0 hh a b (not_lt.1 hab))).le
  refine ⟨∑ i : Fin k, ∑ c, (h.val - 1) i.castSucc c * (h'.val - 1) c i.succ / π +
    ∑ c, (h.val - 1) (Fin.last k) c / π * ((h'.val - 1) c 0 / π), add_mem (sum_mem fun i _ => sum_mem fun c _ => ?_)
      (sum_mem fun c _ => mul_mem (p0 hh _ _ (Fin.le_last c)) (p0 hh' _ _ (Fin.zero_le c))), ?_⟩
  · by_cases h : c ≤ i.castSucc
    · rw [mul_div_right_comm]; exact mul_mem (p0 hh _ _ h) (p1 hh' _ _)
    · rw [mul_div_assoc]; exact mul_mem (p1 hh _ _) (p0 hh' _ _ (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h)))
  · simp only [ell, sd_eq, Units.val_mul, mul_sub_one, Finset.sum_add_distrib, div_mul_div_comm, ← Finset.sum_div, ← sq]
    ring
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
