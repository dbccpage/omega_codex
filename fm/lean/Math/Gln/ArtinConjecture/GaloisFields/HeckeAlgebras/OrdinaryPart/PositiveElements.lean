import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.ParabolicMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem v_minor {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι x.K} (h : ∀ a b, Valued.v (M a b) ≤ 1) :
    Valued.v M.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine v_sum _ _ fun s _ => ?_
  have : Valued.v (∏ i, M (s i) i) ≤ 1 := by
    rw [map_prod]; exact Finset.prod_le_one' fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with e | e <;> simpa [e, Valuation.map_neg] using this

def HasSmallLastRow (m c : ℕ) (ϖ : x.Kˣ) (g : GeneralLinearSucc x m) : Prop :=
  g ∈ RamanujanSelberg.KO x.v (m + 1) ∧ ∀ a, a ≠ LastIndex₄ m → Valued.v (g.val (LastIndex₄ m) a) ≤ Valued.v ((ϖ : x.K) ^ c)

theorem HasSmallLastRow.last (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {g : GeneralLinearSucc x m} (hg : HasSmallLastRow m c ϖ g) : Valued.v (g.val (LastIndex₄ m) (LastIndex₄ m)) = 1 := by
  obtain ⟨h1, h2⟩ := mem_integralGL_iff_det_unit.1 hg.1
  refine le_antisymm (h1 _ _) (le_of_not_gt fun hlt => ?_)
  have : Valued.v g.val.det < 1 := by
    rw [Matrix.det_succ_row _ (LastIndex₄ m)]
    refine Valuation.map_sum_lt _ one_ne_zero fun b _ => ?_
    rw [map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (v_minor fun a b => h1 _ _)) ?_
    by_cases hb : b = LastIndex₄ m
    · rw [hb]; exact hlt
    · exact (hg.2 b hb).trans_lt (Unif.pow_lt hu hc)
  exact this.ne h2

theorem HasSmallLastRow.one : HasSmallLastRow m c ϖ (1 : GeneralLinearSucc x m) :=
  ⟨one_mem _, fun a ha => by rw [Units.val_one, Matrix.one_apply_ne (Ne.symm ha)]; simp⟩

theorem HasSmallLastRow.mul {g h : GeneralLinearSucc x m} (hg : HasSmallLastRow m c ϖ g) (hh : HasSmallLastRow m c ϖ h) : HasSmallLastRow m c ϖ (g * h) := by
  refine ⟨mul_mem hg.1 hh.1, fun a ha => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply]
  refine v_sum _ _ fun b _ => ?_
  rw [map_mul]
  by_cases hb : b = LastIndex₄ m
  · subst hb; exact (mul_le_of_le_one_left' ((mem_integralGL_iff_det_unit.1 hg.1).1 _ _)).trans (hh.2 a ha)
  · exact (mul_le_of_le_one_right' ((mem_integralGL_iff_det_unit.1 hh.1).1 _ _)).trans (hg.2 b hb)

theorem HasSmallLastRow.inv (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {g : GeneralLinearSucc x m} (hg : HasSmallLastRow m c ϖ g) : HasSmallLastRow m c ϖ g⁻¹ := by
  refine ⟨inv_mem hg.1, fun a ha => ?_⟩
  have e := congrArg (fun y : GeneralLinearSucc x m => y.val (LastIndex₄ m) a) (mul_inv_cancel g)
  simp only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply_ne (Ne.symm ha)] at e
  rw [Fin.sum_univ_castSucc, add_eq_zero_iff_eq_neg] at e
  have hs : Valued.v (g.val (LastIndex₄ m) (LastIndex₄ m) * (g⁻¹).val (LastIndex₄ m) a) ≤ Valued.v ((ϖ : x.K) ^ c) := by
    rw [← Valuation.map_neg, ← e]
    refine v_sum _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((mem_integralGL_iff_det_unit.1 (inv_mem hg.1)).1 _ _)).trans (hg.2 _ (Fin.castSucc_lt_last b).ne)
  rwa [map_mul, HasSmallLastRow.last hu hc hg, one_mul] at hs

theorem mem_parahoricCongruence_succ_iff (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {g : GeneralLinearSucc x m} : g ∈ ParahoricCongruenceSubgroup (x := x) (n := m + 1) m c ϖ ↔ HasSmallLastRow m c ϖ g := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem y hy => exact ⟨hy.1, fun a ha => hy.2 (LastIndex₄ m) a (by simp) (lt_iff.2 ha)⟩
    | one => exact HasSmallLastRow.one
    | mul a b _ _ ha hb => exact ha.mul hb
    | inv a _ ha => exact ha.inv hu hc
  · intro h
    refine Subgroup.subset_closure ⟨h.1, fun a b ha hb => ?_⟩
    obtain rfl : a = LastIndex₄ m := Fin.ext (by have := a.isLt; simp; omega)
    exact h.2 b (lt_iff.1 hb)

theorem chi_mul (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {g h : GeneralLinearSucc x m} (hg : HasSmallLastRow m c ϖ g) (hh : HasSmallLastRow m c ϖ h) :
    χ ((g * h).val (LastIndex₄ m) (LastIndex₄ m)) = χ (g.val (LastIndex₄ m) (LastIndex₄ m)) * χ (h.val (LastIndex₄ m) (LastIndex₄ m)) := by
  have v1 := hg.last hχ.1 hc
  have v2 := hh.last hχ.1 hc
  have hne : g.val (LastIndex₄ m) (LastIndex₄ m) * h.val (LastIndex₄ m) (LastIndex₄ m) ≠ 0 := fun e => by
    have := congrArg Valued.v e
    rw [map_mul, v1, v2, map_zero, one_mul] at this
    exact one_ne_zero this
  have h3 : Valued.v ((g * h).val (LastIndex₄ m) (LastIndex₄ m) / (g.val (LastIndex₄ m) (LastIndex₄ m) * h.val (LastIndex₄ m) (LastIndex₄ m)) - 1)
      ≤ Valued.v ((ϖ : x.K) ^ c) := by
    rw [div_sub_one hne, map_div₀, map_mul, v1, v2, one_mul, div_one, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_castSucc, add_sub_cancel_right]
    refine v_sum _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((mem_integralGL_iff_det_unit.1 hh.1).1 _ _)).trans (hg.2 _ (Fin.castSucc_lt_last b).ne)
  have := hχ.2.2 _ h3
  rw [map_div₀, map_mul] at this
  exact eq_of_div_eq_one this

theorem uu_apply_last_last (y : Fin m → x.K) : (uu y).val (LastIndex₄ m) (LastIndex₄ m) = 1 := by simp [upperUnipotent_apply₂]
theorem ll_apply_last_last (r : Fin m → x.K) : (ll r).val (LastIndex₄ m) (LastIndex₄ m) = 1 := by simp [lowerUnipotent_apply]

theorem det_upperUnipotent₂ (y : Fin m → x.K) : (uu y).val.det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    rw [upperUnipotent_apply₂, if_pos rfl]
    by_cases ha : a = LastIndex₄ m <;> simp [ha]
  · intro a b (hab : b < a)
    rw [upperUnipotent_apply₂, if_neg hab.ne', zero_add, if_neg]
    rintro rfl
    exact absurd hab (not_lt.2 (Fin.le_last a))

theorem det_lowerUnipotent (r : Fin m → x.K) : (ll r).val.det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    rw [lowerUnipotent_apply, if_pos rfl]
    by_cases ha : a = LastIndex₄ m <;> simp [ha]
  · intro a b (hab : a < b)
    rw [lowerUnipotent_apply, if_neg hab.ne, zero_add, if_neg]
    rintro rfl
    exact absurd hab (not_lt.2 (Fin.le_last b))

theorem snoc_v {y : Fin m → x.K} {B : WithZero (Multiplicative ℤ)} (h : ∀ a, Valued.v (y a) ≤ B) (a : Fin (m + 1)) :
    Valued.v ((Fin.snoc y 0 : Fin (m + 1) → x.K) a) ≤ B := by
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp
  · simpa using h i

theorem JM_uu_of_valuation_le_one {y : Fin m → x.K} (h : ∀ a, Valued.v (y a) ≤ 1) : HasSmallLastRow m c ϖ (uu y) := by
  refine ⟨mem_integralGL_iff_det_unit.2 ⟨fun a b => ?_, by rw [det_upperUnipotent₂, map_one]⟩, fun a ha => ?_⟩
  · rw [upperUnipotent_apply₂]
    refine Valuation.map_add_le _ ?_ ?_
    · split_ifs <;> simp
    · split_ifs
      · exact snoc_v h a
      · simp
  · simp [upperUnipotent_apply₂, Ne.symm ha, ha]

theorem JM_ll_of_valuation_le {r : Fin m → x.K} (h1 : ∀ a, Valued.v (r a) ≤ 1) (h : ∀ a, Valued.v (r a) ≤ Valued.v ((ϖ : x.K) ^ c)) :
    HasSmallLastRow m c ϖ (ll r) := by
  refine ⟨mem_integralGL_iff_det_unit.2 ⟨fun a b => ?_, by rw [det_lowerUnipotent, map_one]⟩, fun a ha => ?_⟩
  · rw [lowerUnipotent_apply]
    refine Valuation.map_add_le _ ?_ ?_
    · split_ifs <;> simp
    · split_ifs
      · exact snoc_v h1 b
      · simp
  · rw [lowerUnipotent_apply, if_neg (Ne.symm ha), if_pos rfl, zero_add]
    exact snoc_v h a

theorem hasSmallLastRow_of_mem_integralLevi (hu : RamanujanSelberg.Unif x.v ϖ) {l : GeneralLinearSucc x m} (hl : l ∈ IntegralLeviSubgroup (x := x) (n := m + 1) m) : HasSmallLastRow m c ϖ l := by
  obtain ⟨h1, h2⟩ := (mem_integralLevi_succ_iff hu).1 hl
  exact ⟨h2, fun a ha => by rw [(isLev_iff.1 h1 a ha).2]; simp⟩

theorem factor (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {g : GeneralLinearSucc x m} (hg : HasSmallLastRow m c ϖ g) :
    ∃ y r : Fin m → x.K, (∀ a, Valued.v (y a) ≤ 1) ∧ (∀ a, Valued.v (r a) ≤ Valued.v ((ϖ : x.K) ^ c)) ∧
      ∃ l ∈ IntegralLeviSubgroup (x := x) (n := m + 1) m, g = uu y * l * ll r := by
  have v1 := hg.last hu hc
  have hne : g.val (LastIndex₄ m) (LastIndex₄ m) ≠ 0 := fun e => by rw [e, map_zero] at v1; exact zero_ne_one v1
  let y : Fin m → x.K := fun a => g.val a.castSucc (LastIndex₄ m) / g.val (LastIndex₄ m) (LastIndex₄ m)
  let r : Fin m → x.K := fun b => g.val (LastIndex₄ m) b.castSucc / g.val (LastIndex₄ m) (LastIndex₄ m)
  have hy : ∀ a, Valued.v (y a) ≤ 1 := fun a => by
    simp only [y, map_div₀, v1, div_one]; exact (mem_integralGL_iff_det_unit.1 hg.1).1 _ _
  have hr : ∀ a, Valued.v (r a) ≤ Valued.v ((ϖ : x.K) ^ c) := fun a => by
    simp only [r, map_div₀, v1, div_one]; exact hg.2 _ (Fin.castSucc_lt_last a).ne
  have hr1 : ∀ a, Valued.v (r a) ≤ 1 := fun a => (hr a).trans (Unif.pow_le hu)
  refine ⟨y, r, hy, hr, (uu y)⁻¹ * g * (ll r)⁻¹, ?_, by group⟩
  refine (mem_integralLevi_succ_iff hu).2 ⟨isLev_iff.2 fun a ha => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Fin.eq_castSucc_of_ne_last ha
    have el : (ll r)⁻¹.val = 1 - lastRowMatrix r := rfl
    have eu : ∀ i j, ((uu y)⁻¹.val * g.val) i j = g.val i j + (Fin.snoc (-y) 0 : Fin (m + 1) → x.K) i * g.val (LastIndex₄ m) j := by
      intro i j
      rw [← upperUnipotent_neg₃, Matrix.mul_apply]
      simp [upperUnipotent_apply₂, add_mul, Finset.sum_add_distrib]
    have e : ∀ i j, (((uu y)⁻¹ * g * (ll r)⁻¹ : GeneralLinearSucc x m)).val i j =
        ((uu y)⁻¹.val * g.val) i j - ((uu y)⁻¹.val * g.val) i (LastIndex₄ m) * (Fin.snoc r 0 : Fin (m + 1) → x.K) j := by
      intro i j
      rw [Units.val_mul, Units.val_mul, el, mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply (N := lastRowMatrix r)]
      simp [lastRowMatrix]
    constructor
    · rw [e, eu]; simp [y, hne]
    · rw [e, eu, eu]
      simp [r]
      field_simp
      ring
  · exact mul_mem (mul_mem (inv_mem (JM_uu_of_valuation_le_one (c := c) (ϖ := ϖ) hy).1) hg.1) (inv_mem (JM_ll_of_valuation_le hr1 hr).1)

def PP (ϖ : x.Kˣ) (g : GeneralLinearSucc x m) : Prop := IsLev m g ∧
  (∀ u ∈ NO (x := x) (n := m + 1) m, g * u * g⁻¹ ∈ NO (x := x) (n := m + 1) m) ∧
  ∀ (e : ℕ) (r : Fin m → x.K), (∀ a, Valued.v (r a) ≤ Valued.v ((ϖ : x.K) ^ e)) →
    ∃ r' : Fin m → x.K, (∀ a, Valued.v (r' a) ≤ Valued.v ((ϖ : x.K) ^ e)) ∧ g⁻¹ * ll r * g = ll r'

theorem PP.mul (hu : RamanujanSelberg.Unif x.v ϖ) {g h : GeneralLinearSucc x m} (hg : PP ϖ g) (hh : PP ϖ h) : PP ϖ (g * h) := by
  refine ⟨(lev_iff_comm hu).2 (mul_mem ((lev_iff_comm hu).1 hg.1) ((lev_iff_comm hu).1 hh.1)), fun u hu' => ?_, fun e r hr => ?_⟩
  · convert hg.2.1 _ (hh.2.1 u hu') using 1; group
  · obtain ⟨r', h1, e1⟩ := hg.2.2 e r hr
    obtain ⟨r'', h2, e2⟩ := hh.2.2 e r' h1
    exact ⟨r'', h2, by rw [← e2, ← e1]; group⟩

theorem PP.of_int (hu : RamanujanSelberg.Unif x.v ϖ) {g : GeneralLinearSucc x m} (hg : IsLev m g) (h1 : ∀ a b, Valued.v (g.val a b) ≤ 1)
    (h2 : Valued.v (g.val (LastIndex₄ m) (LastIndex₄ m)) = 1) : PP ϖ g := by
  refine ⟨hg, fun u hu' => ?_, fun e r hr => ⟨_, fun b => ?_, by rw [mul_assoc, ll_mul_levi_eq_levi_mul_ll hg, inv_mul_cancel_left]⟩⟩
  · obtain ⟨y, hy, rfl⟩ := mem_integralUnipotent_succ_iff.1 hu'
    refine mem_integralUnipotent_succ_iff.2 ⟨_, fun a => ?_, lev_conj' hg y⟩
    rw [act, map_div₀, h2, div_one]
    exact v_sum _ _ fun b _ => by rw [map_mul]; exact mul_le_one' (h1 _ _) (hy b)
  · rw [map_div₀, h2, div_one]
    exact v_sum _ _ fun a _ => by rw [map_mul]; exact (mul_le_of_le_one_right' (h1 _ _)).trans (hr a)

theorem PP.of_integralLevi (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {l : GeneralLinearSucc x m} (hl : l ∈ IntegralLeviSubgroup (x := x) (n := m + 1) m) : PP ϖ l := by
  obtain ⟨h1, h2⟩ := (mem_integralLevi_succ_iff hu).1 hl
  exact PP.of_int hu h1 (mem_integralGL_iff_det_unit.1 h2).1 ((hasSmallLastRow_of_mem_integralLevi (c := c) hu hl).last hu hc)

theorem PP.of_lp (hu : RamanujanSelberg.Unif x.v ϖ) {j : ℕ} (hj : j ≤ m) : PP ϖ (lp j ϖ : GeneralLinearSucc x m) := by
  refine PP.of_int hu (isLev_iff.2 fun a ha => ⟨?_, ?_⟩) (fun a b => ?_) ?_
  · rw [lp_apply, if_neg ha]
  · rw [lp_apply, if_neg (Ne.symm ha)]
  · rw [lp_apply]; split_ifs <;> simp [(Unif.lt_one hu).le]
  · rw [lp_apply, if_pos rfl, if_neg (by simpa using hj)]; simp

theorem PP.pos {g : GeneralLinearSucc x m} (hu : RamanujanSelberg.Unif x.v ϖ) (hg : PP ϖ g) : Pos m ϖ g := by
  refine ⟨hg.1, hg.2.1, fun u hu' => ?_⟩
  have key : ∀ r : Fin m → x.K, (∀ a, Valued.v (r a) ≤ 1) → ll r ∈ NmO (x := x) (n := m + 1) m 0 ϖ := by
    intro r hr
    refine Subgroup.subset_closure ⟨fun a b hab h => ?_, fun a => ?_, fun a b _ hb => ?_⟩
    · rw [lowerUnipotent_apply, if_neg hab, zero_add]
      split_ifs with ha
      · obtain rfl : b = LastIndex₄ m := by
          by_contra hb
          exact h ⟨by simp [ha], lt_iff.2 hb⟩
        simp
      · rfl
    · rw [lowerUnipotent_apply, if_pos rfl]
      by_cases ha : a = LastIndex₄ m <;> simp [ha]
    · rw [pow_zero, map_one, lowerUnipotent_apply]
      refine Valuation.map_add_le _ ?_ ?_
      · split_ifs <;> simp
      · split_ifs
        · exact snoc_v hr b
        · simp
  induction hu' using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨h1, h2, h3⟩ := hy
    have hr : ∀ a : Fin m, Valued.v (y.val (LastIndex₄ m) a.castSucc) ≤ Valued.v ((ϖ : x.K) ^ 0) :=
      fun a => h3 _ _ (by simp) (by simp)
    have ey : y = ll fun a => y.val (LastIndex₄ m) a.castSucc := Units.ext (Matrix.ext fun a b => by
      rw [lowerUnipotent_apply]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, h2]
        by_cases ha : a = LastIndex₄ m <;> simp [ha]
      · rw [if_neg hab, zero_add]
        split_ifs with ha
        · subst ha
          obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last (Ne.symm hab)
          simp
        · exact h1 a b hab fun hh => ha (Fin.ext (by have := a.isLt; simp; omega)))
    obtain ⟨r', hr', e'⟩ := hg.2.2 0 _ hr
    rw [ey, e']
    exact key r' fun a => by simpa using hr' a
  | one => simp
  | mul a b _ _ ha hb => convert mul_mem ha hb using 1; group
  | inv a _ ha => convert inv_mem ha using 1; group
end ArtinGaloisProofs.f42
