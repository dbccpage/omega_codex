import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.PrincipalSeriesPairs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.ContractingOperator
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.DoubleCosetSums
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}
abbrev GeneralLinearSucc (x : LocalCorrespondence.LF) (m : ℕ) : Type := GL (Fin (m + 1)) x.K
abbrev LastIndex₄ (m : ℕ) : Fin (m + 1) := Fin.last m

theorem lt_iff {a : Fin (m + 1)} : a.val < m ↔ a ≠ LastIndex₄ m := by
  rw [Ne, Fin.ext_iff, Fin.val_last]; omega

theorem isLev_iff {g : GeneralLinearSucc x m} : IsLev m g ↔ ∀ a, a ≠ LastIndex₄ m → g.val a (LastIndex₄ m) = 0 ∧ g.val (LastIndex₄ m) a = 0 := by
  constructor
  · intro h a ha
    exact ⟨h _ _ ⟨fun _ => by simp, fun _ => lt_iff.2 ha⟩, h _ _ ⟨fun hh => absurd hh (by simp), fun hh => absurd (lt_iff.2 ha) hh⟩⟩
  · intro h a b hab
    by_cases ha : a = LastIndex₄ m
    · subst ha
      by_cases hb : b = LastIndex₄ m
      · subst hb; simp at hab
      · exact (h b hb).2
    · by_cases hb : b = LastIndex₄ m
      · subst hb; exact (h a ha).1
      · exact absurd (hab.1 (lt_iff.2 ha)) (not_not.2 (lt_iff.2 hb))

theorem secondBlockDet_eq_last_entry (g : GeneralLinearSucc x m) : secondBlockDet m g = g.val (LastIndex₄ m) (LastIndex₄ m) := by
  have : Subsingleton {a : Fin (m + 1) // m ≤ a.val} := ⟨fun a b => Subtype.ext (Fin.ext (by
    have := a.1.isLt; have := b.1.isLt; have := a.2; have := b.2; omega))⟩
  rw [secondBlockDet, det_eq_elem_of_subsingleton _ ⟨LastIndex₄ m, by simp⟩]
  rfl

theorem v_sum {ι : Type} (s : Finset ι) (f : ι → x.K) {b : WithZero (Multiplicative ℤ)} (h : ∀ i ∈ s, Valued.v (f i) ≤ b) :
    Valued.v (∑ i ∈ s, f i) ≤ b := Valuation.map_sum_le _ h

theorem mem_integralGL_iff_det_unit {g : GeneralLinearSucc x m} : g ∈ RamanujanSelberg.KO x.v (m + 1) ↔ (∀ a b, Valued.v (g.val a b) ≤ 1) ∧ Valued.v g.val.det = 1 := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, SymplecticTransfer.mem_integralGL_iff_norm_det]
  refine and_congr (forall₂_congr fun a b => Valued.toNormedField.norm_le_one_iff) ?_
  rw [le_antisymm_iff (a := ‖_‖), le_antisymm_iff (a := Valued.v g.val.det)]
  exact and_congr Valued.toNormedField.norm_le_one_iff Valued.toNormedField.one_le_norm_iff

theorem Unif.ne_one (h : RamanujanSelberg.Unif x.v ϖ) : (ϖ : x.K) ≠ 1 := fun e => by
  have : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) := h
  rw [e, map_one, eq_comm, ← WithZero.exp_zero, WithZero.exp_inj] at this
  omega

theorem Unif.lt_one (h : RamanujanSelberg.Unif x.v ϖ) : Valued.v (ϖ : x.K) < 1 := by
  have : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) := h
  rw [this, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem Unif.pow_lt (h : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) : Valued.v ((ϖ : x.K) ^ c) < 1 := by
  rw [map_pow]
  exact pow_lt_one₀ zero_le' (Unif.lt_one h) (by omega)

theorem Unif.pow_le (h : RamanujanSelberg.Unif x.v ϖ) : Valued.v ((ϖ : x.K) ^ c) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le' (Unif.lt_one h).le

theorem diag_apply (d : Fin (m + 1) → x.Kˣ) (a b : Fin (m + 1)) :
    (diagonalGL₂ d : GeneralLinearSucc x m).val a b = if a = b then (d a : x.K) else 0 := Matrix.diagonal_apply (d := fun a => (d a : x.K)) a b

theorem lp_apply (j : ℕ) (a b : Fin (m + 1)) :
    (lp j ϖ : GeneralLinearSucc x m).val a b = if a = b then (if a.val < j then (ϖ : x.K) else 1) else 0 := by
  rw [ArtinGalois.CyclicBaseChangeInputs.lp, diag_apply]; split_ifs <;> simp

theorem lev_iff_comm (h : RamanujanSelberg.Unif x.v ϖ) {g : GeneralLinearSucc x m} : IsLev m g ↔ g ∈ Subgroup.centralizer {(lp m ϖ : GeneralLinearSucc x m)} := by
  have eL : ∀ a b, ((lp m ϖ : GeneralLinearSucc x m).val * g.val) a b = (if a.val < m then (ϖ : x.K) else 1) * g.val a b := fun a b => by
    rw [ArtinGalois.CyclicBaseChangeInputs.lp, show (diagonalGL₂ (fun a : Fin (m+1) => if a.val < m then ϖ else 1) : GeneralLinearSucc x m).val = Matrix.diagonal _ from rfl,
      Matrix.diagonal_mul]
    split_ifs <;> simp [*]
  have eR : ∀ a b, (g.val * (lp m ϖ : GeneralLinearSucc x m).val) a b = g.val a b * (if b.val < m then (ϖ : x.K) else 1) := fun a b => by
    rw [ArtinGalois.CyclicBaseChangeInputs.lp, show (diagonalGL₂ (fun a : Fin (m+1) => if a.val < m then ϖ else 1) : GeneralLinearSucc x m).val = Matrix.diagonal _ from rfl,
      Matrix.mul_diagonal]
    split_ifs <;> simp [*]
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [Units.val_mul, Units.val_mul, eL, eR]
    by_cases hab : (a.val < m ↔ ¬ b.val < m)
    · simp [hg a b hab]
    · have : (a.val < m ↔ b.val < m) := by tauto
      simp only [this]; ring
  · intro hg a b hab
    have e := congrArg (fun y : GeneralLinearSucc x m => y.val a b) hg
    simp only [Units.val_mul, eL, eR] at e
    have h1 : (ϖ : x.K) - 1 ≠ 0 := sub_ne_zero.2 (Unif.ne_one h)
    by_cases ha : a.val < m
    · have hb := hab.1 ha
      rw [if_pos ha, if_neg hb, mul_one] at e
      have : ((ϖ : x.K) - 1) * g.val a b = 0 := by linear_combination -e
      exact (mul_eq_zero.1 this).resolve_left h1
    · have hb : b.val < m := by tauto
      rw [if_neg ha, if_pos hb, one_mul] at e
      have : ((ϖ : x.K) - 1) * g.val a b = 0 := by linear_combination e
      exact (mul_eq_zero.1 this).resolve_left h1

theorem mem_integralLevi_succ_iff (h : RamanujanSelberg.Unif x.v ϖ) {l : GeneralLinearSucc x m} : l ∈ IntegralLeviSubgroup (x := x) (n := m + 1) m ↔ IsLev m l ∧ l ∈ RamanujanSelberg.KO x.v (m + 1) := by
  refine ⟨fun hl => ?_, fun hl => Subgroup.subset_closure hl⟩
  have : IntegralLeviSubgroup (x := x) (n := m + 1) m ≤ Subgroup.centralizer {(lp m ϖ : GeneralLinearSucc x m)} ⊓ RamanujanSelberg.KO x.v (m + 1) :=
    (Subgroup.closure_le _).2 fun g hg => ⟨(lev_iff_comm h).1 hg.1, hg.2⟩
  exact ⟨(lev_iff_comm h).2 (this hl).1, (this hl).2⟩

def uu (y : Fin m → x.K) : GeneralLinearSucc x m := RamanujanSelberg.uni (fun p : RamanujanSelberg.Blk (m + 1) m => y ⟨p.1.1.val, p.2.1⟩)

theorem blk_pos' (z : RamanujanSelberg.Blk (m + 1) m → x.K) {a b : Fin (m + 1)} (h : a.val < m ∧ m ≤ b.val) :
    RamanujanSelberg.blk z a b = z ⟨(a, b), h⟩ := dif_pos h
theorem blk_neg' (z : RamanujanSelberg.Blk (m + 1) m → x.K) {a b : Fin (m + 1)} (h : ¬ (a.val < m ∧ m ≤ b.val)) :
    RamanujanSelberg.blk z a b = 0 := dif_neg h

theorem upperUnipotent_apply₂ (y : Fin m → x.K) (a b : Fin (m + 1)) :
    (uu y).val a b = (if a = b then 1 else 0) + if b = LastIndex₄ m then (Fin.snoc y 0 : Fin (m + 1) → x.K) a else 0 := by
  show (1 + RamanujanSelberg.blk _ : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) a b = _
  rw [Matrix.add_apply, Matrix.one_apply]
  congr 1
  by_cases hb : b = LastIndex₄ m
  · subst hb
    rw [if_pos rfl]
    by_cases ha : a = LastIndex₄ m
    · subst ha; rw [blk_neg']
      · simp [Fin.snoc]
      · simp
    · rw [blk_pos' _ ⟨lt_iff.2 ha, by simp⟩, Fin.snoc, dif_pos (lt_iff.2 ha), cast_eq]
      rfl
  · rw [if_neg hb, blk_neg']
    rintro ⟨-, h2⟩; exact absurd (lt_iff.2 hb) (by omega)

theorem upperUnipotent_add₃ (y z : Fin m → x.K) : uu (y + z) = uu y * uu z := (RamanujanSelberg.UnipotentHeckeOperator.uni_add (fun p : RamanujanSelberg.Blk (m + 1) m => y ⟨p.1.1.val, p.2.1⟩) _).symm

theorem upperUnipotent_zero₅ : uu (0 : Fin m → x.K) = 1 := by
  have := upperUnipotent_add₃ (x := x) (m := m) 0 0
  rw [add_zero, eq_comm, mul_eq_left] at this
  exact this

theorem upperUnipotent_neg₃ (y : Fin m → x.K) : uu (-y) = (uu y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← upperUnipotent_add₃, neg_add_cancel, upperUnipotent_zero₅])

theorem blockUnipotent_eq_upperUnipotent (u : RamanujanSelberg.Blk (m + 1) m → x.K) :
    RamanujanSelberg.uni u = uu fun a => u ⟨(a.castSucc, LastIndex₄ m), ⟨a.isLt, by simp⟩⟩ := by
  refine congrArg RamanujanSelberg.uni (funext fun p => congrArg u (Subtype.ext (Prod.ext rfl (Fin.ext ?_))))
  show p.1.2.val = m
  have := p.1.2.isLt; have := p.2.2; omega

theorem uu_injective {y z : Fin m → x.K} (h : uu y = uu z) : y = z := by
  funext a
  have e := congrArg (fun g : GeneralLinearSucc x m => g.val a.castSucc (LastIndex₄ m)) h
  simpa [upperUnipotent_apply₂, Fin.snoc_castSucc, (Fin.castSucc_lt_last a).ne] using e

theorem mem_integralUnipotent_succ_iff {g : GeneralLinearSucc x m} : g ∈ NO (x := x) (n := m + 1) m ↔ ∃ y : Fin m → x.K, (∀ a, Valued.v (y a) ≤ 1) ∧ g = uu y := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨u, hu, rfl⟩ := hg
      exact ⟨_, fun a => hu _, blockUnipotent_eq_upperUnipotent u⟩
    | one => exact ⟨0, fun a => by simp, upperUnipotent_zero₅.symm⟩
    | mul a b _ _ ha hb =>
      obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨z, hz, rfl⟩ := hb
      exact ⟨y + z, fun i => Valuation.map_add_le _ (hy i) (hz i), (upperUnipotent_add₃ y z).symm⟩
    | inv a _ ha =>
      obtain ⟨y, hy, rfl⟩ := ha
      exact ⟨-y, fun i => by rw [Pi.neg_apply, Valuation.map_neg]; exact hy i, (upperUnipotent_neg₃ y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact Subgroup.subset_closure ⟨_, fun p => hy _, rfl⟩

def act (g : GeneralLinearSucc x m) (y : Fin m → x.K) : Fin m → x.K :=
  fun a => (∑ b, g.val a.castSucc (Fin.castSucc b) * y b) / g.val (LastIndex₄ m) (LastIndex₄ m)

theorem lev_last_ne {g : GeneralLinearSucc x m} (hg : IsLev m g) : g.val (LastIndex₄ m) (LastIndex₄ m) ≠ 0 := fun h => by
  have : g.val.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (LastIndex₄ m) fun b => by
    by_cases hb : b = LastIndex₄ m
    · rw [hb]; exact h
    · exact (isLev_iff.1 hg b hb).2
  exact (g.isUnit.map (Matrix.detMonoidHom)).ne_zero this

theorem lev_conj {g : GeneralLinearSucc x m} (hg : IsLev m g) (y : Fin m → x.K) : g * uu y = uu (act g y) * g := by
  have hL := lev_last_ne hg
  have hg' := isLev_iff.1 hg
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp only [Units.val_mul, Matrix.mul_apply, upperUnipotent_apply₂, mul_add, add_mul, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  by_cases hb : b = LastIndex₄ m
  · subst hb
    simp only [if_true]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, mul_zero, add_zero]
    simp only [Fin.snoc_castSucc]
    by_cases ha : a = LastIndex₄ m
    · subst ha
      simp [fun b : Fin m => (hg' b.castSucc (Fin.castSucc_lt_last b).ne).2]
    · obtain ⟨a, rfl⟩ := Fin.eq_castSucc_of_ne_last ha
      rw [Fin.snoc_castSucc, act, div_mul_cancel₀ _ hL]
  · simp [hb, (hg' b hb).2]

theorem lev_conj' {g : GeneralLinearSucc x m} (hg : IsLev m g) (y : Fin m → x.K) : g * uu y * g⁻¹ = uu (act g y) := by
  rw [lev_conj hg, mul_inv_cancel_right]

def lastRowMatrix (r : Fin m → x.K) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K :=
  Matrix.of fun a b => if a = LastIndex₄ m then (Fin.snoc r 0 : Fin (m + 1) → x.K) b else 0

theorem lastRowMatrix_mul (r s : Fin m → x.K) : lastRowMatrix r * lastRowMatrix s = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro d _
  by_cases hd : d = LastIndex₄ m
  · subst hd; simp [lastRowMatrix]
  · simp [lastRowMatrix, hd]

def ll (r : Fin m → x.K) : GeneralLinearSucc x m :=
  ⟨1 + lastRowMatrix r, 1 - lastRowMatrix r, by simp [add_mul, mul_sub, lastRowMatrix_mul], by simp [sub_mul, mul_add, lastRowMatrix_mul]⟩

theorem lowerUnipotent_apply (r : Fin m → x.K) (a b : Fin (m + 1)) :
    (ll r).val a b = (if a = b then 1 else 0) + if a = LastIndex₄ m then (Fin.snoc r 0 : Fin (m + 1) → x.K) b else 0 := by
  show (1 + lastRowMatrix r : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) a b = _
  simp [lastRowMatrix, Matrix.one_apply]

theorem ll_mul_levi_eq_levi_mul_ll {g : GeneralLinearSucc x m} (hg : IsLev m g) (r : Fin m → x.K) :
    ll r * g = g * ll fun b : Fin m => (∑ a : Fin m, r a * g.val a.castSucc b.castSucc) / g.val (LastIndex₄ m) (LastIndex₄ m) := by
  have hL := lev_last_ne hg
  have hg' := isLev_iff.1 hg
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp only [Units.val_mul, Matrix.mul_apply, lowerUnipotent_apply, mul_add, add_mul, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  by_cases ha : a = LastIndex₄ m
  · subst ha
    simp only [if_true]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, zero_mul, add_zero]
    simp only [Fin.snoc_castSucc]
    by_cases hb : b = LastIndex₄ m
    · subst hb
      simp [fun a : Fin m => (hg' a.castSucc (Fin.castSucc_lt_last a).ne).1]
    · obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last hb
      rw [Fin.snoc_castSucc, mul_div_cancel₀ _ hL]
  · simp [ha, (hg' a ha).1]
end ArtinGaloisProofs.f42
