import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.SphericalEmbedding
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Mathlib.Data.Matrix.Basis
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
variable {x : LocalCorrespondence.LF} {m n : ℕ}

def ResidueDigitRepresentatives (x : LocalCorrespondence.LF) : Finset x.K := (SymplecticTransfer.exists_reps x.v).choose

abbrev κ (x : LocalCorrespondence.LF) := {r : x.K // r ∈ ResidueDigitRepresentatives x}

def dig (c : κ x) : x.K := c.1

theorem valuation_digit_le_one (c : κ x) : Valued.v (dig c) ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff.1 ((SymplecticTransfer.exists_reps x.v).choose_spec.2.1 c.1 c.2)

theorem eq_of_valuation_digit_sub_lt_one {a b : κ x} (h : Valued.v (dig a - dig b) < 1) : a = b :=
  Subtype.ext ((SymplecticTransfer.exists_reps x.v).choose_spec.2.2.1 a.1 a.2 b.1 b.2 (Valued.toNormedField.norm_lt_one_iff.2 h))

theorem exists_digit_valuation_sub_lt_one {z : x.K} (h : Valued.v z ≤ 1) : ∃ c : κ x, Valued.v (z - dig c) < 1 := by
  obtain ⟨r, hr, e⟩ := (SymplecticTransfer.exists_reps x.v).choose_spec.2.2.2 z (Valued.toNormedField.norm_le_one_iff.2 h)
  exact ⟨⟨r, hr⟩, Valued.toNormedField.norm_lt_one_iff.1 e⟩

def mo (z : x.K) : κ x := if h : Valued.v z ≤ 1 then (exists_digit_valuation_sub_lt_one h).choose else (exists_digit_valuation_sub_lt_one (z := (0 : x.K)) (by simp)).choose

theorem valuation_sub_digit_residue_lt_one {z : x.K} (h : Valued.v z ≤ 1) : Valued.v (z - dig (mo z)) < 1 := by
  rw [mo, dif_pos h]; exact (exists_digit_valuation_sub_lt_one h).choose_spec

instance : Nonempty (κ x) := ⟨mo 0⟩

theorem v_add {a b : x.K} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a + b) ≤ 1 :=
  (Valuation.map_add _ _ _).trans (max_le ha hb)

theorem v_sum {ι : Type} (s : Finset ι) (f : ι → x.K) {r : WithZero (Multiplicative ℤ)}
    (h : ∀ i ∈ s, Valued.v (f i) ≤ r) : Valued.v (∑ i ∈ s, f i) ≤ r := Valued.v.map_sum_le h

theorem v_unif {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {z : x.K} (hz : Valued.v z < 1) : Valued.v (z / ϖ) ≤ 1 := by
  rw [map_div₀, h, div_le_one₀ WithZero.exp_pos]
  exact WithZero.lt_mul_exp_iff_le (by simp) |>.1 (by simpa [← WithZero.exp_add] using hz)

theorem unif_lt {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : Valued.v (ϖ : x.K) < 1 := by
  rw [h, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)

def pm (x : LocalCorrespondence.LF) (s : Equiv.Perm (Fin m)) : GL (Fin m) x.K :=
  ⟨of fun a b => if a = s b then 1 else 0, of fun a b => if a = s⁻¹ b then 1 else 0,
    Matrix.ext fun a b => by simp [mul_apply, one_apply, Equiv.Perm.inv_def, eq_comm],
    Matrix.ext fun a b => by simp [mul_apply, one_apply, Equiv.Perm.inv_def, eq_comm]⟩

theorem permMatrix_mul_apply₇ (s : Equiv.Perm (Fin m)) (M : Matrix (Fin m) (Fin m) x.K) (a b : Fin m) :
    ((pm x s).val * M) a b = M (s⁻¹ a) b := by
  simp [pm, mul_apply, Equiv.Perm.inv_def, ← Equiv.symm_apply_eq]

theorem mul_permMatrix_apply₅ (s : Equiv.Perm (Fin m)) (M : Matrix (Fin m) (Fin m) x.K) (a b : Fin m) :
    (M * (pm x s).val) a b = M a (s b) := by
  simp [pm, Matrix.mul_apply, Equiv.eq_symm_apply, eq_comm]

theorem permMatrixGL_mul₃ (s t : Equiv.Perm (Fin m)) : pm x (s * t) = pm x s * pm x t := Units.ext <| Matrix.ext fun a b => by
  rw [Units.val_mul, permMatrix_mul_apply₇]; simp [pm, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; congr 1

theorem pm_one : pm x (1 : Equiv.Perm (Fin m)) = 1 := Units.ext <| Matrix.ext fun a b => by
  simp [pm, one_apply]; congr 1

def tv (a b : Fin m) (c : x.K) : GL (Fin m) x.K :=
  if h : a = b then 1 else
  ⟨transvection a b c, transvection a b (-c), by rw [transvection_mul_transvection_same a b h]; simp,
    by rw [transvection_mul_transvection_same a b h]; simp⟩

theorem transvectionGL_val₂ {a b : Fin m} (h : a ≠ b) (c : x.K) : (tv a b c).val = transvection a b c := by rw [tv, dif_neg h]

theorem transvectionGL_apply {a b : Fin m} (h : a ≠ b) (c : x.K) (p q : Fin m) :
    (tv a b c).val p q = (if p = q then 1 else 0) + if p = a ∧ q = b then c else 0 := by
  rw [transvectionGL_val₂ h]; simp [transvection, Matrix.add_apply, one_apply, Matrix.single, eq_comm]

def rw0 (u : Fin m → x.K) : GL (Fin (m + 1)) x.K :=
  ⟨of fun a b => Fin.cases ((Fin.cons 1 u : Fin (m + 1) → x.K) b) (fun a' => if a'.succ = b then 1 else 0) a,
   of fun a b => Fin.cases ((Fin.cons 1 (-u) : Fin (m + 1) → x.K) b) (fun a' => if a'.succ = b then 1 else 0) a,
    Matrix.ext fun a b => by
      cases a using Fin.cases <;> cases b using Fin.cases <;> simp [mul_apply, one_apply, Fin.sum_univ_succ, eq_comm],
    Matrix.ext fun a b => by
      cases a using Fin.cases <;> cases b using Fin.cases <;> simp [mul_apply, one_apply, Fin.sum_univ_succ, eq_comm]⟩

theorem firstRowUnipotent_zero_succ (u : Fin m → x.K) (j : Fin m) : (rw0 u).val 0 j.succ = u j := by simp [rw0]

theorem firstRowUnipotent_succ (u : Fin m → x.K) (a : Fin m) (b : Fin (m + 1)) :
    (rw0 u).val a.succ b = if a.succ = b then 1 else 0 := by simp [rw0]

theorem firstRowUnipotent_diag (u : Fin m → x.K) (a : Fin (m + 1)) : (rw0 u).val a a = 1 := by
  cases a using Fin.cases <;> simp [rw0]

theorem firstRowUnipotent_add (u w : Fin m → x.K) : rw0 (u + w) = rw0 u * rw0 w := Units.ext <| Matrix.ext fun a b => by
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp [rw0, mul_apply, Fin.sum_univ_succ, eq_comm, add_comm]

def inc (x : LocalCorrespondence.LF) (f : Fin m → Fin n) : Matrix (Fin n) (Fin m) x.K := of fun a b => if a = f b then 1 else 0

theorem inc_inc {f : Fin m → Fin n} (hf : Function.Injective f) : (inc x f)ᵀ * inc x f = (1 : Matrix (Fin m) (Fin m) x.K) :=
  Matrix.ext fun a b => by simp [inc, mul_apply, one_apply, hf.eq_iff, eq_comm]

def matrixExtendByIdentity (f : Fin m → Fin n) (M : Matrix (Fin m) (Fin m) x.K) : Matrix (Fin n) (Fin n) x.K :=
  1 + inc x f * (M - 1) * (inc x f)ᵀ

theorem matrixExtendByIdentity_mul {f : Fin m → Fin n} (hf : Function.Injective f) (M N : Matrix (Fin m) (Fin m) x.K) :
    matrixExtendByIdentity f (M * N) = matrixExtendByIdentity f M * matrixExtendByIdentity f N := by
  have e : inc x f * (M - 1) * (inc x f)ᵀ * (inc x f * (N - 1) * (inc x f)ᵀ) = inc x f * ((M - 1) * (N - 1)) * (inc x f)ᵀ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (inc x f)ᵀ (inc x f), inc_inc hf, Matrix.one_mul]
  rw [matrixExtendByIdentity, matrixExtendByIdentity, matrixExtendByIdentity, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, e,
    show M * N - 1 = (M - 1) + (N - 1) + (M - 1) * (N - 1) by noncomm_ring]
  simp only [Matrix.mul_add, Matrix.add_mul]; abel

def emb (f : Fin m ↪ Fin n) : GL (Fin m) x.K →* GL (Fin n) x.K :=
  Units.map { toFun := matrixExtendByIdentity f, map_one' := by simp [matrixExtendByIdentity], map_mul' := matrixExtendByIdentity_mul f.injective }

theorem emb_val (f : Fin m ↪ Fin n) (g : GL (Fin m) x.K) : (emb f g).val = matrixExtendByIdentity f g.val := rfl

theorem emb_in (f : Fin m ↪ Fin n) (g : GL (Fin m) x.K) (a b : Fin m) : (emb f g).val (f a) (f b) = g.val a b := by
  simp [emb_val, matrixExtendByIdentity, inc, mul_apply, one_apply]

theorem emb_out (f : Fin m ↪ Fin n) (g : GL (Fin m) x.K) (a b : Fin n) (h : ¬ ((∃ i, f i = a) ∧ ∃ j, f j = b)) :
    (emb f g).val a b = (1 : Matrix (Fin n) (Fin n) x.K) a b := by
  simp only [emb_val, matrixExtendByIdentity, Matrix.add_apply, add_eq_left, mul_apply, inc, transpose_apply, of_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hb : b = f j
  · rw [Finset.sum_eq_zero fun i _ => ?_, zero_mul]
    rw [if_neg fun ha => h ⟨⟨i, ha.symm⟩, j, hb.symm⟩, zero_mul]
  · rw [if_neg hb, mul_zero]

end ArtinGaloisProofs.BorelFunctionalGoodOrdering
