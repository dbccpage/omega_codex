import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Space
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Whittaker Rapid ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Level
variable (κ : ArchimedeanType) {N : ℕ} {f : ℍ → ℂ}

def U (x : ℤ) : SL(2, ℤ) := sl 1 x 0 1 (by simp)
def L (x : ℤ) : SL(2, ℤ) := sl 1 0 x 1 (by simp)
@[simp] lemma U_val (x : ℤ) : (U x).1 = !![1, x; 0, 1] := rfl
@[simp] lemma L_val (x : ℤ) : (L x).1 = !![1, 0; x, 1] := rfl
lemma U_add (x y : ℤ) : U (x + y) = U x * U y := Subtype.ext (by simp [add_comm])
lemma L_add (x y : ℤ) : L (x + y) = L x * L y := Subtype.ext (by simp)
lemma zq_U_eq_up (x : ℤ) : zq (U x) = up x := by simp [U, zq_sl_eq_matrix, up]
lemma ratCastSL_lowerUnipotent (x : ℤ) : zq (L x) = !![1, 0; (x : ℚ), 1] := by simp [L, zq_sl_eq_matrix]
lemma mul_mem' {G : Type*} [Group G] {H : Subgroup G} {φ : ℤ → G} (hφ : ∀ x y, φ (x + y) = φ x * φ y) {n : ℤ} (hn : φ n ∈ H)
    (x : ℤ) : φ (n * x) ∈ H := by
  induction x using Int.induction_on with
  | zero => have := hφ 0 n; rw [zero_add] at this; rw [mul_zero, ← H.mul_mem_cancel_right hn, ← this]; exact hn
  | succ i ih => rw [mul_add, mul_one, hφ]; exact H.mul_mem ih hn
  | pred i ih => rw [← H.mul_mem_cancel_right hn, ← hφ]; convert ih using 2; ring
lemma det' (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.det_coe

lemma exists_shift {a c : ℤ} (h : IsCoprime a c) {M : ℕ} (hM : 0 < M) : ∃ x, IsCoprime (a + x * c) M := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨u, v, e⟩ := h
    exact ⟨0, u, 0, by linear_combination e⟩
  obtain ⟨p, hp, pp, e⟩ := Nat.forall_exists_prime_gt_and_zmodEq M (q := c.natAbs) (a := a) (by simpa) (by simpa using h.abs_right)
  obtain ⟨x, hx⟩ := Int.natAbs_dvd.1 e.symm.dvd
  refine ⟨x, ?_⟩
  rw [show a + x * c = p by linear_combination -hx, Nat.isCoprime_iff_coprime, pp.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt hM hp

lemma fricke_wohlfahrt {H : Subgroup SL(2, ℤ)} {M : ℕ} (hM : 0 < M) (h : Γ(M) ≤ H) (hU : U 1 ∈ H) (hL : L N ∈ H) : Gamma1 N ≤ H := by
  have hU' (x : ℤ) : U x ∈ H := by simpa using mul_mem' U_add hU x
  have hL' := mul_mem' L_add hL
  have key : ∀ γ ∈ Gamma1 N, IsCoprime (γ 0 0) M → γ ∈ H := by
    rintro γ hγ ⟨a', m, e⟩
    rw [Gamma1_mem] at hγ
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hγ.2.2
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 0 - 1) N).1 (by simp [hγ.1])
    have hδ := H.mul_mem (H.mul_mem (H.mul_mem (hL' (a' * (c - 1))) (hU' r)) hL) (hU' (a' * (γ 0 1 - r)))
    rw [← H.mul_mem_cancel_right (H.inv_mem hδ)]
    refine h ?_
    rw [Gamma_mem', map_mul, map_inv, mul_inv_eq_one]
    have e1 := congrArg (Int.cast : ℤ → ZMod M) e
    have e2 := congrArg (Int.cast : ℤ → ZMod M) (det' γ)
    have e3 := congrArg (Int.cast : ℤ → ZMod M) hc
    have e4 := congrArg (Int.cast : ℤ → ZMod M) hr
    simp at e1 e2 e3 e4
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> grind
  intro γ hγ
  obtain ⟨x, hx⟩ := exists_shift (a := γ 0 0) (c := γ 1 0) ⟨γ 1 1, -γ 0 1, by linear_combination det' γ⟩ hM
  rw [← H.mul_mem_cancel_left (hU' x)]
  refine key _ (mul_mem (by simp [Gamma1_mem]) hγ) ?_
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hx

def stab (f : ℍ → ℂ) : Subgroup SL(2, ℤ) where
  carrier := {γ | f ∣[κ.k] γ = f}
  one_mem' := SlashAction.slash_one _ _
  mul_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [SlashAction.slash_mul, ha, hb]
  inv_mem' {a} (ha : _ = _) := show _ = _ by
    conv_lhs => rw [← ha, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
lemma mem_stab {γ : SL(2, ℤ)} : γ ∈ stab κ f ↔ f ∣[κ.k] γ = f := Iff.rfl

lemma fix_Gamma1 (hf : f ∈ V κ) (h1 : act κ f (up 1) = f) (h2 : act κ f !![1, 0; N, 1] = f) : Fix κ (Gamma1 N) f := by
  obtain ⟨-, -, M, hM, h⟩ := (Space.inV_iff κ).1 hf
  refine fricke_wohlfahrt (H := stab κ f) hM h ?_ ?_
  · rw [mem_stab, ← act_ratCastSL_eq_slash, zq_U_eq_up]; simpa using h1
  · rw [mem_stab, ← act_ratCastSL_eq_slash, ratCastSL_lowerUnipotent]; simpa using h2

def Mod (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop := ∀ γ ∈ Gamma0 N, f ∣[κ.k] γ = χ (γ 1 1) • f
lemma Mod.fix {χ : DirichletCharacter ℂ N} (h : Mod κ χ f) : Fix κ (Gamma1 N) f := fun γ hγ => by
  rw [h γ (Gamma1_in_Gamma0 N hγ), ((Gamma1_mem N γ).1 hγ).2.1]; simp
lemma exists_rep (a : ZMod N) : ∃ γ ∈ Gamma0 N, IsUnit a → (γ 1 1 : ZMod N) = a := by
  by_cases ha : IsUnit a
  · obtain ⟨d, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨x, y, e⟩ := (ZMod.coe_int_isUnit_iff_isCoprime d N).1 ha
    exact ⟨sl y (-x) N d (by linear_combination e), by rw [Gamma0_mem]; simp, fun _ => by simp⟩
  · exact ⟨1, one_mem _, fun h => (ha h).elim⟩
def rep (a : ZMod N) : SL(2, ℤ) := (exists_rep a).choose
lemma rep_mem (a : ZMod N) : rep a ∈ Gamma0 N := (exists_rep a).choose_spec.1
lemma rep_val {a : ZMod N} (ha : IsUnit a) : (rep a 1 1 : ZMod N) = a := (exists_rep a).choose_spec.2 ha
lemma mul_diag {γ : SL(2, ℤ)} (h : γ ∈ Gamma0 N) : (γ 0 0 : ZMod N) * γ 1 1 = 1 := by
  have e := congrArg (Int.cast : ℤ → ZMod N) (det' γ)
  simpa [Gamma0_mem.1 h] using e
lemma slash_congr (hf : Fix κ (Gamma1 N) f) {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (hδ : δ ∈ Gamma0 N)
    (e : (γ 1 1 : ZMod N) = δ 1 1) : f ∣[κ.k] γ = f ∣[κ.k] δ := by
  rw [← inv_mul_cancel_right γ δ, SlashAction.slash_mul, hf]
  have := mul_diag hγ
  have := mul_diag hδ
  rw [Gamma0_mem] at hγ hδ
  simp [Gamma1_mem, Matrix.mul_apply, Matrix.adjugate_fin_two, hγ, hδ]
  grind

variable [NeZero N] (χ ψ : DirichletCharacter ℂ N)
def proj : (ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ) := ∑ a : ZMod N, χ⁻¹ a • actLinearMap₅ κ (g := zq (rep a)) (by simp)
lemma proj_apply : proj κ χ f = ∑ a : ZMod N, χ⁻¹ a • f ∣[κ.k] rep a := by simp [proj, act_ratCastSL_eq_slash]
lemma proj_mem (hf : f ∈ V κ) : proj κ χ f ∈ V κ := by
  rw [proj_apply]; exact sum_mem fun a _ => Submodule.smul_mem _ _ (Space.slash_mem κ _ hf)
lemma proj_mod (hf : Fix κ (Gamma1 N) f) : Mod κ χ (proj κ χ f) := fun γ hγ => by
  obtain ⟨u, hu⟩ : IsUnit (γ 1 1 : ZMod N) := .of_mul_eq_one_right _ (mul_diag hγ)
  rw [proj_apply, SlashAction.sum_slash, Finset.smul_sum, ← hu]
  refine Fintype.sum_bijective _ u.mulRight_bijective _ _ fun a => ?_
  rw [ModularForm.SL_smul_slash, smul_smul, map_mul, mul_left_comm, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe,
    mul_one]
  by_cases ha : IsUnit a
  · rw [← SlashAction.slash_mul, slash_congr κ hf (mul_mem (rep_mem a) hγ) (rep_mem (a * u.1))]
    rw [rep_val (ha.mul u.isUnit), hu]
    simp [Matrix.mul_apply, rep_val ha, Gamma0_mem.1 (rep_mem a)]
  · simp [MulChar.map_nonunit _ ha]
lemma sum_proj (hf : Fix κ (Gamma1 N) f) : ∑ χ : DirichletCharacter ℂ N, proj κ χ f = (N.totient : ℂ) • f := by
  simp only [proj_apply]
  rw [Finset.sum_comm]
  have (a : ZMod N) : ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a = if a = 1 then (N.totient : ℂ) else 0 := by
    rw [← DirichletCharacter.sum_characters_eq]; exact Equiv.sum_comp (Equiv.inv _) fun χ : DirichletCharacter ℂ N => χ a
  simp only [← Finset.sum_smul, this, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [slash_congr κ hf (rep_mem 1) (one_mem _) (by simp [rep_val]), SlashAction.slash_one]
lemma proj_of_mod (h : Mod κ ψ f) : proj κ χ f = (if ψ = χ then (N.totient : ℂ) else 0) • f := by
  have (a : ZMod N) : χ⁻¹ a • f ∣[κ.k] rep a = (χ⁻¹ * ψ) a • f := by
    by_cases ha : IsUnit a
    · rw [h _ (rep_mem a), rep_val ha, smul_smul, MulChar.mul_apply]
    · simp [MulChar.map_nonunit _ ha]
  simp only [proj_apply, this, ← Finset.sum_smul]
  split_ifs with e
  · rw [e, inv_mul_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · rw [MulChar.sum_eq_zero_of_ne_one (by rw [Ne, inv_mul_eq_one]; exact Ne.symm e)]

end GeneralLinearForms.ClassicalNewforms.Level
