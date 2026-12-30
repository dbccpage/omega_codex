import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
set_option autoImplicit false
open scoped NumberField Pointwise
open IsDedekindDomain

noncomputable section
namespace ArtinGaloisProofs.DihedralFieldConstruction
open ArtinGalois.Data

lemma sq_sq (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ CharactersWithLocalConditions.Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ CharactersWithLocalConditions.Qb a) two_pos)

lemma sq_ne {a : ℚ} (ha : a ≠ 0) : ArtinGalois.Data.sq a ≠ 0 := by
  intro h; have := sq_sq a; rw [h] at this; simp at this; exact ha (by exact_mod_cast this.symm)

lemma g_sq (a : ℚ) (g : CharactersWithLocalConditions.G) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
  rw [← map_pow, sq_sq]; exact g.commutes a

lemma quad_val (a : ℚ) (g : CharactersWithLocalConditions.G) : quad a g = 1 ∨ quad a g = -1 := by
  unfold quad; split_ifs <;> simp

lemma quad_eq_one {a : ℚ} {g : CharactersWithLocalConditions.G} : quad a g = 1 ↔ g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  unfold quad; split_ifs with h <;> simp [h]

lemma quad_eq_neg {a : ℚ} (ha : a ≠ 0) {g : CharactersWithLocalConditions.G} : quad a g = -1 ↔ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  unfold quad; split_ifs with h
  · simp only [false_iff]
    intro h'; rw [h] at h'
    have : (2 : CharactersWithLocalConditions.Qb) * ArtinGalois.Data.sq a = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h2 | h2
    · norm_num at h2
    · exact sq_ne ha h2
  · simp only [true_iff]; exact (g_sq a g).resolve_left h

lemma quad_mul {a : ℚ} (ha : a ≠ 0) (g h : CharactersWithLocalConditions.G) : quad a (g * h) = quad a g * quad a h := by
  rcases g_sq a h with e | e <;> rcases g_sq a g with f | f
  · rw [quad_eq_one.2 (by rw [AlgEquiv.mul_apply, e, f]), quad_eq_one.2 f, quad_eq_one.2 e]; rfl
  · rw [(quad_eq_neg ha).2 (by rw [AlgEquiv.mul_apply, e, f]), (quad_eq_neg ha).2 f, quad_eq_one.2 e]; rfl
  · rw [(quad_eq_neg ha).2 (by rw [AlgEquiv.mul_apply, e, map_neg, f]), quad_eq_one.2 f, (quad_eq_neg ha).2 e]; rfl
  · rw [quad_eq_one.2 (by rw [AlgEquiv.mul_apply, e, map_neg, f, neg_neg]), (quad_eq_neg ha).2 f,
      (quad_eq_neg ha).2 e]; rfl

lemma sq_mem (a : ℚ) : ArtinGalois.Data.sq a ∈ sqrtF a := IntermediateField.subset_adjoin ℚ {ArtinGalois.Data.sq a} rfl

lemma mem_Gal_sqrt {a : ℚ} {g : CharactersWithLocalConditions.G} : g ∈ CharactersWithLocalConditions.Gal (sqrtF a) ↔ g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a :=
  CharactersWithLocalConditions.mem_Gal_adjoin

lemma fix_sq {l : ℕ} (hl : l % 4 = 1) {P : Ideal CharactersWithLocalConditions.Zb} [hP : P.IsPrime] (hlP : (l : CharactersWithLocalConditions.Zb) ∉ P)
    {g : CharactersWithLocalConditions.G} (hg : g ∈ CharactersWithLocalConditions.Ine P) : g (ArtinGalois.Data.sq (l : ℚ)) = ArtinGalois.Data.sq (l : ℚ) := by
  set y := ArtinGalois.Data.sq (l : ℚ)
  have hy2 : y ^ 2 = (l : CharactersWithLocalConditions.Qb) := by rw [sq_sq]; simp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l = 4 * m + 1 := ⟨l / 4, by omega⟩
  have hyI : IsIntegral ℤ y := ⟨Polynomial.X ^ 2 - Polynomial.C (l : ℤ),
    Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hy2]⟩
  have hxI : IsIntegral ℤ ((1 + y) / 2) := ⟨Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (m : ℤ), by
      have : (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (m : ℤ)) =
        Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (m : ℤ)) := by ring
      rw [this]; exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X_add_C]; norm_num), by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      have : (l : CharactersWithLocalConditions.Qb) = 4 * m + 1 := by rw [hm]; push_cast; ring
      rw [show ((1 + y) / 2) ^ 2 = (1 + 2 * y + y ^ 2) / 4 by ring, hy2, this]; push_cast; ring⟩
  let X : CharactersWithLocalConditions.Zb := ⟨_, hxI⟩
  let Y : CharactersWithLocalConditions.Zb := ⟨_, hyI⟩
  rcases g_sq (l : ℚ) g with e | e
  · exact e
  · exfalso
    have h1 := hg X
    have h2 : g • X - X = -Y := by
      apply NumberField.RingOfIntegers.ext
      change g ((1 + y) / 2) - (1 + y) / 2 = -y
      have e2 : g (2 : CharactersWithLocalConditions.Qb) = 2 := map_ofNat g 2
      rw [map_div₀, map_add, map_one, e, e2]; ring
    rw [h2, neg_mem_iff] at h1
    apply hlP
    have : Y ^ 2 = (l : CharactersWithLocalConditions.Zb) := NumberField.RingOfIntegers.ext (by
      change y ^ 2 = _; rw [hy2]; simp)
    rw [← this]; exact P.pow_mem_of_mem h1 2 two_pos

section
variable {d1 : I1} (d : I2 d1)

lemma mod4 {l n : ℕ} (h : (l : ZMod (8 * n)) = 1) : l % 4 = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at h
  have h4 : 4 ∣ 8 * n := Dvd.dvd.mul_right (by norm_num) n
  have := congrArg (· % 4) h
  simp only [Nat.mod_mod_of_dvd _ h4] at this
  simpa using this

lemma l1_mod : d.l1 % 4 = 1 := mod4 d.cong.2.2.1
lemma l2_mod : d.l2 % 4 = 1 := mod4 d.cong.2.2.2

lemma l_ne : d.l1 ≠ d.l2 := by
  have := d.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at this
  tauto

lemma l1_ne0 : (d.l1 : ℚ) ≠ 0 := by exact_mod_cast d.prime.2.2.1.ne_zero
lemma l2_ne0 : (d.l2 : ℚ) ≠ 0 := by exact_mod_cast d.prime.2.2.2.ne_zero

def QuadraticCharacterField : CharactersWithLocalConditions.Fld := d.kp ⊔ sqrtF (d.l1 : ℚ)

instance finiteDimensional_auxCompositum : FiniteDimensional ℚ (QuadraticCharacterField d) := by unfold QuadraticCharacterField; infer_instance
instance numberField_auxCompositum : NumberField (QuadraticCharacterField d) := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }

lemma mem_gal_quadraticCharacterField {g : CharactersWithLocalConditions.G} : g ∈ CharactersWithLocalConditions.Gal (QuadraticCharacterField d) ↔ g ∈ CharactersWithLocalConditions.Gal d.kp ∧ d.ω g = 1 := by
  rw [QuadraticCharacterField, CharactersWithLocalConditions.Gal_sup, Subgroup.mem_inf, mem_Gal_sqrt, I2.ω, quad_eq_one]

lemma kPlus_le_quadraticCharacterField : d.kp ≤ QuadraticCharacterField d := le_sup_left

lemma ω_mul (g h : CharactersWithLocalConditions.G) : d.ω (g * h) = d.ω g * d.ω h := quad_mul (l1_ne0 d) g h
lemma ω_val (g : CharactersWithLocalConditions.G) : d.ω g = 1 ∨ d.ω g = -1 := quad_val _ g

lemma sq_prod (a b : ℚ) : ArtinGalois.Data.sq (a * b) = ArtinGalois.Data.sq a * ArtinGalois.Data.sq b ∨
    ArtinGalois.Data.sq (a * b) = -(ArtinGalois.Data.sq a * ArtinGalois.Data.sq b) := by
  refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
  rw [sq_sq, mul_pow, sq_sq, sq_sq, map_mul]

lemma unram {P : Ideal CharactersWithLocalConditions.Zb} [P.IsMaximal] {g : CharactersWithLocalConditions.G} (hI : g ∈ CharactersWithLocalConditions.Ine P) (hg : g ∈ CharactersWithLocalConditions.Gal d.kp) :
    d.ω g = 1 := by
  rw [I2.ω, quad_eq_one]
  by_cases h1 : ((d.l1 : ℕ) : CharactersWithLocalConditions.Zb) ∈ P
  · have h2 : ((d.l2 : ℕ) : CharactersWithLocalConditions.Zb) ∉ P := fun h2 =>
      l_ne d (CharactersWithLocalConditions.prime_unique (Ideal.IsMaximal.ne_top inferInstance) d.prime.2.2.1 d.prime.2.2.2 h1 h2)
    have e2 := fix_sq (l2_mod d) h2 hI
    have e12 : g (ArtinGalois.Data.sq ((d.l1 : ℚ) * d.l2)) = ArtinGalois.Data.sq ((d.l1 : ℚ) * d.l2) :=
      CharactersWithLocalConditions.mem_Gal.1 hg _ ((le_sup_right : sqrtF ((d.l1 : ℚ) * d.l2) ≤ d.kp) (sq_mem _))
    have hne : ArtinGalois.Data.sq (d.l1 : ℚ) * ArtinGalois.Data.sq (d.l2 : ℚ) ≠ 0 :=
      mul_ne_zero (sq_ne (l1_ne0 d)) (sq_ne (l2_ne0 d))
    rcases g_sq (d.l1 : ℚ) g with e | e
    · exact e
    · exfalso
      rcases sq_prod (d.l1 : ℚ) d.l2 with f | f <;> rw [f] at e12 <;>
        simp only [map_mul, map_neg, e, e2] at e12
      · have : (2 : CharactersWithLocalConditions.Qb) * (ArtinGalois.Data.sq (d.l1 : ℚ) * ArtinGalois.Data.sq (d.l2 : ℚ)) = 0 := by
          linear_combination -e12
        rcases mul_eq_zero.1 this with h | h
        · norm_num at h
        · exact hne h
      · have : (2 : CharactersWithLocalConditions.Qb) * (ArtinGalois.Data.sq (d.l1 : ℚ) * ArtinGalois.Data.sq (d.l2 : ℚ)) = 0 := by
          linear_combination e12
        rcases mul_eq_zero.1 this with h | h
        · norm_num at h
        · exact hne h
  · exact fix_sq (l1_mod d) h1 hI
end

end ArtinGaloisProofs.DihedralFieldConstruction
