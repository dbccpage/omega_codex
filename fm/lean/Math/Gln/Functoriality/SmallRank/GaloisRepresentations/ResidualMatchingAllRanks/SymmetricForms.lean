import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.GenericFibreModel
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Polarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ProjectivelyRationalMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.PolarisationOverFiniteField
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.ReferencePointClass
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.ComplexConjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.RationalPolarisation
section
open Matrix
noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.FiniteFieldSymmetricForms
open DworkFamily.C.SymmetricFormCongruence
variable {n : ℕ} {F : Type} [Field F]

theorem cong [Fintype F] (h2 : (2 : F) ≠ 0) (i0 : Fin n) (A B : Matrix (Fin n) (Fin n) F)
    (sA : Aᵀ = A) (sB : Bᵀ = B) (dA : A.det ≠ 0) (dB : B.det ≠ 0) {t : F} (ht : t ≠ 0)
    (e : B.det = t ^ 2 * A.det) : MatrixCongruent₂ A B := by
  obtain ⟨y₁, d₁, hy₁, e₁, c₁⟩ := nf h2 i0 A sA dA
  obtain ⟨y₂, d₂, hy₂, e₂, c₂⟩ := nf h2 i0 B sB dB
  have ht' : y₂ * t / y₁ ≠ 0 := div_ne_zero (mul_ne_zero hy₂ ht) hy₁
  have hd₂ : d₂ = (y₂ * t / y₁) ^ 2 * d₁ := by
    rw [e₂, e₁, e]; field_simp
  have c₃ := scale i0 (d := d₁) ht'
  rw [← hd₂] at c₃
  exact (c₁.trans c₃).trans c₂.symm

theorem reflect [Fintype F] (h2 : (2 : F) ≠ 0) (i0 : Fin n) (A : Matrix (Fin n) (Fin n) F)
    (sA : Aᵀ = A) (dA : A.det ≠ 0) :
    ∃ R : Matrix (Fin n) (Fin n) F, R.det = -1 ∧ R * A * Rᵀ = A := by
  obtain ⟨y, d, -, -, Y, hY, hYe⟩ := nf h2 i0 A sA dA
  have hu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have h1 : Y⁻¹ * Y = 1 := nonsing_inv_mul Y hu
  have h3 : Yᵀ * (Y⁻¹)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have hS : diagonal (nd i0 (-1 : F)) * diagonal (nd i0 d) * (diagonal (nd i0 (-1 : F)))ᵀ
      = diagonal (nd i0 d) := by
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i = i0
    · subst h; simp [nd]
    · simp [nd, h]
  refine ⟨Y⁻¹ * diagonal (nd i0 (-1 : F)) * Y, ?_, ?_⟩
  · have h4 : (Y⁻¹).det * Y.det = 1 := by rw [← det_mul, h1, det_one]
    rw [det_mul, det_mul, det_diagonal_single_entry]
    linear_combination (-1 : F) * h4
  · calc Y⁻¹ * diagonal (nd i0 (-1 : F)) * Y * A * (Y⁻¹ * diagonal (nd i0 (-1 : F)) * Y)ᵀ
        = Y⁻¹ * (diagonal (nd i0 (-1 : F)) * (Y * A * Yᵀ) * (diagonal (nd i0 (-1 : F)))ᵀ)
            * (Y⁻¹)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Y⁻¹ * (Y * A * Yᵀ) * (Y⁻¹)ᵀ := by rw [hYe, hS]
      _ = (Y⁻¹ * Y) * A * (Yᵀ * (Y⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [h1, h3]; simp

theorem exists_similitude_det_sq [Fintype F] (h2 : (2 : F) ≠ 0) (i0 : Fin n) {k : ℕ} (hk : n = 2 * k)
    (A B : Matrix (Fin n) (Fin n) F) (sA : Aᵀ = A) (sB : Bᵀ = B) (dA : A.det ≠ 0)
    (dB : B.det ≠ 0) {x : F} (hx : B.det = x ^ 2 * A.det) {ν : F} (hν : ν ≠ 0) :
    ∃ Y : Matrix (Fin n) (Fin n) F, Y.det ≠ 0 ∧ Y * A * Yᵀ = ν • B ∧
      Y.det ^ 2 = (ν ^ k * x) ^ 2 := by
  have hx0 : x ≠ 0 := by
    intro h
    apply dB
    rw [hx, h]
    simp
  have hdet : (ν • B).det = (ν ^ k * x) ^ 2 * A.det := by
    have h6 : ν ^ n = (ν ^ k) ^ 2 := by rw [hk, pow_mul']
    rw [det_smul, Fintype.card_fin, hx, h6]
    ring
  have hs : (ν • B)ᵀ = ν • B := by rw [transpose_smul, sB]
  have ht : ν ^ k * x ≠ 0 := mul_ne_zero (pow_ne_zero _ hν) hx0
  have hn : (ν • B).det ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (pow_ne_zero _ ht) dA
  obtain ⟨Y, hY, e⟩ := cong h2 i0 A (ν • B) sA hs dA hn ht hdet
  refine ⟨Y, hY, e, ?_⟩
  have h4 := MatrixCongruent₂.det_eq e
  rw [hdet] at h4
  exact (mul_right_cancel₀ dA h4).symm

theorem exists_symmetric_congruence_det_pow_eq [Fintype F] (h2 : (2 : F) ≠ 0) (i0 : Fin n) {k m : ℕ} (hk : n = 2 * k)
    (A B : Matrix (Fin n) (Fin n) F) (sA : Aᵀ = A) (sB : Bᵀ = B) (dA : A.det ≠ 0)
    (dB : B.det ≠ 0) {x : F} (hx : B.det = x ^ 2 * A.det) {δ : F} (hδ0 : δ ≠ 0)
    (hδ : δ ^ (k * m) = -1) {s : F} (hs : s = 1 ∨ s = -1) :
    ∃ (Y : Matrix (Fin n) (Fin n) F) (ν : F), Y.det ≠ 0 ∧ ν ≠ 0 ∧ Y * A * Yᵀ = ν • B ∧
      Y.det ^ m = s * x ^ m := by
  rcases Nat.even_or_odd m with ⟨l, rfl⟩ | hm
  · have key : ∀ ν : F, ν ≠ 0 → ∃ Y : Matrix (Fin n) (Fin n) F, Y.det ≠ 0 ∧
        Y * A * Yᵀ = ν • B ∧ Y.det ^ (l + l) = ν ^ (k * (l + l)) * x ^ (l + l) := by
      intro ν hν
      obtain ⟨Y, hY, e, hd⟩ := exists_similitude_det_sq h2 i0 hk A B sA sB dA dB hx hν
      refine ⟨Y, hY, e, ?_⟩
      have h5 : Y.det ^ (l + l) = (Y.det ^ 2) ^ l := by rw [← pow_mul]; congr 1; ring
      rw [h5, hd, ← pow_mul, mul_pow, ← pow_mul, two_mul]
    rcases hs with rfl | rfl
    · obtain ⟨Y, hY, e, hd⟩ := key 1 one_ne_zero
      exact ⟨Y, 1, hY, one_ne_zero, e, by simpa using hd⟩
    · obtain ⟨Y, hY, e, hd⟩ := key δ hδ0
      exact ⟨Y, δ, hY, hδ0, e, by rw [hd, hδ]⟩
  · obtain ⟨Y, hY, e, hd⟩ := exists_similitude_det_sq h2 i0 hk A B sA sB dA dB hx (one_ne_zero (α := F))
    rw [one_smul] at e
    obtain ⟨R, hR, eR⟩ := reflect h2 i0 A sA dA
    have e' : (Y * R) * A * (Y * R)ᵀ = Y * A * Yᵀ := by
      calc (Y * R) * A * (Y * R)ᵀ = Y * (R * A * Rᵀ) * Yᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = Y * A * Yᵀ := by rw [eR]
    have hd' : Y.det = x ∨ Y.det = -x := by
      have := sq_eq_sq_iff_eq_or_eq_neg.1 hd
      simpa using this
    have hsm : s ^ m = s := by
      rcases hs with rfl | rfl
      · simp
      · exact hm.neg_one_pow
    have fin : ∀ Z : Matrix (Fin n) (Fin n) F, Z * A * Zᵀ = B → Z.det = s * x →
        ∃ (Y : Matrix (Fin n) (Fin n) F) (ν : F), Y.det ≠ 0 ∧ ν ≠ 0 ∧ Y * A * Yᵀ = ν • B ∧
          Y.det ^ m = s * x ^ m := by
      intro Z hZ hz
      have hx0 : x ≠ 0 := by
        intro h
        apply dB
        rw [hx, h]
        simp
      have hs0 : s ≠ 0 := by
        rcases hs with rfl | rfl
        · exact one_ne_zero
        · exact neg_ne_zero.2 one_ne_zero
      refine ⟨Z, 1, by rw [hz]; exact mul_ne_zero hs0 hx0, one_ne_zero, by rw [one_smul, hZ], ?_⟩
      rw [hz, mul_pow, hsm]
    have hYR : (Y * R).det = -Y.det := by rw [det_mul, hR]; ring
    have e2 : (Y * R) * A * (Y * R)ᵀ = B := e'.trans e
    rcases hs with rfl | rfl <;> rcases hd' with h | h
    · exact fin Y e (by rw [h]; ring)
    · exact fin (Y * R) e2 (by rw [hYR, h]; ring)
    · exact fin (Y * R) e2 (by rw [hYR, h]; ring)
    · exact fin Y e (by rw [h]; ring)

end DworkFamily.ResidualMatchingAllRanks.FiniteFieldSymmetricForms
end
end
section
open Matrix
noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks

theorem exists_rational_similitude_det_class (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n f : ℕ)
    (J J' : Matrix (Fin n) (Fin n) K) (hp : p ≠ 2) (hf : 0 < f) (hn : 0 < n) (he : Even n)
    (hdv : n ∣ p ^ f - 1)
    (hJ : DworkFamily.C.Fix (p ^ f) J) (hJ' : DworkFamily.C.Fix (p ^ f) J') (sJ : Jᵀ = J) (sJ' : J'ᵀ = J')
    (dJ : J.det ≠ 0) (dJ' : J'.det ≠ 0) (x : K) (hxq : x ^ (p ^ f) = x)
    (hx : x ^ 2 = J'.det / J.det)
    (z : K) (hz : z ^ 2 = (x ^ 2) ^ ((p ^ f - 1) / n)) :
    ∃ (Y : Matrix (Fin n) (Fin n) K) (ν : K), DworkFamily.C.Fix (p ^ f) Y ∧ Y.det ≠ 0 ∧ ν ≠ 0 ∧
      ν ^ (p ^ f) = ν ∧ Y * J * Yᵀ = ν • J' ∧ Y.det ^ ((p ^ f - 1) / n) = z := by
  have hpp : p.Prime := Fact.out
  let k : Subfield K := (iterateFrobenius K p f).eqLocusField (RingHom.id K)
  have hk : ∀ x : K, x ∈ k ↔ x ^ p ^ f = x := fun x => Iff.rfl
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hpp.one_lt
  have hfin : Finite k := by
    have h0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
    refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot h0).subset ?_)
    intro x hx
    have := (hk x).1 hx
    simp [Polynomial.IsRoot, this]
  let _ : Fintype k := Fintype.ofFinite k
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have h3 : (2 : K) = 0 := by
      have := congrArg k.subtype h
      rwa [map_ofNat, map_zero] at this
    have h4 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h3
    have h5 := (CharP.cast_eq_zero_iff K p 2).1 h4
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h5)
  obtain ⟨r, hr⟩ : Odd (p ^ f) := (hpp.odd_of_ne_two hp).pow
  obtain ⟨c, hc'⟩ := he
  have hc : n = 2 * c := by omega
  obtain ⟨m, hm⟩ := hdv
  have hmm : (p ^ f - 1) / n = m := by rw [hm]; exact Nat.mul_div_cancel_left m hn
  rw [hmm] at hz ⊢
  have hrc : r = c * m := by
    have h1 : 2 * r = 2 * (c * m) := by
      rw [← Nat.mul_assoc, ← hc, ← hm, hr]; omega
    omega
  have hr0 : 0 < r := by omega
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) hr0
  have hδq : δ ^ p ^ f = δ := by
    rw [hr, pow_succ, pow_mul', hδ]
    simp
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [zero_pow hr0.ne'] at hδ
    exact neg_ne_zero.2 one_ne_zero hδ.symm
  let J₀ : Matrix (Fin n) (Fin n) k := fun i j => ⟨J i j, (hk _).2 (hJ i j)⟩
  let J₀' : Matrix (Fin n) (Fin n) k := fun i j => ⟨J' i j, (hk _).2 (hJ' i j)⟩
  have m₀ : k.subtype.mapMatrix J₀ = J := by ext i j; rfl
  have m₀' : k.subtype.mapMatrix J₀' = J' := by ext i j; rfl
  have t₀ : J₀ᵀ = J₀ := by
    ext i j
    exact congrFun (congrFun sJ i) j
  have t₀' : J₀'ᵀ = J₀' := by
    ext i j
    exact congrFun (congrFun sJ' i) j
  have c₀ : k.subtype J₀.det = J.det := by rw [RingHom.map_det, m₀]
  have c₀' : k.subtype J₀'.det = J'.det := by rw [RingHom.map_det, m₀']
  have d₀ : J₀.det ≠ 0 := by
    intro h
    apply dJ
    rw [← c₀, h, map_zero]
  have d₀' : J₀'.det ≠ 0 := by
    intro h
    apply dJ'
    rw [← c₀', h, map_zero]
  let x₀ : k := ⟨x, (hk _).2 hxq⟩
  let δ₀ : k := ⟨δ, (hk _).2 hδq⟩
  have hx₀ : J₀'.det = x₀ ^ 2 * J₀.det := by
    apply k.subtype.injective
    rw [map_mul, map_pow, c₀, c₀']
    exact ((eq_div_iff dJ).1 hx).symm
  have hδ₀ : δ₀ ^ (c * m) = -1 := by
    apply k.subtype.injective
    rw [map_pow, map_neg, map_one, ← hrc]
    exact hδ
  have hδ₀0 : δ₀ ≠ 0 := by
    intro h
    exact hδ0 (congrArg k.subtype h)
  have main : ∀ s : k, (s = 1 ∨ s = -1) → z = k.subtype s * x ^ m →
      ∃ (Y : Matrix (Fin n) (Fin n) K) (ν : K), DworkFamily.C.Fix (p ^ f) Y ∧ Y.det ≠ 0 ∧ ν ≠ 0 ∧
        ν ^ (p ^ f) = ν ∧ Y * J * Yᵀ = ν • J' ∧ Y.det ^ m = z := by
    intro s hs hzs
    obtain ⟨Y, ν, hY, hν, e, hd⟩ :=
      FiniteFieldSymmetricForms.exists_symmetric_congruence_det_pow_eq h2 (⟨0, hn⟩ : Fin n) hc J₀ J₀' t₀ t₀' d₀ d₀' hx₀ hδ₀0 hδ₀ hs
    refine ⟨k.subtype.mapMatrix Y, (ν : K), fun i j => (hk _).1 (Y i j).2, ?_, ?_,
      (hk _).1 ν.2, ?_, ?_⟩
    · rw [← RingHom.map_det]
      simpa using hY
    · simpa using hν
    · have e2 : k.subtype.mapMatrix Y * k.subtype.mapMatrix J₀ * k.subtype.mapMatrix Yᵀ
          = k.subtype.mapMatrix (ν • J₀') := by rw [← map_mul, ← map_mul, e]
      have e3 : k.subtype.mapMatrix (ν • J₀') = (ν : K) • J' := by
        rw [← m₀']
        ext i j
        simp
      rw [← e3, ← e2, m₀]
      rfl
    · rw [← RingHom.map_det, ← map_pow, hd, map_mul, map_pow, hzs]
      rfl
  have hzz : z ^ 2 = (x ^ m) ^ 2 := by rw [hz, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hzz with h | h
  · exact main 1 (Or.inl rfl) (by rw [map_one, one_mul]; exact h)
  · exact main (-1) (Or.inr rfl) (by rw [map_neg, map_one, neg_one_mul]; exact h)

end DworkFamily.ResidualMatchingAllRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.TransposeInverse
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.Q

section lin
variable {n : ℕ} {K : Type} [Field K]

def tpG (X : GL (Fin n) K) : GL (Fin n) K where
  val := X.valᵀ
  inv := X⁻¹.valᵀ
  val_inv := by rw [← Matrix.transpose_mul]; simp
  inv_val := by rw [← Matrix.transpose_mul]; simp

lemma tpG_inv_val_eq_transpose (X : GL (Fin n) K) : (tpG X)⁻¹.val = X⁻¹.valᵀ := rfl

lemma vi (X : GL (Fin n) K) : X.val * X⁻¹.val = 1 := by simp
lemma iv (X : GL (Fin n) K) : X⁻¹.val * X.val = 1 := by simp

lemma tr_rel (X Jg r r' : GL (Fin n) K) (l : K)
    (h : (X * r' * X⁻¹).val = l • (Jg.val * ((X * r * X⁻¹)⁻¹.val)ᵀ * Jg⁻¹.val)) :
    r'.val = l • ((X⁻¹ * Jg * tpG X⁻¹).val * (r⁻¹.val)ᵀ * (X⁻¹ * Jg * tpG X⁻¹)⁻¹.val) := by
  have e1 : (X * r * X⁻¹)⁻¹.val = X.val * r⁻¹.val * X⁻¹.val := by
    simp [mul_assoc]
  have e2 : (X⁻¹ * Jg * tpG X⁻¹)⁻¹.val = X.valᵀ * Jg⁻¹.val * X.val := by
    have : (X⁻¹ * Jg * tpG X⁻¹)⁻¹ = (tpG X⁻¹)⁻¹ * Jg⁻¹ * X := by simp [mul_assoc]
    rw [this, Units.val_mul, Units.val_mul, tpG_inv_val_eq_transpose, inv_inv]
  have e3 : (X⁻¹ * Jg * tpG X⁻¹).val = X⁻¹.val * Jg.val * X⁻¹.valᵀ := rfl
  have e4 : (X * r' * X⁻¹).val = X.val * r'.val * X⁻¹.val := rfl
  rw [e4, e1, Matrix.transpose_mul, Matrix.transpose_mul] at h
  rw [e2, e3]
  have h2 : X⁻¹.val * (X.val * r'.val * X⁻¹.val) * X.val = X⁻¹.val * (l • (Jg.val * (X⁻¹.valᵀ * ((r⁻¹.val)ᵀ * X.valᵀ)) * Jg⁻¹.val)) * X.val := by
    rw [h]
  have l1 : X⁻¹.val * (X.val * r'.val * X⁻¹.val) * X.val = r'.val := by
    calc _ = (X⁻¹.val * X.val) * r'.val * (X⁻¹.val * X.val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iv]; simp
  rw [l1] at h2
  rw [h2, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]

lemma tr_back (X Jg : GL (Fin n) K) : X.val * (X⁻¹ * Jg * tpG X⁻¹).val * X.valᵀ = Jg.val := by
  have e3 : (X⁻¹ * Jg * tpG X⁻¹).val = X⁻¹.val * Jg.val * X⁻¹.valᵀ := rfl
  have h1 : X⁻¹.valᵀ * X.valᵀ = 1 := by rw [← Matrix.transpose_mul, vi]; simp
  rw [e3]
  calc _ = (X.val * X⁻¹.val) * Jg.val * (X⁻¹.valᵀ * X.valᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [vi, h1]; simp

lemma tr_sym (X Jg : GL (Fin n) K) (h : (X⁻¹ * Jg * tpG X⁻¹).valᵀ = (X⁻¹ * Jg * tpG X⁻¹).val) :
    Jg.valᵀ = Jg.val := by
  rw [← tr_back X Jg, Matrix.transpose_mul, Matrix.transpose_mul, h, Matrix.transpose_transpose,
    Matrix.mul_assoc]
end lin

section gal
variable {L : Fld}

lemma gal_le (cm : CM (kp L) L) : Gal L ≤ Gal (kp L) := fun _ hg => by
  exact IntermediateField.fixingSubgroup_antitone cm.le hg

lemma conj_mem (cm : CM (kp L) L) {s g : G} (hs : s ∈ Gal (kp L)) (ho : s ∉ Gal L) (hg : g ∈ Gal L) :
    s * g * s⁻¹ ∈ Gal L := by
  have h1 : s * g ∉ Gal L := fun h => ho (by simpa using mul_mem h (inv_mem hg))
  have h2 : s⁻¹ ∉ Gal L := fun h => ho (by simpa using inv_mem h)
  exact cm.two _ (mul_mem hs (gal_le cm hg)) _ (inv_mem hs) h1 h2

lemma lift_ex (cm : CM (kp L) L) (S : DworkFamily.R.Sg (kp L)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) {τ : G} (hτ : τ ∈ Gal L) :
    ∃ h, DworkFamily.R.MemPlaceDecompositionGroup p0 h ∧ S.σ h = τ :=
  S.lift 0 p0 τ (gal_le cm hτ) (map_zero τ)
end gal

theorem family_form_symm_and_det_isSquare {L : Fld} {S : DworkFamily.R.Sg (kp L)} {N n u p q : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : DworkFamily.Jac p jp}
    {Fp : DworkFamily.Fam N n u p jp Jp} {c : Qb} {om : G →* (kl p)ˣ} (A : DworkFamily.R.PolarisedRepWithAdjoint S L n (kl p)) (tf : DworkFamily.R.IsTransportedFamily A N c Fp.R om)
    (hN : 0 < N) (hc : c ≠ 0) (cm : CM (kp L) L) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (g0 : DworkFamily.R.FunctionFieldGaloisGroup (kp L)) (hg0 : DworkFamily.R.MemPlaceDecompositionGroup p0 g0)
    (hs : PolarisedDeformation.GreenbergWilesCohomology.Conj (S.σ g0)) (hout : S.σ g0 ∉ Gal L)
    (hrat : ∀ h, S.σ h ∈ Gal L → DworkFamily.R.IsProjRational q (A.ρ h))
    (fd : DworkFamily.ResidualMatchingAllRanks.FermatFibreFormSquareDet Fp L c q) (μ : (kl p)ˣ) (hμ : DworkFamily.C.Fix q ((μ : kl p) • (A.J g0).val)) :
    (A.J g0).valᵀ = (A.J g0).val ∧ ∃ x : kl p, x ^ q = x ∧ x ^ 2 = ((μ : kl p) • (A.J g0).val).det := by
  obtain ⟨-, X, hX⟩ := DworkFamily.R.I.isHom_red_and_exists_conj tf hN hc cm p0
  have sm := S.mem g0
  have rel : ∀ τ ∈ Gal L, ∃ l : (kl p)ˣ, (red (Fp.R c 0) (S.σ g0 * τ * (S.σ g0)⁻¹)).val =
      (l : kl p) • ((X⁻¹ * A.J g0 * tpG X⁻¹).val * ((red (Fp.R c 0) τ)⁻¹.val)ᵀ *
        (X⁻¹ * A.J g0 * tpG X⁻¹)⁻¹.val) := by
    intro τ hτ
    obtain ⟨h, hst, rfl⟩ := lift_ex cm S p0 hτ
    refine ⟨A.lam h, ?_⟩
    have e1 := A.pol g0 h hout hτ
    have hst' : DworkFamily.R.MemPlaceDecompositionGroup p0 (g0 * h * g0⁻¹) :=
      DworkFamily.R.I.st_mul (DworkFamily.R.I.st_mul hg0 hst) (DworkFamily.R.I.st_inv hg0)
    have em : S.σ (g0 * h * g0⁻¹) = S.σ g0 * S.σ h * (S.σ g0)⁻¹ := by simp
    have hm' : S.σ (g0 * h * g0⁻¹) ∈ Gal L := em ▸ conj_mem cm sm hout hτ
    rw [hX _ hst' hm', hX h hst hτ, em] at e1
    exact tr_rel X (A.J g0) _ _ _ e1
  choose! lam hlam using rel
  obtain ⟨sJ, hq⟩ := fd _ sm hout hs _ lam hlam
  refine ⟨tr_sym X _ sJ, ?_⟩
  have key := hq X ?_ μ (by rw [tr_back]; exact hμ)
  · rwa [tr_back] at key
  · intro τ hτ
    obtain ⟨h, hst, rfl⟩ := lift_ex cm S p0 hτ
    obtain ⟨ν, hν⟩ := hrat h hτ
    exact ⟨ν, by rwa [hX h hst hτ] at hν⟩

theorem rep_form_symm_and_det_isSquare {L : Fld} {S : DworkFamily.R.Sg (kp L)} {N n p q : ℕ} [Fact p.Prime] {om : G →* (kl p)ˣ} {ρb : Rep n (kl p)}
    (B : DworkFamily.R.PolarisedRepWithAdjoint S L n (kl p)) (tg : DworkFamily.R.IsTargetRep B ρb om) (hom : DworkFamily.R.IsCyclotomicCharacterPower p N om) (cm : CM (kp L) L) (hev : Even n)
    (ok : DworkFamily.FontaineMazurAllRanks.ResidualModelDetPower N n p q L ρb) (g0 : DworkFamily.R.FunctionFieldGaloisGroup (kp L)) (hs : PolarisedDeformation.GreenbergWilesCohomology.Conj (S.σ g0)) (hout : S.σ g0 ∉ Gal L)
    (μ : (kl p)ˣ) (hμ : DworkFamily.C.Fix q ((μ : kl p) • (B.J g0).val)) :
    (B.J g0).valᵀ = (B.J g0).val ∧ ∃ x : kl p, x ^ q = x ∧ x ^ 2 = ((μ : kl p) • (B.J g0).val).det := by
  obtain ⟨p0⟩ := DworkFamily.G.DworkGenericSpecialisation.nonempty_place₆ 0
  have sm := S.mem g0
  have rel : ∀ τ ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p τ b →
      ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (S.σ g0 * τ * (S.σ g0)⁻¹)).val =
        (B.J g0).val * ((ρb τ)⁻¹.val)ᵀ * (B.J g0)⁻¹.val := by
    intro τ hτ b hb
    obtain ⟨h, -, rfl⟩ := lift_ex cm S p0 hτ
    have e1 := B.pol g0 h hout hτ
    have em : S.σ (g0 * h * g0⁻¹) = S.σ g0 * S.σ h * (S.σ g0)⁻¹ := by simp
    have hm' : S.σ (g0 * h * g0⁻¹) ∈ Gal L := em ▸ conj_mem cm sm hout hτ
    rw [tg.hρ _ hm', tg.hρ h hτ, tg.hl h hτ, em] at e1
    rw [e1, smul_smul, mul_comm, hom.2 _ b hb, one_smul]
  exact ⟨ok.sym hev _ sm hout hs _ rel, ok.auxiliarySquare hev _ sm hout hs _ rel μ hμ⟩

end DworkFamily.ResidualMatchingAllRanks.TransposeInverse

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.FiniteFieldDeterminantClass
open DworkFamily DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.B DworkFamily.C.ProjectiveNormaliserDeterminant DworkFamily.F.RationalPolarisationFq

section alg
variable {K : Type} [Field K]

lemma key_mul_pow_eq_self {n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q) (hdv : n ∣ q - 1) {u c1 c2 x1 x2 d1 d2 : K}
    (hu0 : u ≠ 0) (hx10 : x1 ≠ 0) (hx20 : x2 ≠ 0) (hd2 : d2 ≠ 0)
    (hu : u ^ q = u) (hx1 : x1 ^ q = x1) (hx2 : x2 ^ q = x2)
    (e : u ^ n * d1 = d2⁻¹) (e1 : d1 = c1 ^ n * x1 ^ n) (e2 : d2 = c2 ^ n * x2 ^ n) :
    (c1 * c2) ^ q = c1 * c2 := by
  have hy : (u * x1 * x2 * (c1 * c2)) ^ n = 1 := by
    have : (u * x1 * x2 * (c1 * c2)) ^ n = u ^ n * d1 * d2 := by rw [e1, e2]; ring
    rw [this, e, inv_mul_cancel₀ hd2]
  have hy0 : u * x1 * x2 * (c1 * c2) ≠ 0 := by
    intro h0; rw [h0, zero_pow hn.ne'] at hy; exact zero_ne_one hy
  have hyq : (u * x1 * x2 * (c1 * c2)) ^ q = u * x1 * x2 * (c1 * c2) := by
    have e3 : (u * x1 * x2 * (c1 * c2)) ^ (q - 1) = 1 := by
      rw [← Nat.mul_div_cancel' hdv, pow_mul, hy, one_pow]
    calc _ = (u * x1 * x2 * (c1 * c2)) ^ (q - 1) * (u * x1 * x2 * (c1 * c2)) := by
          rw [← pow_succ, Nat.sub_add_cancel hq]
      _ = _ := by rw [e3, one_mul]
  rw [mul_pow, mul_pow, mul_pow, hu, hx1, hx2] at hyq
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hu0 hx10) hx20) hyq
end alg

lemma exists_fixed_root_det_of_cv_eq_one {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p] [IsAlgClosed K] (hn : 0 < n)
    (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val))
    (h : cv p f M = 1) : ∃ x : K, x ^ (p ^ f) = x ∧ x ^ n = ((μ : K) • M.val).det := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (((μ : K) • M.val).det) hn
  refine ⟨x, ?_, hx⟩
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have e : x ^ (p ^ f - 1) = 1 := by
    rw [← Nat.mul_div_cancel' hdv, pow_mul, hx, ← detClass_eq_det_pow hn hdv h1, h]
  calc x ^ (p ^ f) = x ^ (p ^ f - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel q1]
    _ = x := by rw [e, one_mul]

lemma det_TH_eq_inv {n : ℕ} {K : Type} [Field K] (x : GL (Fin n) K) : (InverseTransposeHom₅ n K x).val.det = (x.val.det)⁻¹ := by
  rw [TH_val, Matrix.det_transpose]
  have h : (x⁻¹).val.det * x.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_left h

lemma det_conj_generalLinear {n : ℕ} {K : Type} [Field K] (J y : GL (Fin n) K) : (J * y * J⁻¹).val.det = y.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

theorem rational_polarisation_form_of_cm (hOM : CyclotomicCharacterPowerExists) (N n p f : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)) (hn : 0 < n)
    (hf : 0 < f) (hdv : n ∣ p ^ f - 1) (cm : CM (kp L) L) (ok : ResidualRepHypothesesFq N n p (p ^ f) L ρb)
    (hps : ∀ g ∈ Gal L, PSq (p ^ f) (ρb g)) : PolarisationRationalOverFq N n p (p ^ f) L ρb := by
  have hp : p.Prime := Fact.out
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have E := general_linear_frobenius_pow_setting (n := n) (K := kl p) p f hf hn
  have hq1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
  obtain ⟨om, hb, hom⟩ := hOM p N
  have hu : ∀ g (b : ZMod p), ActsOnRootsOfUnityByPow p g b → ((b.val : ℕ) : kl p) ^ (N - 2) = ((om g)⁻¹ : (kl p)ˣ) := fun g b h =>
    (Units.inv_eq_of_mul_eq_one_right (hom g b h)).symm
  have hup1 : ∀ g, (om g)⁻¹ ^ p = (om g)⁻¹ := fun g => by
    obtain ⟨b, h⟩ := hb g
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← hu g b h, ← pow_mul, mul_comm, pow_mul]
    congr 1
    exact map_natCast (frobenius (kl p) p) _
  have hup : ∀ g, (om g)⁻¹ ^ (p ^ f) = (om g)⁻¹ := fun g => by
    have : ∀ k : ℕ, (om g)⁻¹ ^ (p ^ k) = (om g)⁻¹ := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, hup1]
    exact this f
  have conv : ∀ (ρ : Rep n (kl p)) (s : G) (J : GL (Fin n) (kl p)),
      (∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b → ((b.val : ℕ) : kl p) ^ (N - 2) • (ρ (s * g * s⁻¹)).val =
        J.val * ((ρ g)⁻¹.val)ᵀ * J⁻¹.val) ↔
      ∀ g ∈ Gal L, sc n _ (om g)⁻¹ * ρ (s * g * s⁻¹) = J * InverseTransposeHom₅ n _ (ρ g) * J⁻¹ := fun ρ s J => by
    constructor
    · intro h g hg
      obtain ⟨b, h'⟩ := hb g
      rw [← pol_iff, ← hu g b h']
      exact h g hg b h'
    · intro h g hg b h'
      rw [hu g b h', pol_iff]
      exact h g hg
  have le : Gal L ≤ Gal (PolarisedDeformation.kp L) := IntermediateField.fixingSubgroup_antitone cm.le
  obtain ⟨ρ₀, χ, h0, hfix, hχ⟩ := ok.fix
  have hχ' : ∀ g ∈ Gal L, ρb g = sc n _ (χ g) * ρ₀ g := fun g hg =>
    Units.ext (by rw [sc_mul_val]; exact hχ g hg)
  have hdet : ∀ g ∈ Gal L, ∃ x : kl p, x ≠ 0 ∧ x ^ (p ^ f) = x ∧
      (ρb g).val.det = (χ g : kl p) ^ n * x ^ n := by
    intro g hg
    have h1 : C.Fix (p ^ f) ((((χ g)⁻¹ : (kl p)ˣ) : kl p) • (ρb g).val) := by
      rw [hχ g hg, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]; exact hfix g hg
    obtain ⟨x, hx, hxn⟩ := exists_fixed_root_det_of_cv_eq_one hn hdv h1 (cv_eq_one_of_pSq hn hdv (hps g hg))
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact det_smul_ne (M := ρb g) _ (by rw [← hxn, zero_pow hn.ne'])
    refine ⟨x, hx0, hx, ?_⟩
    rw [hxn, Matrix.det_smul, Fintype.card_fin, ← mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_pow, one_mul]
  let a : G → (kl p)ˣ := fun g => χ g ^ (p ^ f) * (χ g)⁻¹
  have ha : ∀ g ∈ Gal L, EntrywisePowFrobeniusGL p f n (kl p) (ρb g) = sc n _ (a g) * ρb g := fun g hg => by
    rw [hχ' g hg, map_mul, E.hΦ, (fix_iff_entrywisePowFrobeniusGL_eq p f _).1 (hfix g hg), ← mul_assoc, ← map_mul,
      inv_mul_cancel_right]
  intro c hc hc'
  obtain ⟨J, hJ⟩ := ok.pol c hc hc'
  have hJ' := (conv ρb c J).1 hJ
  have h1 : ∀ g ∈ Gal L, a (c * g * c⁻¹) * a g = 1 := by
    intro g hg
    have hg' : c * g * c⁻¹ ∈ Gal L := nrm le cm.two hc hc' hg
    obtain ⟨x1, x10, hx1, e1⟩ := hdet _ hg'
    obtain ⟨x2, x20, hx2, e2⟩ := hdet _ hg
    have e : ((sc n _ (om g)⁻¹ * ρb (c * g * c⁻¹)).val).det = ((J * InverseTransposeHom₅ n _ (ρb g) * J⁻¹).val).det := by
      rw [hJ' g hg]
    rw [det_conj_generalLinear, det_TH_eq_inv, sc_mul_val, Matrix.det_smul, Fintype.card_fin] at e
    have hd2 : (ρb g).val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (ρb g).isUnit).ne_zero
    have hk := key_mul_pow_eq_self hn hq1 hdv (Units.ne_zero _) x10 x20 hd2
      (by rw [← Units.val_pow_eq_pow_val, hup]) hx1 hx2 e e1 e2
    apply Units.ext
    simp only [a, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
    have hc0 : ((χ (c * g * c⁻¹) : kl p) * χ g) ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    have : (χ (c * g * c⁻¹) : kl p) ^ (p ^ f) * ((χ (c * g * c⁻¹))⁻¹ : (kl p)ˣ) *
        ((χ g : kl p) ^ (p ^ f) * ((χ g)⁻¹ : (kl p)ˣ)) =
        ((χ (c * g * c⁻¹) : kl p) * χ g) ^ (p ^ f) * ((χ (c * g * c⁻¹) : kl p) * χ g)⁻¹ := by
      simp only [Units.val_inv_eq_inv_val]; rw [mul_pow, mul_inv]; ring
    rw [this, hk, mul_inv_cancel₀ hc0]
  refine ⟨J, ?_, hJ⟩
  obtain ⟨μ, hμ⟩ := fin E (· ∈ Gal L) ρb (fun g => ρb (c * g * c⁻¹)) (fun g => (om g)⁻¹) a
    (fun g => a (c * g * c⁻¹)) J (fun g _ => hup g) ha
    (fun g hg => ha _ (nrm le cm.two hc hc' hg)) hJ' h1 (fun V hV => by
      obtain ⟨e, he⟩ := schur hn ok.irr V.val fun g hg => congrArg Units.val (hV g hg)
      exact exists_sc_of_val hn V e he)
  exact ⟨μ, by rw [← sc_mul_val]; exact (fix_iff_entrywisePowFrobeniusGL_eq p f _).2 hμ⟩
end DworkFamily.ResidualMatchingAllRanks.FiniteFieldDeterminantClass
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.ReferencePointEvenRank
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.TransposeInverse
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

open DworkFamily.R.I in
theorem reference_point_class_even {N n u p f : ℕ} [Fact p.Prime] {L : Fld} {S : Sg (kp L)} {c : Qb} {jp : Qb →+* Ql p}
    {Jp : Jac p jp} {Fp : Fam N n u p jp Jp} {om : G →* (kl p)ˣ} (A B : PolarisedRepWithAdjoint S L n (kl p)) {ρb : Rep n (kl p)}
    (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (s : G) (hN : 0 < N) (hc : c ≠ 0) (hf : 0 < f) (hev : Even n) (hp : p ≠ 2)
    (cm : CM (kp L) L) (tf : IsTransportedFamily A N c Fp.R om) (tg : IsTargetRep B ρb om) (hom : IsCyclotomicCharacterPower p N om)
    (hJA : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (A.J h))
    (hJB : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (B.J h)) (hs : EllipticTateModule.IsComplexConjugation₄ s) (hn0 : 0 < n) (hdv : n ∣ p ^ f - 1)
    (hrat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (A.ρ h))
    (cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (A.J h) = cv p f (A.ρ k) * cv p f (B.J h))
    (hgeo : ∀ k, S.σ k = 1 → cv p f (A.ρ k) = 1)
    (fd : DworkFamily.ResidualMatchingAllRanks.FermatFibreFormSquareDet Fp L c (p ^ f)) (ok : DworkFamily.FontaineMazurAllRanks.ResidualModelDetPower N n p (p ^ f) L ρb) :
    ConjugateByGeometricDetClass f A B p0 {s} := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  by_cases hex : ∃ g0, MemPlaceDecompositionGroup p0 g0 ∧ S.σ g0 = s
  swap
  · exact ⟨1, by simpa using Fr.fix_one (p := p) (f := f), ⟨1, map_one _, by rw [rho_one, detClass_one hn0 hdv]⟩, fun g hg hσ => (hex ⟨g, hg, hσ⟩).elim⟩
  obtain ⟨g0, hg0, hσ0⟩ := hex
  obtain ⟨φ, hφ⟩ := id hs
  have hconj : GreenbergWilesCohomology.Conj s := ⟨φ, fun x => by rw [hφ]; rfl⟩
  have hout : S.σ g0 ∉ Gal L := hσ0 ▸ cm.cx s hconj
  have hconj0 : GreenbergWilesCohomology.Conj (S.σ g0) := hσ0 ▸ hconj
  obtain ⟨μA, hFA⟩ := hJA g0 hout
  obtain ⟨μB, hFB⟩ := hJB g0 hout
  obtain ⟨sA, xA, hxAq, hxA⟩ := family_form_symm_and_det_isSquare A tf hN hc cm p0 g0 hg0 hconj0 hout hrat fd μA hFA
  obtain ⟨sB, xB, hxBq, hxB⟩ := rep_form_symm_and_det_isSquare B tg hom cm hev ok g0 hconj0 hout μB hFB
  have dA := unit_det (A.J g0)
  have dB := unit_det (B.J g0)
  have dsm : ∀ (μ : (kl p)ˣ) (J : Mat n (kl p)), IsUnit J.det → ((μ : kl p) • J).det ≠ 0 := by
    intro μ J hJ
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) hJ.ne_zero
  have hxB0 : xB ≠ 0 := by
    rintro rfl
    exact dsm μB _ dB (by rw [← hxB]; ring)
  set x := xA / xB with hxdef
  have hxq : x ^ (p ^ f) = x := by rw [hxdef, div_pow, hxAq, hxBq]
  have hx : x ^ 2 = ((μA : kl p) • (A.J g0).val).det / ((μB : kl p) • (B.J g0).val).det := by
    rw [hxdef, div_pow, hxA, hxB]
  have hz : (1 : kl p) ^ 2 = (x ^ 2) ^ ((p ^ f - 1) / n) := by
    obtain ⟨k, hk, hck⟩ := cJ g0 hout
    rw [hgeo k hk, one_mul, detClass_eq_det_pow hn0 hdv hFA, detClass_eq_det_pow hn0 hdv hFB] at hck
    rw [hx, div_pow, hck, div_self (pow_ne_zero _ (dsm μB _ dB)), one_pow]
  obtain ⟨Y, ν, hY, hdet, hν, hνq, hYJ, hYd⟩ := DworkFamily.ResidualMatchingAllRanks.exists_rational_similitude_det_class p (kl p) n f ((μB : kl p) • (B.J g0).val)
    ((μA : kl p) • (A.J g0).val) hp hf hn0 hev hdv hFB hFA (by rw [Matrix.transpose_smul, sB])
    (by rw [Matrix.transpose_smul, sA]) (dsm _ _ dB) (dsm _ _ dA) x hxq hx 1 hz
  have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hdet
  have cls : ∃ k, S.σ k = 1 ∧ cv p f (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) = cv p f (A.ρ k) := by
    refine ⟨1, map_one _, ?_⟩
    rw [cv_eq_det_pow_of_fix hn0 hdv (M := Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet) hY, rho_one, detClass_one hn0 hdv]
    exact hYd
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet, hY, cls, fun g hg hσ => ?_⟩
  have hσ' : S.σ (g0⁻¹ * g) = 1 := by rw [map_mul, map_inv, hσ0, hσ, inv_mul_cancel]
  rw [ad_eq A (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul (st_inv hg0) hg) hσ'), ad_eq B (targetRep_adjoint_eq_one tg hσ'),
    A.adjoint_eq_outer g0 hout, B.adjoint_eq_outer g0 hout]
  have eZ : (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet).val = Y := rfl
  rw [eZ]
  funext M
  simp only [Function.comp]
  rw [innerAut_outerAut Y _ hYu M]
  have hu : IsUnit (Y * (B.J g0).val * Yᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hYu.mul dB).mul hYu
  have e1 : C.out (Y * (B.J g0).val * Yᵀ) = C.out (A.J g0).val := by
    rw [← out_smul _ hu μB.ne_zero]
    have : (μB : kl p) • (Y * (B.J g0).val * Yᵀ) = ν • (μA : kl p) • (A.J g0).val := by
      rw [← hYJ]; simp
    rw [this, smul_smul, out_smul _ dA (mul_ne_zero hν μA.ne_zero)]
  rw [e1]
end DworkFamily.ResidualMatchingAllRanks.ReferencePointEvenRank

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkCurveStepClass
open DworkFamily DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurveGroupTransport DworkFamily.ResidualMatchingAllRanks.DworkCurveGroupTransport.F DworkFamily.ResidualMatchingAllRanks.DworkPolarisedFibre DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation DworkFamily.ResidualMatchingAllRanks.DworkSpecialisation.G DworkFamily.ResidualMatchingAllRanks.DworkCurvePolarisationInputs DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation DworkFamily.ResidualMatchingAllRanks.DworkMonodromyPolarisation.P DworkFamily.ResidualMatchingAllRanks.FiniteFieldMonodromyPolarisation DworkFamily.ResidualMatchingAllRanks.ReferencePointClass
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq

open DworkFamily.R.Z in
theorem res2cX (hi1 : HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (N n u p f f' l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
    (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld)
    (c : Qb) (ρb : Rep n (kl p)) (Y : Fld) (hJ : PolarisationRationalOverFq N n p (p ^ f') L ρb) (par : IsDworkParameterAnyRank N n u)
    (hl1 : l ≡ 1 [MOD N]) (hp2 : p ≠ 2) (fd' : f' ∣ f) (f0 : 0 < f')
    (auxiliary_condition : BigMonodromyGoursatFq Fp Fl (p ^ f')) (fam : FamSq Fp (p ^ f') L) (hdv : n ∣ p ^ f' - 1)
    (hps : ∀ g ∈ Gal L, PSq (p ^ f') (ρb g)) (fd : Fd L) (hK0 : K0 N n u ≤ L)
    (hout : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) (hc : c ∈ kp L) (hc0 : c ≠ 0)
    (rok : ResidualRepHypothesesFq N n p (p ^ f') L ρb) (hnp : n < p)
    (rx : Even n → DworkFamily.FontaineMazurAllRanks.ResidualModelDetPower N n p (p ^ f') L ρb) (fdx : Even n → DworkFamily.ResidualMatchingAllRanks.FermatFibreFormSquareDet Fp L c (p ^ f'))
    (geo : Even n → ∀ Xp : GL (Fin n) (kl p), (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f') ((μ : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val))) → ∀ g, Geo g → ∀ μ : (kl p)ˣ,
      C.Fix (p ^ f') ((μ : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val)) →
      ∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = ((μ : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val)).det)
    (hL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
      (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1)
    (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (hLY : L ≤ Y) :
    ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
      ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have cm : CM (kp L) L := fd.1
  have hN : 0 < N := by have := par.three; omega
  have hn : 0 < n := par.np.pos
  have hq : 1 < p ^ f' := Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨S⟩ := sig (kp L)
  obtain ⟨Θ⟩ := dworkCurveGroupExists_holds img N n u L c S par hK0 hc hc0
  obtain ⟨op, hop⟩ := om p N
  obtain ⟨ol, hol⟩ := om l N
  obtain ⟨Y0, hrat0, hsl0, hcl0⟩ := fam
  obtain ⟨Ap0, tp0, hAp0⟩ := dworkPolarisedFibreAllRanks_holds polarisedRepConstruction_holds dworkSpecialisationCompat_holds N n u p jp Jp Fp L c S Θ Y0 op par cm hK0 hout hc hc0 hop
    (monodromy_polarised_of_irreducible_lt C.brauerNesbittIrreducibleCase_holds par Fp hnp auxiliary_condition.residual_irreducible_at_p) auxiliary_condition.irreducible_mod_p
  obtain ⟨Al, tl, hAl⟩ := dworkPolarisedFibreAllRanks_holds polarisedRepConstruction_holds dworkSpecialisationCompat_holds N n u l jl Jl Fl L c S Θ 1 ol par cm hK0 hout hc hc0 hol
    (dworkMonodromyPolarised_holds C.brauerNesbittIrreducibleCase_holds N n u l jl Jl Fl par hl1 auxiliary_condition.residual_irreducible_at_ell) auxiliary_condition.irreducible_mod_l
  have gr0 := dwork_goursat_class Fp Fl L c S Θ par f0 hnp auxiliary_condition Y0 hrat0 hsl0 Ap0 Al hAp0 hAl
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨Bp, gp, rq, jq⟩ := exists_target_rep_rational_Fq polarisedRepConstruction_holds N n p (p ^ f') L S ρb op cm hop rok hJ
  obtain ⟨W, hWf, h₁, hWJ⟩ : ∃ W : GL (Fin n) (kl p), C.Fix (p ^ f') W.val ∧ ∃ h₁ : FunctionFieldGaloisGroup (kp L),
      ∀ h, S.σ h ∉ Gal L → S.σ h₁ ∉ Gal L ∧
        cv p f' (W * Ap0.J h₁ * (DworkFamily.R.B.InverseTransposeHom₅ n _ W)⁻¹) = cv p f' (Bp.J h₁) := by
    rcases Nat.even_or_odd n with hev | hodd'
    · obtain ⟨s₁, hs₁⟩ := DworkFamily.ResidualMatchingAllRanks.exists_conj
      obtain ⟨h₁, hst, hσ₁⟩ := S.lift 0 p0 s₁ (DworkFamily.BrauerDescentConjugateFields.tr_conj cm.tr hs₁) (map_zero s₁)
      have hc₁ : GreenbergWilesCohomology.Conj (S.σ h₁) := hσ₁ ▸ hs₁
      have hh₁ : S.σ h₁ ∉ Gal L := cm.cx _ hc₁
      obtain ⟨μ₀, hμ₀⟩ := gr0.projFixedOutside h₁ hh₁
      obtain ⟨ν₀, hν₀⟩ := jq h₁ hh₁
      obtain ⟨-, xA, hxAq, hxA⟩ := DworkFamily.ResidualMatchingAllRanks.TransposeInverse.family_form_symm_and_det_isSquare Ap0 tp0 hN hc0 cm p0 h₁ hst hc₁ hh₁ gr0.rat (fdx hev) μ₀ hμ₀
      obtain ⟨-, xB, hxBq, hxB⟩ := DworkFamily.ResidualMatchingAllRanks.TransposeInverse.rep_form_symm_and_det_isSquare Bp gp hop cm hev (rx hev) h₁ hc₁ hh₁ ν₀ hν₀
      have hxA0 : xA ≠ 0 := fun h => det_smul_ne μ₀ (by rw [← hxA, h]; ring)
      have hxB0 : xB ≠ 0 := fun h => det_smul_ne ν₀ (by rw [← hxB, h]; ring)
      have hvn : ((xB / xA) ^ ((p ^ f' - 1) / n)) ^ n = 1 := by
        rw [← pow_mul, Nat.div_mul_cancel hdv]
        exact pow_q1 (div_ne_zero hxB0 hxA0) (by rw [div_pow, hxAq, hxBq]) (Fact.out : p.Prime).pos
      obtain ⟨w, hw0, hwq, hwt⟩ := exists_fixed_pow_eq_of_pow_eq_one hn hdv hq hvn
      have hWf' := cornerDiagonal_frobenius_fixed hn (Units.mk0 w hw0) hwq
      refine ⟨dg hn (Units.mk0 w hw0), hWf', h₁, fun _ _ => ⟨hh₁, ?_⟩⟩
      have cW : cv p f' (dg hn (Units.mk0 w hw0)) = (xB / xA) ^ ((p ^ f' - 1) / n) := by
        rw [cv_eq_det_pow_of_fix hn hdv hWf', det_cornerDiagonal]; exact hwt
      have fW1 : C.Fix (p ^ f') (((1 : (kl p)ˣ) : kl p) • (dg hn (Units.mk0 w hw0)).val) := by simpa using hWf'
      rw [detClass_mul hn hdv (fix_mul_smul fW1 hμ₀) (fix_inv_smul (fix_inv_smul_transposeInverse fW1)), detClass_mul hn hdv fW1 hμ₀,
        detClass_inv hn hdv (fix_inv_smul_transposeInverse fW1), cv_TH_eq_inv hn hdv fW1, inv_inv, cW, detClass_eq_det_pow hn hdv hμ₀, detClass_eq_det_pow hn hdv hν₀,
        ← hxA, ← hxB, div_pow, ← pow_mul, ← pow_mul]
      field_simp
      ring
    · by_cases hex : ∃ h₁ : FunctionFieldGaloisGroup (kp L), S.σ h₁ ∉ Gal L
      · obtain ⟨h₁, hh₁⟩ := hex
        obtain ⟨μ₀, hμ₀⟩ := gr0.projFixedOutside h₁ hh₁
        obtain ⟨ν₀, hν₀⟩ := jq h₁ hh₁
        have hA0 : cv p f' (Ap0.J h₁) ≠ 0 := by rw [detClass_eq_det_pow hn hdv hμ₀]; exact pow_ne_zero _ (det_smul_ne μ₀)
        set t := cv p f' (Bp.J h₁) * (cv p f' (Ap0.J h₁))⁻¹ with ht_def
        have ht : t ^ n = 1 := by
          rw [ht_def, mul_pow, inv_pow, cv_pow_eq_one hn hdv hν₀, cv_pow_eq_one hn hdv hμ₀, inv_one, one_mul]
        obtain ⟨r, hr⟩ := hodd'
        obtain ⟨w, hw0, hwq, hwt⟩ := exists_fixed_pow_eq_of_pow_eq_one hn hdv hq (t := t ^ (r + 1))
          (by rw [← pow_mul, mul_comm, pow_mul, ht, one_pow])
        have hWf' := cornerDiagonal_frobenius_fixed hn (Units.mk0 w hw0) hwq
        refine ⟨dg hn (Units.mk0 w hw0), hWf', h₁, fun _ _ => ⟨hh₁, ?_⟩⟩
        have cW : cv p f' (dg hn (Units.mk0 w hw0)) = t ^ (r + 1) := by
          rw [cv_eq_det_pow_of_fix hn hdv hWf', det_cornerDiagonal]; exact hwt
        have fW1 : C.Fix (p ^ f') (((1 : (kl p)ˣ) : kl p) • (dg hn (Units.mk0 w hw0)).val) := by simpa using hWf'
        rw [detClass_mul hn hdv (fix_mul_smul fW1 hμ₀) (fix_inv_smul (fix_inv_smul_transposeInverse fW1)), detClass_mul hn hdv fW1 hμ₀,
          detClass_inv hn hdv (fix_inv_smul_transposeInverse fW1), cv_TH_eq_inv hn hdv fW1, inv_inv, cW]
        calc t ^ (r + 1) * cv p f' (Ap0.J h₁) * t ^ (r + 1) = t ^ (2 * (r + 1)) * cv p f' (Ap0.J h₁) := by ring
          _ = t ^ (n + 1) * cv p f' (Ap0.J h₁) := by rw [show 2 * (r + 1) = n + 1 by omega]
          _ = t * cv p f' (Ap0.J h₁) := by rw [pow_succ, ht, one_mul]
          _ = _ := by rw [ht_def, mul_assoc, inv_mul_cancel₀ hA0, mul_one]
      · exact ⟨1, by simpa using Fr.fix_one (p := p) (f := f') (n := n) (K := kl p), 1,
          fun h hh => (hex ⟨h, hh⟩).elim⟩
  have irr0 := transported_family_commutant_scalar Fp Fl L c S Θ auxiliary_condition Y0 Ap0 hAp0
  obtain ⟨Ap, hAρ, hAl', hAJ⟩ := exists_conj_polarisedRep polarisedRepConstruction_holds cm Ap0 W irr0
  have tp : IsTransportedFamily Ap N c Fp.R op := isTransportedFamily_conj W hAρ hAl' tp0
  have hAp : ∀ h, Ap.ρ h = (Y0 * W⁻¹)⁻¹ * Fp.rhob (Θ.g h) * (Y0 * W⁻¹) := fun h => by
    rw [hAρ, hAp0]; group
  have hWi : C.Fix (p ^ f') W⁻¹.val := fix_inv W hWf
  have hratW : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f') ((μ : kl p) • ((Y0 * W⁻¹)⁻¹.val * (Fp.rhob g).val * (Y0 * W⁻¹).val)) := by
    intro g hg
    obtain ⟨μ, hμ⟩ := hrat0 g hg
    refine ⟨μ, ?_⟩
    have e : (μ : kl p) • ((Y0 * W⁻¹)⁻¹.val * (Fp.rhob g).val * (Y0 * W⁻¹).val) =
        W.val * ((μ : kl p) • (Y0⁻¹.val * (Fp.rhob g).val * Y0.val)) * W⁻¹.val := by
      simp only [mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e]; exact fix_mul (fix_mul hWf hμ) hWi
  have hslW : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f') A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn ((Y0 * W⁻¹).val * A.val * (Y0 * W⁻¹)⁻¹.val) := by
    intro A hA hd
    obtain ⟨g, hg, e⟩ := hsl0 (W⁻¹ * A * W) (by simp only [Units.val_mul]; exact fix_mul (fix_mul hWi hA) hWf)
      (by
        simp only [Units.val_mul, Matrix.det_mul]
        rw [hd, mul_one, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
    refine ⟨g, hg, ?_⟩
    rw [e]
    congr 1
    simp only [← Units.val_mul]
    congr 1
    group
  have gr := dwork_goursat_class Fp Fl L c S Θ par f0 hnp auxiliary_condition (Y0 * W⁻¹) hratW hslW Ap Al hAp hAl
  have hgeoA : Even n → ∀ k, S.σ k = 1 → cv p f' (Ap.ρ k) = 1 := by
    intro hev k hk
    obtain ⟨μ, hμ⟩ := gr.rat k (by rw [hk]; exact (Gal L).one_mem)
    have e : (Ap.ρ k).val = (Y0 * W⁻¹)⁻¹.val * (Fp.rhob (Θ.g k)).val * (Y0 * W⁻¹).val := by
      rw [hAp k]; simp only [Units.val_mul]
    have hμ' := hμ
    rw [e] at hμ'
    obtain ⟨a, haq, han⟩ := geo hev (Y0 * W⁻¹) hratW (Θ.g k) (Θ.geo k hk) μ hμ'
    rw [detClass_eq_det_pow hn hdv hμ, e, ← han, ← pow_mul, Nat.mul_div_cancel' hdv]
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply det_smul_ne (M := Ap.ρ k) μ
      rw [e, ← han, zero_pow hn.ne']
    exact pow_q1 ha0 haq (Fact.out : p.Prime).pos
  obtain ⟨Bl, X, gl, hX, hBl⟩ := targetRepModL_holds N n l L S c Fl.R ol Al p0 hN hc0 cm tl
  have hb0 : ∀ h, S.σ h ∈ Gal L → cv p f' (Bp.ρ h) = 1 := fun h hh => by
    rw [gp.hρ h hh]; exact cv_eq_one_of_pSq hn hdv (hps _ hh)
  have cρ : ∀ h, S.σ h ∈ Gal L → ∃ k, S.σ k = 1 ∧ cv p f' (Ap.ρ h) = cv p f' (Ap.ρ k) * cv p f' (Bp.ρ h) := by
    intro h hh
    obtain ⟨k', hk', hps'⟩ := hcl0 (Θ.g h) (S.σ h) (Θ.ovr h) hh (Θ.in0 h hh)
    obtain ⟨k, hk, rfl⟩ := Θ.geo' k' hk'
    have hkL : S.σ k ∈ Gal L := by rw [hk]; exact (Gal L).one_mem
    obtain ⟨μ, hμ⟩ := gr.rat h hh
    obtain ⟨ν, hν⟩ := gr.rat k hkL
    have e : Ap.ρ h * (Ap.ρ k)⁻¹ = W * (Y0⁻¹ * Fp.rhob (Θ.g h) * (Fp.rhob (Θ.g k))⁻¹ * Y0) * W⁻¹ := by
      rw [hAp, hAp]; group
    have c1 : cv p f' (Ap.ρ h * (Ap.ρ k)⁻¹) = 1 := by
      rw [e]; exact cv_eq_one_of_pSq hn hdv (detClassTrivial_conj hWf hps')
    rw [detClass_mul hn hdv hμ (fix_inv_smul hν), detClass_inv hn hdv hν] at c1
    have hk0 : cv p f' (Ap.ρ k) ≠ 0 := by rw [detClass_eq_det_pow hn hdv hν]; exact pow_ne_zero _ (det_smul_ne ν)
    exact ⟨k, hk, by rw [hb0 h hh, mul_one]; exact (mul_inv_eq_one₀ hk0).1 c1⟩
  have cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f' (Ap.J h) = cv p f' (Ap.ρ k) * cv p f' (Bp.J h) := by
    intro h hh
    obtain ⟨hh₁, e₁⟩ := hWJ h hh
    have ht : S.σ (h₁⁻¹ * h) ∈ Gal L := by
      rw [map_mul, map_inv]
      exact cm.two _ ((Gal (kp L)).inv_mem (S.mem h₁)) _ (S.mem h)
        (fun e => hh₁ (by simpa using (Gal L).inv_mem e)) hh
    obtain ⟨k, hk, hck⟩ := cρ _ ht
    have hkL : S.σ k ∈ Gal L := by rw [hk]; exact (Gal L).one_mem
    obtain ⟨μA, hμA⟩ := gr.projFixedOutside h₁ hh₁
    obtain ⟨μB, hμB⟩ := jq h₁ hh₁
    obtain ⟨νA, hνA⟩ := gr.rat _ ht
    obtain ⟨νB, hνB⟩ := rq _ ht
    obtain ⟨νk, hνk⟩ := gr.rat k hkL
    have eA := cv_J_mul hn hdv Ap hh₁ ht hμA hνA
    have eB := cv_J_mul hn hdv Bp hh₁ ht hμB hνB
    rw [mul_inv_cancel_left] at eA eB
    have eJ : cv p f' (Ap.J h₁) = cv p f' (Bp.J h₁) := by rw [hAJ]; exact e₁
    refine ⟨k⁻¹, by rw [map_inv, hk, inv_one], ?_⟩
    rw [eA, eB, eJ, hck, rho_inv Ap hkL, detClass_inv hn hdv hνk]
    ring
  obtain ⟨k1, k2⟩ := exists_simultaneous_adjoint_conj hn hdv Ap Bp Al Bl p0 gr rq jq hBl cρ cJ
  obtain ⟨K, Kn, Ko, Ki, Kp⟩ := kx N n p l L S c Fp.R Fl.R op ol Ap Bp Al Bl ρb _ p0 hN hc0 cm tp tl gp gl
  have hD0 : IsSplitPlaceSetAwayFromEll p L ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨Ss, s1, s2, s3⟩ := exists_place_representatives_division p l L ∅ Fact.out cm.tr.1 hD0
  have hSl : ∀ P ∈ Ss, (l : Zb) ∈ P := fun P h => (s1 P h).2.resolve_left (by simp)
  let Ad := Ap.Ad.prod Al.Ad
  let Bd := Bp.Ad.prod Bl.Ad
  have hKq : ∀ h ∈ K, Ad h = 1 ∧ Bd h = 1 := fun h hh => by
    obtain ⟨-, -, -, a1, a2, a3, a4⟩ := Kp h hh
    simp [Ad, Bd, Prod.ext_iff, a1, a2, a3, a4]
  have hBg : ∀ k, S.σ k = 1 → Bd k = 1 := fun k hk => by
    simp [Bd, Prod.ext_iff, adjoint_eq_one_of_isTargetRep gp k hk, adjoint_eq_one_of_isTargetRep gl k hk]
  have hkk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * Bd h := fun h => by
    obtain ⟨k, e1, e2, e3⟩ := k1 h
    exact ⟨k, e1, Prod.ext e2 e3⟩
  let d : (kp L)[X] := Polynomial.X ^ N - Polynomial.C ⟨c, hc⟩
  have hd0 : d ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN _
  obtain ⟨t0, pa, hdt, hina, hsur⟩ := exists_reference_point_hilbert_irreducibility S Ad Bd hi1 fi cm K Kn Ko Y fY gY hKq hBg hkk d hd0
  have ht0 : ((t0 : Qb)) ∈ kp L := t0.2
  have hta : (algebraMap (kp L) Qb t0) ^ N ≠ c := fun e => hdt (by
    have e' : t0 ^ N = ⟨c, hc⟩ := Subtype.ext (by simpa using e)
    simp [d, e'])
  obtain ⟨-, sp, Xp, hXp⟩ := tp.spc _ pa L hta cm.fd le_rfl (cm.le ht0)
  obtain ⟨-, sl, Xl, hXl⟩ := tl.spc _ pa L hta cm.fd le_rfl (cm.le ht0)
  obtain ⟨N1, f1, e1⟩ := rok.sm
  obtain ⟨N2, f2, e2⟩ := gl.sm
  obtain ⟨N3, f3, e3⟩ := sp
  obtain ⟨N4, f4, e4⟩ := sl
  obtain ⟨W, fW, hYW, w1, w2, w3, w4⟩ := five Y N1 N2 N3 N4 fY f1 f2 f3 f4
  have hLW : L ≤ W := hLY.trans hYW
  have hW : ∀ h, MemPlaceDecompositionGroup pa h → S.σ h ∈ Gal W → Ad h = 1 ∧ Bd h = 1 := fun h hs hm => by
    have hgL : S.σ h ∈ Gal L := Gal_anti hLW hm
    have a1 : ρb (S.σ h) = 1 := e1 _ hgL (Gal_anti w1 hm)
    have a2 := e2 _ hgL (Gal_anti w2 hm)
    have a3 := e3 _ hgL (Gal_anti w3 hm)
    have a4 := e4 _ hgL (Gal_anti w4 hm)
    have b1 : Ap.Ad h = 1 := ad_one Ap h hgL (by rw [hXp h hs hgL, a3, mul_one, mul_inv_cancel])
    have b2 : Al.Ad h = 1 := ad_one Al h hgL (by rw [hXl h hs hgL, a4, mul_one, mul_inv_cancel])
    have b3 : Bp.Ad h = 1 := ad_one Bp h hgL (by rw [gp.hρ h hgL, a1])
    have b4 : Bl.Ad h = 1 := ad_one Bl h hgL (by rw [gl.hρ h hgL]; exact a2)
    exact ⟨Prod.ext b1 b2, Prod.ext b3 b4⟩
  obtain ⟨T, t1, t2⟩ := exists_auxiliary_places_all_cosets S Ad Bd cheb cm pa ht0 Y W fW fY cm.fd hLW hYW hLY hW hsur {l}
  obtain ⟨Sa, sub, sa2, s4⟩ := exists_place_representatives₂ (kp L) T
  have hoff : ∀ P ∈ Sa, (l : Zb) ∉ P := fun P h => (t1 P (sub h)).2.1 l (by simp) Fact.out
  have hmx : ∀ P ∈ Ss ∪ Sa, P.IsMaximal := fun P h => by
    rcases Finset.mem_union.1 h with h | h
    · exact (s1 P h).1
    · exact (t1 P (sub h)).1
  have hsm : ∀ P ∈ Ss ∪ Sa, ∀ P' ∈ Ss ∪ Sa, Same (kp L) P P' → P = P' := fun P h P' h' e => by
    rcases Finset.mem_union.1 h with a | a <;> rcases Finset.mem_union.1 h' with b | b
    · exact s2 P a P' b e
    · obtain ⟨g, -, e⟩ := e
      refine absurd (nat_smul_mem (s := g⁻¹) ?_) (hoff P' b)
      rw [e, inv_smul_smul]
      exact hSl P a
    · obtain ⟨g, -, e⟩ := e
      exact absurd (nat_smul_mem (s := g) (e ▸ hSl P' b)) (hoff P a)
    · exact sa2 P a P' b e
  have hdis : ∀ P ∈ Ss, P ∉ Sa := fun P h h' => hoff P h' (hSl P h)
  have spl : ∀ P ∈ Ss, loc (kp L) P ≤ Gal L := fun P hP => (hL P (s1 P hP).1 (hSl P hP)).2.1
  have ref : ∀ P : Ideal Zb, ∃ k, P ∈ Ss → S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc (kp L) P →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
    intro P
    by_cases hP : P ∈ Ss
    · have : ConjugateByGeometricDetClass f' Ap Bp p0 (loc (kp L) P) := by
        have hsc := hL P (s1 P hP).1 (hSl P hP)
        refine ⟨1, by simpa using Fr.fix_one (p := p) (f := f') (n := n) (K := kl p),
          ⟨1, map_one _, by rw [rho_one, detClass_one hn hdv]⟩, fun g hst hσ => ?_⟩
        have hm : S.σ g ∈ Gal L := hsc.2.1 hσ
        obtain ⟨⟨a, ha⟩, b, hb⟩ := hsc.2.2 _ (⟨hσ.1, hm⟩ : S.σ g ∈ Dec P ⊓ Gal L)
        obtain ⟨-, X', hX'⟩ := DworkFamily.R.I.isHom_red_and_exists_conj tp hN hc0 cm p0
        have e1 : Ap.Ad g = 1 := by
          refine DworkFamily.R.I.ad_one Ap hm (a := b) ?_
          rw [hX' g hst hm]
          have : (X' * red (Fp.R c 0) (S.σ g) * X'⁻¹).val =
              X'.val * (red (Fp.R c 0) (S.σ g)).val * X'⁻¹.val := rfl
          rw [this, hb]
          simp
        have e2 : Bp.Ad g = 1 := by
          refine DworkFamily.R.I.ad_one Bp hm (a := a) ?_
          rw [gp.hρ g hm, ha]
        rw [e1, e2]
        rfl
      obtain ⟨k, hk⟩ := k2 _ this
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hP⟩
  choose k₀ hk₀ using ref
  obtain ⟨M, a, pb, gal, tr, ha, hd, hfix, hS, hSa⟩ := moret_bailly_adjoint_action_general img fi (kp L) S _ Ad Bd K p0 Ss Sa d k₀ t0 pa cm.tr hmx hsm
    hdis
    (by
      rw [eval_sub, eval_pow, eval_X, eval_C, zero_pow hN.ne', zero_sub, neg_ne_zero]
      exact fun h => hc0 (congrArg Subtype.val h)) hdt Kn Ko Ki hina hKq hBg hkk
    (fun P hP => ⟨(hk₀ P hP).1, fun g h1 h2 => Prod.ext ((hk₀ P hP).2.2 g h1 h2).1 ((hk₀ P hP).2.2 g h1 h2).2⟩)
    (fun P hP g h1 h2 => (t1 P (sub hP)).2.2.2 g h1 h2.1)
    (fun s hs => by
      obtain ⟨k, e1, -, e3⟩ := k2 {s} (by
        rcases Nat.even_or_odd n with hev | hodd
        · exact DworkFamily.ResidualMatchingAllRanks.ReferencePointEvenRank.reference_point_class_even Ap Bp p0 s hN hc0 f0 hev hp2 cm tp gp hop gr.projFixedOutside jq hs hn hdv gr.rat cJ (hgeoA hev) (fdx hev) (rx hev)
        · exact reference_point_class_of_rational Ap Bp p0 s hN hc0 f0 hodd hp2 cm tp gp gr.projFixedOutside jq hs hn hdv gr.rat cJ)
      exact ⟨k, e1, fun g h1 h2 => Prod.ext (e3 g h1 h2).1 (e3 g h1 h2).2⟩)
  have hac : a ^ N ≠ c := by
    intro h; apply hd
    simp only [d]
    rw [map_sub, map_pow, aeval_X, aeval_C, h]
    exact sub_self c
  obtain ⟨η, cdp, isop, hη⟩ := out N n p L M S c a Fp.R op Ap Bp ρb pb hn cm gal.1 tr ha hac tp gp
    (fun g h1 h2 => congrArg Prod.fst (hfix g h1 h2))
  obtain ⟨η', cdl, isol, hη'⟩ := out N n l L M S c a Fl.R ol Al Bl _ pb hn cm gal.1 tr ha hac tl gl
    (fun g h1 h2 => congrArg Prod.snd (hfix g h1 h2))
  have s5 : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ P ∈ Ss, ∃ s ∈ Gal (kp L), P' = s • P :=
    fun P' hP' h => s3 P' hP' (Or.inr h)
  have splM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp L) P ≤ Gal M := by
    intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact (hS P hP s hs).1
  have setup : ∀ P ∈ Ss, ∀ s ∈ Gal (kp L), ∀ τ ∈ Dec (s • P), τ ∈ Gal (M ⊔ L) → ∃ w g g₂, S.σ w = s ∧
      Al.Ad w = Bl.Ad w ∧ MemPlaceDecompositionGroup pb g ∧ S.σ g = τ ∧ MemPlaceDecompositionGroup p0 g₂ ∧ S.σ g₂ = s⁻¹ * τ * s ∧ S.σ g₂ ∈ loc L P ∧
      S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ ∧ g⁻¹ * (w * g₂ * w⁻¹) ∈ K := by
    intro P hP s hs τ h1 h2
    obtain ⟨-, -, w, w1, w2, w3⟩ := hS P hP s hs
    have hτ : τ ∈ Gal (kp L) := gal_le cm.le (gal_sup h2).2
    obtain ⟨g, g1, g2⟩ := S.lift a pb τ hτ ((gal_sup h2).1 ⟨a, ha⟩)
    have hm : s⁻¹ * τ * s ∈ loc (kp L) P := ⟨dec_conj h1, (Gal (kp L)).mul_mem ((Gal (kp L)).mul_mem (inv_mem hs) hτ) hs⟩
    obtain ⟨g₂, e1, e2⟩ := S.lift 0 p0 _ hm.2 (map_zero _)
    have e3 : S.σ g = s * S.σ g₂ * s⁻¹ := by rw [g2, e2]; group
    refine ⟨w, g, g₂, w1, ?_, g1, g2, e1, e2, ?_, by rw [w1, e3], w3 g g₂ g1 e1 (e2 ▸ hm) e3⟩
    · have := congrArg Prod.snd w2
      simpa [Ad, Bd, (hk₀ P hP).2.1] using this
    · rw [e2]; exact ⟨hm.1, spl P hP hm⟩
  refine ⟨M, a, η, η', ⟨tr, gal, ha, by simp, fun P h h' => splM P h h', ?_, iso_tw _ _ _ X _ isol, isop, cdl, cdp,
    ?_, by simp⟩, ?_⟩
  · intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact good N P s a c hN (s1 P hP).1 (hS P hP s⁻¹ (inv_mem hs)).2.1 (hL _ hP' h).1
  · intro P' hP' h τ hτ
    have h' := h.resolve_left (by simp)
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h'
    obtain ⟨w, g, g₂, w1, w2, g1, g2, e1, -, e3, e4, e5⟩ := setup P hP s hs τ hτ.1 hτ.2
    obtain ⟨w0, v1, v2⟩ := S.lift 0 p0 s hs (map_zero _)
    have := hη' g g1 (g2 ▸ hτ.2)
    rw [← g2]
    exact trl_holds n l L S Al (fun τ => X * red (Fl.R c 0) τ * X⁻¹) p0 K w w0 g g₂ _ hn cm hX (fun h hh => ⟨(Kp h hh).1, (Kp h hh).2.2.1⟩) v1
      (v2.trans w1.symm) (w2.trans (hBl w w0 v1 (v2.trans w1.symm))) e1 e3.2 e4 e5 this
  · refine disjointOfFrobeniusCosets_holds L M Y fY gY hLY fun g hg => ?_
    obtain ⟨P, hP, φ, hF, hφ⟩ := t2 g hg
    obtain ⟨P', hP', s, hs, e⟩ := s4 P hP
    obtain ⟨m1, -, m3, -⟩ := t1 P hP
    exact ⟨P, φ, m1, inf_le_left.trans m3, e ▸ hSa P' hP' s hs, hF, hφ⟩
end DworkFamily.ResidualMatchingAllRanks.DworkCurveStepClass
end
end
