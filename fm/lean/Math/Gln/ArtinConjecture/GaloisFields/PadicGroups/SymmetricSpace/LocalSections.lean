import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertObjects
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.NormalisedInvariantMeasureExistence
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem sig_f (a : Q.y.K) : Q.σ (Q.e.f a) = Q.e.f a := (Q.fix _).2 ⟨a, rfl⟩

theorem f_eq_zero {a : Q.y.K} (h : Q.e.f a = 0) : a = 0 :=
  (map_eq_zero_iff Q.e.f Q.e.f.injective).1 h

theorem sig_sig (z : Q.x.K) : Q.σ (Q.σ z) = z := by
  let _ := Q.e.f.toAlgebra
  have hd : Module.finrank Q.y.K Q.x.K = 2 := Q.deg2
  have : Module.Finite Q.y.K Q.x.K := Module.finite_of_finrank_pos (by omega)
  have hli : ¬ LinearIndependent Q.y.K ![(1 : Q.x.K), z, z ^ 2] := fun h => by
    have := h.fintype_card_le_finrank; simp at this; omega
  rw [Fintype.linearIndependent_iff] at hli
  push Not at hli
  obtain ⟨c, hc, i, hi⟩ := hli
  replace hc : Q.e.f (c 0) + Q.e.f (c 1) * z + Q.e.f (c 2) * z ^ 2 = 0 := by
    simp [Fin.sum_univ_three, Algebra.smul_def] at hc; exact hc
  set w := Q.σ z with hw
  have hc' : Q.e.f (c 0) + Q.e.f (c 1) * w + Q.e.f (c 2) * w ^ 2 = 0 := by
    have := congrArg Q.σ hc
    simpa only [map_add, map_mul, map_pow, sig_f, map_zero] using this
  have key : w = z ∨ Q.σ (z + w) = z + w := by
    by_cases h2 : c 2 = 0
    · left
      by_cases h1 : c 1 = 0
      · exfalso
        rw [h1, h2, map_zero, zero_mul, zero_mul, add_zero, add_zero] at hc
        have h0 := f_eq_zero Q hc
        fin_cases i <;> simp_all
      · have e : z = Q.e.f (-(c 0) / c 1) := by
          have : Q.e.f (c 1) ≠ 0 := fun h => h1 (f_eq_zero Q h)
          rw [map_div₀, map_neg, eq_div_iff this]
          rw [h2, map_zero] at hc
          linear_combination hc
        rw [hw, e, sig_f]
    · by_cases hzw : w = z
      · exact Or.inl hzw
      · right
        have hne : z - w ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
        have h3 : (z - w) * (Q.e.f (c 1) + Q.e.f (c 2) * (z + w)) = 0 := by
          linear_combination hc - hc'
        have h4 := (mul_eq_zero.1 h3).resolve_left hne
        have h5 : Q.e.f (c 2) ≠ 0 := fun h => h2 (f_eq_zero Q h)
        have e : z + w = Q.e.f (-(c 1) / c 2) := by
          rw [map_div₀, map_neg, eq_div_iff h5]
          linear_combination h4
        rw [e, sig_f]
  rcases key with h | h
  · calc Q.σ (Q.σ z) = Q.σ w := rfl
      _ = Q.σ z := by rw [h]
      _ = z := h
  · rw [map_add] at h
    have : Q.σ w = z := by
      have h' : w + Q.σ w = w + z := by rw [h, add_comm]
      exact add_left_cancel h'
    exact this

variable {N : ℕ}

abbrev ι (N : ℕ) : Q.y.G N →* Q.x.G N := Matrix.GeneralLinearGroup.map Q.e.f

theorem ι_val (x : Q.y.G N) : (ι Q N x).val = x.val.map Q.e.f := rfl

def Ψ (N : ℕ) (g : Q.x.G N) : Q.BorelMatrixSpace N := Q.act 1 g.val

theorem conjMatrix_mul₃ (A B : Matrix (Fin N) (Fin N) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.mul_apply, map_sum]

theorem conjSquareMatrix_one : Q.entrywiseConjugate (1 : Matrix (Fin N) (Fin N) Q.x.K) = 1 := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.one_apply, apply_ite]

theorem conjSquareMatrix_add (A B : Matrix (Fin N) (Fin N) Q.x.K) : Q.entrywiseConjugate (A + B) = Q.entrywiseConjugate A + Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate]

theorem conjSquareMatrix_smul (a : Q.x.K) (A : Matrix (Fin N) (Fin N) Q.x.K) : Q.entrywiseConjugate (a • A) = Q.σ a • Q.entrywiseConjugate A := by
  ext i j; simp [QL.entrywiseConjugate]

theorem conjSquareMatrix_involutive (A : Matrix (Fin N) (Fin N) Q.x.K) : Q.entrywiseConjugate (Q.entrywiseConjugate A) = A := by
  ext i j; simp [QL.entrywiseConjugate, sig_sig]

theorem conjMatrix_baseEmbedding (x : Q.y.G N) : Q.entrywiseConjugate (ι Q N x).val = (ι Q N x).val := by
  ext i j; simp [QL.entrywiseConjugate, sig_f]

theorem conjMatrix_inv_mul (g : Q.x.G N) : Q.entrywiseConjugate (g⁻¹).val * Q.entrywiseConjugate g.val = 1 := by
  rw [← conjMatrix_mul₃, ← Units.val_mul, inv_mul_cancel, Units.val_one, conjSquareMatrix_one]

theorem conjMatrix_mul_inv (g : Q.x.G N) : Q.entrywiseConjugate g.val * Q.entrywiseConjugate (g⁻¹).val = 1 := by
  rw [← conjMatrix_mul₃, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjSquareMatrix_one]

theorem Ψ_val (g : Q.x.G N) : Ψ Q N g = (g⁻¹).val * Q.entrywiseConjugate g.val := by
  rw [Ψ, QL.act, Matrix.coe_units_inv, Matrix.mul_one]

theorem Ψ_mul (g h : Q.x.G N) : Ψ Q N (g * h) = Q.act (Ψ Q N g) h.val := by
  rw [Ψ_val, Ψ_val, QL.act, ← Matrix.coe_units_inv, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, conjMatrix_mul₃]
  simp only [Matrix.mul_assoc]

theorem Ψ_ι1 (x : Q.y.G N) : Ψ Q N (ι Q N x) = 1 := by
  rw [Ψ_val, conjMatrix_baseEmbedding, ← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem Ψ_ι (x : Q.y.G N) (g : Q.x.G N) : Ψ Q N (ι Q N x * g) = Ψ Q N g := by
  rw [Ψ_mul, Ψ_ι1]; rfl

theorem orbitMap_mem_symmetricSpace (g : Q.x.G N) : Q.InLocalSymmetricSpace (Ψ Q N g) := by
  unfold QL.InLocalSymmetricSpace
  rw [Ψ_val, conjMatrix_mul₃, conjSquareMatrix_involutive]
  calc (g⁻¹).val * Q.entrywiseConjugate g.val * (Q.entrywiseConjugate (g⁻¹).val * g.val)
      = (g⁻¹).val * (Q.entrywiseConjugate g.val * Q.entrywiseConjugate (g⁻¹).val) * g.val := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [conjMatrix_mul_inv, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem Ψ_eq {g g' : Q.x.G N} (h : Ψ Q N g = Ψ Q N g') : ∃ x, g' = ι Q N x * g := by
  set M := (g' * g⁻¹).val with hMdef
  have hM : Q.entrywiseConjugate M = M := by
    have e1 : M = g'.val * ((g⁻¹).val * Q.entrywiseConjugate g.val) * Q.entrywiseConjugate (g⁻¹).val := by
      rw [hMdef, Units.val_mul]; simp only [Matrix.mul_assoc, conjMatrix_mul_inv, Matrix.mul_one]
    rw [← Ψ_val, h, Ψ_val] at e1
    have e2 : M = Q.entrywiseConjugate g'.val * Q.entrywiseConjugate (g⁻¹).val := by
      rw [e1, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    have e3 : M = Q.entrywiseConjugate M := by
      conv_lhs => rw [e2]
      rw [hMdef, Units.val_mul, conjMatrix_mul₃]
    exact e3.symm
  have hent : ∀ i j, ∃ a, Q.e.f a = M i j := fun i j => by
    obtain ⟨a, ha⟩ := (Q.fix (M i j)).1 (by simpa [QL.entrywiseConjugate] using congrFun (congrFun hM i) j)
    exact ⟨a, ha⟩
  choose A0 hA using hent
  let A : Matrix (Fin N) (Fin N) Q.y.K := Matrix.of A0
  have hAM : A.map Q.e.f = M := Matrix.ext fun i j => hA i j
  have hdet : A.det ≠ 0 := fun h0 => by
    have h1 : M.det = 0 := by rw [← hAM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have h2 : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
    exact h2.ne_zero h1
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, ?_⟩
  have e : ι Q N (Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet) = g' * g⁻¹ := Units.ext (by
    rw [ι_val]; exact hAM)
  rw [e, inv_mul_cancel_right]

theorem sig_δ : Q.σ Q.δv = -Q.δv := by
  rw [QL.δv, Q.ext, G.δσ, map_neg]

theorem δv_ne : Q.δv ≠ 0 := by
  rw [QL.δv]; exact (map_ne_zero_iff _ (algebraMap k Q.x.K).injective).2 G.δne

theorem Ψ_sec (s : Matrix (Fin N) (Fin N) Q.x.K) (hs : Q.InLocalSymmetricSpace s) (a a' : Q.x.K) (ha : Q.σ a = a')
    (ha' : Q.σ a' = a) (hb : (a • (1 : Matrix (Fin N) (Fin N) Q.x.K) + a' • s).det ≠ 0) :
    Ψ Q N (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hb)⁻¹ = s := by
  set b := a • (1 : Matrix (Fin N) (Fin N) Q.x.K) + a' • s with hbdef
  set u := Matrix.GeneralLinearGroup.mkOfDetNeZero b hb
  have hu : u.val = b := rfl
  have hbb : Q.entrywiseConjugate b = a' • 1 + a • Q.entrywiseConjugate s := by
    rw [hbdef, conjSquareMatrix_add, conjSquareMatrix_smul, conjSquareMatrix_smul, conjSquareMatrix_one, ha, ha']
  have hsb : s * Q.entrywiseConjugate b = b := by
    rw [hbb, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hs, hbdef, add_comm]
  rw [Ψ_val, inv_inv]
  calc u.val * Q.entrywiseConjugate (u⁻¹).val = s * Q.entrywiseConjugate u.val * Q.entrywiseConjugate (u⁻¹).val := by rw [hu, hsb]
    _ = s := by rw [Matrix.mul_assoc, conjMatrix_mul_inv, Matrix.mul_one]

theorem den_ne (j : ℕ) : (j : Q.x.K) - Q.δv ≠ 0 := fun h => by
  have e : Q.δv = j := (sub_eq_zero.1 h).symm
  have h1 := sig_δ Q
  rw [e, map_natCast] at h1
  have h2 : (j : Q.x.K) = 0 := by linear_combination h1 / 2
  exact δv_ne Q (e.trans h2)

theorem sig_num (j : ℕ) : Q.σ ((j : Q.x.K) + Q.δv) = (j : Q.x.K) - Q.δv := by
  rw [map_add, map_natCast, sig_δ, sub_eq_add_neg]

theorem sig_den (j : ℕ) : Q.σ ((j : Q.x.K) - Q.δv) = (j : Q.x.K) + Q.δv := by
  rw [map_sub, map_natCast, sig_δ, sub_neg_eq_add]

def bj (j : ℕ) (s : Matrix (Fin N) (Fin N) Q.x.K) : Matrix (Fin N) (Fin N) Q.x.K :=
  ((j : Q.x.K) + Q.δv) • (1 : Matrix (Fin N) (Fin N) Q.x.K) + ((j : Q.x.K) - Q.δv) • s

theorem exists_good (s : Matrix (Fin N) (Fin N) Q.x.K) : ∃ j : ℕ, j ≤ N ∧ (bj Q j s).det ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set β : ℕ → Q.x.K := fun j => ((j : Q.x.K) + Q.δv) / ((j : Q.x.K) - Q.δv) with hβ
  have hinj : Function.Injective β := fun i j hij => by
    simp only [hβ] at hij
    rw [div_eq_div_iff (den_ne Q i) (den_ne Q j)] at hij
    have h1 : ((i : Q.x.K) - j) * (2 * Q.δv) = 0 := by linear_combination -hij
    have h2 : (2 * Q.δv) ≠ 0 := mul_ne_zero two_ne_zero (δv_ne Q)
    have h3 := (mul_eq_zero.1 h1).resolve_right h2
    exact_mod_cast sub_eq_zero.1 h3
  set p := (-s).charpoly with hp
  have hp0 : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hroot : ∀ j, j ≤ N → β j ∈ p.roots := fun j hj => by
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, hp, Matrix.eval_charpoly]
    have e : bj Q j s = ((j : Q.x.K) - Q.δv) • (Matrix.scalar (Fin N) (β j) - -s) := by
      rw [bj, sub_neg_eq_add, smul_add, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_smul,
        hβ, mul_div_cancel₀ _ (den_ne Q j)]
    have h := hcon j hj
    rw [e, Matrix.det_smul] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (den_ne Q j))
  have hsub : (Finset.range (N + 1)).image β ⊆ p.roots.toFinset := fun z hz => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    exact Multiset.mem_toFinset.2 (hroot j (by simpa [Nat.lt_succ_iff] using hj))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc
  have hc2 := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  have hdeg : p.natDegree = N := by rw [hp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [hdeg] at hc2
  omega

end ArtinGaloisProofs.NormalisedInvariantMeasureExistence
