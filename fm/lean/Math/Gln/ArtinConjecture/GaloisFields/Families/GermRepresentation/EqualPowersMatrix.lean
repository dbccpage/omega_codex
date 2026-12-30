import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.CompanionMatrix

set_option autoImplicit false

open Polynomial

noncomputable section
namespace ArtinGaloisProofs.GermFrobeniusPower

theorem coeff_charpolyRev_card {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) : M.charpolyRev.coeff (Fintype.card n) = (-1) ^ Fintype.card n * M.det := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  rw [← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim, revAt_le le_rfl, Nat.sub_self,
    Matrix.det_eq_sign_charpoly_coeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem rev_rev {R : Type*} [Semiring R] (f : R[X]) (h : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have ht : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr h)
  ext k
  rw [coeff_reverse, coeff_reverse, reverse_natDegree, ht, Nat.sub_zero, revAt_invol]

theorem rev_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (f : R[X]) (h : φ f.leadingCoeff ≠ 0) :
    (f.map φ).reverse = f.reverse.map φ := by
  unfold reverse
  rw [natDegree_map_of_leadingCoeff_ne_zero φ h, reflect_map]

theorem charpoly_coeff_zero_ne {R : Type*} [CommRing R] [Nontrivial R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (h : IsUnit M.det) : M.charpoly.coeff 0 ≠ 0 := by
  intro h0
  have := Matrix.det_eq_sign_charpoly_coeff M
  rw [h0, mul_zero] at this
  exact h.ne_zero this

theorem deg_of {T K : Type*} [CommRing T] [Field K] {n : Type*} [Fintype n] [DecidableEq n] (ι : T →+* K)
    (hι : Function.Injective ι) (g : T[X]) (D : Matrix n n K) (hg : g.map ι = D.charpolyRev)
    (ug : IsUnit (g.coeff (Fintype.card n))) : g.leadingCoeff = g.coeff (Fintype.card n) := by
  have hc0 : (g.map ι).coeff (Fintype.card n) ≠ 0 := by rw [coeff_map]; exact (ug.map ι).ne_zero
  have hle : g.natDegree ≤ Fintype.card n := by
    rw [← natDegree_map_eq_of_injective hι, hg, ← Matrix.reverse_charpoly]
    exact (reverse_natDegree_le _).trans (Matrix.charpoly_natDegree_eq_dim D).le
  have hge : Fintype.card n ≤ g.natDegree := by
    rw [← natDegree_map_eq_of_injective hι]; exact le_natDegree_of_ne_zero hc0
  rw [leadingCoeff, le_antisymm hle hge]

theorem charpolyRev_diagonal {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] (α : n → R) :
    (Matrix.diagonal α).charpolyRev = ∏ i, (1 - C (α i) * X) := by
  have e : (1 : Matrix n n R[X]) - (X : R[X]) • (Matrix.diagonal α).map C =
      Matrix.diagonal fun i => 1 - C (α i) * X := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [Matrix.charpolyRev, e, Matrix.det_diagonal]

theorem core {T K A : Type*} [CommRing T] [Field K] [CommRing A] [Nontrivial A] {n : Type*} [Fintype n]
    [DecidableEq n] (ι : T →+* K) (hι : Function.Injective ι) (ψ : T →+* A) (f : ℕ) (h ρp : T[X])
    (D1 D2 : Matrix n n K) (hD1 : h.map ι = D1.charpolyRev) (hD2 : ρp.map ι = D2.charpolyRev)
    (hf : (D1 ^ f).charpoly = (D2 ^ f).charpoly) (uh : IsUnit (h.coeff (Fintype.card n)))
    (uρ : IsUnit (ρp.coeff (Fintype.card n))) (M : Matrix n n A) (hM : M.charpolyRev = ρp.map ψ) :
    ∃ (k : ℕ) (N0 : Matrix (Fin k) (Fin k) A), N0.charpoly = h.reverse.map ψ ∧ (N0 ^ f).charpoly = (M ^ f).charpoly := by
  set c := Fintype.card n
  have hdeg : ∀ (g : T[X]) (D : Matrix n n K), g.map ι = D.charpolyRev → IsUnit (g.coeff c) →
      g.natDegree = c ∧ IsUnit D.det ∧ g.leadingCoeff = g.coeff c := by
    intro g D hg ug
    have hc0 : (g.map ι).coeff c ≠ 0 := by rw [coeff_map]; exact (ug.map ι).ne_zero
    have hle : g.natDegree ≤ c := by
      rw [← natDegree_map_eq_of_injective hι, hg, ← Matrix.reverse_charpoly]
      exact (reverse_natDegree_le _).trans (Matrix.charpoly_natDegree_eq_dim D).le
    have hge : c ≤ g.natDegree := by
      rw [← natDegree_map_eq_of_injective hι]; exact le_natDegree_of_ne_zero hc0
    have hn : g.natDegree = c := le_antisymm hle hge
    refine ⟨hn, ?_, by rw [leadingCoeff, hn]⟩
    have := hc0
    rw [hg, coeff_charpolyRev_card] at this
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul this)
  obtain ⟨hn1, u1, l1⟩ := hdeg h D1 hD1 uh
  obtain ⟨hn2, u2', l2⟩ := hdeg ρp D2 hD2 uρ
  have hr : ∀ (g : T[X]) (D : Matrix n n K), g.map ι = D.charpolyRev → IsUnit D.det →
      g.leadingCoeff = g.coeff c → IsUnit (g.coeff c) → g.reverse.map ι = D.charpoly ∧ g.reverse.Monic := by
    intro g D hg uD hl ug
    have hm : g.reverse.map ι = D.charpoly := by
      rw [← rev_map ι g (by rw [hl]; exact (ug.map ι).ne_zero), hg, ← Matrix.reverse_charpoly,
        rev_rev _ (charpoly_coeff_zero_ne D uD)]
    refine ⟨hm, ?_⟩
    have h1 := (Matrix.charpoly_monic D).leadingCoeff
    rw [← hm, leadingCoeff_map_of_injective hι] at h1
    exact hι (h1.trans (map_one ι).symm)
  obtain ⟨hm1, mo1⟩ := hr h D1 hD1 u1 l1 uh
  obtain ⟨hm2, mo2⟩ := hr ρp D2 hD2 u2' l2 uρ
  set N1 := comp h.reverse.natDegree h.reverse
  set N2 := comp ρp.reverse.natDegree ρp.reverse
  have c1 : N1.charpoly = h.reverse := charpoly_comp mo1
  have c2 : N2.charpoly = ρp.reverse := charpoly_comp mo2
  have hG : (N1 ^ f).charpoly = (N2 ^ f).charpoly := by
    apply map_injective ι hι
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, Matrix.map_pow, Matrix.map_pow,
      u2 f (N1.map ι) D1 (by rw [Matrix.charpoly_map, c1, hm1]), u2 f (N2.map ι) D2 (by rw [Matrix.charpoly_map, c2, hm2]), hf]
  refine ⟨_, N1.map ψ, by rw [Matrix.charpoly_map, c1], ?_⟩
  have uψ : IsUnit (ψ (ρp.coeff c)) := uρ.map ψ
  have hMd : IsUnit M.det := by
    have := coeff_charpolyRev_card M
    rw [hM, coeff_map] at this
    rw [this] at uψ
    exact (isUnit_of_mul_isUnit_right uψ)
  rw [← Matrix.map_pow, Matrix.charpoly_map, hG, ← Matrix.charpoly_map, Matrix.map_pow]
  refine u2 f _ M ?_
  rw [Matrix.charpoly_map, c2, ← rev_map ψ ρp (by rw [l2]; exact uψ.ne_zero), ← hM, ← Matrix.reverse_charpoly,
    rev_rev _ (charpoly_coeff_zero_ne M hMd)]

end ArtinGaloisProofs.GermFrobeniusPower
