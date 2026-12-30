import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LargeScalars
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.CoordinateImage
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.ReverseCharpoly
set_option autoImplicit false
open scoped Classical Pointwise
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.ArithmeticDescent
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine qN)

theorem frob_pow {k : Fld} {P : Ideal Zb} {g : AbsGaloisRat} (h : IsFrob k P g) :
    ∀ (n : ℕ) (x : Zb), g ^ n • x - x ^ (qN k P ^ n) ∈ P := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    have h1 := h.2 (g ^ n • x)
    have h2 := ih x
    have h3 : (g ^ n • x) ^ qN k P - (x ^ (qN k P ^ n)) ^ qN k P ∈ P := by
      rw [← Ideal.Quotient.eq] at h2 ⊢
      simp only [map_pow, h2]
    rw [pow_succ', mul_smul]
    have e : x ^ (qN k P ^ (n + 1)) = (x ^ (qN k P ^ n)) ^ qN k P := by rw [← pow_mul, pow_succ]
    rw [e]
    have := P.add_mem h1 h3
    simpa [sub_add_sub_cancel] using this

theorem iota_mem {k l : Fld} {P : Ideal Zb} {g φ : AbsGaloisRat} {f : ℕ} (hg : IsFrob k P g) (hφ : IsFrob l P φ)
    (hq : qN l P = qN k P ^ f) : g ^ f * φ⁻¹ ∈ Ine P := by
  show ∀ x : Zb, (g ^ f * φ⁻¹) • x - x ∈ P
  intro x
  have h1 := frob_pow hg f (φ⁻¹ • x)
  have h2 := hφ.2 (φ⁻¹ • x)
  rw [hq, smul_inv_smul] at h2
  rw [mul_smul]
  have := P.sub_mem h1 h2
  simpa using this

theorem ex_fn {α : Type} (a : Multiset α) {n : ℕ} (h : Multiset.card a = n) :
    ∃ z : Fin n → α, Finset.univ.val.map z = a := by
  subst h
  refine ⟨fun i => a.toList.get (Fin.cast (by simp) i), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList a]
  congr 1
  apply List.ext_get <;> simp

theorem prod_one_sub_C_mul_X_eq_pr {L : Type} [Field L] {n : ℕ} (b : Fin n → L) :
    ∏ i, (1 - C (b i) * X) = ArtinGaloisProofs.CharpolyRevPullback.pr (Finset.univ.val.map b) := by
  rw [ArtinGaloisProofs.CharpolyRevPullback.pr, Multiset.map_map]; rfl

theorem charpolyRev_diag {L : Type} [Field L] [IsAlgClosed L] {n : ℕ} (d : Fin n → L) :
    (Matrix.diagonal d).charpolyRev = ArtinGaloisProofs.CharpolyRevPullback.pr (Finset.univ.val.map d) := by
  rw [(ArtinGaloisProofs.CharpolyRevPullback.charpolyRev_eq _).1, Matrix.charpoly_diagonal]
  congr 1
  have : ∏ i, (X - C (d i)) = ((Finset.univ.val.map d).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C]

theorem eig {L : Type} [Field L] [IsAlgClosed L] {N : ℕ} (T : Matrix (Fin N) (Fin N) L) (b d : Fin N → L) (e k : ℕ)
    (h : (T ^ e).charpolyRev = ∏ i, (1 - C (b i ^ e) * X)) (hd : T ^ (e * k) = Matrix.diagonal d) :
    (Matrix.diagonal b ^ (e * k)).charpoly = ∏ i, (X - C (d i)) := by
  have h1 := ArtinGaloisProofs.CharpolyRevPullback.charpolyRev_pow (Fintype.card_fin N) (T ^ e) (fun i => b i ^ e) h k
  rw [← pow_mul, hd, charpolyRev_diag, prod_one_sub_C_mul_X_eq_pr] at h1
  have h2 := ArtinGaloisProofs.CharpolyRevPullback.multiset_eq_of_reverseProd_eq (by simp) h1
  rw [Matrix.diagonal_pow, Matrix.charpoly_diagonal]
  have e1 : ∀ c : Fin N → L, ∏ i, (X - C (c i)) = ((Finset.univ.val.map c).map fun a => X - C a).prod := fun c => by
    rw [Multiset.map_map]; rfl
  rw [e1, e1 d, h2]
  simp only [Pi.pow_apply, pow_mul]

end ArtinGaloisProofs.ArithmeticDescent
