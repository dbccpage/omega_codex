import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.RestrictionOfScalars
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Jacobson.Ideal
set_option autoImplicit false
open Matrix Module IsLocalRing

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {F A : Type} [Field F] [CommRing A] [Algebra F A] [IsLocalRing A]

theorem sub_mem_max (ψ : A →ₐ[F] F) (a : A) : a - algebraMap F A (ψ a) ∈ maximalIdeal A := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro h
  have := h.map ψ
  simp at this

theorem mem_max_iff (ψ : A →ₐ[F] F) (a : A) : a ∈ maximalIdeal A ↔ ψ a = 0 := by
  constructor
  · intro h
    by_contra h0
    have h1 : algebraMap F A (ψ a) ∈ maximalIdeal A := by
      have := Ideal.sub_mem _ h (sub_mem_max ψ a)
      simpa using this
    exact (mem_maximalIdeal _).1 h1 ((IsUnit.mk0 _ h0).map _)
  · intro h
    have := sub_mem_max ψ a
    simpa [h] using this

theorem socle [FiniteDimensional F A] (h : maximalIdeal A ≠ ⊥) :
    ∃ ε : A, ε ≠ 0 ∧ ε ∈ maximalIdeal A ∧ ∀ x ∈ maximalIdeal A, x * ε = 0 := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  have hn : IsNilpotent (maximalIdeal A) := by
    have := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this
  have hex : ∃ k, maximalIdeal A ^ k = ⊥ := hn
  classical
  have hk : maximalIdeal A ^ Nat.find hex = ⊥ := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top] at hk
    exact top_ne_bot hk
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero hk0
  have hj0 : j ≠ 0 := by
    intro h0; apply h; rw [hj, h0, zero_add, pow_one] at hk; exact hk
  have hne : maximalIdeal A ^ j ≠ ⊥ := fun e => Nat.find_min hex (by omega : j < Nat.find hex) e
  obtain ⟨ε, hε, hε0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨ε, hε0, Ideal.pow_le_self hj0 hε, fun x hx => ?_⟩
  have : x * ε ∈ maximalIdeal A ^ Nat.find hex := by
    rw [hj, pow_succ']; exact Ideal.mul_mem_mul hx hε
  rwa [hk, Ideal.mem_bot] at this

theorem mul_socle (ψ : A →ₐ[F] F) {ε : A} (hε : ∀ x ∈ maximalIdeal A, x * ε = 0) (x : A) : x * ε = ψ x • ε := by
  have := hε _ (sub_mem_max ψ x)
  rw [sub_mul, sub_eq_zero] at this
  rw [Algebra.smul_def, this]

theorem finrank_quot [FiniteDimensional F A] (ψ : A →ₐ[F] F) {ε : A} (hε0 : ε ≠ 0)
    (hε : ∀ x ∈ maximalIdeal A, x * ε = 0) :
    finrank F A = finrank F (A ⧸ Ideal.span {ε}) + 1 := by
  have hq := Submodule.finrank_quotient_add_finrank ((Ideal.span {ε}).restrictScalars F)
  rw [(Submodule.Quotient.restrictScalarsEquiv F (Ideal.span {ε})).finrank_eq] at hq
  have hI : (Ideal.span {ε}).restrictScalars F = F ∙ ε := by
    ext x
    simp only [Submodule.restrictScalars_mem, Ideal.mem_span_singleton', Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨ψ a, by rw [mul_socle ψ hε]⟩
    · rintro ⟨c, rfl⟩; exact ⟨algebraMap F A c, by rw [Algebra.smul_def]⟩
  rw [hI, finrank_span_singleton hε0] at hq
  omega

theorem adapted [FiniteDimensional F A] (ψ : A →ₐ[F] F) {ε : A} (hε0 : ε ≠ 0)
    (hε : ∀ x ∈ maximalIdeal A, x * ε = 0) {ℓ' : ℕ} (b' : Basis (Fin ℓ') F (A ⧸ Ideal.span {ε})) :
    ∃ B : Basis (Fin (ℓ' + 1)) F A, ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) A),
      (∀ i j, blk B M (i, Fin.last ℓ') (j, Fin.last ℓ') = ψ (M i j)) ∧
      (∀ i j (a : Fin ℓ'), blk B M (i, a.castSucc) (j, Fin.last ℓ') = 0) ∧
      ∀ i j (a c : Fin ℓ'), blk B M (i, a.castSucc) (j, c.castSucc) =
        blk b' (M.map (Ideal.Quotient.mk (Ideal.span {ε}))) (i, a) (j, c) := by
  let I := Ideal.span {ε}
  have hmk : ∀ c, ∃ y, Ideal.Quotient.mk I y = b' c := fun c => Ideal.Quotient.mk_surjective _
  choose β hβ using hmk
  let v : Fin (ℓ' + 1) → A := Fin.snoc β ε
  have hε' : Ideal.Quotient.mk I ε = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ε)
  let mkF := Ideal.Quotient.mkₐ F I
  have hmkF : ∀ y, mkF y = Ideal.Quotient.mk I y := fun y => rfl
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last] at hg
    have h1 : ∑ c, g c.castSucc • b' c = 0 := by
      have := congrArg mkF hg
      simp only [map_add, map_sum, map_smul] at this
      simp only [hmkF, hβ, hε', smul_zero, add_zero] at this
      exact this
    have h2 : ∀ c : Fin ℓ', g c.castSucc = 0 := fun c : Fin ℓ' => (Fintype.linearIndependent_iff.1 b'.linearIndependent _ h1) c
    have h3 : g (Fin.last ℓ') = 0 := by
      simp only [h2, zero_smul, Finset.sum_const_zero, zero_add] at hg
      exact (smul_eq_zero.1 hg).resolve_right hε0
    intro i
    exact Fin.lastCases h3 (fun c => h2 c) i
  have hcard : Fintype.card (Fin (ℓ' + 1)) = finrank F A := by
    rw [Fintype.card_fin, finrank_quot ψ hε0 hε, finrank_eq_card_basis b', Fintype.card_fin]
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = v i := fun i => by simp [B]
  have hBl : B (Fin.last ℓ') = ε := by simp [hB, v]
  have hBc : ∀ c : Fin ℓ', B c.castSucc = β c := fun c => by simp [hB, v]
  have R1 : ∀ y (a : Fin ℓ'), B.repr y a.castSucc = b'.repr (Ideal.Quotient.mk I y) a := by
    intro y a
    have e1 : Ideal.Quotient.mk I y = ∑ c : Fin ℓ', B.repr y c.castSucc • b' c := by
      conv_lhs => rw [← B.sum_repr y]
      rw [← hmkF, map_sum, Fin.sum_univ_castSucc]
      simp only [map_smul]
      simp only [hmkF, hBc, hBl, hβ, hε', smul_zero, add_zero]
    rw [e1, map_sum]
    simp [Finsupp.single_apply]
  have R2 : ∀ x, B.repr (x * ε) = Finsupp.single (Fin.last ℓ') (ψ x) := by
    intro x
    rw [mul_socle ψ hε, ← hBl, map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨B, fun M => ⟨fun i j => ?_, fun i j a => ?_, fun i j a c => ?_⟩⟩
  · simp only [blk, Algebra.leftMulMatrix_eq_repr_mul, hBl, R2, Finsupp.single_eq_same]
  · simp only [blk, Algebra.leftMulMatrix_eq_repr_mul, hBl, R2]
    rw [Finsupp.single_apply, if_neg (Fin.castSucc_ne_last a).symm]
  · simp only [blk, Algebra.leftMulMatrix_eq_repr_mul, R1, Matrix.map_apply, hBc, map_mul, hβ]
    rfl

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
