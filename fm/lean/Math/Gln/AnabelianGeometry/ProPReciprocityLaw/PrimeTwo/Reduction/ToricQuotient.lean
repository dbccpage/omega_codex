import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.PeriodLattice
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Assembly

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Tropical
open Matrix Filter Topology ProP.Reduction

variable {p d : ℕ} [Fact p.Prime] {μ : (Fin d → ℚ) → ℝ} (flat : IsFlat μ) (h₀ : μ ≠ 0) (hμ : IsDivisible μ p)
include flat h₀ hμ

theorem exists_toricQuotient :
    ∃ (r a : ℕ) (C : Matrix (Fin r) (Fin d) ℚ_[p]), 0 < r ∧ C.mulVec.Surjective ∧
      (∀ φ, IsLipschitz μ μ φ → ∃ ψ : Matrix (Fin r) (Fin r) ℚ,
        C * φ.map (Int.cast : ℤ → ℚ_[p]) = ψ.map (Rat.cast : ℚ → ℚ_[p]) * C) ∧
      ∀ γ : Matrix (Fin d) (Fin d) ℤ_[p], IsIsometry μ γ → γ.map (PadicInt.toZModPow a) = 1 →
        C * γ.map ((↑) : ℤ_[p] → ℚ_[p]) = C := by
  have h := flat.isPadicFlat hμ
  obtain ⟨r, e, he⟩ := h.exists_basis
  choose b hb he using he
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin r) (Fin d) ℚ_[p], ∀ v, C *ᵥ v = e.equivFun (h.nullSpace.mkQ v) :=
    ⟨LinearMap.toMatrix' (e.equivFun.toLinearMap ∘ₗ h.nullSpace.mkQ), LinearMap.toMatrix'_mulVec _⟩
  have ker (v : Fin d → ℚ_[p]) : C *ᵥ v = 0 ↔ v ∈ h.nullSpace := by
    rw [hC, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have single (j : Fin r) : C *ᵥ b j = Pi.single j 1 := by
    ext i
    simp only [hC, he, e.equivFun_self, Pi.single_apply, eq_comm]
  have eq (M M' : Matrix (Fin r) (Fin d) ℚ_[p]) (hM : ∀ v ∈ h.nullSpace, M *ᵥ v = 0)
      (hM' : ∀ v ∈ h.nullSpace, M' *ᵥ v = 0) (H : ∀ j, M *ᵥ b j = M' *ᵥ b j) : M = M' := by
    have : h.nullSpace.liftQ M.mulVecLin hM = h.nullSpace.liftQ M'.mulVecLin hM' :=
      e.ext fun j => by rw [← he]; exact H j
    exact ext_iff_mulVec.2 fun v => LinearMap.congr_fun this (h.nullSpace.mkQ v)
  have keeps (M : Matrix (Fin d) (Fin d) ℚ_[p]) {K : ℝ}
      (hK : ∀ v, padicExtension p μ (M *ᵥ v) ≤ K * padicExtension p μ v) :
      ∀ v ∈ h.nullSpace, (C * M) *ᵥ v = 0 := fun v hv => by
    rw [← mulVec_mulVec, ker]
    exact h.map_mem_nullSpace hv (f := M.mulVecLin) hK
  choose B hB using id hb
  obtain ⟨a, ha⟩ := (eventually_all.2 fun j =>
    eventually_forall_mulVec_sub_mem (b j) (h.eventually_mem_nullSpace (2 * (1 * B j + B j)))).exists
  refine ⟨r, a, C, Nat.pos_of_ne_zero ?_, ?_, fun φ hφ => ?_, fun γ hγ near => ?_⟩
  · rintro rfl
    refine flat.padicExtension_ne_zero hμ h₀ (funext fun v => ?_)
    simpa using (ker v).1 (Subsingleton.elim _ _) 1
  · rw [funext hC]
    exact e.equivFun.surjective.comp h.nullSpace.mkQ_surjective
  · obtain ⟨K, hK₀, hK⟩ := flat.exists_padicExtension_mulVec_le (p := p) hφ
    choose ψ hψ using fun i j =>
      h.exists_ratCast_eq_equivFun hb he ⟨_, (hB j).map (f := (φ.map Int.cast).mulVecLin) hK₀ hK⟩ i
    refine ⟨of ψ, eq _ _ (keeps _ hK) (fun v hv => ?_) fun j => ?_⟩
    · rw [← mulVec_mulVec, (ker v).2 hv, mulVec_zero]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, single, hC, mulVec_single_one]
      exact funext fun i => (hψ i j).symm
  · have hK (v : Fin d → ℚ_[p]) := ((flat.padicExtension_mulVec hγ v).trans (one_mul _).symm).le
    refine eq (C * γ.map (algebraMap ℤ_[p] ℚ_[p])) C (keeps _ hK) (fun v => (ker v).2) fun j => ?_
    rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, ker]
    have image := (hB j).map (f := (γ.map (algebraMap ℤ_[p] ℚ_[p])).mulVecLin) zero_le_one hK
    exact ha j γ near (h.heightLE_sub image (hB j))

theorem exists_fixed_eigenvector {φ} (hφ : IsLipschitz μ μ φ) {P : Polynomial ℚ} (hP : Irreducible P)
    (kills : P.aeval (φ.map (Int.cast : ℤ → ℚ)) = 0) {E : Type} [Field E] [CharZero E] [Algebra ℚ_[p] E] {θ : E}
    (hθ : P.aeval θ = 0) : ∃ (a : ℕ) (w : Fin d → E), w ≠ 0 ∧ w ᵥ* φ.map Int.cast = θ • w ∧
      ∀ γ : Matrix (Fin d) (Fin d) ℤ_[p], IsIsometry μ γ → γ.map (PadicInt.toZModPow a) = 1 →
        w ᵥ* γ.map (fun c : ℤ_[p] => algebraMap ℚ_[p] E c) = w := by
  obtain ⟨r, a, C, hr, onto, rational, fixed⟩ := exists_toricQuotient flat h₀ hμ
  obtain ⟨ψ, hψ⟩ := rational φ hφ
  obtain ⟨S, hS⟩ := mulVec_surjective_iff_exists_right_inverse.1 onto
  let f := algebraMap ℚ_[p] E
  have inv : C.map f * S.map f = 1 := by rw [← Matrix.map_mul, hS]; simp
  have comm : C.map f * φ.map (Int.cast : ℤ → E) = ψ.map (algebraMap ℚ E) * C.map f := by
    have := congrArg (·.map f) hψ
    simp only [Matrix.map_mul] at this
    convert this using 2 <;> ext <;> simp
  obtain ⟨v, hv, eigen⟩ := exists_eigenvector hr inv (ψ := ψ)
    (by rw [← comm]; congr 1; ext; simp) hP kills hθ
  refine ⟨a, v ᵥ* C.map f, fun zero => hv (by rw [← vecMul_one v, ← inv, ← vecMul_vecMul, zero, zero_vecMul]),
    by rw [vecMul_vecMul, comm, ← vecMul_vecMul, eigen, smul_vecMul], fun γ hγ near => ?_⟩
  conv_rhs => rw [← fixed γ hγ near, Matrix.map_mul]
  exact vecMul_vecMul ..

end MainClauses.AnabelianReciprocity.ProP.Two.Tropical
