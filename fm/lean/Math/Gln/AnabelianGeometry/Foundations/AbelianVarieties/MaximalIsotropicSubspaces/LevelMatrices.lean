import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MaximalIsotropicSubspaces.IsotropicSubgroups

noncomputable section

open Classical Matrix

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem exists_integral_matrix_range_eq {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] (W : Submodule ℚ_[l] (n → ℚ_[l])) :
    ∃ Q : Matrix n n ℚ_[l], LinearMap.range Q.mulVecLin = W ∧ ∀ i j, ‖Q i j‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := W.exists_isCompl
  let p := W.subtype ∘ₗ Submodule.projectionOnto W C hC
  have hp : LinearMap.range p = W := by
    rw [LinearMap.range_comp, Submodule.range_projectionOnto, Submodule.map_top,
      Submodule.range_subtype]
  let M₀ := LinearMap.toMatrix' p
  obtain ⟨N, hN⟩ := exists_norm_prime_pow_smul_le_one (l := l) (fun q : n × n => M₀ q.1 q.2)
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine ⟨(l : ℚ_[l]) ^ N • M₀, ?_, fun i j => by simpa using hN (i, j)⟩
  have e : ((l : ℚ_[l]) ^ N • M₀).mulVecLin = (l : ℚ_[l]) ^ N • p := by
    rw [← Matrix.toLin'_apply', map_smul, Matrix.toLin'_toMatrix']
  rw [e, LinearMap.range_smul _ _ (pow_ne_zero _ hl0), hp]

theorem existsUnique_integral_matrix_mulVec (hMx1 : TorsionMapsHaveIntegralMatrices) {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n]
    {ζ : ℕ → Ω} {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {Ψ : Matrix n n ℤ_[l]} (hTl : IsTorsionBasisWithWeilPairing l T ζ ι Ψ)
    (v : ThetaQuotientGroup T →+ ThetaQuotientGroup T) :
    ∃ M : Matrix n n ℚ_[l], (∀ x, v (ι x) = ι (M *ᵥ x)) ∧ (∀ i j, ‖M i j‖ ≤ 1) ∧
      ∀ M' : Matrix n n ℚ_[l], (∀ x, v (ι x) = ι (M' *ᵥ x)) → M' = M := by
  obtain ⟨⟨M, hM, huniq⟩, hint⟩ :=
    hMx1 (ThetaQuotientGroup T) (ThetaQuotientGroup T) l n n ι ι (v.comp ι.range.subtype) hTl.1 hTl.1 hTl.2.1
  exact ⟨M, hM, hint M hM, fun M' hM' => huniq M' hM'⟩

theorem exists_integral_matrices_mul_eq_pow_smul (hMx1 : TorsionMapsHaveIntegralMatrices) {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n]
    {ζ : ℕ → Ω} {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {Ψ : Matrix n n ℤ_[l]} (hTl : IsTorsionBasisWithWeilPairing l T ζ ι Ψ)
    (W : Submodule ℚ_[l] (n → ℚ_[l])) (hW : ∀ y, y ∈ W ↔ ∀ x ∈ W, x ⬝ᵥ Ψq Ψ *ᵥ y = 0)
    (Q : Matrix n n ℚ_[l]) (hQi : ∀ i j, ‖Q i j‖ ≤ 1) (hQW : ∀ y, Q *ᵥ y ∈ W)
    {m₀ m : ℕ} (ū : T.M ⧸ torsionLevelSubgroup ι W m₀ ≃+ T.M ⧸ torsionLevelSubgroup ι W m) (u u' : ThetaQuotientGroup T →+ ThetaQuotientGroup T)
    (hrel : ∀ X Y : T.M, ū (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
      u (cl T X) = cl T (l ^ (2 * m) • Y) ∧ u' (cl T Y) = cl T (l ^ (2 * m₀) • X)) :
    ∃ A B : Matrix n n ℚ_[l], (∀ x, u (ι x) = ι (A *ᵥ x)) ∧ (∀ i j, ‖A i j‖ ≤ 1) ∧
      (∀ i j, ‖B i j‖ ≤ 1) ∧ A * B = ((l : ℚ_[l]) ^ (2 * m₀)) • Q ∧
      ∀ x w : n → ℚ_[l], (∀ i, ‖x i‖ ≤ 1) → w ∈ W → (∀ i, ‖w i‖ ≤ 1) →
        ‖w ⬝ᵥ Ψq Ψ *ᵥ (A *ᵥ x)‖ ≤ ‖(l : ℚ_[l]) ^ (2 * m)‖ := by
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  set ν := (l : ℚ_[l]) ^ (2 * m)
  set ν₀ := (l : ℚ_[l]) ^ (2 * m₀)
  have hν : ν ≠ 0 := pow_ne_zero _ hl0
  obtain ⟨A, hA, hAi, -⟩ := existsUnique_integral_matrix_mulVec hMx1 hTl u
  obtain ⟨A', hA', -, -⟩ := existsUnique_integral_matrix_mulVec hMx1 hTl u'
  obtain ⟨P, -, -, hPu⟩ := existsUnique_integral_matrix_mulVec hMx1 hTl (u.comp u')
  have hcomp : ∀ y, (u.comp u') (ι y) = ι ((ν * ν₀) • y) := by
    intro y
    obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (ι y)
    obtain ⟨q, hq⟩ := ū.surjective (QuotientAddGroup.mk Y)
    obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨h1, h2⟩ := hrel X Y hq
    have e : ν * ν₀ = (l : ℚ_[l]) ^ (2 * m₀ + 2 * m) := by rw [pow_add, mul_comm]
    rw [AddMonoidHom.comp_apply, ← hY, h2, e, map_prime_pow_smul_thetaQuotient, ← hY]
    change u ((l ^ (2 * m₀)) • cl T X) = _
    rw [map_nsmul, h1, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_nsmul]
    congr 1
    rw [smul_smul, ← pow_add]
  have hAA' : A * A' = (ν * ν₀) • (1 : Matrix n n ℚ_[l]) := by
    rw [hPu (A * A') (fun x => by
      rw [AddMonoidHom.comp_apply, hA', hA, Matrix.mulVec_mulVec]),
      hPu ((ν * ν₀) • (1 : Matrix n n ℚ_[l])) (fun x => by
      rw [hcomp, Matrix.smul_mulVec, Matrix.one_mulVec])]
  have hker : ∀ q ∈ W, (∀ i, ‖q i‖ ≤ 1) → ∀ i, ‖(ν⁻¹ • (A' *ᵥ q)) i‖ ≤ 1 := by
    intro q hq hqi
    rw [← hTl.1, ← Matrix.mulVec_smul, ← hA']
    obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (ι (ν⁻¹ • q))
    have hYW : Y ∈ torsionLevelSubgroup ι W m := by
      refine ⟨?_, ν⁻¹ • q, W.smul_mem _ hq, hY.symm⟩
      change (l ^ (2 * m)) • Y ∈ T.Λ
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      change (l ^ (2 * m)) • cl T Y = 0
      rw [show cl T Y = ι (ν⁻¹ • q) from hY, ← map_prime_pow_smul_thetaQuotient, smul_smul, mul_inv_cancel₀ hν, one_smul,
        hTl.1]
      exact hqi
    have h0 : ū (QuotientAddGroup.mk 0) = QuotientAddGroup.mk Y := by
      rw [QuotientAddGroup.mk_zero, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff]
      exact hYW
    rw [← hY]
    change u' (cl T Y) = 0
    rw [(hrel 0 Y h0).2, smul_zero]
    rfl
  refine ⟨A, ν⁻¹ • (A' * Q), hA, hAi, ?_, ?_, ?_⟩
  · intro i j
    have e : (ν⁻¹ • (A' * Q)) i j = (ν⁻¹ • (A' *ᵥ (Q *ᵥ Pi.single j 1))) i := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      simp
    rw [e]
    refine hker _ (hQW _) (fun i' => ?_) i
    rw [Matrix.mulVec_single_one]
    exact hQi i' j
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hAA', Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 1
    field_simp
  · intro x w hxi hw hwi
    set x' := ν⁻¹ • x
    obtain ⟨X', hX'⟩ := QuotientAddGroup.mk_surjective (ι x')
    obtain ⟨Y', hY'⟩ := QuotientAddGroup.mk_surjective (ū (QuotientAddGroup.mk X'))
    have hΛ : (l ^ (2 * m)) • X' ∈ torsionLevelSubgroup ι W m₀ := by
      have hL : (l ^ (2 * m)) • X' ∈ T.Λ := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
        change (l ^ (2 * m)) • cl T X' = 0
        rw [show cl T X' = ι x' from hX', ← map_prime_pow_smul_thetaQuotient]
        change ι (ν • x') = 0
        rw [smul_smul, mul_inv_cancel₀ hν, one_smul, hTl.1]
        exact hxi
      refine ⟨?_, 0, W.zero_mem, ?_⟩
      · change (l ^ (2 * m₀)) • ((l ^ (2 * m)) • X') ∈ T.Λ
        exact T.Λ.nsmul_mem hL _
      · rw [map_zero]
        exact ((QuotientAddGroup.eq_zero_iff _).2 hL).symm
    have hYW : (l ^ (2 * m)) • Y' ∈ torsionLevelSubgroup ι W m := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, hY', ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hΛ, map_zero]
    obtain ⟨-, s, hs, hsY⟩ := hYW
    have h1 := (hrel X' Y' hY'.symm).1
    have hz : ι (A *ᵥ x' - s) = 0 := by
      rw [map_sub, ← hA, show ι x' = cl T X' from hX'.symm, h1, hsY, sub_self]
    have hzi := (hTl.1 _).1 hz
    set z := A *ᵥ x' - s
    have hAx : A *ᵥ x = ν • s + ν • z := by
      simp only [z, smul_sub, x', Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hν, one_smul]
      abel
    rw [hAx, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, (hW s).1 hs w hw, smul_zero, zero_add, smul_eq_mul,
      norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    let w' : n → ℤ_[l] := fun i => ⟨w i, hwi i⟩
    let z' : n → ℤ_[l] := fun i => ⟨z i, hzi i⟩
    have e := padicInt_coe_dotProduct_mulVec Ψ w' z'
    have ew : (fun i => (w' i : ℚ_[l])) = w := rfl
    have ez : (fun i => (z' i : ℚ_[l])) = z := rfl
    rw [ew, ez] at e
    rw [← e, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one _

end PadicSections.G.ZarhinThetaJacobians
