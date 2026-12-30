import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedHilbert90.ResidueConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.IntegralLangHilbertNinety

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k}
  (Q : ArtinGalois.EllipticWhittakerLocal.QL G)

theorem conjMatrix_add₂ {a b : Type} (X Y : Matrix a b Q.x.K) : Q.entrywiseConjugate (X + Y) = Q.entrywiseConjugate X + Q.entrywiseConjugate Y := by
  ext i j; simp [ArtinGalois.EllipticWhittakerLocal.QL.entrywiseConjugate]

theorem conjMatrix_smul₂ {a b : Type} (c : Q.x.K) (X : Matrix a b Q.x.K) : Q.entrywiseConjugate (c • X) = Q.σ c • Q.entrywiseConjugate X := by
  ext i j; simp [ArtinGalois.EllipticWhittakerLocal.QL.entrywiseConjugate]

theorem conjMatrix_one₃ {n : ℕ} : Q.entrywiseConjugate (1 : Matrix (Fin n) (Fin n) Q.x.K) = 1 := by
  ext i j; by_cases h : i = j <;> simp [ArtinGalois.EllipticWhittakerLocal.QL.entrywiseConjugate, Matrix.one_apply, h]

theorem conjMatrix_conjMatrix₃ {a b : Type} (X : Matrix a b Q.x.K) : Q.entrywiseConjugate (Q.entrywiseConjugate X) = X := by
  ext i j; simp [ArtinGalois.EllipticWhittakerLocal.QL.entrywiseConjugate, sig_sig]

theorem mem_O (x : Q.x.K) : x ∈ Q.w.adicCompletionIntegers k ↔ ‖x‖ ≤ 1 := SymplecticTransfer.mem_int_iff (F := k) (v := Q.w) x

theorem hilb90 {n : ℕ} (s : Matrix (Fin n) (Fin n) Q.x.K) (hS : Q.InLocalSymmetricSpace s) (hs : ∀ i j, ‖s i j‖ ≤ 1) :
    ∃ u : RamanujanSelberg.KO Q.w n, Q.act 1 u.1.val = s := by
  classical
  obtain ⟨θ, hθ1, hθδ⟩ := exists_theta Q
  set σθ := Q.σ θ with hσθ
  have hσθ1 : ‖σθ‖ ≤ 1 := sig_le Q hθ1
  have hs' : Q.entrywiseConjugate s * s = 1 := mul_eq_one_comm.1 hS
  have hbs : ∀ i j, ‖Q.entrywiseConjugate s i j‖ ≤ 1 := fun i j => sig_le Q (hs i j)
  let A : Matrix (Fin n) (Fin n) Q.x.K := θ • 1 + σθ • Q.entrywiseConjugate s
  let B : Matrix (Fin n) (Fin n) Q.x.K := 1 + Q.entrywiseConjugate s
  let C : Matrix (Fin n ⊕ Fin n) (Fin n) Q.x.K := Matrix.fromRows A B
  have hA : Q.entrywiseConjugate A = A * s := by
    simp only [A, conjMatrix_add₂, conjMatrix_smul₂, conjMatrix_one₃, conjMatrix_conjMatrix₃, sig_sig, hσθ, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul, hs']
    abel
  have hB : Q.entrywiseConjugate B = B * s := by
    simp only [B, conjMatrix_add₂, conjMatrix_one₃, conjMatrix_conjMatrix₃, Matrix.add_mul, Matrix.one_mul, hs']
    abel
  have hC : Q.entrywiseConjugate C = C * s := by
    simp only [C, Matrix.fromRows_mul, ← hA, ← hB]
    ext i j; rcases i with i | i <;> rfl
  have one_le : ∀ i j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤ 1 := fun i j => by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hCi : ∀ i j, ‖C i j‖ ≤ 1 := by
    intro i j
    rcases i with i | i
    · show ‖(θ • (1 : Matrix (Fin n) (Fin n) Q.x.K) + σθ • Q.entrywiseConjugate s) i j‖ ≤ 1
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact norm_add_le_one_of_le_one Q (nmul_le Q hθ1 (one_le i j)) (nmul_le Q hσθ1 (hbs i j))
    · show ‖((1 : Matrix (Fin n) (Fin n) Q.x.K) + Q.entrywiseConjugate s) i j‖ ≤ 1
      exact norm_add_le_one_of_le_one Q (one_le i j) (hbs i j)
  let O := Q.w.adicCompletionIntegers k
  let CO : Matrix (Fin n ⊕ Fin n) (Fin n) O := fun i j => ⟨C i j, (mem_O Q _).2 (hCi i j)⟩
  let res := IsLocalRing.residue O
  let V : Fin n ⊕ Fin n → Fin n → IsLocalRing.ResidueField O := fun i j => res (CO i j)
  let δO : O := ⟨θ - σθ, (mem_O Q _).2 (le_of_eq hθδ)⟩
  let σθO : O := ⟨σθ, (mem_O Q _).2 hσθ1⟩
  have hδne : (θ - σθ) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hθδ; exact zero_ne_one hθδ
  have hδu : IsUnit δO := by
    exact (Units.mkOfMulEqOne δO ⟨(θ - σθ)⁻¹, (mem_O Q _).2 (by rw [norm_inv, hθδ, inv_one])⟩
      (Subtype.ext (mul_inv_cancel₀ hδne))).isUnit
  have hδr : res δO ≠ 0 := (hδu.map res).ne_zero
  have hrel : ∀ i j, CO (Sum.inl i) j - σθO * CO (Sum.inr i) j = δO * (if i = j then 1 else 0) := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, mul_one]
      apply Subtype.ext
      show (θ • (1 : Matrix (Fin n) (Fin n) Q.x.K) + σθ • Q.entrywiseConjugate s) i i - σθ * ((1 : Matrix (Fin n) (Fin n) Q.x.K) + Q.entrywiseConjugate s) i i = θ - σθ
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
      ring
    · rw [if_neg h, mul_zero]
      apply Subtype.ext
      show (θ • (1 : Matrix (Fin n) (Fin n) Q.x.K) + σθ • Q.entrywiseConjugate s) i j - σθ * ((1 : Matrix (Fin n) (Fin n) Q.x.K) + Q.entrywiseConjugate s) i j = 0
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne h]
      ring
  have hspan : Submodule.span (IsLocalRing.ResidueField O) (Set.range V) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (IsLocalRing.ResidueField O) (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have e : Pi.basisFun (IsLocalRing.ResidueField O) (Fin n) i =
        (res δO)⁻¹ • (V (Sum.inl i) - res σθO • V (Sum.inr i)) := by
      ext j
      have := congrArg res (hrel i j)
      simp only [map_sub, map_mul] at this
      simp only [Pi.basisFun_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, V, this]
      by_cases h : i = j
      · subst h; simp [hδr]
      · simp [h, Ne.symm h]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (IsLocalRing.ResidueField O) V
  have hfin : Finite κ := Finite.of_injective a ha
  let bas := Module.Basis.mk hli (by rw [hsp, hspan])
  have hcard : Nat.card κ = n := by
    have := Module.finrank_eq_nat_card_basis bas
    simpa using this.symm
  let e : Fin n ≃ κ := (Finite.equivFinOfCardEq hcard).symm
  let f : Fin n → Fin n ⊕ Fin n := a ∘ e
  let UO : Matrix (Fin n) (Fin n) O := CO.submatrix f id
  have hUli : LinearIndependent (IsLocalRing.ResidueField O) (res.mapMatrix UO).row := by
    have h1 := hli.comp e e.injective
    have heq : (res.mapMatrix UO).row = (V ∘ a) ∘ e := by ext i j; rfl
    rw [heq]
    exact h1
  have hunitbar := Matrix.linearIndependent_rows_iff_isUnit.1 hUli
  have hdet : IsUnit UO.det := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det] at hunitbar
    exact (isUnit_map_iff res _).1 hunitbar
  have hUO : IsUnit UO := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  let u0 : GL (Fin n) O := hUO.unit
  let UK : Matrix (Fin n) (Fin n) Q.x.K := C.submatrix f id
  refine ⟨⟨Matrix.GeneralLinearGroup.map O.subtype u0, ⟨u0, rfl⟩⟩, ?_⟩
  have hval : (Matrix.GeneralLinearGroup.map O.subtype u0).val = UK := by ext i j; rfl
  show Q.act 1 (Matrix.GeneralLinearGroup.map O.subtype u0).val = s
  rw [hval]
  have hdetK : IsUnit UK.det := by
    have : UK = O.subtype.mapMatrix UO := by ext; rfl
    rw [this, ← RingHom.map_det]; exact hdet.map _
  have hbarU : Q.entrywiseConjugate UK = UK * s := by
    have : Q.entrywiseConjugate UK = (Q.entrywiseConjugate C).submatrix f id := rfl
    rw [this, hC]; rfl
  unfold ArtinGalois.EllipticWhittakerLocal.QL.act
  rw [Matrix.mul_one, hbarU, Matrix.nonsing_inv_mul_cancel_left _ _ hdetK]

end ArtinGaloisProofs.IntegralLangHilbertNinety
