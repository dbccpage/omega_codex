import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Objects
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicHaarMeasure
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1asm
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem irreducible_smul {κ : Type} [Field κ] {β : Matrix (Fin n) (Fin n) κ} {s : κ} (hs : s ≠ 0)
    (hβ : Irreducible β.charpoly) : Irreducible (s • β).charpoly := by
  have : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
  let φ : Polynomial κ ≃ₐ[κ] Polynomial κ := Polynomial.algEquivCMulXAddC s⁻¹ 0
  have h1 : φ β.charpoly = Polynomial.C s⁻¹ ^ n * (s • β).charpoly := by
    have h2 : φ.toRingEquiv.toRingHom.mapMatrix (Matrix.charmatrix β)
        = Polynomial.C s⁻¹ • Matrix.charmatrix (s • β) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [φ, Matrix.charmatrix_apply_eq, mul_sub, ← map_mul, hs]
      · simp [φ, Matrix.charmatrix_apply_ne _ _ _ h, ← map_mul, hs]
    have h3 := congrArg Matrix.det h2
    rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin] at h3
    exact h3
  have h4 : Irreducible (φ β.charpoly) := (MulEquiv.irreducible_iff φ).2 hβ
  rw [h1] at h4
  exact (irreducible_isUnit_mul ((Polynomial.isUnit_C.2 (IsUnit.mk0 _ (inv_ne_zero hs))).pow n)).1 h4

theorem exists_shift {κ : Type} [Field κ] [Finite κ] {ψ ψ' : AddChar κ ℂ} (hψ : ψ ≠ 1) :
    ∃ c : κ, ∀ t, ψ' t = ψ (c * t) := by
  have : Fintype κ := Fintype.ofFinite κ
  have hb : Function.Bijective ψ.mulShift := (Fintype.bijective_iff_injective_and_card _).2
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ), AddChar.card_eq.symm⟩
  obtain ⟨c, hc⟩ := hb.2 ψ'
  exact ⟨c, fun t => by rw [← hc]; rfl⟩

theorem exists_unit {ϖ ϖ' : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (h' : RamanujanSelberg.Unif x.v ϖ') :
    ∃ w : (x.v.adicCompletionIntegers x.F)ˣ, (ϖ' : x.K) = ((w : x.v.adicCompletionIntegers x.F) : x.K) * ϖ := by
  unfold RamanujanSelberg.Unif at h h'
  let u : x.Kˣ := ϖ' * ϖ⁻¹
  have hu : Valued.v (u : x.K) = 1 := by
    simp [u, h, h']
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  have hu' : Valued.v ((u⁻¹ : x.Kˣ) : x.K) = 1 := by
    simp [u, h, h']
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  refine ⟨⟨⟨(u : x.K), hu.le⟩, ⟨((u⁻¹ : x.Kˣ) : x.K), hu'.le⟩, ?_, ?_⟩, ?_⟩
  · exact Subtype.ext (Units.mul_inv u)
  · exact Subtype.ext (Units.inv_mul u)
  · show (ϖ' : x.K) = (u : x.K) * ϖ
    simp [u]

theorem reparam {e : ℕ} {ϖ ϖ' : x.Kˣ} {ψ ψ' : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} (h : RamanujanSelberg.Unif x.v ϖ) (h' : RamanujanSelberg.Unif x.v ϖ')
    (hψ : ψ ≠ 1) (hψ' : ψ' ≠ 1) : ∃ s : ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x, s ≠ 0 ∧ ∀ (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x))
      (σ : LocalCorrespondence.Irr x n), ArtinGalois.EllipticPrimeRank.mult e ϖ' ψ' β σ = ArtinGalois.EllipticPrimeRank.mult e ϖ ψ (s • β) σ := by
  obtain ⟨w, hw⟩ := exists_unit h h'
  obtain ⟨c, hc⟩ := exists_shift (ψ' := ψ') hψ
  let res : x.v.adicCompletionIntegers x.F →+* ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x := IsLocalRing.residue _
  let W : (x.v.adicCompletionIntegers x.F)ˣ := w ^ (e - 1)
  have hW : res W.val * res (W⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine hψ' ?_
    ext t
    rw [hc t, zero_mul, AddChar.map_zero_eq_one, AddChar.one_apply]
  refine ⟨c * res (W⁻¹).val, mul_ne_zero hc0 (right_ne_zero_of_mul_eq_one hW), fun β σ => ?_⟩
  have hval : ∀ X : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F),
      (ϖ' : x.K) ^ (e - 1) • X.map (fun y => (y : x.K))
        = (ϖ : x.K) ^ (e - 1) • (W.val • X).map (fun y => (y : x.K)) := by
    intro X
    ext i j
    simp [hw, W, mul_pow]
    ring
  have hchar : ∀ X : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F),
      ψ' (Matrix.trace (β * X.map res)) = ψ (Matrix.trace ((c * res (W⁻¹).val) • β * (W.val • X).map res)) := by
    intro X
    have e1 : (W.val • X).map res = res W.val • X.map res := by ext i j; simp
    rw [hc, e1, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    linear_combination (-(c * Matrix.trace (β * X.map res))) * hW
  have hiff : ∀ a, ArtinGalois.EllipticPrimeRank.IsoVec e ϖ' ψ' β σ a ↔ ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ ((c * res (W⁻¹).val) • β) σ a := by
    intro a
    constructor
    · intro ha X g hg
      have hX : W.val • ((W⁻¹).val • X) = X := by rw [smul_smul, Units.mul_inv, one_smul]
      rw [ha ((W⁻¹).val • X) g (by rw [hval, hX]; exact hg), hchar, hX]
    · intro ha X g hg
      rw [ha (W.val • X) g (by rw [← hval]; exact hg), hchar]
  unfold ArtinGalois.EllipticPrimeRank.mult
  rw [show {a | ArtinGalois.EllipticPrimeRank.IsoVec e ϖ' ψ' β σ a} = {a | ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ ((c * res (W⁻¹).val) • β) σ a} from Set.ext hiff]

theorem main (hsc : ArtinGalois.EllipticWhittakerLocal.EllipticLevelIsSupercuspidal) (hc : ArtinGalois.EllipticWhittakerLocal.EllipticIsCompactInduction) (hd : ArtinGalois.EllipticWhittakerLocal.CliffordInducingTypeDimensionBound) (he : ArtinGalois.EllipticWhittakerLocal.IsotypicMultiplicityBound)
    (hf : ArtinGalois.EllipticWhittakerLocal.CompactInductionCount) : ArtinGalois.EllipticPrimeRank.E1 := by
  intro n hn x
  obtain ⟨cd, Cd, hcd, hCd, hd⟩ := hd x n hn
  obtain ⟨ce, hce, he⟩ := he x n hn
  obtain ⟨Cf, hCf, hf⟩ := hf x n hn
  refine ⟨ce * cd, max Cd Cf, mul_pos hce hcd, lt_max_of_lt_left hCd, fun e σ hσ => ⟨hsc x n e σ hn hσ, ?_⟩, ?_⟩
  · intro ϖ ψ β hϖ hψ hβ
    obtain ⟨he2, ϖ₁, ψ₁, β₁, a, hϖ₁, hψ₁, hβ₁, ha0, ha⟩ := hσ
    obtain ⟨L, hL, hI⟩ := hc x n e ϖ₁ ψ₁ β₁ σ a hn he2 hϖ₁ hψ₁ hβ₁ ha0 ha
    obtain ⟨s, hs, hmult⟩ := reparam (e := e) (n := n) hϖ₁ hϖ hψ₁ hψ
    rw [hmult β σ]
    obtain ⟨hlo, hhi⟩ := hd e ϖ₁ ψ₁ β₁ L he2 hϖ₁ hψ₁ hβ₁ hL
    rcases he e ϖ₁ ψ₁ β₁ (s • β) L σ he2 hϖ₁ hψ₁ hβ₁ (irreducible_smul hs hβ) hL hI with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · refine Or.inr ⟨?_, ?_⟩
      · calc ce * cd * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ)
            = ce * (cd * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ)) := mul_assoc _ _ _
          _ ≤ ce * Module.finrank ℂ L.V := mul_le_mul_of_nonneg_left hlo hce.le
          _ ≤ _ := h1
      · refine le_trans (Nat.cast_le.2 h2) (le_trans hhi ?_)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro e ϖ z m τ ω hϖ h hinj
    exact le_trans (hf e ϖ z m τ ω hϖ h hinj)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) _))

end ArtinGaloisProofs.a5_e1asm

theorem ArtinGalois.EllipticWhittakerLocal.compactInduction_assembly_holds : ArtinGalois.EllipticWhittakerLocal.EllipticInductionAssembly := by
  unfold ArtinGalois.EllipticWhittakerLocal.EllipticInductionAssembly
  intro hsc _ _ hc hd he hf
  exact ArtinGaloisProofs.a5_e1asm.main hsc hc hd he hf
