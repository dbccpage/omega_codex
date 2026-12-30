import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.EquivarianceStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.NoHalfDimensionalSubspace
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem galoisActionBijectiveEquivariant_isAwayFromConstantTerms (hU4 : U4) (hK1 : K1) : GaloisActionBijectiveEquivariant := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι σ hσ
  have hkk : ∀ σ, IsIsometryFixingField k σ → IsIsometryFixingField k₀ σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (hG.2.1.1 hc)⟩
  have hσ0 := hkk σ hσ
  let N : ConstantPreservingAut₃ Ω F → Matrix (Fin T.w) (Fin T.w) ℚ_[l] := fun s =>
    epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, Pic.push s (T.b v) = T.b (M *ᵥ v)
  have hspec : ∀ s v, Pic.push s (T.b v) = T.b (N s *ᵥ v) := fun s => PadicSections.G.ArtinSchreierPicard.map_b_eq_b_matrix_mulVec T (Pic.push s)
  have hgv : ∀ v : Vp T φ θ, ((g (some σ) v : Vp T φ θ) : Fin T.w → ℚ_[l]) = N (τ σ) *ᵥ (v : Fin T.w → ℚ_[l]) :=
    fun v => (hR v).2 σ hσ0
  have hinv : IsIsometryFixingField k₀ σ⁻¹ := by
    refine ⟨fun z => ?_, fun c hc => ?_⟩
    · have := hσ0.1 (σ⁻¹ z)
      rw [← this]; congr 1; exact RingEquiv.apply_symm_apply σ z
    · have := hσ0.2 c hc
      calc σ⁻¹ c = σ⁻¹ (σ c) := by rw [this]
        _ = c := RingEquiv.symm_apply_apply σ c
  have h1k : IsIsometryFixingField k₀ (1 : Au l) := ⟨fun z => rfl, fun c _ => rfl⟩
  have ht1 : (τ 1).σ = 1 := by
    have h := hG.1.mul 1 1 h1k h1k
    rw [mul_one] at h
    exact mul_left_cancel (a := (τ 1).σ) (by rw [mul_one]; exact h.symm)
  have hmul : (τ (σ⁻¹ * σ)).σ = (τ σ⁻¹).σ * (τ σ).σ := hG.1.mul σ⁻¹ σ hinv hσ0
  rw [inv_mul_cancel] at hmul
  have hpush : ∀ x, Pic.push (τ σ⁻¹) (Pic.push (τ σ) x) = x := by
    intro x
    have e1 := PadicSections.G.ArtinSchreierPicard.pic_push_of_eq_mul (τ σ⁻¹) (τ σ) (τ 1) hmul
    have e2 := PadicSections.G.ArtinSchreierPicard.pic_push_of_eq_one (τ 1) ht1
    have := DFunLike.congr_fun e1 x
    rw [e2] at this
    exact this.symm
  have hNN : N (τ σ⁻¹) * N (τ σ) = 1 := by
    refine PadicSections.G.ArtinSchreierPicard.matrix_eq_of_torsion_basis_mulVec_eq T _ _ (fun v => ?_)
    rw [← Matrix.mulVec_mulVec, ← hspec, ← hspec, hpush, Matrix.one_mulVec]
  have hinj : Function.Injective (g (some σ)) := by
    intro v v' hvv
    apply Subtype.ext
    have e := congrArg (fun x : Vp T φ θ => N (τ σ⁻¹) *ᵥ (x : Fin T.w → ℚ_[l])) hvv
    simp only [hgv, Matrix.mulVec_mulVec, hNN, Matrix.one_mulVec] at e
    exact e
  refine ⟨⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩, ?_⟩
  have hSr := hG.2.2.2.1
  obtain ⟨nn, u, u', NN, hBl⟩ := hG.2.2.2.2
  have hK := hK1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X hSr
  obtain ⟨_, _, _, _, _, -, -, -, hLa⟩ := hU4 l f r k ρ R Ω κ F B P b a ε E Y M τ S X nn u u' NN hBl
  have hLaEq : ∀ j ∈ InducedHomLattice X E, j ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j := fun j hj => (hLa j hj).2.2.1 σ hσ
  have huniq : ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo y z' → z = z' := by
    intro y z z' hz hz'
    apply Subtype.ext
    funext n
    apply Subtype.ext
    obtain ⟨h, e1⟩ := hz n
    obtain ⟨h', e2⟩ := hz' n
    have : S.at z n = S.at z' n := by rw [e1, e2]
    exact this
  have hιeq : ∀ v : Vp T φ θ, ι (g (some σ) v) = S.V.g σ (ι v) := by
    intro v
    have hA := hK.1 σ _ _ hσ (hι v)
    have hB := hι (g (some σ) v)
    have hy : (Pic.push (τ σ) ∘ fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (v : Fin T.w → ℚ_[l]))) =
        fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • ((g (some σ) v : Vp T φ θ) : Fin T.w → ℚ_[l])) := by
      funext n
      simp only [Function.comp_apply]
      rw [hspec, hgv, Matrix.mulVec_smul]
    rw [hy] at hA
    exact huniq _ _ _ hB hA
  intro j hj
  induction hj using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j', hj', rfl⟩ := hx
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply]
    rw [hιeq, ← LinearMap.comp_apply j' (S.V.g σ), hLaEq j' hj']
    rfl
  | zero => rw [LinearMap.zero_comp, LinearMap.comp_zero]
  | add x y _ _ hx hy => rw [LinearMap.add_comp, hx, hy, LinearMap.comp_add]
  | neg x _ hx => rw [LinearMap.neg_comp, hx, LinearMap.comp_neg]
end PadicSections.G.LocalCurveModels
