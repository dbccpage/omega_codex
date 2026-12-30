import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.LiftUniqueness
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.MatrixRingMap
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem stableLift_of_doubleDifferenceSpan (hU4 : U4) (hK1 : K1) (hC2 : C2) (hSp : DoubleDifferenceSpanStatement) (hTz : LevelZeroKernelFromTorsionBasis) (hKl : LatticeSpanLevelZeroVanishing) : StableLiftStatement := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hne hdis hcom hsup hψ hLa
  obtain ⟨k', hkk', hk0k', hM9, hle⟩ := hSp l f r k ρ R Ω κ F B P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hne hdis hcom hsup hψ hLa
  have hGk : ∀ {k1 k2 : FinitePadicSubfield l} {σ : Au l}, k1.1 ≤ k2.1 → IsIsometryFixingField k2 σ → IsIsometryFixingField k1 σ := fun h hσ => ⟨hσ.1, fun c hc => hσ.2 c (h hc)⟩
  have hgen : ∀ σ σ' v, T'.b ((mq T' (Pic.push (τ' σ)) - 1) ((mq T' (Pic.push (τ' σ')) - 1) v)) =
      Pic.push (τ' σ) (Pic.push (τ' σ') (T'.b v) - T'.b v) - (Pic.push (τ' σ') (T'.b v) - T'.b v) := by
    intro σ σ' v
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, ← PadicSections.G.EquivariantMatrixRingMap.spec]
    abel
  have hyp450 : ∀ σ σ' v, IsInertiaElement₄ k' σ → IsIsometryFixingField k' σ' →
      T'.b ((mq T' (Pic.push (τ' σ)) - 1) ((mq T' (Pic.push (τ' σ')) - 1) v)) ∈ M'.SameDiscClasses := by
    intro σ σ' v hσ hσ'
    rw [hgen σ σ' v]
    exact (hM9 σ σ' _ hσ').2 hσ (hM9 σ σ' (T'.b v) hσ').1
  have hV : ∀ u ∈ DoubleDifferenceSpan T' τ' k', ∀ c : ℚ_[l], T'.b (c • u) ∈ M'.SameDiscClasses := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, σ', v, hσ, hσ', rfl⟩ := hx
      intro c
      rw [← LinearMap.map_smul, ← LinearMap.map_smul]
      exact hyp450 σ σ' (c • v) hσ hσ'
    | zero => intro c; simp
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact M'.SameDiscClasses.add_mem (hx c) (hy c)
    | smul d x _ hx => intro c; rw [smul_smul]; exact hx (c * d)
  have hV1 : ∀ u ∈ DoubleDifferenceSpan T' τ' k', T'.b u ∈ M'.SameDiscClasses := fun u hu => by simpa using hV u hu 1
  have hcomm : ∀ σ, IsIsometryFixingField k' σ → mq T' φ' * (mq T' (Pic.push (τ' σ)) - 1) = (mq T' (Pic.push (τ' σ)) - 1) * mq T' φ' := by
    intro σ hσ
    have e := (hcom σ (hGk hk0k' hσ)).eq
    rw [mul_sub, sub_mul, mul_one, one_mul, e]
  have hst : ∀ u ∈ DoubleDifferenceSpan T' τ' k', mq T' φ' u ∈ DoubleDifferenceSpan T' τ' k' := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, σ', v, hσ, hσ', rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨σ, σ', mq T' φ' v, hσ, hσ', ?_⟩
      have e : mq T' φ' * ((mq T' (Pic.push (τ' σ)) - 1) * (mq T' (Pic.push (τ' σ')) - 1)) =
          (mq T' (Pic.push (τ' σ)) - 1) * (mq T' (Pic.push (τ' σ')) - 1) * mq T' φ' := by
        rw [← mul_assoc, hcomm σ hσ.1, mul_assoc, hcomm σ' hσ', mul_assoc]
      exact LinearMap.congr_fun e v
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  refine ⟨DoubleDifferenceSpan T' τ' k', TateLiftLinearMap X' T' _ hV1, hle, hst, tateLiftLinearMap_coverInclusionCondition X' T' _ hV1, ?_⟩
  intro j hj hj0
  apply hKl l f r k ρ R Ω κ F B P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hne hdis hcom hsup hψ hLa j hj
  intro z hz
  obtain ⟨u, hu⟩ := hTz l f r k ρ R Ω κ F B P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hne hdis hcom hsup hψ hLa z hz
  obtain ⟨nB, uB, uB', NB, hBl⟩ := hGc'.2.2.2.2
  obtain ⟨_x, _y, _e, _J, _J', _, _, _, h4⟩ := hU4 l f r' k ρ R Ω κ F' B P b a ε E _Y M' τ' S' X' nB uB uB' NB hBl
  have heq : ∀ j ∈ Submodule.span ℚ_[l] (InducedHomLattice X' E : Set (S'.Z →ₗ[ℚ_[l]] E.toSv.Z)), ∀ σ, IsIsometryFixingField k σ →
      j ∘ₗ S'.V.g σ = E.V.g σ ∘ₗ j := by
    have key : ∀ (V W : Type) [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
        (s : Set (V →ₗ[ℚ_[l]] W)) (A : V →ₗ[ℚ_[l]] V) (C : W →ₗ[ℚ_[l]] W), (∀ x ∈ s, x ∘ₗ A = C ∘ₗ x) →
        ∀ j ∈ Submodule.span ℚ_[l] s, j ∘ₗ A = C ∘ₗ j := by
      intro V W _ _ _ _ s A C hs j hj
      induction hj using Submodule.span_induction with
      | mem x hx => exact hs x hx
      | zero => simp
      | add x y _ _ hx hy => rw [LinearMap.add_comp, LinearMap.comp_add, hx, hy]
      | smul c x _ hx => rw [LinearMap.smul_comp, LinearMap.comp_smul, hx]
    intro j hj σ hσ
    exact key S'.Z E.toSv.Z _ (S'.V.g σ) (E.V.g σ) (fun x hx => (h4 x hx).2.2.1 σ hσ) j hj
  obtain ⟨hK1a, -, -⟩ := hK1 l f r' k ρ R Ω κ F' B P b a ε E _Y M' τ' S' X' hGc'.2.2.2.1
  have hkey : ∀ σ σ', IsInertiaElement₄ k' σ → IsIsometryFixingField k' σ' →
      E.V.g σ (E.V.g σ' (j z) - j z) - (E.V.g σ' (j z) - j z) = 0 := by
    intro σ σ' hσ hσ'
    have hσk : IsIsometryFixingField k σ := hGk hkk' hσ.1
    have hσ'k : IsIsometryFixingField k σ' := hGk hkk' hσ'
    have h1 := hK1a σ' _ _ hσ'k hu
    have h2 := sequence_lift_sub X' h1 hu
    have h3 := hK1a σ _ _ hσk h2
    have h4' := sequence_lift_sub X' h3 h2
    have hw : (mq T' (Pic.push (τ' σ)) - 1) ((mq T' (Pic.push (τ' σ')) - 1) u) ∈ DoubleDifferenceSpan T' τ' k' :=
      Submodule.subset_span ⟨σ, σ', u, hσ, hσ', rfl⟩
    have h5 : X'.PicardSequenceMapsTo (fun n => T'.b (((l : ℚ_[l]) ^ n)⁻¹ • ((mq T' (Pic.push (τ' σ)) - 1) ((mq T' (Pic.push (τ' σ')) - 1) u))))
        (TateLiftLinearMap X' T' _ hV1 ⟨_, hw⟩) := tateLiftLinearMap_coverInclusionCondition X' T' _ hV1 ⟨_, hw⟩
    have hseq : (fun n => T'.b (((l : ℚ_[l]) ^ n)⁻¹ • ((mq T' (Pic.push (τ' σ)) - 1) ((mq T' (Pic.push (τ' σ')) - 1) u)))) =
        (fun n => Pic.push (τ' σ) (Pic.push (τ' σ') (T'.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) - T'.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) -
          (Pic.push (τ' σ') (T'.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) - T'.b (((l : ℚ_[l]) ^ n)⁻¹ • u))) := by
      funext m
      rw [← LinearMap.map_smul, ← LinearMap.map_smul, hgen]
    rw [hseq] at h5
    have hZ := eq_of_sequence_lift X' h5 h4'
    have hj1 : j (TateLiftLinearMap X' T' _ hV1 ⟨_, hw⟩) = 0 := by
      have := LinearMap.congr_fun hj0 ⟨_, hw⟩
      simpa using this
    have key : ∀ (V W : Type) [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
        (j : V →ₗ[ℚ_[l]] W) (A A' : V →ₗ[ℚ_[l]] V) (C C' : W →ₗ[ℚ_[l]] W) (z y : V),
        j ∘ₗ A = C ∘ₗ j → j ∘ₗ A' = C' ∘ₗ j → y = A (A' z - z) - (A' z - z) → j y = 0 →
        C (C' (j z) - j z) - (C' (j z) - j z) = 0 := by
      intro V W _ _ _ _ j A A' C C' z y hA hA' hy hj1
      rw [hy] at hj1
      have e1 : ∀ w, j (A w) = C (j w) := fun w => LinearMap.congr_fun hA w
      have e2 : ∀ w, j (A' w) = C' (j w) := fun w => LinearMap.congr_fun hA' w
      rw [← hj1]
      simp only [map_sub, e1, e2]
    exact key S'.Z E.toSv.Z j (S'.V.g σ) (S'.V.g σ') (E.V.g σ) (E.V.g σ') z _ (heq j hj σ hσk) (heq j hj σ' hσ'k) hZ hj1
  have hfix : ∀ x : E.toSv.Z, (∀ σ, IsInertiaElement₄ k' σ → E.V.g σ x = x) → x = 0 := fun x hx =>
    (hC2 l f 0 k ρ R E.K P E.D E.C E.V x).1 ⟨k', fun σ hσ hIn => hx σ ⟨hσ, hIn.2⟩⟩
  have hσ'fix : ∀ σ', IsIsometryFixingField k' σ' → E.V.g σ' (j z) - j z = 0 := fun σ' hσ' =>
    hfix _ fun σ hσ => sub_eq_zero.1 (hkey σ σ' hσ hσ')
  exact hfix _ fun σ hσ => sub_eq_zero.1 (hσ'fix σ hσ.1)
end PadicSections.G.LocalCurveModels
