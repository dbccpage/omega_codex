import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Defs
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem radius_filtration_mono {K : Type} [NormedCommRing K] (C : Ce K) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : C.G ρ₁ ≤ C.G ρ₂ :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem latticeSpanLevelZeroVanishing_holds (hU4 : U4) (hK1 : K1) (hY0 : Y0) (hU0 : U0) : LatticeSpanLevelZeroVanishing := by
  intro l f r _
  have key : ∀ (V W ι : Type) [AddCommMonoid V] [Module ℚ_[l] V] [AddCommMonoid W] [Module ℚ_[l] W]
      (Q : (V →ₗ[ℚ_[l]] W) → Prop) (A : Set (V →ₗ[ℚ_[l]] W)) (G : ι → Prop) (p : ι → V →ₗ[ℚ_[l]] V) (q : ι → W →ₗ[ℚ_[l]] W)
      (D : V → Prop), Q 0 → (∀ x y, Q x → Q y → Q (x + y)) → (∀ (c : ℚ_[l]) x, ‖c‖ ≤ 1 → Q x → Q (c • x)) → (∀ x ∈ A, Q x) →
      (∀ x ∈ A, ∀ σ, G σ → x ∘ₗ p σ = q σ ∘ₗ x) →
      (∀ j, Q j → (∀ σ, G σ → j ∘ₗ p σ = q σ ∘ₗ j) → (∀ z, D z → j z = 0) → j = 0) →
      ∀ j ∈ Submodule.span ℚ_[l] A, (∀ z, D z → j z = 0) → j = 0 := by
    intro V W ι _ _ _ _ Q A G p q D hzero hadd hsmul hLaCt h4 hK j hj hz
    have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
    have hlp : ∀ m : ℕ, ‖((l : ℚ_[l]) ^ m)‖ ≤ 1 := fun m => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (Padic.norm_p_lt_one (p := l)).le
    have hspan : ∀ x ∈ Submodule.span ℚ_[l] A, ∃ m : ℕ, Q (((l : ℚ_[l]) ^ m) • x) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact ⟨0, by simpa using hLaCt x hx⟩
      | zero => exact ⟨0, by simpa using hzero⟩
      | add x y _ _ hx hy =>
        obtain ⟨m₁, h₁⟩ := hx
        obtain ⟨m₂, h₂⟩ := hy
        refine ⟨m₁ + m₂, ?_⟩
        rw [smul_add]
        refine hadd _ _ ?_ ?_
        · rw [pow_add, mul_comm ((l : ℚ_[l]) ^ m₁), mul_smul]; exact hsmul _ _ (hlp m₂) h₁
        · rw [pow_add, mul_smul]; exact hsmul _ _ (hlp m₁) h₂
      | smul c x _ hx =>
        obtain ⟨m, h⟩ := hx
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ‖c‖ + 1)) (Padic.norm_p_lt_one (p := l))
        have hcM : ‖((l : ℚ_[l]) ^ M) * c‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          have h1 : ‖(l : ℚ_[l])‖ ^ M * ‖c‖ ≤ (‖c‖ + 1)⁻¹ * ‖c‖ := mul_le_mul_of_nonneg_right hM.le (norm_nonneg _)
          have h2 : (‖c‖ + 1)⁻¹ * ‖c‖ ≤ 1 := by
            rw [inv_mul_le_iff₀ (by positivity)]; linarith
          linarith
        refine ⟨m + M, ?_⟩
        have e : ((l : ℚ_[l]) ^ (m + M)) • (c • x) = (((l : ℚ_[l]) ^ M) * c) • (((l : ℚ_[l]) ^ m) • x) := by
          rw [smul_smul, smul_smul]; congr 1; ring
        rw [e]; exact hsmul _ _ hcM h
    have heq : ∀ j ∈ Submodule.span ℚ_[l] A, ∀ σ, G σ → j ∘ₗ p σ = q σ ∘ₗ j := by
      intro j hj
      induction hj using Submodule.span_induction with
      | mem x hx => exact h4 x hx
      | zero => intro σ _; simp
      | add x y _ _ hx hy => intro σ hσ; rw [LinearMap.add_comp, LinearMap.comp_add, hx σ hσ, hy σ hσ]
      | smul c x _ hx => intro σ hσ; rw [LinearMap.smul_comp, LinearMap.comp_smul, hx σ hσ]
    obtain ⟨m, hm⟩ := hspan j hj
    have h0 := hK (((l : ℚ_[l]) ^ m) • j) hm
      (fun σ hσ => by rw [LinearMap.smul_comp, LinearMap.comp_smul, heq j hj σ hσ])
      (fun z hz0 => by rw [LinearMap.smul_apply, hz z hz0, smul_zero])
    rw [← inv_smul_smul₀ (pow_ne_zero m hl0) j, h0, smul_zero]
  intro k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hne hdis hcom hsup hψ hLa
  intro j hj hz
  obtain ⟨U⟩ := hY0 l f r' k ρ R Ω κ F' B P b a ε E _Y M' τ' S' X'
  have hCtUc : ∀ i u J, IsInducedByPoint X' E i u J → S'.C.toCe.IsRadiusContinuous E.C.toCe J.toAddMonoidHom := fun i u J h =>
    ((hU0 l f r' k ρ R Ω κ F' B P b a ε E _Y M' τ' S' X' U i u).2.2 J h).1
  have hzero : S'.C.toCe.IsRadiusContinuous E.C.toCe (0 : CoverHom E S').toAddMonoidHom :=
    ⟨1, one_pos, 0, zero_lt_one, fun z m _ => by
      show E.C.toCe.at (0 : E.toSv.Z) m ∈ _
      exact zero_mem _⟩
  have hadd : ∀ x y : CoverHom E S', S'.C.toCe.IsRadiusContinuous E.C.toCe x.toAddMonoidHom → S'.C.toCe.IsRadiusContinuous E.C.toCe y.toAddMonoidHom →
      S'.C.toCe.IsRadiusContinuous E.C.toCe (x + y).toAddMonoidHom := by
    rintro x y ⟨ρ₁, h₁, ρ₁', h₁', hx⟩ ⟨ρ₂, h₂, ρ₂', h₂', hy⟩
    refine ⟨min ρ₁ ρ₂, lt_min h₁ h₂, max ρ₁' ρ₂', max_lt h₁' h₂', fun z m hz => ?_⟩
    show E.C.toCe.at (x z + y z) m ∈ _
    exact add_mem (radius_filtration_mono _ (le_max_left _ _) (hx z m (radius_filtration_mono _ (min_le_left _ _) hz)))
      (radius_filtration_mono _ (le_max_right _ _) (hy z m (radius_filtration_mono _ (min_le_right _ _) hz)))
  have hneg : ∀ x : CoverHom E S', S'.C.toCe.IsRadiusContinuous E.C.toCe x.toAddMonoidHom → S'.C.toCe.IsRadiusContinuous E.C.toCe (-x).toAddMonoidHom := by
    rintro x ⟨ρ₁, h₁, ρ₁', h₁', hx⟩
    refine ⟨ρ₁, h₁, ρ₁', h₁', fun z m hz => ?_⟩
    show E.C.toCe.at (-(x z)) m ∈ _
    exact neg_mem (hx z m hz)
  have hsmul : ∀ (c : ℚ_[l]) (x : CoverHom E S'), ‖c‖ ≤ 1 → S'.C.toCe.IsRadiusContinuous E.C.toCe x.toAddMonoidHom →
      S'.C.toCe.IsRadiusContinuous E.C.toCe (c • x).toAddMonoidHom := by
    rintro c x hc ⟨ρ₁, h₁, ρ₁', h₁', hx⟩
    exact ⟨ρ₁, h₁, ρ₁', h₁', fun z m hz => E.V.md.2.1 c (x z) m ρ₁' hc (hx z m hz)⟩
  have hLaCt : ∀ x ∈ InducedHomLattice X' E, S'.C.toCe.IsRadiusContinuous E.C.toCe x.toAddMonoidHom := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨i, u, h⟩ := hx; exact hCtUc i u x h
    | zero => exact hzero
    | add x y _ _ hx hy => exact hadd x y hx hy
    | neg x _ hx => exact hneg x hx
  obtain ⟨nB, uB, uB', NB, hBl⟩ := hGc'.2.2.2.2
  obtain ⟨_x, _y, _e, _J, _J', _, _, _, h4⟩ := hU4 l f r' k ρ R Ω κ F' B P b a ε E _Y M' τ' S' X' nB uB uB' NB hBl
  exact @key S'.Z E.toSv.Z _ _ S'.md _ E.toSv.md (fun x => S'.C.toCe.IsRadiusContinuous E.C.toCe x.toAddMonoidHom) (InducedHomLattice X' E : Set (CoverHom E S')) (fun σ => IsIsometryFixingField k σ)
    (fun σ => S'.V.g σ) (fun σ => E.V.g σ) (fun z => S'.at z 0 = 0) hzero hadd hsmul hLaCt (fun x hx => (h4 x hx).2.2.1)
    (hK1 l f r' k ρ R Ω κ F' B P b a ε E _Y M' τ' S' X' hGc'.2.2.2.1).2.2 j hj hz
end PadicSections.G.LocalCurveModels
