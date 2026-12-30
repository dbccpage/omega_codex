import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem padicEigenformsSpan_holds : PadicEigenformsSpan := by
  intro hFwd hBwd k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hDec hHk hSp G P m' hm' I J s hOK f hf
  classical
  let _ : StarRing (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := UnitaryBaseChange.DefiniteFrameBoxes.dS k n
  have _ : StarModule k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra k n
  have hC' := hC
  obtain ⟨hn, hAF, hHM, -, -, hsplit, hp1, -⟩ := hC'
  have e1 : (fun u : AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁ => ι.symm ((fun _ => (1 : ℂ)) u)) = 1 := by
    funext u; simp
  have hOgs : ∀ J' (t : AutomorphyLiftingStatement.Ql p) g, ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ J' t g = t • ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ J' 1 g := by
    intro J' t g
    funext x
    simp only [ArtinGaloisProofs.UnitaryCountDimensionReduction.Og, one_smul, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    funext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hKc : ∀ (w : AdelicSymplecticBasics.Pl k) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), UnitaryBaseChange.prW w g.1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w →
      UnitaryBaseChange.prW (UnitaryLift.cP w) g.1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K (UnitaryLift.cP w) := by
    intro w g hg
    have hu : star g.1 * g.1 = 1 := g.2
    have hst : star (g.1⁻¹) = g.1 := by
      have h1 : star g.1 = g.1⁻¹ := eq_inv_of_mul_eq_one_left hu
      have h2 : star (g.1⁻¹) * star g.1 = 1 := by rw [← star_mul, mul_inv_cancel, star_one]
      rw [eq_inv_of_mul_eq_one_left h2, h1, inv_inv]
    have hx : UnitaryBaseChange.prW w (g.1⁻¹) ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w := by
      rw [map_inv]; exact ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w).inv_mem hg
    have := (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K_star w _ hx
    rwa [hst] at this
  have heig : ∀ (N : Submodule ℂ M.Y) (σ : ∀ w : AdelicSymplecticBasics.Pl k, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * n + 1)) w)),
      IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N σ →
      ∀ ψ ∈ LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m' (fun _ => 1) N, ∀ b : {b // b ∈ I},
      ∃ c : AutomorphyLiftingStatement.Ql p, ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) (P.Tr ψ) = c • P.Tr ψ := by
    intro N σ hU ψ hψ b
    obtain ⟨hOk, hOp⟩ := hOK b
    obtain ⟨-, -, -, -, hb, J', hR, hTr⟩ := hOp
    by_cases hψ0 : ψ = 0
    · refine ⟨0, ?_⟩
      subst hψ0
      rw [map_zero, zero_smul]
      funext x
      simp [ArtinGaloisProofs.UnitaryCountDimensionReduction.Og]
    obtain ⟨d1, d2, d3, d4, -, -, -⟩ := hDec k n unr so b.1.1 hb hn hOk.1
    have hw1 : w₁ ≠ b.1.1 := fun e => hOk.2.1 e.symm
    have hw2 : w₁ ≠ UnitaryLift.cP b.1.1 := by
      intro e; apply hOk.2.2.1; rw [e]; exact (AutomorphyLiftingStatement.cPl_cPl b.1.1).symm
    have hfix : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup b.1.1 (Fin (2 * n + 1)), M.π (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1.1 hb x) ψ = ψ := by
      intro x hx
      have hK : UnitaryBaseChange.prW b.1.1 (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1.1 hb x).1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K b.1.1 := (d4 x).2 hx
      have h := hψ.2 (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1.1 hb x) (fun w hwa hwb => by
        by_cases e1' : w = b.1.1
        · subst e1'; exact hK
        by_cases e2' : w = UnitaryLift.cP b.1.1
        · subst e2'; exact hKc _ _ hK
        rw [d2 x w e1' e2']; exact Subgroup.one_mem _) (by
        rw [d2 x w₁ hw1 hw2, map_one]; exact Subgroup.one_mem _)
      rw [h, one_smul]
    obtain ⟨-, -, hall⟩ := hHk k n unr so l M i N σ b.1.1 hb hn hAF hHM hU hOk.1 ⟨ψ, hψ.1, hψ0, hfix⟩
    have hE := hall ψ hψ.1 hfix b.1.2 hOk.2.2.2.1 J'
    obtain ⟨e, he⟩ : ∃ e : ℂ, HcD (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M b.1.1 hb J' ψ = e • ψ := by
      unfold IsHeckeCosetRepresentatives at hR
      split_ifs at hR
      · exact ⟨_, hE.2 hR⟩
      · exact ⟨_, hE.1 hR⟩
    refine ⟨s b * ι.symm e, ?_⟩
    rw [hOgs, ← hTr, he, LinearMap.map_smulₛₗ, smul_smul]
    rfl
  have hEV : f ∈ Submodule.span (AutomorphyLiftingStatement.Ql p) {f' | f' ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m') 1 ∧
      ∀ b, ∃ c : AutomorphyLiftingStatement.Ql p, ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f' = c • f'} := by
    obtain ⟨y, hy, rfl⟩ := hBwd k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hDec G P m' m' le_rfl (fun _ => 1)
      (fun _ _ => rfl) f (by rw [e1]; exact hf)
    have hsp := hSp k n unr so l M i w₁ (hsplit w₁ hp1) h₁ m' (fun _ => 1) hn hAF hHM
      (fun _ _ _ _ => (one_mul 1).symm) ⟨m', fun _ _ => rfl⟩ hy
    have : RingHomSurjective ι.symm.toRingHom := ⟨ι.symm.surjective⟩
    have h2 := Submodule.mem_map_of_mem (f := P.Tr) hsp
    rw [← Submodule.span_image] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨N, ⟨σ, hU, -⟩, hψN⟩ := Set.mem_iUnion₂.1 hψ
    refine ⟨?_, heig N σ hU ψ hψN⟩
    have := hFwd k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hDec G P m' (fun _ => 1) ψ ⟨trivial, hψN.2⟩
    rwa [e1] at this
  have hmem : ∀ g ∈ Submodule.span (AutomorphyLiftingStatement.Ql p) {f' | f' ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m') 1 ∧
      ∀ b, ∃ c : AutomorphyLiftingStatement.Ql p, ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f' = c • f'}, ∀ b,
      ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL P.τ (J b) (s b) g ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PFs G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m') 1 := by
    intro g hg b
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c, hc⟩ := hg.2 b
      rw [ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL_apply, hc]; exact Submodule.smul_mem _ c hg.1
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add g g' _ _ h₁' h₂' => rw [map_add]; exact Submodule.add_mem _ h₁' h₂'
    | smul c g _ h₁' => rw [map_smul]; exact Submodule.smul_mem _ c h₁'
  have hcomm : ∀ g ∈ Submodule.span (AutomorphyLiftingStatement.Ql p) {f' | f' ∈ ArtinGaloisProofs.UnitaryCountDimensionReduction.PadicFormsOfLevel G.j (UnitaryBaseChange.rationalUnitaryInclusion).range G.U' P.τ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m') 1 ∧
      ∀ b, ∃ c : AutomorphyLiftingStatement.Ql p, ArtinGaloisProofs.UnitaryCountDimensionReduction.Og P.τ (J b) (s b) f' = c • f'}, ∀ b b',
      ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL P.τ (J b) (s b) (ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL P.τ (J b') (s b') g) =
        ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL P.τ (J b') (s b') (ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL P.τ (J b) (s b) g) := by
    intro g hg b b'
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c, hc⟩ := hg.2 b
      obtain ⟨c', hc'⟩ := hg.2 b'
      rw [ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL_apply P.τ (J b') (s b') g, hc', ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL_apply P.τ (J b) (s b) g, hc, map_smul,
        map_smul, ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL_apply, ArtinGaloisProofs.UnitaryCountDimensionReduction.OgL_apply, hc, hc', smul_smul, smul_smul, mul_comm c' c]
    | zero => simp only [map_zero]
    | add g g' _ _ h₁' h₂' => simp only [map_add, h₁', h₂']
    | smul c g _ h₁' => simp only [map_smul, h₁']
  exact ⟨fun b => hmem f hEV b, fun b b' => hcomm f hEV b b', hEV⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
