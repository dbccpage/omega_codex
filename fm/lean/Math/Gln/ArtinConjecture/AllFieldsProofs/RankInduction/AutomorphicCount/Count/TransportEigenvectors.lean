import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem padicEigenformExistence_holds : PadicEigenformExistence := by
  intro hFwd k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hDec hH G P I J s hI
  obtain ⟨hn, hAF, hHM, -, -, -, -, -, -, -, -, hU, -, -, hFix⟩ := id hC
  obtain ⟨y₀, hy₀N, hy₀ne, hy₀fix⟩ := hFix h₁
  have hTyp : y₀ ∈ LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ 2 (fun _ => (1 : ℂ)) ⊤ := by
    simp only [LevelCharacterVectors, Set.mem_ofPred_eq, one_smul]
    exact ⟨Submodule.mem_top, fun u hu hu1 => hy₀fix u hu hu1⟩
  have hmem := hFwd k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hDec G P 2 (fun _ => (1 : ℂ)) y₀ hTyp
  have hone : (fun u : AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁ => ι.symm ((fun _ => (1 : ℂ)) u)) = 1 := by
    funext u; simp
  rw [hone] at hmem
  refine ⟨P.Tr y₀, hmem, ?_, ?_⟩
  · intro h0
    apply hy₀ne
    apply P.inj
    rw [h0, map_zero]
  · intro b
    obtain ⟨hok, hop⟩ := hI b
    obtain ⟨hcp, hb1, hb1c, hb2, -⟩ := hok
    obtain ⟨hs, -, -, hnv, hb, J', hrep, htr⟩ := hop
    have hD := hDec k n unr so b.1.1 hb hn hcp
    dsimp only at hD
    obtain ⟨-, hd2, -, hd4, -, -, -⟩ := hD
    have hfixb : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup b.1.1 (Fin (2 * n + 1)),
        M.π (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1.1 hb x) y₀ = y₀ := by
      intro x hx
      apply hy₀fix
      · intro w hw1 hw1c
        by_cases hwb : w = b.1.1
        · subst hwb; exact (hd4 x).2 hx
        by_cases hwc : w = UnitaryLift.cP b.1.1
        · subst hwc
          have h1 := @UnitaryBaseChange.Fr.K_star _ _ _ _ _ _ _ _ (UnitaryBaseChange.DefiniteFrameBoxes.dS _ _) (UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra _ _) (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1.1 _ ((hd4 x).2 hx)
          have uuStar : ∀ {R : Type} {_ : Ring R} {_ : StarRing R} (g : Rˣ), g ∈ UnitaryBaseChange.UnitarySubgroupOfUnits R → star g = g⁻¹ :=
            fun g hg => eq_inv_of_mul_eq_one_left hg
          rw [uuStar _ (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) b.1.1 hb x).2, map_inv] at h1
          exact (Subgroup.inv_mem_iff _).1 h1
        · rw [hd2 x w hwb hwc]; exact Subgroup.one_mem _
      · have hw1b : w₁ ≠ b.1.1 := fun h => hb1 h.symm
        have hw1c : w₁ ≠ UnitaryLift.cP b.1.1 := fun h => hb1c (by rw [h, UnitaryLift.conjPlace_conjPlace₆])
        rw [hd2 x w₁ hw1b hw1c, map_one]; exact Subgroup.one_mem _
    have hHk := hH k n unr so l M i N₀ σ₀ b.1.1 hb hn hAF hHM hU hcp
    dsimp only at hHk
    obtain ⟨-, -, hev⟩ := hHk ⟨y₀, hy₀N, hy₀ne, hfixb⟩
    obtain ⟨hev1, hev2⟩ := hev y₀ hy₀N hfixb b.1.2 hb2 J'
    have hHc : HcD (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M b.1.1 hb J' y₀ = baseHeckeEigenvalue W₀ σ₀ b.1 • y₀ := by
      unfold IsHeckeCosetRepresentatives at hrep
      unfold baseHeckeEigenvalue
      split_ifs at hrep ⊢ with hW
      · exact hev2 hrep
      · exact hev1 hrep
    have hog : ∀ {Γ : Type} {_ : Group Γ} {ι' : Type} {_ : Fintype ι'} {_ : DecidableEq ι'} (τ : Γ →* Matrix ι' ι' (AutomorphyLiftingStatement.Ql p))
        (J₀ : Finset Γ) (s₀ : AutomorphyLiftingStatement.Ql p) (f : Γ → ι' → AutomorphyLiftingStatement.Ql p),
        ArtinGaloisProofs.UnitaryCountDimensionReduction.Og τ J₀ s₀ f = s₀ • ArtinGaloisProofs.UnitaryCountDimensionReduction.Og τ J₀ 1 f := by
      intro Γ _ ι' _ _ τ J₀ s₀ f
      funext x
      simp [ArtinGaloisProofs.UnitaryCountDimensionReduction.Og, Finset.smul_sum, Matrix.smul_mulVec]
    beta_reduce
    rw [hog, ← htr, hHc, LinearMap.map_smulₛₗ, hnv, smul_smul]
    rfl

end ArtinAllFieldsProofs.EligibleFormCount.Count
