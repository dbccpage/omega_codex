import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MainTheorem

open scoped Matrix NumberField
open IsDedekindDomain
open SymplecticTransfer SymplecticTransfer.LB
open AutomorphicComparison (Rp GLv)

namespace TameTaylorWilesSystems
noncomputable section
namespace IwahoriEigenvector
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅ ParahoricBlocks P1

theorem fs_u (x : WeilDeligneTheory.Pt) (a : ℕ) (ha : 0 < a) (ρ : Rp (GLv (Fin a) x.v)) (χ : Fin a → Fv x.v → ℂ) (ϖ : (Fv x.v)ˣ)
    (hg : ρ.Good) (hχ : ∀ j, IsTameChar x.v (χ j)) (hϖ : Unif ϖ)
    (hreg : ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y) (u₁ : ℂ) (y₀ : ρ.Y)
    (hy₀ : y₀ ∈ Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ)) (h0 : y₀ ≠ 0)
    (h1 : hkR ρ.π (IwahoriSubgroup₃ x.v a) (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) (diagonalPowerOnSet ϖ (firstS a 1)) y₀ = u₁ • y₀) :
    ∃ y ∈ Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ), y ≠ 0 ∧ ∃ u : ℕ → ℂ, u 0 = 1 ∧ u 1 = u₁ ∧ ∀ j ≤ a, u j ≠ 0 ∧
      hkR ρ.π (IwahoriSubgroup₃ x.v a) (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) (diagonalPowerOnSet ϖ (firstS a j)) y = u j • y := by
  set I := Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) with hI
  have hs := hg.1
  have had : Admis ρ.π := (LocalHarmonicAnalysis.Jac.glD x.v (Fin a)).irr_adm hs hg.2
  have hJ : I ≤ fx ρ.π (PrincipalCongruenceSubgroupGL x.v (Fin a) 1) := fun y hy g hgJ => by
    rw [(mem_Iso ρ.π).1 hy _ (principalCongruenceSubgroupGL_le_iwahori hgJ), blockCharacter_eq_one_of_mem_principalCongruence hχ hgJ, one_smul]
  haveI : FiniteDimensional ℂ (fx ρ.π (PrincipalCongruenceSubgroupGL x.v (Fin a) 1)) := fd_adm had (principalCongruenceSubgroupGL_open 1)
  haveI : FiniteDimensional ℂ I := Submodule.finiteDimensional_of_le hJ
  let n : ℕ → Fin a → ℤ := fun j i => if i ∈ firstS a j then (1 : ℤ) else 0
  have hn : ∀ j, Antitone (n j) := fun j => anti_first a j
  let T : ℕ → Module.End ℂ ρ.Y := fun j => hkR ρ.π (IwahoriSubgroup₃ x.v a) (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ (n j))
  have hu := fun j j' (m) (hm : m ∈ I) => uComm ParahoricHeckeTheory.finIdx x.k x.v a ℂ ρ.Y ρ.π χ ϖ (n j) (n j') hχ hϖ (hn j) (hn j') m hm
  have hI' : ∀ j m, m ∈ I → T j m ∈ I := fun j m hm => (hu j j m hm).1
  have hcm : ∀ j j' m, m ∈ I → T j (T j' m) = T j' (T j m) := fun j j' m hm => by
    show hkR _ _ _ _ _ (hkR _ _ _ _ _ m) = hkR _ _ _ _ _ (hkR _ _ _ _ _ m)
    rw [(hu j j' m hm).2, (hu j' j m hm).2, add_comm]
  let W : Submodule ℂ ρ.Y := I ⊓ LinearMap.ker (T 1 - u₁ • 1)
  have memW : ∀ m, m ∈ W ↔ m ∈ I ∧ T 1 m = u₁ • m := fun m => by
    simp [W, sub_eq_zero]
  have hWs : ∀ j m, m ∈ W → T j m ∈ W := fun j m hm => by
    obtain ⟨hm1, hm2⟩ := (memW m).1 hm
    refine (memW _).2 ⟨hI' j m hm1, ?_⟩
    rw [hcm 1 j m hm1, hm2, map_smul]
  haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (inf_le_left : W ≤ I)
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 fun e => h0 (by
    have : y₀ ∈ W := (memW _).2 ⟨hy₀, h1⟩
    rw [e] at this; exact (Submodule.mem_bot _).1 this)
  let f : Fin (a + 1) → Module.End ℂ W := fun j => (T j.val).restrict fun m hm => hWs j.val m hm
  have hc : ∀ i j, Commute (f i) (f j) := fun i j => LinearMap.ext fun m => Subtype.ext
    (hcm i.val j.val m.1 ((memW _).1 m.2).1)
  obtain ⟨m, m0, hm⟩ := TaylorWilesLevels.commonEig ℂ W (Fin (a + 1)) f hc inferInstance
  choose c hc' using hm
  have hy0 : (m : ρ.Y) ≠ 0 := fun e => m0 (Subtype.ext e)
  have hmW := (memW _).1 m.2
  have hfe : ∀ j : Fin (a + 1), T j.val m = c j • (m : ρ.Y) := fun j => congrArg Subtype.val (hc' j)
  have hne : ∀ j : Fin (a + 1), c j ≠ 0 := fun j e => hy0 (hecke_injective_on_regular_tame_isotypic hs hχ hreg hϖ (hn j.val) hmW.1 (by
    have := hfe j
    rw [e, zero_smul] at this
    exact this))
  have e1 : c ⟨1, by omega⟩ = u₁ := by
    have := hfe ⟨1, by omega⟩
    rw [show T (⟨1, by omega⟩ : Fin (a + 1)).val m = u₁ • (m : ρ.Y) from hmW.2] at this
    exact (smul_left_injective ℂ hy0 this).symm
  have e0 : c ⟨0, by omega⟩ = 1 := by
    have h2 := (hu 0 0 m hmW.1).2
    have hnn : n 0 + n 0 = n 0 := by
      funext i
      simp [n, firstS]
    rw [hnn] at h2
    have h3 : T 0 (T 0 m) = T 0 m := h2
    have h4 := hfe ⟨0, by omega⟩
    have h4' : T 0 m = c ⟨0, by omega⟩ • (m : ρ.Y) := h4
    rw [h4', map_smul, h4', smul_smul] at h3
    have h5 := smul_left_injective ℂ hy0 h3
    exact mul_left_cancel₀ (hne ⟨0, by omega⟩) (h5.trans (mul_one _).symm)
  refine ⟨m, hmW.1, hy0, fun j => if h : j < a + 1 then c ⟨j, h⟩ else 1, ?_, ?_, fun j hj => ?_⟩
  · simp only [dif_pos (show 0 < a + 1 by omega)]; exact e0
  · simp only [dif_pos (show 1 < a + 1 by omega)]; exact e1
  have hj' : j < a + 1 := Nat.lt_succ_of_le hj
  beta_reduce
  rw [dif_pos hj']
  exact ⟨hne _, hfe ⟨j, hj'⟩⟩

end IwahoriEigenvector
end
end TameTaylorWilesSystems
