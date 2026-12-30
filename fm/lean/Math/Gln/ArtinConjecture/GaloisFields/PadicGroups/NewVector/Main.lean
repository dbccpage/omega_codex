import Gln.ArtinConjecture.GaloisFields.PadicGroups.NewVector.MirabolicDecomposition
set_option autoImplicit false
noncomputable section
open ArtinGaloisProofs.NewVectorDecomposition

theorem ArtinGalois.AutomorphyLiftingGlobalData.newVec_holds : ArtinGalois.AutomorphyLiftingGlobalData.NewVec := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.NewVec
  intro F _ _ v n ρ c
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := c.1; omega⟩
  obtain ⟨ψ, hc, h1, htr⟩ := psi_int v
  have gen : AutomorphicRepresentationsGL.Generic ρ ψ := LocalHarmonicAnalysis.Ja.sc_gen hc h1 c
  have gw : RankinSelbergTheory.IsIrreducibleGeneric₂ ρ ψ := RankinSelbergTheory.isIrreducibleGeneric_of_generic c.2.1 hc h1 gen
  obtain ⟨W, hWm, W1, hP⟩ := CMBaseChange.AsaiIntegralAuxiliary.exW gw (m := 1) one_pos
  obtain ⟨Λ, -, y, rfl⟩ := hWm
  have hop : {h | ρ.π h y = y} ∈ nhds (1 : GL (Fin (k + 1)) (AdelicSymplecticBasics.Fv F v)) :=
    (c.2.1.1 y).mem_nhds (by simp)
  obtain ⟨e0, he0⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hop
  have hy : ∀ κ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin (k + 1)) (e0 + 1), ρ.π κ y = y := fun κ hκ =>
    he0 κ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (Nat.le_succ e0) hκ)
  set H := MirabolicSubgroup₂ (k + 1) v ⊓ SymplecticTransfer.IntegralGLSubgroup v (Fin (k + 1)) with hH
  have hfin := fin_orbit ρ.π H inf_le_right y (e0 + 1) hy
  have hS : ∀ z, z ∈ hfin.toFinset ↔ ∃ p ∈ H, z = ρ.π p y := fun z => Set.Finite.mem_toFinset hfin
  have hc' : ∀ p ∈ H, ∀ κ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin (k + 1)) (e0 + 1), p⁻¹ * κ * p ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin (k + 1)) (e0 + 1) :=
    fun p hp κ hκ => by
      have := SymplecticTransfer.principalCongruenceSubgroupGL_conj (Subgroup.inv_mem _ (Subgroup.mem_inf.1 hp).2) hκ
      simpa using this
  have hv : ∀ p ∈ H, Λ (ρ.π p y) = 0 ∨ Λ (ρ.π p y) = 1 := fun p hp => by
    rcases hP p (Subgroup.mem_inf.1 hp).1 with z | ⟨u, κ, hu, hκ, e, hW⟩
    · exact Or.inl z
    · right
      have hW' : Λ (ρ.π p y) = ψ (SymplecticTransfer.supA u.val) := hW
      have uK : u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (k + 1)) := by
        have : u = p * κ⁻¹ := by rw [e]; group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.mem_inf.1 hp).2 (Subgroup.inv_mem _ (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1 hκ))
      rw [hW', htr _ (norm_superdiagonal_le_one uK)]
      simp
  have h1' : Λ y = 1 := by simpa using W1
  refine ⟨e0 + 1, ∑ z ∈ hfin.toFinset, z, ?_, ?_⟩
  · intro h0
    exact avg_ne ρ.π H y hfin.toFinset hS Λ hv h1' (by rw [h0, map_zero])
  · intro g hg hl
    obtain ⟨p, hp, κ, hκ, rfl⟩ := decomp (Nat.succ_pos e0) hg hl
    rw [← pi_mul', sum_orbit_fixed_by_normalized_subgroup ρ.π H _ y hfin.toFinset hS hy hc' κ hκ, sum_orbit_fixed_by_subgroup ρ.π H y hfin.toFinset hS p hp]
