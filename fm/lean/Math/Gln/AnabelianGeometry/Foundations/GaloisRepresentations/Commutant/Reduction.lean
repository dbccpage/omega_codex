import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.RankBound
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.CommutationStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.EndomorphismGeneration
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.PolynomialCommutant
noncomputable section
open Classical
set_option linter.style.haveILetI false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
open PadicSections.G.StableSpanCommutant

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sizeBounds_of_galoisActionCommutes (hCT : DimensionCount₃) (hAI : IrreducibleMatrixSetStatement) (hC3 : C3) (hBd : Bd) (hG4 : G4) (hPk : EquivariantMapCountLatticeHypotheses) (hEq : GaloisActionBijectiveEquivariant)
    (hUp : SourceRankBound) (hCm : GaloisActionCommutes) : SizeBounds₂ := by
  have key : ∀ (l : ℕ) [Fact l.Prime] (k k₀ : FinitePadicSubfield l) (Z V : Type) [AddCommGroup Z] [AddCommGroup V] [Module ℚ_[l] Z] [Module ℚ_[l] V]
      [FiniteDimensional ℚ_[l] V] (p : Polynomial ℤ) (g : Option (Au l) → Module.End ℚ_[l] V) (gE : Fin 4 → (Module.End ℚ_[l] Z)ˣ)
      (s : Fin 4 → (Module.End ℚ_[l] V)ˣ) (L : AddSubgroup (V →ₗ[ℚ_[l]] Z)) (Tu : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] Z))ˣ)
      (m n : ℤ) (e : Au l → Module.End ℚ_[l] Z) (d : ℕ), p.natDegree = d →
      Irreducible (p.map (Int.castRingHom ℚ_[l])) → Polynomial.aeval (g none) p = 0 →
      (∀ i j, (Tu i).1 j = (gE i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 (g none) ∧ (j ∈ L → IsInSaturation L ((Tu i).1 j) ∧ IsInSaturation L (j ∘ₗ g none))) → PreservesLinearIndependence l L →
      Module.rank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z))) ≤ 4 * p.natDegree → Tu 0 * Tu 1 = -(Tu 1 * Tu 0) →
      (Tu 0 ^ 2).1 = m → (Tu 1 ^ 2).1 = n → (∀ i < 2, ∀ j ≥ 2, Commute (Tu i) (Tu j)) →
      (∃ j ∈ L, (((Tu 2 * Tu 3 * (Tu 2)⁻¹ * (Tu 3)⁻¹).1 - 1) ^ 2 : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] Z)) j ≠ 0) →
      (∀ i, (s i).1 = 1 ∨ ∃ σ, IsIsometryFixingField k₀ σ ∧ (s i).1 = g (some σ)) →
      (∀ σ, IsIsometryFixingField k σ → Function.Bijective (g (some σ)) ∧ ∀ j ∈ L, j ∘ₗ g (some σ) = e σ ∘ₗ j) →
      Module.finrank ℚ_[l] V ≤ 2 * d → (∀ σ, IsIsometryFixingField k₀ σ → Commute (g (some σ)) (g none)) → (∀ σ, IsIsometryFixingField k σ → IsIsometryFixingField k₀ σ) →
      RBh ℚ_[l] Z (Au l) (IsIsometryFixingField k) e → ActionFamilyCondition k₀ g d := by
    intro l _ k k₀ Z V _ _ _ _ _ p g gE s L Tu m n e d hdeg hirr haev hT hId hrk hac hm hn hcm hcomm hun hEq' hUp' hCm' hkk hRB
    obtain ⟨hcount, hsimp, h3, -⟩ := hCT l 0 Z V V p (g none) (g none) gE s (fun _ => 0)
      L Tu m n hirr haev hT hId hrk hac hm hn hcm hcomm
    let G0 : Set (Module.End ℚ_[l] V) := {x | ∃ σ, IsIsometryFixingField k₀ σ ∧ x = g (some σ)}
    let SL := Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z))
    have hg : ∀ σ, IsIsometryFixingField k σ → Function.Bijective (g (some σ)) := fun σ hσ => (hEq' σ hσ).1
    have hSLe : ∀ j ∈ SL, ∀ σ, IsIsometryFixingField k σ → j ∘ₗ g (some σ) = e σ ∘ₗ j := by
      have hle : SL ≤ eqv (IsIsometryFixingField k) e (fun σ => g (some σ)) :=
        Submodule.span_le.2 (fun j hj => (mem_eqv _ _ _ j).2 fun σ hσ => (hEq' σ hσ).2 j hj)
      exact fun j hj => (mem_eqv _ _ _ j).1 (hle hj)
    have hP : ∀ σ, IsIsometryFixingField k σ → g (some σ) ∈ G0 := fun σ hσ => ⟨σ, hkk σ hσ, rfl⟩
    have hG0a : ∀ x ∈ G0, Commute x (g none) := by
      rintro x ⟨σ, hσ, rfl⟩; exact hCm' σ hσ
    set q := p.map (Int.castRingHom ℚ_[l]) with hqdef
    have hqD : q.natDegree = p.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ_[l]).injective_int p
    have haq : Polynomial.aeval (g none) q = 0 := by
      rw [hqdef, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]; exact haev
    have hD : 0 < p.natDegree := by
      rw [← hqD]
      exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
    haveI : Module.Finite ℚ_[l] SL := Module.finite_of_finrank_pos (by rw [hcount]; omega)
    have hV : Module.finrank ℚ_[l] V = 2 * p.natDegree := by
      have h1 := finrank_equivariant_le_two_mul_finrank hRB (fun σ => g (some σ)) hg SL hSLe
      rw [hcount] at h1
      rw [← hdeg] at hUp'
      omega
    have hs : ∀ i, (s i).1 = 1 ∨ (s i).1 ∈ G0 := by
      intro i
      rcases hun i with h1 | ⟨σ, hσ, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨σ, hσ, h2⟩
    have hsimp' : ∀ N ≤ SL, (∀ j ∈ N, j ∘ₗ g none ∈ N ∧ ∀ i, (gE i).1 ∘ₗ j ∘ₗ (s i).1 ∈ N) → N = ⊥ ∨ N = SL := by
      intro N hN h
      refine hsimp N hN fun j hj => ⟨(h j hj).1, fun i => ?_⟩
      rw [(hT i j).1]; exact (h j hj).2 i
    have hSLa : ∀ j ∈ SL, j ∘ₗ g none ∈ SL :=
      span_stable L (LinearMap.lcomp ℚ_[l] Z (g none)) (fun j hj => ((hT 0 j).2.2 hj).2)
    have hSLT : ∀ j ∈ SL, ∀ i, (gE i).1 ∘ₗ j ∘ₗ (s i).1 ∈ SL := by
      intro j hj i
      rw [← (hT i j).1]
      exact span_stable L (Tu i).1 (fun j' hj' => ((hT i j').2.2 hj').1) j hj
    have hNo := no_line hRB (fun σ => g (some σ)) hg (g none) G0 hP SL hSLe p.natDegree hD hcount hV
      (fun i => (gE i).1) (fun i => (s i).1) hs hsimp' hSLa hSLT
    have h3' : ∀ η : Module.End ℚ_[l] V, Commute η (g none) → (∀ x ∈ G0, Commute η x) → (∀ j ∈ SL, j ∘ₗ η ∈ SL) →
        ∃ c : Polynomial ℚ_[l], ∀ j ∈ SL, j ∘ₗ η = j ∘ₗ Polynomial.aeval (g none) c := by
      intro η hηa hηG hjη
      obtain ⟨c, hc⟩ := h3 η hηa (fun i => by
          rcases hs i with h1 | h1
          · rw [h1]; exact Commute.one_right η
          · exact hηG _ h1) (fun j hj => hjη j (Submodule.subset_span hj))
      refine ⟨c, fun j hj => ?_⟩
      have hle : SL ≤ LinearMap.ker (LinearMap.lcomp ℚ_[l] Z η -
          LinearMap.lcomp ℚ_[l] Z (Polynomial.aeval (g none) c)) := by
        rw [Submodule.span_le]
        intro j' hj'
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.lcomp_apply', LinearMap.lcomp_apply',
          hc j' hj', sub_self]
      have := hle hj
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.lcomp_apply', LinearMap.lcomp_apply', sub_eq_zero] at this
      exact this
    have hNo' : ∀ W : Submodule ℚ_[l] V, (∀ w ∈ W, g none w ∈ W) → (∀ x ∈ G0, ∀ w ∈ W, x w ∈ W) →
        Module.finrank ℚ_[l] W ≠ q.natDegree := by
      rw [hqD]; exact hNo
    have hCmm := commutant hRB (fun σ => g (some σ)) hg (g none) G0 hP hG0a SL hSLe p.natDegree hD hcount hV q hirr haq hqD
      hNo h3'
    refine ⟨by rw [hV, hdeg], ?_⟩
    rw [← hdeg, ← hqD]
    exact PadicSections.G.AdjoinRootFinrank.adjoin_finrank hAI q hirr (g none) haq (by rw [hV, hqD]) G0 hG0a hNo' hCmm
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  obtain ⟨p, gE, s, Tu, m, n, hdeg, hirr, haev, hT, hId, hrk, hac, hm, hn, hcm, hcomm, hun⟩ :=
    hPk l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  have hEq' := hEq l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  have hUp' := hUp l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR
  have hCm' := hCm l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR
  have hkk : ∀ σ, IsIsometryFixingField k σ → IsIsometryFixingField k₀ σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (hG.2.1.1 hc)⟩
  have hRB : RBh ℚ_[l] E.toSv.Z (Au l) (IsIsometryFixingField k) (fun σ => E.V.g σ) := by
    intro M' _ _ _ I _ h j hh hj hli
    exact card_le_two_mul_finrank_of_equivariant hC3 hBd hG4 E Y h j hh hj hli
  exact key l k k₀ E.toSv.Z (Vp T φ θ) p g gE s (MapSubgroupAlongEmbedding X E ι) Tu m n (fun σ => E.V.g σ) _ hdeg hirr haev hT hId hrk hac hm hn hcm hcomm
    (fun i => (hun i).imp And.left (fun h => h.imp fun _ h' => ⟨h'.1, h'.2.1⟩)) hEq' hUp' hCm' hkk hRB
end PadicSections.G.LocalCurveModels
