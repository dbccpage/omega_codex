import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.OrbitSum
import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.CornerMinors
import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.OrbitMoves
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
variable {k : Fld} [NumberField k] [IsCMField k]

theorem rationalMatrix_map_eq_out (g : GlobalChoices k) {N : ℕ} (s : g.RationalSymmetricSpaceModCenter N) :
    (representativeRationalMatrix g s).map (algebraMap k (RamanujanSelberg.Ad k)) = (s.out.1.1 : RamanujanSelberg.G k N).val := by
  have h := (MonoidHom.mem_range.mp s.out.1.2).choose_spec
  exact congrArg Units.val h

theorem bar_eq (g : GlobalChoices k) {N : ℕ} (A : Matrix (Fin N) (Fin N) k) :
    ArtinGalois.KA.bar g.G.c A = conjMatrix₂ A := Matrix.ext fun i j => g.hG (A i j)

theorem rationalMatrix_mem_symmetricSpace (g : GlobalChoices k) {N : ℕ} (s : g.RationalSymmetricSpaceModCenter N) : ArtinGalois.KA.InSymmetricSpace g.G.c (representativeRationalMatrix g s) := by
  have h1 := congrArg Units.val s.out.2
  have hinj : Function.Injective (algebraMap k (RamanujanSelberg.Ad k)) :=
    NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers k) k
  unfold ArtinGalois.KA.InSymmetricSpace
  rw [bar_eq]
  apply Matrix.map_injective hinj
  show (representativeRationalMatrix g s * conjMatrix₂ (representativeRationalMatrix g s)).map (algebraMap k (RamanujanSelberg.Ad k)) = (1 : Matrix (Fin N) (Fin N) k).map _
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), rationalMatrix_map_eq_out]
  have h2 : (conjMatrix₂ (representativeRationalMatrix g s)).map (algebraMap k (RamanujanSelberg.Ad k)) = (g.bar s.out.1.1).val := by
    ext i j
    have := g.hc.2 (representativeRationalMatrix g s i j)
    have h3 := congrFun (congrFun (rationalMatrix_map_eq_out g s) i) j
    simp only [Matrix.map_apply] at h3
    simp only [conjMatrix₂, Matrix.map_apply, GlobalChoices.bar]
    rw [← this, h3]; rfl
  rw [h2]; exact h1

theorem not_contrib_of_mem_partBad (hKA : ArtinGalois.KA.RelevantOrbitClassification) (g : GlobalChoices k) (n : ℕ) (s : g.RationalSymmetricSpaceModCenter (2 * n + 1))
    (hs : s ∈ partBad g (2 * n + 1) n) : ¬ ArtinGalois.KA.IsRelevantOrbit g.G.c (representativeRationalMatrix g s) := by
  intro hC
  obtain ⟨u, v, z, hu, hvu, hz, hor⟩ := hKA _ _ g.G.c (2 * n + 1) ⟨n, rfl⟩ two_ne_zero (representativeRationalMatrix g s) (rationalMatrix_mem_symmetricSpace g s) hC
  rcases hor with h1 | ⟨r, hr1, hr2, a, ha, h2⟩
  · exact hs.1 ⟨u, v, z, hu, hvu, by rwa [← g.hG], by rwa [bar_eq] at h1⟩
  · apply hs.2 r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
    obtain ⟨hd1, hd2⟩ := ArtinGalois.KA.relevantOrbitMinorIndex_holds _ _ g.G.c (2 * n + 1) r ⟨n, rfl⟩ hr1 hr2 a ha v u z
      (unitri_inv hu hvu) (mul_eq_one_comm.mp hvu) hz
    have hM : representativeRationalMatrix g s = z • (u * ArtinGalois.KA.sCirc g.G.c (2 * n + 1) r a * ArtinGalois.KA.bar g.G.c v) :=
      back (σ := (g.G.c.σ : k →+* k)) hvu h2
    refine ⟨hr2, hr1, ?_, ?_⟩
    · rw [hM]; exact hd1
    · intro r' hr' h'; rw [hM]; exact hd2 r' hr' h'

theorem bad_stable (g : GlobalChoices k) (n : ℕ) (s s' : g.RationalSymmetricSpaceModCenter (2 * n + 1)) (hs : s ∈ partBad g (2 * n + 1) n)
    (u v : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) k) (z : k) (hu : ArtinGalois.KA.IsUpperUnitriangular₆ u) (hvu : v * u = 1)
    (hz : z * IsCMField.complexConj k z = 1) (h : v * representativeRationalMatrix g s * conjMatrix₂ u = z • representativeRationalMatrix g s') :
    s' ∈ partBad g (2 * n + 1) n := by
  set σ : k →+* k := (g.G.c.σ : k →+* k)
  have hσ : ∀ x, σ x = IsCMField.complexConj k x := fun x => g.hG x
  have hcb : ∀ A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) k, conjMatrix₂ A = A.map σ := fun A => (bar_eq g A).symm
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have huv : u * v = 1 := mul_eq_one_comm.mp hvu
  have hv : ArtinGalois.KA.IsUpperUnitriangular₆ v := unitri_inv hu hvu
  have hm : v * representativeRationalMatrix g s * u.map σ = z • representativeRationalMatrix g s' := by rw [← hcb]; exact h
  have hrev : u * representativeRationalMatrix g s' * v.map σ = z⁻¹ • representativeRationalMatrix g s := by
    rw [back hvu hm, smul_smul, inv_mul_cancel₀ hz0, one_smul]
  have hzi : z⁻¹ * σ z⁻¹ = 1 := by
    rw [map_inv₀, hσ, ← mul_inv, hz, inv_one]
  have hzσ : z * σ z = 1 := by rw [hσ]; exact hz
  refine ⟨fun h1 => hs.1 ?_, fun r hr h2 => hs.2 r hr ?_⟩
  · obtain ⟨u₁, v₁, z₁, hu₁, hvu₁, hz₁, he₁⟩ := h1
    rw [hcb] at he₁
    obtain ⟨a1, a2, a3, a4⟩ := one_move (σ := σ) hv huv hzi hrev hu₁ hvu₁ (by rw [hσ]; exact hz₁) he₁
    exact ⟨_, _, _, a1, a2, by rw [← hσ]; exact a3, by rw [hcb]; exact a4⟩
  · obtain ⟨hN, hr1, hne, hzero⟩ := h2
    refine ⟨hN, hr1, ?_, ?_⟩
    · rw [← lowMinor_move hu hvu hm]
      exact mul_ne_zero (pow_ne_zero _ hz0) hne
    · intro r' hr' h'
      rw [← lowMinor_move hu hvu hm, hzero r' hr' h', mul_zero]
end ArtinGaloisProofs.NoncontributingOrbits
