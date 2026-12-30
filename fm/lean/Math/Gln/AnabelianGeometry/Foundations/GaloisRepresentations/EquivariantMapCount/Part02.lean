import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.MatrixRingMap
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.ArtinSchreierPicard
theorem thetaPart_eq_range_holds : EquivariantMapRangeStatement := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR
  obtain ⟨hLo, -, -, -, -, -, m, q, hz', hzl, hφ, hp⟩ := hS
  obtain ⟨Q, -, hQ, -⟩ := hLo.ir
  obtain ⟨hdiv, hcop⟩ := hp Q hQ
  have hmφ : mq T φ = aeval (mq T (Pic.push ζ)) q := PadicSections.G.EquivariantMatrixRingMap.aeval_q T q _ φ hφ
  have hA' : mq T (Pic.push ζ') = mq T (Pic.push ζ) ^ l ^ m := PadicSections.G.EquivariantMatrixRingMap.push_pow T ζ ζ' _ hz'
  have hone : mq T (Pic.push ζ) ^ l ^ (m + 1) = 1 := by
    rw [← PadicSections.G.EquivariantMatrixRingMap.push_pow T ζ PadicSections.G.EquivariantMatrixRingMap.identityAut _ (by rw [pow_succ, pow_mul, ← hz', hzl]; rfl),
      pic_push_of_eq_one _ rfl, PadicSections.G.EquivariantMatrixRingMap.one]
  have key := PadicSections.G.EquivariantMatrixRingMap.ker_eq_range (mq T (Pic.push ζ)) (l ^ m) ((Q.comp q).map (algebraMap ℤ ℚ_[l]))
    (cyclotomic (l ^ (m + 1)) ℚ_[l]) (by rw [cyclotomic_prime_pow_mul_X_pow_sub_one]; simp [hone])
    (by rw [← map_cyclotomic (l ^ (m + 1)) (algebraMap ℤ ℚ_[l])]; exact Polynomial.map_dvd _ hdiv)
    (by
      have h := hcop.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[l]))
      rw [Polynomial.coe_mapRingHom, Polynomial.map_map,
        show (algebraMap ℚ ℚ_[l]).comp (Int.castRingHom ℚ) = algebraMap ℤ ℚ_[l] from RingHom.ext_int _ _] at h
      simpa using h)
  rw [Polynomial.aeval_map_algebraMap] at key
  rw [Vp, ← hQ, hmφ, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_comp, hA']
  exact key
end PadicSections.G.LocalCurveModels
