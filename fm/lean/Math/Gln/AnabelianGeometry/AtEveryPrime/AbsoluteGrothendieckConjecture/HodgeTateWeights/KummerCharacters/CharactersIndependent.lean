import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.CharactersIndependent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.LogarithmicFormsIndependent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity LogFormPullbackAt)
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem kummer_characters_independent_atEveryPrime {X : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime X} (C : CvAtEveryPrime A) (κ : X.F → Fin (C.d + 1) → ℤ_[p]) (hK : C.IsLogFormKummerFamily κ)
    (m : Fin (C.d + 1) → ℤ_[p]) (hm : ∀ v ∈ C.V, ∑ j, m j * κ v j = 0) : m = 0 := by
  have hH := W71.etaExistsUnique_holds₂ p
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, hEv⟩ := (R.r_Pnt_atEveryPrime p X A C.T.toPre0AtEveryPrime).1 C.V C.V_open
  have hP2 := (R.r_Pnt_atEveryPrime p X A C.T.toPre0AtEveryPrime).2 n G io hs hx
  obtain ⟨k0, hk0⟩ := (hP2.2 L x0 F hL D hxL hD).1
  have hDe := fun j => hK.2.2 j n G io q L x0 F hL D hs hx hxL hD hEv
  let Pj : Fin (C.d + 1) → G.De → Fin 1 → ℤ_[p] := fun j σ => ![κ (q σ) j]
  let πj : Fin (C.d + 1) → (Fin 1 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 1 → ℤ_[p]) := fun j => m j • LinearMap.id
  have hQ := fun j => ((hH n 1 G).2.1 (Pj j) (hDe j).1).2.2.2.1 1 (πj j)
  obtain ⟨hS, hS2⟩ := AbsoluteGrothendieck.PointsSpecialisationsForms.Dx.gHom_sum_and_hy_sum hH G Finset.univ (fun j σ => πj j (Pj j σ)) fun j _ => (hQ j).1
  have hEv0 : G.HoldsOnOpenGaussSubgroup fun σ => (0 : G.De → Fin 1 → ℤ_[p]) σ = (∑ j, fun σ => πj j (Pj j σ)) σ := by
    obtain ⟨T0, hT0, hq⟩ := hEv
    refine ⟨T0, hT0, fun σ hσ => ?_⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [Finset.sum_apply, Pi.zero_apply, πj, Pj, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul]
    exact (hm _ (hq σ hσ).1.2).symm
  have h0 := (((hH n 1 G).2.1 _ hS).2.1 0 hEv0).2
  have hz : G.hy (0 : G.De → Fin 1 → ℤ_[p]) = 0 := by
    have := (AbsoluteGrothendieck.PointsSpecialisationsForms.Dx.gHom_sum_and_hy_sum hH G (∅ : Finset (Fin 1)) (fun _ => (0 : G.De → Fin 1 → ℤ_[p])) (by simp)).2
    simpa using this
  rw [hz, hS2] at h0
  have h1 : ∑ j, G.zp (m j) * (G.hy (Pj j) 0 k0 * G.θ k0) = 0 := by
    have := congrFun (congrFun h0.symm 0) k0
    simp only [Finset.sum_apply, Pi.zero_apply] at this
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← zero_mul (G.θ k0)]
    congr 1
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hQ j).2 0 k0]
    simp [πj]
  have h2 : ∀ j, G.hy (Pj j) 0 k0 * G.θ k0 =
      io ((C.T.x - algebraMap (Qb p) C.T.KK (C.a j))⁻¹) * D k0 (io C.T.x) := fun j => by
    have := (hDe j).2 k0
    simpa [GaussField₂.frm] using this
  simp only [h2, ← mul_assoc, ← Finset.sum_mul] at h1
  have h3 := (mul_eq_zero.1 h1).resolve_right hk0
  have h4 := hP2.1 (C.d + 1) (fun j => GaussFieldAbelConverse.zc p (m j)) _ (linearIndependent_inv_x_sub_algebraMap_atEveryPrime C.T.toPre0AtEveryPrime C.a C.inj) (by
    simpa [GaussField₂.zp] using h3)
  funext j
  exact AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas.zc_injective_genusZero (by simpa using congrFun h4 j)

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
