import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.LeafAutomorphism.TwistedRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.LeafAutomorphism.RowMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPowerSeries AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]

def leafRestrictionHomCopy {CC : Type} [NontriviallyNormedField CC] {m h : ℕ} (io : ℂ_[p] →+* CC)
    (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) : padicComplexPowerSeries p h →+* PS m CC :=
  (leafRestrictionRingHom io β).copy (onL io β) (funext fun f => (leafRestrictionRingHom_apply io β f).symm)

theorem linear_series_eq_neg_leafRestriction_log (M : Dat p) {g m : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p])
    (w : Fin m → ℤ) (α : Fin g → ℂ_[p]) (α' : Fin m → ℂ_[p]) (a : Fin M.h → ℂ_[p])
    (h0 : ∀ k, ∑ j, a j * c k j = α k) (h1 : ∀ i, ∑ j, a j * b i j = (w i : ℂ_[p]) * α' i) :
    (∑ i, C ((Fin.cons (-∑ k, G.θ k * G.io (α k)) fun i => -((w i : G.CC) * G.io (α' i)) :
      Fin (m + 1) → G.CC) i) * X i : PS m G.CC) = -onL G.io (M.bt G c b) (lg p a) := by
  rw [lg, leafRestriction_sum_log, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← add_mul, ← map_add]
  refine mul_eq_zero_of_left ((congrArg C ?_).trans (map_zero C)) _
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.cons_zero, neg_add_eq_zero]
    simp only [pointForm_zero_single, ← h0, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  · rw [Fin.cons_succ, neg_add_eq_zero]
    simp only [pointForm_succ_single, ← map_mul, ← map_sum, h1]
    rw [map_mul, map_intCast]

theorem twistedConj_acts_on_leaves_of_restriction_mem (hH : ∀ (g m h : ℕ) (G : GaussField₂ p g) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → G.CC),
    (∀ i a, β i a = ∑ l, G.io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) → ∀ r : Fin (m + 1) → ℝ, (∀ i, 0 < r i) →
    ∀ f : padicIntMvPowerSeries p h, onL G.io β (zA p f) ∈ HolomorphicFunctions β r) : TwistedConjugationOfCommutation p := by
  intro hA X M g m G c b w hP v σ γ α α' H hv1 hv2 hγ hio hβ hHo hτ
  obtain ⟨π, J, J', y, a, θ, hθ, hab, hbij, hJ, hy, hPr, hd, hρ, hT⟩ := hA X M v σ hv1 hv2
  have hTan := pt_tan (G := G) M.toDat hP
  have hlin := fun i => (hTan.2.2 i).2.1
  obtain ⟨u, hu⟩ : ∃ u : Fin (m + 1) → G.CC, ∀ i,
      u i = G.io (chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ (Fin.cons 1 w : Fin (m + 1) → ℤ) i := ⟨_, fun _ => rfl⟩
  have hun : ∀ i, ‖u i‖ = 1 := fun i => by rw [hu, norm_zpow, G.io_norm, W71.Ch.norm_chi_eq_one, one_zpow]
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by simpa [h0] using hun i
  have hq : ∀ i z, M.bt G c b i (∑ j, z j • π j) = u i * γ (M.bt G c b i z) := fun i z => by
    obtain ⟨x, hx, rfl⟩ := M.pair.2.2.2.1 z
    rw [← hab x hx, hu]
    exact hβ i x hx
  have hπ : ∀ i l, M.bt G c b i (π l) = u i * γ (M.bt G c b i (Pi.single l 1)) := fun i l => by
    rw [← hq i (Pi.single l 1)]
    simp [Pi.single_apply]
  let φ : padicComplexPowerSeries p M.h →+* LeafSeriesFractionField m G.CC := ik.comp (leafRestrictionHomCopy G.io (M.bt G c b))
  have hφ : ∀ x, φ x = ik (onL G.io (M.bt G c b) x) := fun _ => rfl
  have hθ' : ∀ x, φ (θ x) = (fractionTwistEquiv γ u hu0 : LeafSeriesFractionField m G.CC →+* LeafSeriesFractionField m G.CC) (φ x) := fun x => by
    rw [hφ, hφ, hθ, leafRestriction_pushforward_eq_seriesTwist G.io _ (γ : G.CC →+* G.CC) u _ π hlin hio hπ]
    exact (fractionTwistEquiv_algebraMap γ u hu0 _).symm
  have hJA : J.map (zA p) * J'.map (zA p) = 1 := by
    rw [← Matrix.map_mul, hJ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hO : IsOpen ((H ⊓ X.H0 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hHo.inter X.hyp.2.1
  have hl := linear_series_eq_neg_leafRestriction_log M.toDat G c b w α α' a
    (fun k => by
      have := hPr 1 (c k) (α k) _ one_ne_zero (hP.2.1 k) hO fun τ h => by
        rw [zpow_one, hy ⟨τ, h.2⟩]
        exact (hτ ⟨τ, h.2⟩ h.1).2.1 k
      rwa [Int.cast_one, one_mul] at this)
    (fun i => hPr (w i) (b i) (α' i) _ (hP.2.2.1 i).1 (hP.2.2.1 i).2 hO fun τ h => by
      rw [hy ⟨τ, h.2⟩]
      exact (hτ ⟨τ, h.2⟩ h.1).2.2 i)
  refine ⟨{ γ := γ, γ_norm := hγ, u := u, u_norm := hun, q := Equiv.ofBijective _ hbij, hq := hq
            γK := fractionTwistEquiv γ u hu0, γK_eq := fractionTwistEquiv_algebraMap γ u hu0
            J := J.map ((leafRestrictionHomCopy G.io (M.bt G c b)).comp (zA p))
            J' := J'.map ((leafRestrictionHomCopy G.io (M.bt G c b)).comp (zA p))
            inv := by rw [← Matrix.map_mul, hJ, Matrix.map_one _ (map_zero _) (map_one _)]
            hol := fun r hr i j => ⟨hH g m M.h G _ hlin r hr _, hH g m M.h G _ hlin r hr _⟩
            a := Fin.cons (-∑ k, G.θ k * G.io (α k)) fun i => -((w i : G.CC) * G.io (α' i))
            map_d := rowMap_differential φ θ _ hθ' _ _ hJA (fun r => zA p (th p (M.δ r) - 1)) hd
            map_W1 := fun ψ => ?_, map_Th := fun ψ _ => ?_ }, rfl, hu, rfl⟩
  · rw [mem_W1, mem_W1]
    exact rowMap_annihilates_relations_iff φ θ _ hθ' _ _ hJA (fun k r => zA p (M.ρ k r)) hρ ψ
  · rw [mem_leafCoboundaries_iff, hl, map_neg]
    exact rowMap_connection_defect φ θ _ hθ' _ _ hJA (fun r => zA p (th p (M.δ r) - 1)) hd (dK_ne_zero (leafCompatibility_at_point (G := G) M.toDat hP))
      (LogarithmicVectorField p M.N) (EulerDerivationFractionField (Fin.cons 1 w)) (fun x => by rw [hφ, hφ, leafRestriction_discEuler_of_tangent M.toDat hTan, fractionEuler_toFraction])
      (fractionEuler_sum _ _) (fractionEuler_zero _) (fractionEuler_one _) (fractionEuler_mul _) (eulerOperator_fractionTwistEquiv_comm γ u hu0 _) M.T (lg p a) hT ψ

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
