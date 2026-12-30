import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.VanishingOrder.OrderPreservation

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}
  {b : Fin R → V} {D : F → Fin R → padicIntMvPowerSeries p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
  {ζ : Fin h → ℂ_[p]}
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf

structure CrossedHomWithCharacter (V : Type) [Group V] (A : Type) [CommRing A] {R : ℕ} (b : Fin R → V) (d : Fin R → A) where
  ψ : V →* A
  j : V → Fin R → A
  mul : ∀ v w, j (v * w) = j v + ψ v • j w
  bas : ∀ r, j (b r) = Pi.single r 1
  val : ∀ r, d r = ψ (b r) - 1

def foxCrossedHomAtTorsionPoint (hP : Pair p ρ V act ab) (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U)
    (hζ : ∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) :
    CrossedHomWithCharacter V (padicComplexPowerSeries p h) b fun r => shift p ζ (TransportRankOne.iA p (th p (ab (b r)))) - 1 where
  ψ := (iwasawaShiftRingHom hζ).toMonoidHom.comp ((Units.coeHom _).comp (groupLikeCharacter hP))
  j v := vectorAtPoint p ζ (D v)
  mul v w := funext fun r => by
    have e : D ((v : F) * w) = D v + th p (ab v) • D w := hD.1 v v.2 w w.2
    show shift p ζ (TransportRankOne.iA p (D ((v : F) * w) r)) =
      shift p ζ (TransportRankOne.iA p (D v r)) + iwasawaShiftRingHom hζ (th p (ab v)) * shift p ζ (TransportRankOne.iA p (D w r))
    rw [e, iA_eq_zA, iA_eq_zA, iA_eq_zA, ← shZ_apply hζ, ← shZ_apply hζ, ← shZ_apply hζ, ← map_mul, ← map_add]
    rfl
  bas r := funext fun l => by
    have e : D (b r) = Pi.single r 1 := hD.2.1 r
    show shift p ζ (TransportRankOne.iA p (D (b r) l)) = _
    rw [e, iA_eq_zA, ← shZ_apply hζ, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  val r := by rw [iA_eq_zA, ← shZ_apply hζ]; rfl

section
variable {G A Q : Type} [Group G] [CommRing A] {c : Fin R → G} {d : Fin R → A} (X : CrossedHomWithCharacter G A c d)

theorem crossedHom_pow (v : G) (n : ℕ) : X.j (v ^ n) = (∑ i ∈ Finset.range n, X.ψ v ^ i) • X.j v := by
  induction n with
  | zero =>
    have := X.mul 1 1
    rw [mul_one, map_one, one_smul, left_eq_add] at this
    simpa using this
  | succ n ih => rw [pow_succ, X.mul, ih, map_pow, Finset.sum_range_succ, add_smul]

theorem foxDerivative_commutator (r s : Fin R) : X.ψ (c r * c s * (c s * c r)⁻¹) = 1 ∧
    X.j (c r * c s * (c s * c r)⁻¹) = d r • Pi.single s 1 - d s • Pi.single r 1 := by
  have h1 : X.ψ (c r * c s * (c s * c r)⁻¹) = 1 := by
    rw [map_mul, map_mul, mul_comm (X.ψ (c r)), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  refine ⟨h1, ?_⟩
  have h2 := X.mul (c r * c s * (c s * c r)⁻¹) (c s * c r)
  rw [inv_mul_cancel_right, h1, one_smul, X.mul (c r), X.mul (c s), X.bas, X.bas] at h2
  rw [eq_sub_of_add_eq h2.symm, X.val, X.val, sub_smul, sub_smul, one_smul, one_smul]
  abel
end

theorem crossedHom_mem_of_constantCoeff_eq_one {G : Type} [Group G] {c : Fin R → G} {d : Fin R → padicComplexPowerSeries p h} (X : CrossedHomWithCharacter G (padicComplexPowerSeries p h) c d)
    (Y : Submodule (padicComplexPowerSeries p h) (Fin R → padicComplexPowerSeries p h)) {n : ℕ} (hn : n ≠ 0) (hY : ∀ v, X.j (v ^ n) ∈ Y) (v : G)
    (hv : MvPowerSeries.constantCoeff (X.ψ v) = 1) : X.j v ∈ Y := by
  have h1 : IsUnit (∑ i ∈ Finset.range n, X.ψ v ^ i) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sum]
    simpa [hv] using hn
  have h2 := hY v
  rw [crossedHom_pow] at h2
  obtain ⟨u, hu⟩ := h1
  rw [← hu] at h2
  have h3 := Y.smul_mem (↑u⁻¹) h2
  rwa [smul_smul, Units.inv_mul, one_smul] at h3

end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
