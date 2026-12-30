import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.DerivationOnKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.GeneratorAction

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {G : Type} [Group G] {h : ℕ}

def characterInducedModule (W : Subgroup G) (a : G → Fin h → ℤ_[p]) : Submodule (padicIntMvPowerSeries p h) (G → padicIntMvPowerSeries p h) where
  carrier := {n | ∀ v ∈ W, ∀ g, n (v * g) = th p (a v) * n g}
  add_mem' := fun {n n'} h1 h2 v hv g => by simp only [Pi.add_apply, h1 v hv g, h2 v hv g, mul_add]
  zero_mem' := fun v _ g => by simp
  smul_mem' := fun c n h1 v hv g => by simp only [Pi.smul_apply, smul_eq_mul, h1 v hv g, mul_left_comm]

def inducedRightTranslation (W : Subgroup G) (a : G → Fin h → ℤ_[p]) : G →* Module.End (padicIntMvPowerSeries p h) (characterInducedModule W a) where
  toFun y :=
    { toFun := fun n => ⟨fun g => n.1 (g * y), fun v hv g => by
        show n.1 (v * g * y) = th p (a v) * n.1 (g * y)
        rw [mul_assoc, n.2 v hv]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun n => Subtype.ext (funext fun g => congrArg n.1 (mul_one g))
  map_mul' y z := LinearMap.ext fun n => Subtype.ext (funext fun g => congrArg n.1 (mul_assoc g y z).symm)

theorem characterInducedModule_ext_of_coset_reps {W : Subgroup G} {a : G → Fin h → ℤ_[p]} {ι : Type} {q : ι → G}
    (hq : ∀ y, ∃ k, y * (q k)⁻¹ ∈ W) {n n' : characterInducedModule W a} (e : ∀ k, n.1 (q k) = n'.1 (q k)) : n = n' := by
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨k, hk⟩ := hq y
  rw [← inv_mul_cancel_right y (q k), n.2 _ hk, n'.2 _ hk, e]

open Classical in
def inducedCosetDelta (W : Subgroup G) (a : G → Fin h → ℤ_[p]) (ha : ∀ v ∈ W, ∀ w ∈ W, a (v * w) = a v + a w) (c : G) :
    characterInducedModule W a :=
  ⟨fun g => if g * c⁻¹ ∈ W then th p (a (g * c⁻¹)) else 0, fun v hv g => by
    show (if v * g * c⁻¹ ∈ W then th p (a (v * g * c⁻¹)) else 0) =
      th p (a v) * if g * c⁻¹ ∈ W then th p (a (g * c⁻¹)) else 0
    rw [mul_assoc]
    by_cases hg : g * c⁻¹ ∈ W
    · rw [if_pos hg, if_pos (mul_mem hv hg), ha v hv _ hg, OpenGroupFoxCalculus.binomialMonomial_add]
    · rw [if_neg hg, if_neg fun h' => hg ((W.mul_mem_cancel_left hv).mp h'), mul_zero]⟩

def inducedDifferenceFunction {W : Subgroup G} {a : G → Fin h → ℤ_[p]} {n : ℕ} {E : G → Fin n → padicIntMvPowerSeries p h}
    (hE : ∀ v ∈ W, ∀ y, E (v * y) = E v + th p (a v) • E y)
    (lam : (Fin n → padicIntMvPowerSeries p h) →ₗ[padicIntMvPowerSeries p h] padicIntMvPowerSeries p h) (z : G) : characterInducedModule W a :=
  ⟨fun g => lam (E (g * z) - E g), fun v hv g => by
    show lam (E (v * g * z) - E (v * g)) = th p (a v) * lam (E (g * z) - E g)
    rw [mul_assoc, hE v hv, hE v hv, add_sub_add_left_eq_sub, ← smul_sub, map_smul, smul_eq_mul]⟩

theorem isLocallyConstant_quotient_linearMap_comp {Y A : Type} [TopologicalSpace Y] [CommRing A] (I : Ideal A) {n : ℕ} {E : Y → Fin n → A}
    (hlc : ∀ i, IsLocallyConstant fun y => Ideal.Quotient.mk I (E y i)) (lam : (Fin n → A) →ₗ[A] A) :
    IsLocallyConstant fun y => Ideal.Quotient.mk I (lam (E y)) := by
  have h1 := (OpenGroupFoxCalculus.isLocallyConstant_pi_fin (f := fun y i => Ideal.Quotient.mk I (E y i)) hlc).comp
    fun t => ∑ i, t i * Ideal.Quotient.mk I (lam fun j => if i = j then 1 else 0)
  convert h1 using 1
  funext y
  rw [LinearMap.pi_apply_eq_sum_univ lam (E y)]
  simp only [map_sum, smul_eq_mul, map_mul, Function.comp_apply]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
