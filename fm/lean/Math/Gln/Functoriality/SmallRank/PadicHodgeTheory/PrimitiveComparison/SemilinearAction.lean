import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.GaloisAction

open CategoryTheory Function PadicHodge AlgebraicGeometry
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def untwist₂ (B : Pf p) (g : Γ p) (n : ℕ) (y : (B.tw g).AmaxModPow n) : B.AmaxModPow n := y
theorem unTw_smul_eq_sigmaM_smul (B : Pf p) (g : Γ p) (n : ℕ) (a : AmaxRing p) (y : (B.tw g).AmaxModPow n) :
    untwist₂ B g n (a • y) = σM g a • untwist₂ B g n y := smul_tw' B g n a y
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
theorem amaxModPowCohomology_e_app (g : Fix ι) (n : ℕ) (c : TestObjectOverScheme ι f) (y : (c.1.toPf.tw g.1).AmaxModPow n) :
    (AmaxModPowCohomology.e ι f g n).app c (@ULift.up.{1} ((c.1.toPf.tw g.1).AmaxModPow n) y) =
      @ULift.up.{1} (c.1.toPf.AmaxModPow n) (untwist₂ c.1.toPf g.1 n y) := rfl
theorem amaxCohomology_act_smul (g : Fix ι) (i n : ℕ) (a : AmaxRing p) (x : AmaxModPowCohomology ι f i n) :
    AmaxModPowCohomology.act ι f g i n (a • x) = σM g.1 a • AmaxModPowCohomology.act ι f g i n x :=
  pull_smul (twE ι f g) (onE (pt ι f) (AmaxModPowFunctor p n)) (onE (pt ι f) (AmaxModPowFunctor p n)) (AmaxModPowCohomology.e ι f g n) a (σM g.1 a)
    (fun c => untwist₂ c.1.toPf g.1 n) (amaxModPowCohomology_e_app ι f g n) (fun c => unTw_smul_eq_sigmaM_smul c.1.toPf g.1 n a) i x
end
end PerfectRingCohomology.Q
