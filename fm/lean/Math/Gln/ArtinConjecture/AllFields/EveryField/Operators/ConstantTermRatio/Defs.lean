import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalDefs
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ConstantTermRatio
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

def parabolicConstantTerm {B : Type} [AddCommGroup B] (f : GL (Fin (a + b)) K → B) (l : GL (Fin a) K × GL (Fin b) K) : B := cosetSum (radInt K a b) fun m => f (rad m * levi l)

structure IsEmb (ι : Λ →+* ℂ_[p]) : Prop where
  pt : IsPoint ι
  inj : Injective ι
  z2 : ∀ z : Z2 p, ι (algebraMap _ Λ z) = inc z

structure HasNebentypus₃ (ϰ : (Z2 p)ˣ →* Λˣ) (f : GL (Fin N) K → Λ) : Prop where
  cc : IsCc f
  eq : ∀ z g, ϰ z * f (cen N F z * g) = f g

def mv (j : ℕ) (f : GL (Fin N) K → Λ) : Pole p (F.Idx N) → E.𝔸 Λ := mu F s S Λ fun g => algebraMap Λ _ (toUnramifiedQuadraticIntegers (cyc g.val.det ^ j) • f g)

variable (a b) in
def IsRatio [Algebra (Witt p) Λ] (ϰ ϰ' : (Z2 p)ˣ →* Λˣ) (c : E.𝔸 Λ) : Prop := ∀ (β : Pole p (F.Idx a) × Pole p (F.Idx b)) D, IsRow F s β D →
  ∀ (f : GL (Fin (a + b)) K → Λ) (I : Type) [Fintype I] (f₁ : I → GL (Fin a) K → Λ) (f₂ : I → GL (Fin b) K → Λ),
  HasNebentypus₃ F (ϰ * ϰ') f → RadInv f → (∀ i, HasNebentypus₃ F ϰ (f₁ i)) → (∀ i, HasNebentypus₃ F ϰ' (f₂ i)) → (∀ l, parabolicConstantTerm f l = ∑ i, f₁ i l.1 * f₂ i l.2) →
  HasAdicSumModPowers (fun α => algebraMap (Witt p) Λ (D α) • mv F s S 0 f α) (c * ∑ i, mv F s S 0 (f₁ i) β.1 * mv F s S a (f₂ i) β.2)

end ArtinAllFields.EF.Op.ConstantTermRatio
