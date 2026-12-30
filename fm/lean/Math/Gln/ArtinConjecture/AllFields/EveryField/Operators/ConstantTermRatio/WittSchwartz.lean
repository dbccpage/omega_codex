import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.OneCharacter
import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalConstantTermIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.AllCharacters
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

variable (a b) {S} in
theorem exists_witt {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (hS : S.IsUniv) :
    ∃ κ : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E.𝔸 (Witt p), IsUnitDist κ ∧ ∀ (β : Pole p (F.Idx a) × Pole p (F.Idx b)) D, IsRow F s β D →
    ∀ (f : GL (Fin (a + b)) K → Witt p) (I : Type) [Fintype I] (f₁ : I → GL (Fin a) K → Witt p) (f₂ : I → GL (Fin b) K → Witt p),
    IsCc f → RadInv f → (∀ i, IsCc (f₁ i)) → (∀ i, IsCc (f₂ i)) → (∀ l, parabolicConstantTerm f l = ∑ i, f₁ i l.1 * f₂ i l.2) →
    HasAdicSumModPowers (fun α => D α • mv F s S 0 f α)
      (Cx.integ κ fun z => ∑ i, mv F s S 0 (fun g => f₁ i (cen a F z.1 * g)) β.1 * mv F s S a (fun g => f₂ i (cen b F z.2 * g)) β.2) :=
  (W.main F s S (fun _ _ _ _ _ _ _ _ _ e w _ _ => exists_ratio F s a b Q hS e w) fun β => (exists_gamma F s a b Q).elim fun _ h => ⟨_, h.1 β⟩).imp fun _ h =>
    ⟨h.1, fun β D r f I _ f₁ f₂ c v c₁ c₂ e => h.2 ⟨β, D, r, f, I, f₁, f₂, c, v, c₁, c₂, e⟩⟩

end ArtinAllFields.EF.Op.ConstantTermRatio
