import Gln.GaussianModel.FiniteCovers.AmbientClosure
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Transfer
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory NumberField
open GaussianFoundations.Motives (Qbar)
open Maass.Legs (primesAbove)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z Z' : Flow}

def Join.recast (N : Cover Θ Z') (e : Z ≃ₜ* Z') (pos : ∀ z, Z'.pos (e z) = Z.pos z) : Cover Θ Z where
  field := N.field
  le := N.le
  act := ⟨fun u => N.act (e u), N.act.constants_le, fun _ => N.act.mem _, fun m => by rw [map_one, N.act.one_apply m],
    fun _ _ _ m => by rw [map_mul, N.act.mul_apply _ _ m], fun m => (N.act.continuous m).comp e.continuous, fun _ => N.act.const _⟩
  act_theta u t := by rw [← pos]; exact N.act_theta ..
  faithful g p h := e.injective ((N.faithful _ ((pos g).trans p) h).trans (map_one e).symm)
  fixed m h := N.fixed m (e.surjective.forall.2 fun g p => h g ((pos g).symm.trans p))

theorem Join.isMorphism_recast [Integers.Large L] (N : Cover Θ Z') (e : Z ≃ₜ* Z') (pos) : IsMorphism (recast N e pos) N e :=
  .of_restricts ⟨le_rfl, e.surjective, pos, fun _ _ _ => rfl⟩

namespace Stage
variable [Sheaves L] [Places L] (S : Stage L Z)

theorem eventually_inClass : ∀ᶠ p in cofinite, ∃ z, S.T.InClass p z ∧ IsFrobenius S.E.toCover p z := by
  have := S.ground.large
  have typical : ∀ᶠ x in likely S.Θ.primes, S.T.θ x ∈ S.E.act.periods x.2 ∧ S.T.InClass x.1 (S.T.θ x) :=
    likely_of_ae (.of_forall fun p => (S.E.period p).and (SlidingFunctions.Packets.ae_inClass S.T p))
  filter_upwards [exists_of_likely (typical.and (likely_isFrobenius S.E.toCover))] with p ⟨v, ⟨per, cls⟩, _, frob⟩
  exact ⟨_, cls, frob _ per (S.T.pos_θ _)⟩

structure FrobeniusCompatibleLabels {F : Type} [Field F] [NumberField F] {k : IntermediateField ℚ Qbar} [NumberField k] (e : k ≃+* F) (Λ : Labels S.E.toCover F) : Prop where
  mem_iff (z) : z ∈ Λ.group ↔ S.T.galois z ∈ k.fixingSubgroup
  frob : ∀ᶠ p in cofinite, ∀ v ∈ primesAbove F p, ∃ (z : Z) (u : Λ.group) (𝔭 : Ideles.Place k) (σ : k.fixingSubgroup), S.T.InClass p z ∧
    u = z ^ primeDegree v ∧ Λ.IsFrob v u ∧ 𝔭.asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingHom e.toRingHom) ∧ SlidingFunctions.IsFrobAt 𝔭 σ ∧
      σ.1⁻¹ * S.T.galois u ∈ Motives.inertia p

def StageCoverCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : IntermediateField ℚ Qbar) [NumberField k] (e : k ≃+* F), ∃ Λ, S.FrobeniusCompatibleLabels e Λ

end Stage
end FiniteCoverTheory
