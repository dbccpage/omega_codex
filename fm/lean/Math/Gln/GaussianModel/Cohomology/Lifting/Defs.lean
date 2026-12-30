import Gln.GaussianModel.Cohomology.Lifting.Presentation
import Gln.GaussianModel.Cohomology.Classes.Product.Main

noncomputable section
open TensorProduct

namespace RamanujanBound.Variety.System
variable {k : Type} [Field k] {X : Variety k} (S : X.System (Fin 2)) {Λ : Type} [Ring Λ] [Algebra k Λ]

instance instHomogSpanASingletonSetValFinOfNatNat : X.Homog (.span {S.val 1}) := inferInstanceAs (X.Homog (.span {(S.form 1).val}))

abbrev special : Variety k := X.cut (.span {S.val 1})

abbrev fromSpecial : Map S.special X := X.cutMap _

def eqn (t : Λ) : X.A ⊗[k] Λ := S.val 1 ⊗ₜ 1 - S.val 0 ⊗ₜ t

def Flat (M : Type) [AddCommGroup M] [Module X.A M] : Prop := X.InjOn .univ (LinearMap.lsmul X.A M (S.val 1))

end RamanujanBound.Variety.System

namespace GaussianCohomology.Lift
open RamanujanBound Variety ClassSpace GaussianFoundations.Laurent
variable {k : Type} [Field k] {X P V : Variety k} (S : X.System (Fin 2)) (Λ : Type) [Ring Λ] [Algebra k Λ] (n : ℕ → ℕ) (g : ℕ → X.G)

variable (k) in
def residue : PowerSeries Λ →ₐ[k] Λ := ⟨PowerSeries.constantCoeff, fun _ => rfl⟩

theorem special_eqn : (Arrow.of S.fromSpecial (residue k Λ)).ring (S.eqn .X) = 0 := by
  rw [System.eqn, map_sub, Arrow.ring_tmul, Arrow.ring_tmul, Arrow.of_f, show S.fromSpecial.ring _ = 0 from Ideal.Quotient.mk_singleton_self _]
  simp [show residue k Λ .X = 0 from PowerSeries.constantCoeff_X]

structure Formal where
  d (j : ℕ) : Matrix (Fin (n (j + 1))) (Fin (n j)) (X.A ⊗[k] PowerSeries Λ)
  mem (j i i') : d j i i' ∈ X.O.timesDeg (PowerSeries Λ) (g j - g (j + 1))
  dvd (j i i') : S.eqn PowerSeries.X ∣ (d (j + 1) * d j) i i'

variable {S Λ n g}

@[simps] def Formal.pres (M : Formal S Λ n g) (j : ℕ) : Pres X (PowerSeries Λ) (Fin (n j)) :=
  ⟨g j, .range (M.d j), Set.forall_mem_range.2 fun i => ⟨_, M.mem j i⟩⟩

abbrev Formal.special (M : Formal S Λ n g) (j : ℕ) : Pres S.special Λ (Fin (n j)) := (M.pres j).map (.of S.fromSpecial (residue k Λ))

variable {R R' : Type} [OpField R] [Algebra k R] [OpField R'] [Algebra k R'] (φ : R →ₒ[k] R') (M : P.Rep R')

abbrev times (f : Map V P) [f.Linear] (E : V.Rep R) : V.Rep R' := ((Pairing.sites k R').comap (.id k R') φ.alg).product (M.pull f) E

variable [P.Projective] (ν : ClassSpace P R →L[ℝ] ℝ)

structure Represents : Prop where
  self : M.IsSheaf
  chi_self (a) : M.chi a = ν (twist a 1)
  isSheaf {V : Variety k} [V.Projective] (f : Map V P) [f.Linear] {E : V.Rep R} : E.IsSheaf → (times φ M f E).IsSheaf
  bounded {V : Variety k} [V.Projective] (f : Map V P) [f.Linear] : ∃ T : ClassSpace V R →L[ℝ] ClassSpace V R',
    (∀ E : V.Rep R, E.IsSheaf → T E.cl = (times φ M f E).cl) ∧ ∀ a x, chi (twist a (T x)) = ν (push f (twist a x))

def IsTest (C : ℝ) : Prop := ∀ (Λ : Wild k R) (j : R →ₐ[k] Λ) (σ : R →ₐ[k] Λ.Joint), Λ.pair.comap (.id k R) j = (Pairing.sites k R).map σ →
  ∀ x, |ν x| ≤ C * ‖ClassSpace.map j x‖

end GaussianCohomology.Lift
