import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.Steps
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.Main
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AlgebraGroups

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology Polynomial

namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open SteinbergRankThree.Statement (Adeles)

def St_primes (k : Type) [Field k] [NumberField k] : Prop := Biquadratic k → IsAbelianGalois ℚ k ∧
  ∀ n ≥ 1, {ℓ : ℕ | ℓ.Prime ∧ Nonempty (SteinbergForms.Hasse.InertField k ℓ n)}.Infinite

open SteinbergForms (Base Cyclic F M n ℓ)
def Cyc (P : ∀ [Base] [AdeleTopologyProperties F] (B : Type) [DivisionRing B] [Algebra F B] [Cyclic B], Finset (Pl F) → Prop) : Prop :=
  ∀ [Base] [AdeleTopologyProperties F] (B : Type) [DivisionRing B] [Algebra F B] [Cyclic B] (S : Finset (Pl F)), IwahoriNormaliserMapRules n S → (∀ v, IwahoriCosetRules (k := F) v n) → (∀ v, v ∈ S ↔ (ℓ : 𝓞 F) ∈ v.asIdeal) →
    (∀ v ∉ S, SteinbergForms.Hasse.IsNormAt M v (Cyclic.param B)) → (∀ v ∈ S, SteinbergForms.Hasse.ord v (Cyclic.param B) = -1 ∨ SteinbergForms.Hasse.ord v (Cyclic.param B) = 1) → P B S
def IsReducedNormOrderMap [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Pl F)} (A : Away n S B) (r : (Adeles F B)ˣ →* AwayPartTimesOrders n S) : Prop :=
  ∀ x, (r x).1.1.val = 1 + A.θ (x.val - 1) ∧ (r x).2 = ordersOn₂ S (SteinbergForms.unitReducedNorm (B := B) (R := Ad F) x)
def St_away : Prop := Cyc fun B _ _ _ S => ∃ (A : Away n S B) (r : (Adeles F B)ˣ →* AwayPartTimesOrders n S), IsReducedNormOrderMap A r ∧ Continuous r ∧
  (∀ x, cut S 1 • (x.val - 1) = x.val - 1 → (r x).2 = 1) ∧ (∀ z, r (Units.map (algebraMap (Ad F) _).toMonoidHom z) = nu n S (blockScalarDiagonal n z)) ∧
  ∀ δ, ∃ γ : GL (Fin n) F, (r (ofD F B δ)).1.1.val.det = (off S (rat γ)).val.det ∧ (r (ofD F B δ)).2 = (nu n S (rat γ)).2
def St_top : Prop := Cyc fun B _ _ _ S => ∀ (A : Away n S B) r, IsReducedNormOrderMap A r → Continuous r → (∀ z, r (Units.map (algebraMap (Ad F) _).toMonoidHom z) = nu n S (blockScalarDiagonal n z)) →
  Function.Surjective r ∧ Disc (r.comp (ofD F B)) ∧ ∃ K, IsCompact K ∧ ∀ x, ∃ δ t, r (ofD F B δ) * nu n S (realScalarOfLogDet F n t) * x ∈ K
def EisensteinConjugacyClasses : Prop := Cyc fun B _ _ _ S => ∀ (A : Away n S B) r, IsReducedNormOrderMap A r →
  (∀ γ, IsEisensteinOnPlaces n S γ → ∃ δ, IsConj (nu n S (rat γ)) (r (ofD F B δ))) ∧ ∀ δ, r (ofD F B δ) ∈ U1 n S → (∃ γ, IsEisensteinOnPlaces n S γ ∧ IsConj (nu n S (rat γ)) (r (ofD F B δ))) ∧
    (∀ δ₁, IsConj (r (ofD F B δ)) (r (ofD F B δ₁)) → IsConj δ δ₁) ∧ ∀ d, Commute d δ → ∃ p : F[X], d.val = aeval δ.val p

end GeneralLinearForms.JacquetLanglandsSteinberg
