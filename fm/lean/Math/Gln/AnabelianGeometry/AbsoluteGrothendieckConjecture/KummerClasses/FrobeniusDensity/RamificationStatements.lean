import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain

def UnramifiedOffFiniteNorms : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'], ∃ S0 : Set ℕ, S0.Finite ∧ ∀ (q : HeightOneSpectrum (𝓞 L)) (Q : Ideal (𝓞 L')),
    Q.IsPrime → Q.LiesOver q.asIdeal → Ideal.absNorm q.asIdeal ∉ S0 → Q.ramificationIdx (𝓞 L) = 1

def NormOfPrimeOver : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] (q : HeightOneSpectrum (𝓞 k)) (w : Ideal (𝓞 K)), w.IsPrime → w.LiesOver q.asIdeal →
  Ideal.absNorm w = Ideal.absNorm q.asIdeal ^ w.inertiaDeg (𝓞 k)

def DegreeOnePrimeBelow : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] (w : HeightOneSpectrum (𝓞 K)), w ∈ D1 K →
  ∃ q ∈ D1 k, w.asIdeal.under (𝓞 k) = q.asIdeal ∧ Ideal.absNorm q.asIdeal = Ideal.absNorm w.asIdeal

def SplitPrimeCount : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] (q : HeightOneSpectrum (𝓞 k)),
  (∀ w : Ideal (𝓞 K), w.IsPrime → w.LiesOver q.asIdeal →
    w.ramificationIdx (𝓞 k) = 1 ∧ w.inertiaDeg (𝓞 k) = 1) →
  {w : HeightOneSpectrum (𝓞 K) | w.asIdeal.under (𝓞 k) = q.asIdeal}.ncard = Module.finrank k K

def CyclicSubgroupOfIndex : Prop := ∀ (G : Type) [Group G] [Finite G], IsCyclic G → ∀ d, d ∣ Nat.card G →
  ∃ H : Subgroup G, Nat.card H = Nat.card G / d ∧
    ∀ D : Subgroup G, D ≤ H ↔ Nat.card D ∣ Nat.card G / d

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
