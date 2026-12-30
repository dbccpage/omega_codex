import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain

def fr_Alg (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] :
    Prop :=
  ∃ (S0 : Set ℕ) (E : ℕ → Type) (_ : ∀ d, Field (E d)) (_ : ∀ d, NumberField (E d))
    (_ : ∀ d, Algebra L (E d)) (f : HeightOneSpectrum (𝓞 L) → ℕ), S0.Finite ∧
    (∀ d, d ∣ Module.finrank L L' → ∀ w ∈ D1 (E d), ∃ q ∈ D1 L,
      w.asIdeal.under (𝓞 L) = q.asIdeal ∧ Ideal.absNorm q.asIdeal = Ideal.absNorm w.asIdeal) ∧
    ∀ q ∈ D1 L, Ideal.absNorm q.asIdeal ∉ S0 →
      (∀ d, d ∣ Module.finrank L L' →
        {w : HeightOneSpectrum (𝓞 (E d)) | w.asIdeal.under (𝓞 L) = q.asIdeal ∧
          Ideal.absNorm w.asIdeal = Ideal.absNorm q.asIdeal}.ncard =
          if f q ∣ Module.finrank L L' / d then d else 0) ∧
      (f q = Module.finrank L L' → ∃ Q : Ideal (𝓞 L'), Q.IsPrime ∧ Q.under (𝓞 L) = q.asIdeal ∧
        Ideal.absNorm Q = Ideal.absNorm q.asIdeal ^ Module.finrank L L')

def FrobeniusDensityAnalytic : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'], fr_Alg L L' → ∀ S : Set ℕ, Thin S →
  ∃ (r : ℕ) (Q : Ideal (𝓞 L')), r.Prime ∧ r ∉ S ∧ Q.IsPrime ∧ Ideal.absNorm (Q.under (𝓞 L)) = r ∧
    Ideal.absNorm Q = r ^ Module.finrank L L'

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
