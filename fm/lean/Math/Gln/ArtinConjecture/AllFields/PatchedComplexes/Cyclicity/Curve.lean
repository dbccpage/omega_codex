import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.HypothesisDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.IdealDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CommonCurve.Main
namespace ArtinAllFields.CyclicPatchedModules
open Ideal
variable {A : Type} [CommRing A] [IsNoetherianRing A] {s : A →+* A} {I 𝔞 𝔓 : Ideal A} [𝔓.IsPrime] {f : ℕ} {a : Fin (f + 1) → A} {c : A}
  {P : Cx A} {M : Finset (Fin (f + 1)) → Mat P ((twist s).obj P)} {k : ℤ}

namespace IsBruhat
variable (h : IsBruhat s I a c M) (ff : IsTermwiseFiniteFree P) (bd : ∀ i > k, Subsingleton (P.X i)) (line : IsLine P ⊥ k 𝔞) (cm : IsCM (A ⧸ 𝔞))
  (hc : c ∉ 𝔓) (ht : (𝔓.map (Ideal.Quotient.mk 𝔞)).height = f + 1)
include h ff bd line cm hc ht

theorem curve (min : 𝔓 ∈ (𝔞 ⊔ I).minimalPrimes) {Φ : P ⟶ P} {φ : A} (val : HasVal ⊥ k Φ φ)
    (eq : ∀ J, J.card = f → Inter ⊥ f (M J) Φ ((twist s).map Φ)) :
    ∃ 𝔠 < 𝔓, 𝔠.IsPrime ∧ 𝔞 ⊔ 𝔞.map s ≤ 𝔠 ∧ s φ - φ ∈ 𝔠 := by
  have e : 𝔞 ⊔ Ideal.span {0} = 𝔞 := by simp
  simpa only [e] using CommonCurve.main h ⟨ff, bd, line⟩ cm hc ht.ge (t := 0) (γ := 1) (by simp [Ann]) (fun z => by rw [e, one_mul])
    (by rw [e]; exact min.1.2) val eq

theorem reflected [IsCM A] (reg : f + 1 ≤ I.height) {t γ : A} (ann : Ann 𝔞 t γ) (ann' : Ann 𝔞 γ t)
    (min : 𝔓 ∈ (𝔞 ⊔ Ideal.span {t} ⊔ I).minimalPrimes) : ∃ 𝔠 < 𝔓, 𝔠.IsPrime ∧ 𝔞 ⊔ (𝔞 ⊔ Ideal.span {t}).map s ≤ 𝔠 := by
  obtain ⟨𝔠, h1, h2, h3, -⟩ := CommonCurve.main h ⟨ff, bd, line⟩ cm hc ht.ge ann ann' min.1.2 (Φ := 0) (φ := 0) (by simp [HasVal])
    fun J _ => by rw [CategoryTheory.Functor.map_zero]; exact CommonCurve.inter_zero _ _
  exact ⟨𝔠, h1, h2, h3⟩
end IsBruhat

theorem exists_vector {𝔠 : Ideal A} [𝔠.IsPrime] (le : 𝔠 ≤ 𝔓) (fix : ∀ x, s x - x ∈ 𝔓) (off : ∃ x, s x - x ∉ 𝔠) :
    ∃ D : Derivation ℤ A 𝔓.ResidueField, D ≠ 0 ∧ ∀ x, s x - x ∈ 𝔠 → D x = 0 := CommonCurve.vector le fix off

end ArtinAllFields.CyclicPatchedModules
