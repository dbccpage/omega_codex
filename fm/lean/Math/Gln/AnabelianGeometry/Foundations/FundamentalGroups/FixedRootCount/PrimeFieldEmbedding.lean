import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

namespace PadicSections
namespace G

open Polynomial

theorem constantEmbedding_castHom {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) [CharP D.Om p]
    (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (a : ZMod p) :
    e1 (ZMod.castHom (dvd_refl p) D.Om a) = algebraMap (ZMod p) (HE.RatFuncZModClosure p) a := by
  have hk : ∀ n : ℕ, ((n : D.Om)) ∈ HE.algebraicConstants p D := by
    intro n
    refine ⟨1, le_rfl, ?_⟩
    rw [pow_one]
    have := map_natCast (frobenius D.Om p) n
    rw [frobenius_def] at this
    exact this
  have hn : ∀ n : ℕ, e1 (n : D.Om) = (n : HE.RatFuncZModClosure p) := by
    intro n
    induction n with
    | zero =>
      have h := (he1.2.2.2 0 (by simpa using hk 0) 0 (by simpa using hk 0)).1
      simp only [add_zero] at h
      simpa using h
    | succ n ih =>
      have h := (he1.2.2.2 (n : D.Om) (hk n) 1 (by simpa using hk 1)).1
      push_cast
      rw [h, ih, he1.2.2.1]
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
  simp [hn n]

end G
end PadicSections
