import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Lifts
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.StabilizerTrivialOnTower

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

theorem CRdFacRed_ioStable (io : twT k L A l S →+* ExtendedTower k L A F AA l S)
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (g : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (y : twT k L A l S) :
    ∃ y' : twT k L A l S, g (io y) = io y' := by
  classical
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  let p := minpoly L y
  let q := p.map (algebraMap L (twT k L A l S))
  have hq : q.Splits := Normal.splits inferInstance y
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero hp0
  have hqi0 : q.map io ≠ 0 := Polynomial.map_ne_zero hq0
  let φ : L →+* ExtendedTower k L A F AA l S := (algebraMap F _).comp (algebraMap L F)
  have hφ : φ = io.comp (algebraMap L _) := (RingHom.ext hio).symm
  have hqφ : q.map io = p.map φ := by
    rw [Polynomial.map_map, hφ]
  have hroot : g (io y) ∈ (q.map io).roots := by
    rw [Polynomial.mem_roots hqi0, Polynomial.IsRoot, hqφ, Polynomial.eval_map]
    have hgφ : (g : ExtendedTower k L A F AA l S →+* ExtendedTower k L A F AA l S).comp φ = φ := by
      ext a; simp [φ]
    have h1 : Polynomial.eval₂ φ (io y) p = 0 := by
      rw [hφ, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    have h2 := Polynomial.hom_eval₂ p φ (g : ExtendedTower k L A F AA l S →+* ExtendedTower k L A F AA l S) (io y)
    rw [hgφ] at h2
    calc Polynomial.eval₂ φ (g (io y)) p
        = Polynomial.eval₂ φ ((g : ExtendedTower k L A F AA l S →+* ExtendedTower k L A F AA l S) (io y)) p := rfl
      _ = (g : ExtendedTower k L A F AA l S →+* ExtendedTower k L A F AA l S) (Polynomial.eval₂ φ (io y) p) := h2.symm
      _ = 0 := by rw [h1]; simp
  rw [hq.roots_map_of_injective io.injective, Multiset.mem_map] at hroot
  obtain ⟨y', -, hy'⟩ := hroot
  exact ⟨y', hy'.symm⟩

end G
end PadicSections
