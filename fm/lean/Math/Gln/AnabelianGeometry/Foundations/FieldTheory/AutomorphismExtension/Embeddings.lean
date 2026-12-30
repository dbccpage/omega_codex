import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.TowerRestriction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem exists_algHom_comp_eq_of_normal {L T M : Type} [Field L] [Field T] [Field M] [Algebra L T] [Normal L T]
    (io io₀ : T →+* M) (h : ∀ c : L, io (algebraMap L T c) = io₀ (algebraMap L T c)) :
    ∃ θ : T →ₐ[L] T, ∀ y, io₀ (θ y) = io y := by
  have key : ∀ y : T, ∃ y', io₀ y' = io y := by
    intro y
    have hint : IsIntegral L y := Algebra.IsIntegral.isIntegral y
    have hs := Normal.splits (inferInstance : Normal L T) y
    have hne : (minpoly L y).map (algebraMap L T) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hint)
    have hr : ((minpoly L y).map (algebraMap L T)).IsRoot y := by
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]; exact minpoly.aeval L y
    have hcomp : io₀.comp (algebraMap L T) = io.comp (algebraMap L T) :=
      RingHom.ext fun c => (h c).symm
    have hr' : (((minpoly L y).map (algebraMap L T)).map io₀).IsRoot (io y) := by
      rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]; exact hr.map
    obtain ⟨y', hy'⟩ := hs.mem_range_of_isRoot hne hr'
    exact ⟨y', hy'⟩
  choose f hf using key
  refine ⟨{ toFun := f
            map_one' := io₀.injective (by simp [hf])
            map_mul' := fun x y => io₀.injective (by simp [hf])
            map_zero' := io₀.injective (by simp [hf])
            map_add' := fun x y => io₀.injective (by simp [hf])
            commutes' := fun c => io₀.injective (by simp [hf, h]) }, hf⟩

theorem linearIndependent_towerEmbedding {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]
    [Field AA] [Algebra F AA] (hIo : TowerEmbeddingExists) (l : ℕ) (hB : IsBaseChangeFunctionField k L A F)
    (hAA : IsAlgClosed AA) (halg : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (S : Set (HPlace k L)) (hS : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) :
    ∀ (ι : Type) (b : ι → twT k L A l S), LinearIndependent L b →
      LinearIndependent F (fun i => io (b i)) := by
  obtain ⟨io₀, hio₀, hli₀, -⟩ := hIo k L A F AA l hB hAA halg hl hlk S hS
  have : Normal L (twT k L A l S) := normal_twT₂ S
  obtain ⟨θ, hθ⟩ := exists_algHom_comp_eq_of_normal io io₀ (fun c => by rw [hio, hio₀])
  intro ι b hb
  have := hli₀ ι (fun i => θ (b i))
    (hb.map' θ.toLinearMap (LinearMap.ker_eq_bot.mpr θ.toRingHom.injective))
  convert this using 1
  funext i
  exact (hθ _).symm

end G
end PadicSections
