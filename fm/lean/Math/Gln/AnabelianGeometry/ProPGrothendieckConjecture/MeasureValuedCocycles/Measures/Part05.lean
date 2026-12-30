import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

private theorem exists_eq_x_of_commute_freePair (hFL : FreePairFiltrationExists) (hMT : TranslationInvariantMeasures) (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P)
    (g : P) (hg : Commute g (A.x (ofAdd 1))) : ∃ t, g = A.x t := by
  obtain ⟨Λ⟩ := hFL p P A
  have hN : g * (A.x (A.ex g))⁻¹ ∈ A.N := by
    change A.ex (g * (A.x (A.ex g))⁻¹) = 1
    rw [map_mul, map_inv, A.xx, mul_inv_cancel]
  have hc : Commute (g * (A.x (A.ex g))⁻¹) (A.x (ofAdd 1)) :=
    hg.mul_left ((Commute.all (A.ex g) (ofAdd 1)).map A.x).inv_left
  refine ⟨A.ex g, mul_inv_eq_one.1 ?_⟩
  generalize g * (A.x (A.ex g))⁻¹ = f at hN hc
  have hE : A.ActsOnConjugateGenerators (MulAut.conj (A.x (ofAdd 1))).toMonoidHom 1 (fun t => t + 1) := by
    refine ⟨?_, fun k hk => (MonoidHom.normal_ker _).conj_mem k hk _, fun t => ⟨1, one_mem _, ?_⟩⟩
    · change Continuous fun k => A.x (ofAdd 1) * k * (A.x (ofAdd 1))⁻¹
      fun_prop
    · change A.x (ofAdd 1) * A.Y t 1 * (A.x (ofAdd 1))⁻¹ = _
      simp only [FreePair₂.Y, add_comm t 1, ofAdd_add, map_mul]
      group
  have hf : (MulAut.conj (A.x (ofAdd 1))).toMonoidHom f = f := by
    change A.x (ofAdd 1) * f * (A.x (ofAdd 1))⁻¹ = f
    rw [← hc.eq, mul_inv_cancel_right]
  have key : ∀ j, f ∈ Λ.F (j + 1) := by
    intro j
    induction j with
    | zero => rw [zero_add, Λ.one]; exact hN
    | succ j ih =>
      refine (Λ.ker _ f ih).2 (hMT p j _ (Λ.ms _ f ih) fun k φ ψ h => ?_)
      have := (Λ.en _ _ _ hE _ f ih).2 k φ ψ h
      rwa [hf] at this
  exact Λ.sep f fun j => Λ.anti j (key j)

theorem free_pair_centralizer_of_lemmas : FreePairFiltrationExists → TranslationInvariantMeasures → FreePairCentralizer := by
  intro hFL hMT p _ P _ _ _ A
  refine ⟨exists_eq_x_of_commute_freePair hFL hMT p P A, exists_eq_x_of_commute_freePair hFL hMT p P
    { x := A.y, y := A.x, ex := A.ey, ey := A.ex, free := ⟨A.free.1, fun D _ _ hD u v => ?_⟩, gen := by rw [Set.pair_comm]; exact A.gen
      xx := A.yy, xy := A.yx, yx := A.xy, yy := A.xx }⟩
  simpa only [and_comm, and_left_comm, and_assoc] using A.free.2 D hD v u
end ProPGrothendieck.MeasureValuedCocycles
