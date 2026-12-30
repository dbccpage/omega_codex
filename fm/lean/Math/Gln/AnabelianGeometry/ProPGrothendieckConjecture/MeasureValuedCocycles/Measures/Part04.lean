import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

private theorem lin {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] (e : P →ₜ* Multiplicative ℤ_[p])
    (c : Multiplicative ℤ_[p] →ₜ* P) (t : ℤ_[p]) : toAdd (e (c (ofAdd t))) = toAdd (e (c (ofAdd 1))) * t := by
  have := map_apply_ofAdd_eq_conj_of_one c (ContinuousMonoidHom.id _) e.toMonoidHom e.continuous_toFun (toAdd (e (c (ofAdd 1)))) 1 (by simp) t
  simpa using congrArg toAdd this

theorem thC1 : A0 → FreePairExistence → ExtensionPairSecondProperty → C1 := by
  intro hA hFM hTR p _ K Ω P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s M M' l w J h1 hM hM' hw hp hJ hL
  have := isProfiniteGroup_galoisGroup K Ω
  have := gal_int K Ω
  obtain ⟨α, hα, -⟩ := (hTR p _ P E P' E' 1 _ s M M' l J).1 hL
  obtain ⟨A, hx, hy⟩ := hFM p P' _ _ M'.free
  have key : ∀ e : P' →ₜ* Multiplicative ℤ_[p], toAdd (e (M'.c 0 (ofAdd 1))) * (l 0 - l 2) + toAdd (e (M'.c 1 (ofAdd 1))) * (l 1 - l 2) = 0 := by
    intro e
    have a : ∀ i, toAdd (e (α (M.c i (ofAdd 1)))) = toAdd (e (M'.c i (ofAdd 1))) * l i := fun i => by
      rw [← lin]
      exact congrArg toAdd (isConj_iff_eq.1 (e.toMonoidHom.map_isConj (hα i))).symm
    have b := congrArg (fun x => toAdd (e (α x))) hM
    have c := congrArg (fun x => toAdd (e x)) hM'
    simp only [map_mul, toAdd_mul, a, map_one, toAdd_one] at b c
    linear_combination b - l 2 * c
  have k0 := key A.ex
  have k1 := key A.ey
  rw [← hx, ← hy] at k0 k1
  simp only [A.xx, A.xy, A.yx, A.yy, toAdd_ofAdd, toAdd_one, one_mul, zero_mul, add_zero, zero_add, sub_eq_zero] at k0 k1
  have hl : ∀ i, l i = l 2 := fun i => by
    fin_cases i
    · exact k0
    · exact k1
    · rfl
  refine hA p K Ω P E P' E' 1 s M M' l (fun g i => (hl _).trans (hl _).symm) fun v hv hpv => ⟨w, J, hw, ?_, hJ, hL⟩
  exact h1 _ _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w) hv (by simpa [Ideal.mem_comap] using hp) hpv
end ProPGrothendieck.MeasureValuedCocycles
