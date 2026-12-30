import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.CharacterOnStabiliser
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA

theorem mul_singleR {R : Type} [CommRing R] {N : ℕ} (A B : Matrix (Fin N) (Fin N) R) (i j l0 : Fin N)
    (h : ∀ l, l ≠ l0 → A i l * B l j = 0) : (A * B) i j = A i l0 * B l0 j := by
  rw [mul_apply, Finset.sum_eq_single l0 (fun l _ hl => h l hl) (by simp)]

theorem stR {R : Type} [CommRing R] (cc : R →+* R) {N r : ℕ} {X h : Matrix (Fin N) (Fin N) R}
    (hX0 : ∀ i j, bo N r i + bo N r j ≠ 2 → X i j = 0)
    (hXm : ∀ i j, bo N r i = 1 → bo N r j = 1 → X i j = if i = j then 1 else 0)
    (h0 : ∀ i j : Fin N, i ≠ j → ¬ (bo N r i = 1 ∧ bo N r j = 1) → h i j = 0)
    (h1 : ∀ i, h i i = 1) (hc : ∀ i j, cc (h i j) = h i j) :
    X * h.map cc = h * X := by
  refine Matrix.ext fun i j => ?_
  by_cases hj : bo N r j = 1
  · have hL : (h * X) i j = h i j := by
      rw [mul_singleR _ _ i j j (fun l hl => ?_), hXm j j hj hj, if_pos rfl, mul_one]
      by_cases hl1 : bo N r l = 1
      · rw [hXm l j hl1 hj, if_neg hl, mul_zero]
      · rw [hX0 l j (by omega), mul_zero]
    rw [hL]
    by_cases hi : bo N r i = 1
    · rw [mul_singleR _ _ i j i (fun l hl => ?_), hXm i i hi hi, if_pos rfl, one_mul, map_apply, hc]
      by_cases hl1 : bo N r l = 1
      · rw [hXm i l hi hl1, if_neg (Ne.symm hl), zero_mul]
      · rw [hX0 i l (by omega), zero_mul]
    · have hij : i ≠ j := fun e => hi (e ▸ hj)
      rw [h0 i j hij (fun hh => hi hh.1), mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl1 : bo N r i + bo N r l = 2
      · have hlj : l ≠ j := fun e => by subst e; have := bo_eq_zero_or_one_or_two (N := N) r i; omega
        rw [map_apply, h0 l j hlj (fun hh => by have := bo_eq_zero_or_one_or_two (N := N) r i; omega), map_zero, mul_zero]
      · rw [hX0 i l hl1, zero_mul]
  · rw [mul_singleR _ _ i j j (fun l hl => by rw [map_apply, h0 l j hl (fun hh => hj hh.2), map_zero, mul_zero]),
      map_apply, h1, map_one, mul_one]
    by_cases hi : bo N r i = 1
    · rw [hX0 i j (by have := bo_eq_zero_or_one_or_two (N := N) r j; omega), mul_apply]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl1 : bo N r l = 1
      · rw [hX0 l j (by have := bo_eq_zero_or_one_or_two (N := N) r j; omega), mul_zero]
      · rw [h0 i l (fun e => hl1 (e ▸ hi)) (fun hh => hl1 hh.2), zero_mul]
    · rw [mul_singleR _ _ i j i (fun l hl => by rw [h0 i l (Ne.symm hl) (fun hh => hi hh.1), zero_mul]), h1, one_mul]

variable {k : Fld} [NumberField k] [IsCMField k]

theorem keyZ (g : GlobalChoices k) {N r : ℕ} (hN : 2 * r < N) (a : GL (Fin r) k) (h : RamanujanSelberg.G k N) (hh : StA g N r h) :
    ((sCirc (cmComplexConjugation k) N r a.val).map (algebraMap k (RamanujanSelberg.Ad k))) * (h : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)).map g.c.toRingHom
      = (h : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) * ((sCirc (cmComplexConjugation k) N r a.val).map (algebraMap k (RamanujanSelberg.Ad k))) := by
  have hP := isBlockAntidiagonalMiddleOne_rankRepresentative (cmComplexConjugation k) hN a.val
  refine stR g.c.toRingHom (r := r) (fun i j hij => ?_) (fun i j hi hj => ?_) (fun i j hij hm => ?_) hh.2.1 hh.2.2.2
  · rw [map_apply, hP.1 i j hij, map_zero]
  · rw [map_apply, hP.2 i j hi hj]; split_ifs <;> simp
  · apply hh.1 i j hij
    intro hm'
    apply hm
    unfold bo; constructor
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]

theorem act_rankRepresentative_adelicStabiliser (g : GlobalChoices k) {N r : ℕ} (hN : 2 * r < N) (a : GL (Fin r) k) (h : RamanujanSelberg.G k N) (hh : StA g N r h) :
    g.act (gQ (sCirc (cmComplexConjugation k) N r a.val)) h = gQ (sCirc (cmComplexConjugation k) N r a.val) := by
  have hsC : IsUnit (sCirc (cmComplexConjugation k) N r a.val) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_right_inverse (rankRepresentative_mem_symmetricSpace (cmComplexConjugation k) hN ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit)))
  have key := keyZ g hN a h hh
  unfold GlobalChoices.act
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, val_adelicOfRational hsC]
  exact key

end ArtinGaloisProofs.RankOrbits
