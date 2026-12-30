import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit
open ArtinAllFields CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh IsLocalRing

section
variable {p N : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R] {X : Side p K} {S : Set (Pl K)}

theorem on_linear (T T' : Oper N R X S) {W : Type} [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)) (A : Set (Pos K)) (r : R) :
    (r • T + T').on π A = r • T.on π A + T'.on π A := by
  unfold Oper.on
  split_ifs with h
  · rfl
  · simp

theorem nat_linear (𝔅 : Set (GA K N × H × R)) (T T' : Oper N R X S) (A : Set (Pos K)) (r : R) (V) :
    (Oper.nat 𝔅 (r • T + T') A).app V = r • (Oper.nat 𝔅 T A).app V + (Oper.nat 𝔅 T' A).app V :=
  on_linear T T' _ A r

end

section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {A : Type} [CommRing A] (x : StageRingProduct R →+* A) {Y Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)}

theorem map_piMap_add [(ArtinAllFields.OperatorCalculus.tens x).F.Additive] (u v : ∀ i, Y i ⟶ Y' i) :
    (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap fun i => u i + v i) = (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap u) + (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap v) := by
  rw [← Functor.map_add]
  congr 1

theorem map_piMap_smul [(ArtinAllFields.OperatorCalculus.tens x).F.Additive] (a : StageRingProduct R) (u : ∀ i, Y i ⟶ Y' i) :
    (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap fun i => a i • u i) = x a • (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap u) := by
  ext k : 1
  rw [HomologicalComplex.smul_f_apply, Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_map_f]
  have e : (ArtinAllFields.OperatorCalculus.piMap fun i => a i • u i).f k = a • (ArtinAllFields.OperatorCalculus.piMap u).f k := by
    ext y
    rfl
  rw [e]
  exact (ArtinAllFields.OperatorCalculus.tens x).smul a _

theorem map_piMap_zero [(ArtinAllFields.OperatorCalculus.tens x).F.Additive] :
    (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap fun i => (0 : Y i ⟶ Y' i)) = 0 := by
  have e : (ArtinAllFields.OperatorCalculus.piMap fun i => (0 : Y i ⟶ Y' i)) = 0 := by
    ext k y
    rfl
  rw [e, Functor.map_zero]

theorem map_piMap_sum [(ArtinAllFields.OperatorCalculus.tens x).F.Additive] {ι : Type} (s : Finset ι) (u : ι → ∀ i, Y i ⟶ Y' i) :
    (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap fun i => ∑ a ∈ s, u a i) = ∑ a ∈ s, (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap (u a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using map_piMap_zero x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [map_piMap_add, ih]

theorem map_piMap_congr_of_eventually [(ArtinAllFields.OperatorCalculus.tens x).F.Additive] (hx : ∀ a : StageRingProduct R, (∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), a i = 0) → x a = 0) (u v : ∀ i, Y i ⟶ Y' i)
    (h : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), u i = v i) :
    (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap u) = (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F).map (ArtinAllFields.OperatorCalculus.piMap v) := by
  classical
  let e : StageRingProduct R := fun i => if u i = v i then 0 else 1
  have hu : (ArtinAllFields.OperatorCalculus.piMap u) = ArtinAllFields.OperatorCalculus.piMap fun i => v i + e i • (u i - v i) := by
    congr 1
    funext i
    by_cases hi : u i = v i <;> simp [e, hi]
  rw [hu, map_piMap_add, map_piMap_smul, hx e (h.mono fun i hi => by simp [e, hi]), zero_smul, add_zero]

end

end ArtinAllFieldsProofs.ClassFunctionLimit
