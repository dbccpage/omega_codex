import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.PlaceAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Main

namespace PadicSections
namespace H

open Polynomial PadicSections.B

variable {q : ℕ} {k : Type} [Field k] [IsDomain (ArtinSchreierRing q k)]

noncomputable def ArtinSchreierPlaneCurve (hq : 2 ≤ q) :
    PadicSections.K.KCurve k (ArtinSchreierFunctionField q k) ((X : k[X]) ^ q - X) where
  x := ArtinSchreierRoot q k
  y := ArtinSchreierBaseCoord q k
  eq := by
    rw [map_sub, map_pow (aeval (ArtinSchreierRoot q k)), aeval_X]
    exact (artinSchreierRoot_pow_sub_self q k).symm
  tr := by
    intro h
    have hs : IsIntegral k (ArtinSchreierRoot q k) := h.isIntegral
    have h2 : IsIntegral k (ArtinSchreierBaseCoord q k ^ 2) := by
      rw [← artinSchreierRoot_pow_sub_self]; exact (hs.pow q).sub hs
    exact artinSchreierBaseCoord_not_isIntegral q k hq (IsIntegral.of_pow (by norm_num) h2)
  gen := by
    rw [eq_top_iff]
    intro x _
    have hs : ArtinSchreierRoot q k ∈ IntermediateField.adjoin k ({ArtinSchreierRoot q k, ArtinSchreierBaseCoord q k} : Set (ArtinSchreierFunctionField q k)) :=
      IntermediateField.subset_adjoin k _ (by simp)
    have ht : ArtinSchreierBaseCoord q k ∈ IntermediateField.adjoin k ({ArtinSchreierRoot q k, ArtinSchreierBaseCoord q k} : Set (ArtinSchreierFunctionField q k)) :=
      IntermediateField.subset_adjoin k _ (by simp)
    have himg : ∀ r : ArtinSchreierRing q k, algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) r ∈
        IntermediateField.adjoin k ({ArtinSchreierRoot q k, ArtinSchreierBaseCoord q k} : Set (ArtinSchreierFunctionField q k)) := by
      intro r
      rw [algebraMap_artinSchreierRing_eq_sum_monomials hq r]
      exact sum_mem fun y _ => mul_mem (IntermediateField.algebraMap_mem _ _)
        (mul_mem (pow_mem ht _) (pow_mem hs _))
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ArtinSchreierRing q k) x
    exact div_mem (himg a) (himg b)

omit [IsDomain (ArtinSchreierRing q k)] in
theorem smooth_X_pow_char_sub_X [Fact q.Prime] [CharP k q] (hq2 : q ≠ 2) :
    PadicSections.K.KSmooth ((X : k[X]) ^ q - X) (q / 2) := by
  have hp : q.Prime := Fact.out
  have hq : 2 ≤ q := hp.two_le
  have hodd : q % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hq2)
  refine ⟨by omega, ?_, (galois_poly_separable q q (dvd_refl q)).squarefree, ?_⟩
  · intro h
    have h2 : ((2 : ℕ) : k) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff k q] at h2
    exact hq2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2) hq)
  · left
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq k (by omega : 1 < q)]
    omega

theorem half_le_artinSchreier_genus [Fact q.Prime] [IsAlgClosed k] [CharP k q] (hq2 : q ≠ 2) (g' : ℤ)
    (hg : IsGenus k (ArtinSchreierFunctionField q k) g') : ((q / 2 : ℕ) : ℤ) ≤ g' := by
  classical
  have hp : q.Prime := Fact.out
  have hq : 2 ≤ q := hp.two_le
  have hs := smooth_X_pow_char_sub_X (k := k) hq2
  have hf0 : ((X : k[X]) ^ q - X) ≠ 0 := (galois_poly_separable q q (dvd_refl q)).ne_zero
  have hinf : {x : k | ¬ ((X : k[X]) ^ q - X).IsRoot x}.Infinite := by
    have := (Polynomial.finite_setOfPred_isRoot hf0).infinite_compl
    simpa [Set.compl_ofPred] using this
  let e := hinf.natEmbedding
  let a : Fin (q / 2) → k := fun i => (e i).1
  have ha : Function.Injective a := fun i j h => Fin.ext (e.injective (Subtype.ext h))
  have hfa : ∀ i, ((X : k[X]) ^ q - X).eval (a i) ≠ 0 := fun i => (e i).2
  have hb : ∀ i, ∃ b : k, b ^ 2 = ((X : k[X]) ^ q - X).eval (a i) :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose b hb using hb
  have hb0 : ∀ i, b i ≠ 0 := fun i h => hfa i (by rw [← hb i, h]; ring)
  have hR : ∀ i, ∃ V : HPlace k (ArtinSchreierFunctionField q k), (ArtinSchreierPlaneCurve (k := k) hq).IsFirstChartPoint V (a i) (b i) :=
    fun i => (PadicSections.K.curvePointHasPlace_holds k (ArtinSchreierFunctionField q k) _ (q / 2) (ArtinSchreierPlaneCurve hq) hs).1 _ _ (hb i)
  choose R hR using hR
  have hconst := PadicSections.K.S1DoneA.fGen k (ArtinSchreierFunctionField q k) _ (q / 2) (ArtinSchreierPlaneCurve hq) hs a b R hR hb0 ha
  have hdeg1 := PadicSections.K.hyperellipticPlaceDegreeOne_holds k (ArtinSchreierFunctionField q k) _ (q / 2) (ArtinSchreierPlaneCurve hq) hs
  have hD0 : HDiv.deg (∑ i, Finsupp.single (R i) (1 : ℤ)) = ((q / 2 : ℕ) : ℤ) := by
    have : HDiv.deg (∑ i, Finsupp.single (R i) (1 : ℤ)) =
      degHom k (ArtinSchreierFunctionField q k) (∑ i, Finsupp.single (R i) (1 : ℤ)) := rfl
    rw [this, map_sum]
    have h1 : ∀ i, degHom k (ArtinSchreierFunctionField q k) (Finsupp.single (R i) 1) = 1 := by
      intro i
      show HDiv.deg _ = 1
      unfold HDiv.deg
      rw [Finsupp.sum_single_index (by simp), hdeg1]
      simp
    simp [h1]
  have hle : LSp (∑ i, Finsupp.single (R i) (1 : ℤ)) ≤ Submodule.span k {(1 : ArtinSchreierFunctionField q k)} := by
    apply Submodule.span_le.2
    intro x hx
    obtain ⟨c, rfl⟩ := hconst x hx
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have h1 : Module.finrank k (LSp (∑ i, Finsupp.single (R i) (1 : ℤ))) ≤ 1 := by
    have := Submodule.finrank_mono hle
    rwa [finrank_span_singleton one_ne_zero] at this
  have := (hg.1 (∑ i, Finsupp.single (R i) (1 : ℤ))).2
  rw [hD0] at this
  omega

end H
end PadicSections
