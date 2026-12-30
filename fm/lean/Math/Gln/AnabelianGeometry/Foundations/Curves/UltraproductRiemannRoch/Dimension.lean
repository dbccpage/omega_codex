import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.Coordinatewise

noncomputable section

namespace PadicSections
namespace G

open UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem exists_fin_basis_of_finrank_eq {K F : Type} [Field K] [Field F] [Algebra K F] (V : Submodule K F)
    [FiniteDimensional K V] (d : ℕ) :
    ∃ b : Fin d → F, Module.finrank K V = d → (∀ j, b j ∈ V) ∧
      (∀ c : Fin d → K, ∑ j, c j • b j = 0 → ∀ j, c j = 0) ∧
      (∀ v ∈ V, ∃ c : Fin d → K, v = ∑ j, c j • b j) := by
  by_cases hd : Module.finrank K V = d
  · let B := Module.finBasisOfFinrankEq K V hd
    refine ⟨fun j => (B j : F), fun _ => ⟨fun j => (B j).2, ?_, ?_⟩⟩
    · intro c hc
      have h0 : ∑ j, c j • B j = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum] using hc
      exact Fintype.linearIndependent_iff.1 B.linearIndependent c h0
    · intro v hv
      refine ⟨B.repr ⟨v, hv⟩, ?_⟩
      have := congrArg Subtype.val (B.sum_repr ⟨v, hv⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
  · exact ⟨0, fun h => absurd h hd⟩

theorem ultraproduct_mk_sum {R : ℕ → Type} [∀ i, CommRing (R i)] {d : ℕ} (f : Fin d → ∀ i, R i) :
    mk U (fun i => ∑ j, f j i) = ∑ j, mk U (f j) := by
  rw [← map_sum]; congr 1; funext i; simp [Finset.sum_apply]

variable {S : IntermediateField (UP U k) (UP U L)}

theorem coe_comb {W : Submodule (UP U k) S} {d : ℕ} (E : Fin d → W) (b : ∀ i, Fin d → L i)
    (hE : ∀ j, (((E j : S)) : UP U L) = mk U (fun i => b i j)) (cc : Fin d → ∀ i, k i) :
    ((((∑ j, mk U (cc j) • E j : W) : S)) : UP U L) =
      mk U (fun i => ∑ j, algebraMap (k i) (L i) (cc j i) * b i j) := by
  rw [ultraproduct_mk_sum (fun j i => algebraMap (k i) (L i) (cc j i) * b i j)]
  simp only [Submodule.coe_sum, Submodule.coe_smul, IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IntermediateField.coe_smul, Algebra.smul_def, hE, ultraproduct_algebraMap_mk]
  exact (map_mul (Ideal.Quotient.mk (eventuallyZeroIdeal U L)) _ _).symm

variable {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}

theorem finrank_riemannRochSpace_limit_divisor (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (hA : A3 S pl)
    (hne : ∀ i, Nonempty (B.HPlace (k i) (L i))) (N : ℕ)
    (hu : ∀ i, ∀ q : B.HPlace (k i) (L i), ∃ t, B.IsUnif q t ∧ functionDegree₂ (k i) (L i) t ≤ N)
    (hfin : ∀ i, ∀ D : B.HDiv (k i) (L i), FiniteDimensional (k i) (B.LSp D))
    {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) (M : ℕ)
    (hM : ∀ i, ∀ f ∈ B.LSp (divAt P n i), functionDegree₂ (k i) (L i) f ≤ M) (d : ℕ)
    (hd : ∀ᶠ i in (U : Filter ℕ), Module.finrank (k i) (B.LSp (divAt P n i)) = d) :
    Module.finrank (UP U k) (B.LSp (divLim pl P n)) = d := by
  have hb : ∀ i, ∃ b : Fin d → L i, Module.finrank (k i) (B.LSp (divAt P n i)) = d →
      (∀ j, b j ∈ B.LSp (divAt P n i)) ∧
      (∀ c : Fin d → k i, ∑ j, c j • b j = 0 → ∀ j, c j = 0) ∧
      (∀ v ∈ B.LSp (divAt P n i), ∃ c : Fin d → k i, v = ∑ j, c j • b j) := fun i => by
    have := hfin i (divAt P n i)
    exact exists_fin_basis_of_finrank_eq _ d
  choose b hb using hb
  let e : Fin d → S := fun j => ⟨mk U (fun i => b i j), by
    rw [← SetLike.mem_coe, hS]
    refine ⟨_, rfl, M, ?_⟩
    filter_upwards [hd] with i hi
    exact hM i _ ((hb i hi).1 j)⟩
  have heL : ∀ j, e j ∈ B.LSp (divLim pl P n) := fun j => by
    refine (mem_riemannRochSpace_limit_divisor hS hA hne N hu P n (e j) rfl).2 ?_
    filter_upwards [hd] with i hi
    exact (hb i hi).1 j
  let E : Fin d → B.LSp (divLim pl P n) := fun j => ⟨e j, heL j⟩
  have hE : ∀ j, (((E j : S)) : UP U L) = mk U (fun i => b i j) := fun _ => rfl
  have hli : LinearIndependent (UP U k) E := by
    refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    choose cc hcc using fun j => ultraproduct_exists_mk_eq (U := U) (c j)
    have hc' : ∑ j, mk U (cc j) • E j = 0 := by simpa only [hcc] using hc
    have h0 := congrArg (fun z : B.LSp (divLim pl P n) => ((z : S) : UP U L)) hc'
    simp only [coe_comb E b hE cc] at h0
    rw [show (((0 : B.LSp (divLim pl P n)) : S) : UP U L) = mk U 0 from rfl,
      ultraproduct_mk_eq_mk_iff₂] at h0
    rw [← hcc j, ← map_zero (Ideal.Quotient.mk (eventuallyZeroIdeal U k))]
    refine ultraproduct_mk_eq_mk_iff₂.2 ?_
    filter_upwards [h0, hd] with i h1 h2
    refine (hb i h2).2.1 (fun j => cc j i) ?_ j
    simpa only [Algebra.smul_def, Pi.zero_apply] using h1
  have hsp : ⊤ ≤ Submodule.span (UP U k) (Set.range E) := by
    rintro y -
    obtain ⟨h, hh⟩ := ultraproduct_exists_mk_eq (U := U) ((y : S) : UP U L)
    have hy := (mem_riemannRochSpace_limit_divisor hS hA hne N hu P n (y : S) hh).1 y.2
    have hc : ∀ i, ∃ c : Fin d → k i,
        (Module.finrank (k i) (B.LSp (divAt P n i)) = d ∧ h i ∈ B.LSp (divAt P n i)) →
          h i = ∑ j, c j • b i j := fun i => by
      by_cases hi : Module.finrank (k i) (B.LSp (divAt P n i)) = d ∧ h i ∈ B.LSp (divAt P n i)
      · obtain ⟨c, hc⟩ := (hb i hi.1).2.2 _ hi.2
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h' => absurd h' hi⟩
    choose cc hcc using hc
    have hyeq : y = ∑ j, mk U (fun i => cc i j) • E j := by
      apply Subtype.ext; apply Subtype.ext
      rw [coe_comb E b hE (fun j i => cc i j), ← hh]
      refine ultraproduct_mk_eq_mk_iff₂.2 ?_
      filter_upwards [hd, hy] with i h1 h2
      rw [hcc i ⟨h1, h2⟩]
      simp only [Algebra.smul_def]
    rw [hyeq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

end G
end PadicSections
