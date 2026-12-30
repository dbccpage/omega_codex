import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.CoefficientAction.ClassComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Trace

namespace AbsoluteGrothendieck.LeafBundles.TraceDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
  MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) {F0 F : Subfield Cp}

theorem lin_mem_subfield (hC : S.C ≤ F0) (hta : ∀ j, S.ta j ∈ F0) (a : padicRationalSpace p S.h)
    (i : Fin S.g) : S.lin a i ∈ F0 := by
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [W4Base.lin, Fin.cons_zero, W4Base.be]
    exact sum_mem fun j _ => mul_mem (hC (S.c_mem j a)) (hta j)
  · simp only [W4Base.lin, Fin.cons_succ]
    exact hC (S.up_mem l a)

theorem expLin_coeff_mem (lam : Fin S.g → Cp) (hlam : ∀ i, lam i ∈ F0)
    (I : Fin S.g →₀ ℕ) : coeff I (S.expLin lam) ∈ F0 := by
  rw [aedeca_coeff_expLin]
  exact prod_mem fun i _ => div_mem (pow_mem (hlam i) _) (natCast_mem F0 _)

theorem expLin_lin_mem_OP₂ (hC : S.C ≤ F0) (hta : ∀ j, S.ta j ∈ F0) {t : padicRationalSpace p S.h}
    (ht : t ∈ S.T) : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra F0 :=
  Subring.mem_inf.2 ⟨isRestricted_expLin_of_small S ((mem_smallExponents_iff S).1 ht),
    fun I => expLin_coeff_mem S _ (lin_mem_subfield S hC hta t) I⟩

theorem coeff_seriesCoeffMap (σ : Cp → Cp) (f : S.PS) (I : Fin S.g →₀ ℕ) :
    coeff I (seriesCoeffMap (S := S) σ f) = σ (coeff I f) := rfl

variable {σ : Cp → Cp}

theorem coeffwiseEmbeddingHom_zero (hσ : isIsometricEmbeddingOver F0 F σ) : σ 0 = 0 := hσ.2.1 0 (zero_mem F0)

theorem coeffwiseEmbeddingHom_one (hσ : isIsometricEmbeddingOver F0 F σ) : σ 1 = 1 := hσ.2.1 1 (one_mem F0)

theorem coeffwiseEmbeddingHom_sum (hσ : isIsometricEmbeddingOver F0 F σ) {ι : Type*} (t : Finset ι) (u : ι → Cp)
    (hu : ∀ i ∈ t, u i ∈ F) : σ (∑ i ∈ t, u i) = ∑ i ∈ t, σ (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using coeffwiseEmbeddingHom_zero hσ
  | insert j t hj ih =>
    rw [sum_insert hj, sum_insert hj,
      (hσ.1 _ (hu j (mem_insert_self j t)) _
        (sum_mem fun i hi => hu i (mem_insert_of_mem hi))).1,
      ih fun i hi => hu i (mem_insert_of_mem hi)]

theorem OP_coeff_mem {g : S.PS} (hg : g ∈ S.PolydiscTateAlgebra F) (I : Fin S.g →₀ ℕ) : coeff I g ∈ F :=
  (Subring.mem_inf.1 hg).2 I

def coeffwiseEmbeddingHom (hσ : isIsometricEmbeddingOver F0 F σ) : S.PolydiscTateAlgebra F →+* S.PS where
  toFun g := seriesCoeffMap (S := S) σ (g : S.PS)
  map_one' := by
    ext I
    rw [coeff_seriesCoeffMap, OneMemClass.coe_one, coeff_one]
    split_ifs
    · exact coeffwiseEmbeddingHom_one hσ
    · exact coeffwiseEmbeddingHom_zero hσ
  map_mul' g h := by
    ext I
    rw [coeff_seriesCoeffMap, Subring.coe_mul, coeff_mul, coeff_mul,
      coeffwiseEmbeddingHom_sum hσ _ _ fun q _ =>
        mul_mem (OP_coeff_mem S g.2 _) (OP_coeff_mem S h.2 _)]
    refine sum_congr rfl fun q _ => ?_
    rw [coeff_seriesCoeffMap, coeff_seriesCoeffMap]
    exact (hσ.1 _ (OP_coeff_mem S g.2 _) _ (OP_coeff_mem S h.2 _)).2
  map_zero' := by
    ext I
    rw [coeff_seriesCoeffMap, ZeroMemClass.coe_zero, map_zero]
    exact coeffwiseEmbeddingHom_zero hσ
  map_add' g h := by
    ext I
    rw [coeff_seriesCoeffMap, Subring.coe_add, map_add, map_add, coeff_seriesCoeffMap, coeff_seriesCoeffMap]
    exact (hσ.1 _ (OP_coeff_mem S g.2 _) _ (OP_coeff_mem S h.2 _)).1

theorem coeffwiseEmbeddingHom_coeff (hσ : isIsometricEmbeddingOver F0 F σ) (g : S.PolydiscTateAlgebra F) (I : Fin S.g →₀ ℕ) :
    coeff I (coeffwiseEmbeddingHom S hσ g) = σ (coeff I (g : S.PS)) := rfl

theorem coeffwiseEmbeddingHom_norm (hσ : isIsometricEmbeddingOver F0 F σ) (g : S.PolydiscTateAlgebra F) (I : Fin S.g →₀ ℕ) :
    ‖coeff I (coeffwiseEmbeddingHom S hσ g)‖ = ‖coeff I (g : S.PS)‖ := by
  rw [coeffwiseEmbeddingHom_coeff]
  exact hσ.2.2 _ (OP_coeff_mem S g.2 I)

theorem coeffwiseEmbeddingHom_gauss (hσ : isIsometricEmbeddingOver F0 F σ) (g : S.PolydiscTateAlgebra F) :
    S.gauss (coeffwiseEmbeddingHom S hσ g) = S.gauss (g : S.PS) := by
  unfold W4Base.gauss MvPowerSeries.gaussNorm
  congr 1
  funext I
  beta_reduce
  rw [coeffwiseEmbeddingHom_norm]

theorem coeffwiseEmbeddingHom_OP (hσ : isIsometricEmbeddingOver F0 F σ) (g : S.PolydiscTateAlgebra F) : coeffwiseEmbeddingHom S hσ g ∈ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  show MvPowerSeries.IsRestricted S.rad (coeffwiseEmbeddingHom S hσ g)
  have hR : MvPowerSeries.IsRestricted S.rad (g : S.PS) := (Subring.mem_inf.1 g.2).1
  unfold MvPowerSeries.IsRestricted at hR ⊢
  exact hR.congr fun I => by rw [coeffwiseEmbeddingHom_norm]

theorem coeffwiseEmbeddingHom_fix (hσ : isIsometricEmbeddingOver F0 F σ) (g : S.PolydiscTateAlgebra F) (hg : ∀ I, coeff I (g : S.PS) ∈ F0) :
    coeffwiseEmbeddingHom S hσ g = g := by
  ext I
  rw [coeffwiseEmbeddingHom_coeff]
  exact hσ.2.1 _ (hg I)

end

end AbsoluteGrothendieck.LeafBundles.TraceDecomposition
