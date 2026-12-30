import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.CoordinateExchange
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

def sp (K : Type) [MeasurableSpace K] (A B : Type) : ((A ⊕ B) → K) ≃ᵐ (A → K) × (B → K) :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ B => K)

theorem measurePreserving_pi_sum_split {K : Type} [MeasurableSpace K] {A B : Type} [Fintype A] [Fintype B] (μ : A ⊕ B → Measure K)
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (sp K A B) (Measure.pi μ) ((Measure.pi fun i => μ (.inl i)).prod (Measure.pi fun i => μ (.inr i))) :=
  measurePreserving_sumPiEquivProdPi μ

abbrev W6 (K : Type) (n r m : ℕ) : Type := (Fin (m - r) × Fin r → K) × ((QL.TYd n r m → K) × (((QL.TYk n r m → K) ×
  (Fin r × Fin (n - m - 1) → K)) × ((QL.TYk n r m → K) × (Fin r × Fin (n - m - 1) → K))))

def unflattenSixfold (K : Type) [MeasurableSpace K] (n r m : ℕ) : (I6 n r m → K) ≃ᵐ W6 K n r m :=
  (sp K _ _).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) ((sp K _ _).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) ((sp K _ _).trans (MeasurableEquiv.prodCongr (sp K _ _) (sp K _ _))))))

def unflattenSection (K : Type) [MeasurableSpace K] (n r j : ℕ) : (FlatSectionIndex n r j → K) ≃ᵐ W6 K n r j × ((Fin r → K) × (Fin r → K)) :=
  (sp K _ _).trans (MeasurableEquiv.prodCongr (unflattenSixfold K n r j) (sp K _ _))

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

def sixfoldMeasureFamily (n r m : ℕ) : I6 n r m → Measure Q.x.K :=
  Sum.elim (fun _ => Q.splitQuotientMeasure) (Sum.elim (fun _ => Q.splitQuotientMeasure) (fun _ => Q.D.dx))
def flatSectionMeasureFamily (n r j : ℕ) : FlatSectionIndex n r j → Measure Q.x.K := Sum.elim (sixfoldMeasureFamily Q n r j) (fun _ => Q.D.dx)

theorem isAddHaarMeasure_sixfoldMeasureFamily (n r m : ℕ) (s : I6 n r m) : (sixfoldMeasureFamily Q n r m s).IsAddHaarMeasure := by
  rcases s with (s | (s | s)) <;> simp only [sixfoldMeasureFamily, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
theorem isAddHaarMeasure_flatSectionMeasureFamily (n r j : ℕ) (s : FlatSectionIndex n r j) : (flatSectionMeasureFamily Q n r j s).IsAddHaarMeasure := by
  rcases s with (s | s)
  · exact isAddHaarMeasure_sixfoldMeasureFamily Q n r j s
  · simp only [flatSectionMeasureFamily, Sum.elim_inr]; infer_instance

instance sf6 (n r m : ℕ) (s : I6 n r m) : SigmaFinite (sixfoldMeasureFamily Q n r m s) := by
  haveI := isAddHaarMeasure_sixfoldMeasureFamily Q n r m s; infer_instance
instance sfI (n r j : ℕ) (s : FlatSectionIndex n r j) : SigmaFinite (flatSectionMeasureFamily Q n r j s) := by
  haveI := isAddHaarMeasure_flatSectionMeasureFamily Q n r j s; infer_instance
instance li6 (n r m : ℕ) (s : I6 n r m) : (sixfoldMeasureFamily Q n r m s).IsAddLeftInvariant := by
  haveI := isAddHaarMeasure_sixfoldMeasureFamily Q n r m s; infer_instance
instance liI (n r j : ℕ) (s : FlatSectionIndex n r j) : (flatSectionMeasureFamily Q n r j s).IsAddLeftInvariant := by
  haveI := isAddHaarMeasure_flatSectionMeasureFamily Q n r j s; infer_instance

theorem measurePreserving_unflattenSixfold (n r m : ℕ) : MeasurePreserving (unflattenSixfold Q.x.K n r m) (Measure.pi (sixfoldMeasureFamily Q n r m)) (Q.FactoredOrbitalMeasure n r m) := by
  have h4 := (measurePreserving_pi_sum_split (K := Q.x.K) (fun _ : QL.TYk n r m ⊕ (Fin r × Fin (n - m - 1)) => Q.D.dx)).prod
    (measurePreserving_pi_sum_split (K := Q.x.K) (fun _ : QL.TYk n r m ⊕ (Fin r × Fin (n - m - 1)) => Q.D.dx))
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : QL.TYd n r m => Q.splitQuotientMeasure)).prod
    (h4.comp (measurePreserving_pi_sum_split (K := Q.x.K) (fun _ : (QL.TYk n r m ⊕ (Fin r × Fin (n - m - 1))) ⊕ (QL.TYk n r m ⊕ (Fin r × Fin (n - m - 1))) => Q.D.dx)))
  haveI : ∀ i, SigmaFinite (Sum.elim (fun _ : QL.TYd n r m => Q.splitQuotientMeasure)
      (fun _ : (QL.TYk n r m ⊕ (Fin r × Fin (n - m - 1))) ⊕ (QL.TYk n r m ⊕ (Fin r × Fin (n - m - 1))) => Q.D.dx) i) :=
    fun i => by rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin (m - r) × Fin r => Q.splitQuotientMeasure)).prod
    (h3.comp (measurePreserving_pi_sum_split (K := Q.x.K) (Sum.elim (fun _ : QL.TYd n r m => Q.splitQuotientMeasure) (fun _ => Q.D.dx))))
  exact h2.comp (measurePreserving_pi_sum_split (sixfoldMeasureFamily Q n r m))

theorem measurePreserving_unflattenSection (n r j : ℕ) : MeasurePreserving (unflattenSection Q.x.K n r j) (Measure.pi (flatSectionMeasureFamily Q n r j))
    ((Q.FactoredOrbitalMeasure n r j).prod ((Measure.pi fun _ : Fin r => Q.D.dx).prod (Measure.pi fun _ : Fin r => Q.D.dx))) :=
  ((measurePreserving_unflattenSixfold Q n r j).prod (measurePreserving_pi_sum_split (K := Q.x.K) (fun _ : Fin r ⊕ Fin r => Q.D.dx))).comp (measurePreserving_pi_sum_split (flatSectionMeasureFamily Q n r j))

end ArtinGaloisProofs.TriangularShearMeasure
