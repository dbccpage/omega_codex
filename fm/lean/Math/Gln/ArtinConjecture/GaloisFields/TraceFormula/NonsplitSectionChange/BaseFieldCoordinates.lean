import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.CharacterRelation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.SelfDualMeasure
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

def iota2E : (Q.y.K × Q.y.K) ≃ᵐ Q.x.K := MeasurableEquiv.finTwoArrow.symm.trans (quadraticCoordHomeomorph Q).toMeasurableEquiv

theorem iota2E_apply (p : Q.y.K × Q.y.K) : iota2E Q p = Q.e.f p.1 + Q.δv * Q.e.f p.2 := by
  simp [iota2E, quadraticCoordHomeomorph, MeasurableEquiv.finTwoArrow]
  rfl

theorem iota_mp : MeasurePreserving (quadraticCoordHomeomorph Q).toMeasurableEquiv (Measure.pi fun _ : Fin 2 => Q.Dy.dx) Q.Dx.dx :=
  ⟨(quadraticCoordHomeomorph Q).toMeasurableEquiv.measurable, map_iota Q⟩

theorem measurePreserving_iota2E : MeasurePreserving (iota2E Q) (Q.Dy.dx.prod Q.Dy.dx) Q.Dx.dx :=
  (iota_mp Q).comp (MeasurePreserving.symm _ (measurePreserving_finTwoArrow Q.Dy.dx))

def kE (T : Type) [Fintype T] : (T ⊕ T → Q.y.K) ≃ᵐ (T → Q.x.K) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : T ⊕ T => Q.y.K)).trans
    ((MeasurableEquiv.arrowProdEquivProdArrow Q.y.K Q.y.K T).symm.trans
      (MeasurableEquiv.piCongrRight fun _ => iota2E Q))

theorem quadraticCoordEquiv_apply (T : Type) [Fintype T] (b : T ⊕ T → Q.y.K) (t : T) :
    kE Q T b t = Q.e.f (b (Sum.inl t)) + Q.δv * Q.e.f (b (Sum.inr t)) := by
  rw [← iota2E_apply Q (b (Sum.inl t), b (Sum.inr t))]; rfl

theorem measurePreserving_kE (T : Type) [Fintype T] : MeasurePreserving (kE Q T) (Measure.pi fun _ => Q.Dy.dx) (Measure.pi fun _ => Q.Dx.dx) :=
  ((measurePreserving_pi _ _ fun _ => measurePreserving_iota2E Q).comp
    (MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow Q.y.K Q.y.K T (fun _ => Q.Dy.dx) (fun _ => Q.Dy.dx)))).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : T ⊕ T => Q.Dy.dx))

variable (n r : ℕ)

abbrev BaseFieldSectionIndex (J : ℕ) : Type := (Fin (J - r) × Fin r) ⊕ (QL.TYd n r J ⊕ ((QL.TYk n r J ⊕ QL.TYk n r J) ⊕
  ((Fin r × Fin (n - J - 1)) ⊕ (Fin r × Fin (n - J - 1)))))

def baseFieldCoordEquiv (J : ℕ) : (BaseFieldSectionIndex n r J → Q.y.K) ≃ᵐ Q.SectionCoordinates n r J :=
  (MeasurableEquiv.sumPiEquivProdPi _).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    ((MeasurableEquiv.sumPiEquivProdPi _).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      ((MeasurableEquiv.sumPiEquivProdPi _).trans (MeasurableEquiv.prodCongr (kE Q _) (kE Q _))))))

theorem measurePreserving_baseFieldCoordEquiv (J : ℕ) : MeasurePreserving (baseFieldCoordEquiv Q n r J) (Measure.pi fun _ => Q.Dy.dx) (Q.muJ n r J) := by
  exact ((MeasurePreserving.id _).prod (((MeasurePreserving.id _).prod (((measurePreserving_kE Q _).prod (measurePreserving_kE Q _)).comp
    (measurePreserving_sumPiEquivProdPi _))).comp (measurePreserving_sumPiEquivProdPi _))).comp
    (measurePreserving_sumPiEquivProdPi _)

def baseFieldCoordProdEquiv (j : ℕ) : (BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K) ≃ᵐ Q.SectionCoordinates n r j × (Fin r → Q.x.K) :=
  (MeasurableEquiv.sumPiEquivProdPi _).trans (MeasurableEquiv.prodCongr (baseFieldCoordEquiv Q n r j) (kE Q _))

theorem measurePreserving_baseFieldCoordProdEquiv (j : ℕ) : MeasurePreserving (baseFieldCoordProdEquiv Q n r j) (Measure.pi fun _ => Q.Dy.dx)
    ((Q.muJ n r j).prod (Measure.pi fun _ => Q.Dx.dx)) :=
  ((measurePreserving_baseFieldCoordEquiv Q n r j).prod (measurePreserving_kE Q _)).comp (measurePreserving_sumPiEquivProdPi _)

end ArtinGaloisProofs.QuadraticExtensionCoordinates
