import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFreeComplexes.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFreeComplexes.Cone
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFiniteModel.Model
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFiniteModel.ResidueFieldReduction
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.Main
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory Opposite IsLocalRing TensorProduct

variable {W k : Type} [CommRing W] [Field k] {C D P : ChainComplex (ModuleCat.{0} W) ℕ}

def CohIso (u : C ⟶ D) : Prop := ∀ i, IsIso ((coh W i).map u.op)

structure FiniteFree (P : ChainComplex (ModuleCat.{0} W) ℕ) : Prop where
  free : ∀ i, Module.Free W (P.X i)
  finite : ∀ i, Module.Finite W (P.X i)
  bounded : ∃ d, ∀ i, d ≤ i → Subsingleton (P.X i)

abbrev red {R : Type} [CommRing R] (r : W →+* R) : ChainComplex (ModuleCat.{0} W) ℕ ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  (ModuleCat.extendScalars r).mapHomologicalComplex _

theorem CohIso.finiteCoh {u : C ⟶ D} (hu : CohIso u) : FiniteCoh C ↔ FiniteCoh D :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.finiteCoh_iff_of_iso hu

theorem CohIso.lefschetzNumber_eq_of_homotopy {u : C ⟶ D} (hu : CohIso u) {f : C ⟶ C} {g : D ⟶ D} (h : Homotopy (f ≫ u) (u ≫ g)) : lefschetzNumber f = lefschetzNumber g :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.lefschetz_eq_of_isIso_coh hu h

variable [IsDomain W] [IsDiscreteValuationRing W]

theorem FiniteFree.lefschetzNumber_eq_alternating_trace (hP : FiniteFree P) (f : P ⟶ P) : lefschetzNumber f = ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace W _ (f.f i).hom :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.lefschetz_eq_finsum_trace hP.free hP.finite hP.bounded f

theorem FiniteFree.finiteCoh (hP : FiniteFree P) : FiniteCoh P :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.finiteCoh_of_free hP.free hP.finite hP.bounded

variable [IsAdicComplete (maximalIdeal W) W] [∀ i, Module.Free W (C.X i)] [∀ i, Module.Free W (D.X i)] {r : W →+* k}

theorem finiteCoh_iff (hr : Function.Surjective r) : FiniteCoh C ↔
    (∀ i, Module.Finite k (((red r).obj C).homology i)) ∧ ∃ d, ∀ i, d ≤ i → ((red r).obj C).ExactAt i :=
  ArtinAllFieldsProofs.LefschetzFiniteModelHomology.Red.finiteCoh_iff_aux C hr

theorem coh_zero_iff (hr : Function.Surjective r) : (∀ i, Subsingleton ((coh W i).obj (op C))) ↔ ((red r).obj C).Acyclic :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.coh_zero_iff r hr

theorem cohIso_iff (hr : Function.Surjective r) (u : C ⟶ D) : CohIso u ↔ QuasiIso ((red r).map u) :=
  ArtinAllFieldsProofs.LefschetzTraceInvariance.coh_iso_iff r hr u

theorem FiniteCoh.exists_model (h : FiniteCoh C) : ∃ (P : _) (u : C ⟶ P), FiniteFree P ∧ CohIso u ∧
    ∀ f : C ⟶ C, ∃ g : P ⟶ P, Nonempty (Homotopy (f ≫ u) (u ≫ g)) := by
  obtain ⟨P, u, hfree, hfin, hbd, hiso, hlift⟩ := ArtinAllFieldsProofs.LefschetzFiniteModelHomology.Model.exists_model h
  exact ⟨P, u, ⟨hfree, hfin, hbd⟩, hiso, hlift⟩

theorem FiniteCoh.lef_sub_finsum_contractLeft_mem (hC : FiniteCoh C) (f : C ⟶ C) (I : Ideal W) (t : ∀ i, Module.Dual W (C.X i) ⊗[W] C.X i)
    (ht : ∃ d, ∀ i, d ≤ i → t i = 0) (s : ∀ i j, C.X i ⟶ C.X j)
    (h : ∀ i x, (f - Homotopy.nullHomotopicMap s).f i x - dualTensorHom W _ _ (t i) x ∈ I • (⊤ : Submodule W (C.X i))) :
    lefschetzNumber f - ∑ᶠ i : ℕ, (-1) ^ i * contractLeft W _ (t i) ∈ I := by
  obtain ⟨P, u, hP, hu, hg⟩ := hC.exists_model
  obtain ⟨g, ⟨H⟩⟩ := hg f
  have : ∀ i, Module.Free W (P.X i) := hP.free
  have : ∀ i, Module.Finite W (P.X i) := hP.finite
  have hq := (cohIso_iff (k := ResidueField W) (r := residue W) residue_surjective u).1 hu
  rw [CohIso.lefschetzNumber_eq_of_homotopy hu H, FiniteFree.lefschetzNumber_eq_alternating_trace hP g]
  exact ArtinAllFieldsProofs.LefschetzHomotopyBaseChange.core I hP.bounded u hq f g H t ht s h

end ArtinAllFields.Tr
