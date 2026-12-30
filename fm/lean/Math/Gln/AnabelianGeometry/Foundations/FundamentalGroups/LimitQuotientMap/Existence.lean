import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.FixedField

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData IntermediateField

theorem isClosed_frat (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (l m : ℕ) : IsClosed (FrattiniFrame.frattiniSeries₂ G l m : Set G) := by
  cases m with
  | zero => rw [FrattiniFrame.frattiniSeries₂]; exact isClosed_univ
  | succ j => rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _

section
variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def LimitLayerGermConditions (J : As →+* UP U A) (X : ∀ i, Set (HPlace (k i) (L i))) (Xs : Set (HPlace (UP U k) Sf)) : Prop :=
  FixedFieldImageEqGerms (k := k) (fun i => twT (k i) (L i) (A i) l (X i))
    (fun i => FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (X i)) l m) (twT (UP U k) Sf As l Xs)
    (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l Xs) l m) J ∧
  ∃ d : ℕ, (∀ᶠ i in (U : Filter ℕ),
      FiniteDimensional (L i) (fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (X i)) l m)) ∧
      Module.finrank (L i) (fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (X i)) l m)) = d) ∧
    Module.finrank Sf (fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l Xs) l m)) = d

theorem exists_limit_frattini_quotient_hom (hs : ∀ i, Function.Surjective (nu i))
    (hk : ∀ i, (nu i).ker = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m)
    (hio : Set.range iota = BoundedDegreeClasses (k := k) U) (J : As →+* UP U A) (hJ : IsEmb Sf iota As J)
    (hP : LimitLayerGermConditions (l := l) (m := m) Sf As J (fun i => Set.range fun c => S c i) (Sst S Sf pl)) :
    ∃ nuL, IsLimNu (m := m) S nu Sf iota pl As J nuL := by
  obtain ⟨hI, hd⟩ := hP
  haveI : ∀ i, IsGalois (L i) (twT (k i) (L i) (A i) l (Set.range fun c => S c i)) :=
    fun i => isGalois_tower_field _ _ _ l _
  haveI : IsGalois Sf (twT (UP U k) Sf As l (Sst S Sf pl)) := isGalois_tower_field _ _ _ l _
  obtain ⟨nuL, h1, h2, h3⟩ := limit_galois_hom_of_closed_normal_subgroup
    (T := fun i => twT (k i) (L i) (A i) l (Set.range fun c => S c i))
    (Hs := fun i => FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m)
    (fun i => isClosed_frat _ l m) nu hs hk
    (Hst := FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl)) l m)
    (isClosed_frat _ l m) hI (io := iota) hJ hio hd
  exact ⟨nuL, hJ, h1, h2, h3⟩

theorem labels_fin_zero_eq_range {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ} (S : Fin n → HPlace K F)
    (P : Fin 0 → HPlace K F) : FrattiniFrame.labelledPlaces S P = Set.range S := by
  simp [FrattiniFrame.labelledPlaces, Set.range_eq_empty]

theorem limitQuotientMap_of_limitPlaceSetCompatibility (J : As →+* UP U A) (P : Fin 0 → ∀ i, HPlace (k i) (L i))
    (h0 : LimitLayerGermConditions (l := l) (m := m) Sf As J (fun i => FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))
      (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) :
    LimitLayerGermConditions (l := l) (m := m) Sf As J (fun i => Set.range fun c => S c i) (Sst S Sf pl) := by
  have e1 : (fun i => FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) = fun i => Set.range fun c => S c i :=
    funext fun i => labels_fin_zero_eq_range _ _
  have e2 : FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)) = Sst S Sf pl := labels_fin_zero_eq_range _ _
  rw [e1, e2] at h0
  exact h0

theorem limitEmbeddingExistsGeneral_holds : LimitEmbeddingExistsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro h
  obtain ⟨-, -, -, -, -, -, hA, -, -, -, -, -, hAs, hAlg⟩ := h
  have : IsAlgClosed (UP U A) := ultraproductAlgClosed_U1 U A (fun i => (hA i).1)
  letI : Algebra Sf (UP U A) := ((algebraMap (UP U L) (UP U A)).comp iota.toRingHom).toAlgebra
  obtain ⟨φ⟩ : Nonempty (As →ₐ[Sf] UP U A) := IntermediateField.nonempty_algHom_of_adjoin_splits
    (fun x _ ↦ ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩)
    (IntermediateField.adjoin_univ Sf As)
  refine ⟨φ.toRingHom, fun x => ?_⟩
  show φ (algebraMap Sf As x) = _
  rw [AlgHom.commutes]
  rfl

theorem limitEmbeddingExists_holds : LimitEmbeddingExists (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h7⟩ := h
  exact limitEmbeddingExistsGeneral_holds S nu ze Sf iota pl As ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem limitQuotientMapExistsGeneral_of_layerEqGerms (hL0 : LimitLayerEqGermsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitQuotientMapExistsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro h J hJ
  have h0 := hL0 h J hJ 0 (fun a => a.elim0) (fun _ => ⟨fun a => a.elim0, fun a => a.elim0⟩) m
  obtain ⟨-, -, -, -, -, -, -, hS, hio, -⟩ := h
  refine exists_limit_frattini_quotient_hom S nu Sf iota pl As (fun i => (hS i).2.2.1) (fun i => (hS i).2.2.2.1) hio J hJ
    (limitQuotientMap_of_limitPlaceSetCompatibility S Sf pl As J (fun a => a.elim0) ?_)
  obtain ⟨hI, d, hd1, hd2, -⟩ := h0
  exact ⟨hI, d, hd1, hd2⟩

theorem limitQuotientMapExists_of_layerEqBoundedGerms (hL0 : LimitLayerEqBoundedGerms (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LEx (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro h J hJ
  have h0 := hL0 h J hJ 0 (fun a => a.elim0) (fun _ => ⟨fun a => a.elim0, fun a => a.elim0⟩) m
  obtain ⟨-, -, -, -, -, -, -, -, hS, hio, -⟩ := h
  refine exists_limit_frattini_quotient_hom S nu Sf iota pl As (fun i => (hS i).2.2.1) (fun i => (hS i).2.2.2.1) hio J hJ
    (limitQuotientMap_of_limitPlaceSetCompatibility S Sf pl As J (fun a => a.elim0) ?_)
  obtain ⟨hI, d, hd1, hd2, -⟩ := h0
  exact ⟨hI, d, hd1, hd2⟩

end

end UltralimitFunctionField
end G
end PadicSections
