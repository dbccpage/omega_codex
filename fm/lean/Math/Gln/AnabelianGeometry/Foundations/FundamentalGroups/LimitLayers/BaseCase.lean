import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

theorem fdeg_algEquiv_apply {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (e : F ≃ₐ[K] F') (f : F) : functionDegree₂ K F' (e f) = functionDegree₂ K F f := by
  unfold functionDegree₂
  let K0 := IntermediateField.adjoin K ({f} : Set F)
  have hE : IntermediateField.adjoin K ({e f} : Set F') = K0.map (e : F →ₐ[K] F') := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [hE]
  exact (Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K0 (e : F →ₐ[K] F')).toRingEquiv
    e.toRingEquiv (by ext a; rfl)).symm

theorem frattiniLayerField_zero (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
    (S : Set (HPlace K F)) : FrattiniLayerField K F E l 0 S = ⊥ := by
  haveI : IsGalois F (twT K F E l S) := tower_isGalois K F E l S
  show IntermediateField.fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l 0) = ⊥
  rw [show FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l 0 = ⊤ from rfl]
  exact InfiniteGalois.fixedField_bot

theorem mdeg_zero_algebraMap_eq_fdeg (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
    (S : Set (HPlace K F)) (f : F) :
    layerDegree₂ K F E l 0 S (algebraMap F (twT K F E l S) f) = functionDegree₂ K F f := by
  have hM := frattiniLayerField_zero K F E l S
  unfold layerDegree₂
  have hmem : algebraMap F (twT K F E l S) f ∈ FrattiniLayerField K F E l 0 S := by
    rw [hM]; exact IntermediateField.algebraMap_mem _ f
  rw [dif_pos hmem]
  letI : Algebra K (FrattiniLayerField K F E l 0 S) := ((algebraMap F (FrattiniLayerField K F E l 0 S)).comp (algebraMap K F)).toAlgebra
  let e0 : F ≃ₐ[F] FrattiniLayerField K F E l 0 S :=
    (IntermediateField.botEquiv F (twT K F E l S)).symm.trans (IntermediateField.equivOfEq hM.symm)
  let e : F ≃ₐ[K] FrattiniLayerField K F E l 0 S := AlgEquiv.ofRingEquiv (f := e0.toRingEquiv) (fun c => by
    show e0 (algebraMap K F c) = algebraMap F _ (algebraMap K F c)
    exact e0.commutes _)
  have he : e f = ⟨algebraMap F (twT K F E l S) f, hmem⟩ := by
    apply Subtype.ext; apply Subtype.ext
    show ((((IntermediateField.botEquiv F (twT K F E l S)).symm f : (⊥ : IntermediateField F (twT K F E l S))) : twT K F E l S) : E) = _
    rw [IntermediateField.botEquiv_symm]; rfl
  rw [← he]
  exact fdeg_algEquiv_apply e f

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem algebraMap_ultraproduct_mk (f : ∀ i, L i) :
    algebraMap (UP U L) (UP U A) (mk U f) = mk U (fun i => algebraMap (L i) (A i) (f i)) := rfl

theorem limitLayerGermsBase_holds : LimitLayerGermsBase (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J hJ s P _hP
  have hR : Set.range iota = BoundedDegreeClasses (k := k) U := hyp.2.2.2.2.2.2.2.2.2.1
  ext x
  constructor
  · rintro ⟨y, ⟨h, hy⟩, rfl⟩
    rw [frattiniLayerField_zero] at hy
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hy
    have hy' : y = algebraMap Sf As z := (congrArg Subtype.val hz).symm
    subst hy'
    rw [hJ z]
    have hz' : iota z ∈ BoundedDegreeClasses (k := k) U := hR ▸ ⟨z, rfl⟩
    obtain ⟨f, hf, N, hN⟩ := hz'
    refine ⟨fun i => algebraMap (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (f i),
      Filter.Eventually.of_forall fun i => ?_, ⟨N, ?_⟩, ?_⟩
    · rw [frattiniLayerField_zero]; exact IntermediateField.algebraMap_mem _ _
    · filter_upwards [hN] with i hi
      rw [mdeg_zero_algebraMap_eq_fdeg]; exact hi
    · rw [← hf]; rfl
  · rintro ⟨yi, hmem, ⟨N, hN⟩, rfl⟩
    classical
    let f : ∀ i, L i := fun i =>
      if h : yi i ∈ (⊥ : IntermediateField (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))))
      then (IntermediateField.mem_bot.mp h).choose else 0
    have hf : ∀ᶠ i in (U : Filter ℕ),
        algebraMap (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (f i) = yi i := by
      filter_upwards [hmem] with i hi
      rw [frattiniLayerField_zero] at hi
      simp only [f, dif_pos hi]
      exact (IntermediateField.mem_bot.mp hi).choose_spec
    have hLs : mk U f ∈ BoundedDegreeClasses (k := k) U := ⟨f, rfl, N, by
      filter_upwards [hf, hN] with i h1 h2
      rw [← h1, mdeg_zero_algebraMap_eq_fdeg] at h2; exact h2⟩
    rw [← hR] at hLs
    obtain ⟨z, hz⟩ := hLs
    refine ⟨algebraMap Sf As z, ⟨IntermediateField.algebraMap_mem _ z, ?_⟩, ?_⟩
    · rw [frattiniLayerField_zero]; exact IntermediateField.mem_bot.mpr ⟨z, rfl⟩
    · rw [hJ z, hz, algebraMap_ultraproduct_mk]
      apply Ideal.Quotient.eq.mpr
      show ∀ᶠ i in (U : Filter ℕ), _ = _
      filter_upwards [hf] with i hi
      rw [Pi.sub_apply, ← hi]
      exact sub_self _

end UltralimitFunctionField
end G
end PadicSections
