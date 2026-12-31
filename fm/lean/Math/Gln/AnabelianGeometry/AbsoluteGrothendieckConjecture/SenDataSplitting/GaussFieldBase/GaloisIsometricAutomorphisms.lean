import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.AutomorphismExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.Isometry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension
import Mathlib.FieldTheory.Galois.Profinite

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] (H : Subfield CC)

abbrev relativeAlgebraicClosure : IntermediateField H CC := algebraicClosure H CC

instance instIsGaloisRelativeAlgebraicClosure : IsGalois H (relativeAlgebraicClosure H) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩

def isometricAutToAlgEquiv : isometricAutFixing H →* (CC ≃ₐ[H] CC) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ.1) (fun a => σ.2.2 a a.2)
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

def isometricAutRestrict : isometricAutFixing H →* (relativeAlgebraicClosure H ≃ₐ[H] relativeAlgebraicClosure H) :=
  (AlgEquiv.restrictNormalHom (relativeAlgebraicClosure H)).comp (isometricAutToAlgEquiv H)

theorem isometricAutRestrict_apply (σ : isometricAutFixing H) (x : relativeAlgebraicClosure H) : ((isometricAutRestrict H σ x : relativeAlgebraicClosure H) : CC) = σ.1 x :=
  AlgEquiv.restrictNormalHom_apply (relativeAlgebraicClosure H) _ x

theorem dense_relativeAlgebraicClosure (hD : closure {s : CC | isAlgebraicOverSubfield H s} = Set.univ) :
    Dense (relativeAlgebraicClosure H : Set CC) := by
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)
  rw [← hD]
  refine closure_mono fun s hs => ?_
  exact mem_algebraicClosure_iff.2 (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield H s hs)

theorem continuous_isometricAut (σ : isometricAutFixing H) : Continuous σ.1 :=
  (AddMonoidHomClass.isometry_of_norm σ.1 σ.2.1).continuous

theorem isometricAutRestrict_injective (hD : closure {s : CC | isAlgebraicOverSubfield H s} = Set.univ) :
    Function.Injective (isometricAutRestrict H) := by
  intro σ τ h
  have h1 : ∀ x ∈ (relativeAlgebraicClosure H : Set CC), σ.1 x = τ.1 x := fun x hx => by
    have h2 := congrArg (fun g => ((g ⟨x, hx⟩ : relativeAlgebraicClosure H) : CC)) h
    simpa only [isometricAutRestrict_apply] using h2
  have h2 : (σ.1 : CC → CC) = τ.1 :=
    Continuous.ext_on (dense_relativeAlgebraicClosure H hD) (continuous_isometricAut H σ) (continuous_isometricAut H τ) h1
  exact Subtype.ext (RingEquiv.ext (congrFun h2))

theorem norm_algEquiv_relativeAlgebraicClosure (x0 : CC) (hx : x0 ∈ H) (h1 : 1 < ‖x0‖) (hcl : IsClosed (H : Set CC))
    (e : relativeAlgebraicClosure H ≃ₐ[H] relativeAlgebraicClosure H) (z : relativeAlgebraicClosure H) : ‖((e z : relativeAlgebraicClosure H) : CC)‖ = ‖(z : CC)‖ := by
  let : NontriviallyNormedField H := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.subfieldNontriviallyNormedField₂ H x0 hx h1
  have : CompleteSpace H := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.completeSpace_subfield_of_isClosed H hcl
  have : IsUltrametricDist H := IsUltrametricDist.subtype _
  let φ : relativeAlgebraicClosure H →+* CC := (algebraMap (relativeAlgebraicClosure H) CC).comp e.toRingEquiv.toRingHom
  have h2 := spectralNorm_unique_field_norm_ext (K := H) (L := relativeAlgebraicClosure H)
    (f := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.ringHomPullbackAbsValue φ) (fun x => ?_) z
  have h3 := spectralNorm_unique_field_norm_ext (K := H) (L := relativeAlgebraicClosure H)
    (f := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.ringHomPullbackAbsValue (algebraMap (relativeAlgebraicClosure H) CC)) (fun x => ?_) z
  · rw [AbsoluteGrothendieck.LeafBundles.TraceDecomposition.ringHomPullbackAbsValue_apply] at h2 h3
    exact h2.trans h3.symm
  · rw [AbsoluteGrothendieck.LeafBundles.TraceDecomposition.ringHomPullbackAbsValue_apply]; rfl
  · rw [AbsoluteGrothendieck.LeafBundles.TraceDecomposition.ringHomPullbackAbsValue_apply]
    show ‖((e (algebraMap H (relativeAlgebraicClosure H) x) : relativeAlgebraicClosure H) : CC)‖ = ‖x‖
    rw [e.commutes]; rfl

theorem isometricAutRestrict_surjective (x0 : CC) (hx : x0 ∈ H) (h1 : 1 < ‖x0‖) (hcl : IsClosed (H : Set CC))
    (hD : closure {s : CC | isAlgebraicOverSubfield H s} = Set.univ) : Function.Surjective (isometricAutRestrict H) := by
  intro e
  let L : Subfield CC := (relativeAlgebraicClosure H).toSubfield
  let ρ : L ≃+* L := e.toRingEquiv
  have hρ : ∀ z : L, ‖((ρ z : L) : CC)‖ = ‖(z : CC)‖ := fun z => norm_algEquiv_relativeAlgebraicClosure H x0 hx h1 hcl e z
  obtain ⟨τ, hτn, hτ⟩ := exists_isometric_extension_topologicalClosure L ρ hρ
  have hmem : ∀ x : CC, x ∈ L.topologicalClosure := fun x => by
    show x ∈ closure (relativeAlgebraicClosure H : Set CC)
    rw [(dense_relativeAlgebraicClosure H hD).closure_eq]; trivial
  have hM : (⊤ : Subfield CC) ≤ L.topologicalClosure := fun x _ => hmem x
  let φ : CC →+* CC := L.topologicalClosure.subtype.comp
    (τ.toRingHom.comp ((Subfield.inclusion hM).comp Subfield.topEquiv.symm.toRingHom))
  have hφ : ∀ x, φ x = ((τ ⟨x, hmem x⟩ : L.topologicalClosure) : CC) := fun x => rfl
  have hsurj : Function.Surjective φ := fun y => by
    refine ⟨((τ.symm ⟨y, hmem y⟩ : L.topologicalClosure) : CC), ?_⟩
    rw [hφ]
    show ((τ (τ.symm ⟨y, hmem y⟩) : L.topologicalClosure) : CC) = y
    rw [RingEquiv.apply_symm_apply]
  let σ : CC ≃+* CC := RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
  have hσ : ∀ x, σ x = ((τ ⟨x, hmem x⟩ : L.topologicalClosure) : CC) := fun x => rfl
  have hσL : ∀ z : L, σ z = ((ρ z : L) : CC) := fun z => by
    rw [hσ]; exact hτ z
  have hfix : ∀ a ∈ H, σ a = a := fun a ha => by
    have haL : a ∈ L := (relativeAlgebraicClosure H).algebraMap_mem ⟨a, ha⟩
    rw [hσL ⟨a, haL⟩]
    show ((e (algebraMap H (relativeAlgebraicClosure H) ⟨a, ha⟩) : relativeAlgebraicClosure H) : CC) = a
    rw [e.commutes]; rfl
  refine ⟨⟨σ, fun x => by rw [hσ]; exact hτn _, hfix⟩, ?_⟩
  refine AlgEquiv.ext fun z => Subtype.ext ?_
  rw [isometricAutRestrict_apply]
  exact hσL z

end

end AbsoluteGrothendieck.W71.GaussFieldBase
