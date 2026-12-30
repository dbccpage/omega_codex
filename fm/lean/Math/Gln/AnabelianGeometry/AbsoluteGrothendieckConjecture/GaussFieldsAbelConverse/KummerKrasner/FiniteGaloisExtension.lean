import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

section Gal

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_finite_galois_containing_finset₂ (K : Subfield CC) (T : Finset CC) (hT : finsetAlgebraicOver K T) :
    ∃ N : IntermediateField K CC, FiniteDimensional K N ∧ IsGalois K N ∧ ∀ s ∈ T, s ∈ N := by
  classical
  have hint : ∀ s ∈ T, IsIntegral K s := fun s hs => isAlgebraicOverSubfield_iff_isIntegral.1 (hT s hs)
  set q : K[X] := ∏ s ∈ T.attach, minpoly K (s : CC) with hq
  have hq0 : q ≠ 0 :=
    (Polynomial.monic_prod_of_monic T.attach (fun s : {x // x ∈ T} => minpoly K (s : CC))
      fun s _ => minpoly.monic (hint s.1 s.2)).ne_zero
  set N := IntermediateField.adjoin K (q.rootSet CC)
  have hspl : IsSplittingField K N q :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfin : FiniteDimensional K N := IsSplittingField.finiteDimensional N q
  have hnor : Normal K N := Normal.of_isSplittingField q
  have hgal : IsGalois K N := isGalois_iff.2 ⟨inferInstance, hnor⟩
  refine ⟨N, hfin, hgal, fun s hs => IntermediateField.subset_adjoin K _ ?_⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hq0, ?_⟩
  rw [hq, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨s, hs⟩) (minpoly.aeval K s)

def algEquivOfFixingSubfield (K : Subfield CC) (σ : CC ≃+* CC) (h : ∀ a ∈ K, σ a = a) : CC ≃ₐ[K] CC :=
  AlgEquiv.ofRingEquiv (f := σ) fun x => h x x.2

def restrictIsometricAutNormal (K : Subfield CC) (N : IntermediateField K CC) [Normal K N] (σ : isometricAutFixing K) :
    N ≃ₐ[K] N :=
  (algEquivOfFixingSubfield K σ.1 σ.2.2).restrictNormal N

theorem coe_restrictIsometricAutNormal_apply (K : Subfield CC) (N : IntermediateField K CC) [Normal K N]
    (σ : isometricAutFixing K) (z : N) : ((restrictIsometricAutNormal K N σ z : N) : CC) = σ.1 z :=
  AlgEquiv.restrictNormal_commutes (algEquivOfFixingSubfield K σ.1 σ.2.2) N z

end Gal

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_isometricAutFixing_extending (hE : ExtensionStatement) (S : gaussFieldSetting p CC) (N : IntermediateField S.FF CC)
    [FiniteDimensional S.FF N] (τ : N ≃ₐ[S.FF] N) :
    ∃ σ : isometricAutFixing S.FF, ∀ z : N, σ.1 z = ((τ z : N) : CC) := by
  let φ : N.toSubfield →+* CC := (IntermediateField.val N).toRingHom.comp τ.toRingEquiv.toRingHom
  have hKL : S.FF ≤ N.toSubfield := fun a ha => N.algebraMap_mem ⟨a, ha⟩
  have halg : ∀ z ∈ N.toSubfield, isAlgebraicOverSubfield S.FF z := by
    intro z hz
    have h1 : IsIntegral S.FF (⟨z, hz⟩ : N) := Algebra.IsIntegral.isIntegral _
    exact isAlgebraicOverSubfield_iff_isIntegral.2 (h1.map (IsScalarTower.toAlgHom S.FF N CC))
  have hfix : ∀ a : N.toSubfield, (a : CC) ∈ S.FF → φ a = a := by
    intro a ha
    have h1 : (⟨a.1, a.2⟩ : N) = algebraMap S.FF N ⟨a.1, ha⟩ := rfl
    show ((τ ⟨a.1, a.2⟩ : N) : CC) = a.1
    rw [h1, τ.commutes]; rfl
  obtain ⟨σ, hσn, hσ⟩ := hE p CC S.FF S.FF N.toSubfield φ S.norm_p hKL (isClosed_FF S)
    S.dense S.dense halg (fun a ha => by rw [hfix a ha]) (fun b hb => ⟨⟨b, hKL hb⟩, hb, hfix _ hb⟩)
  refine ⟨⟨σ, hσn, fun a ha => ?_⟩, fun z => hσ z⟩
  rw [show a = ((⟨a, hKL ha⟩ : N.toSubfield) : CC) from rfl, hσ]
  exact hfix _ ha

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
