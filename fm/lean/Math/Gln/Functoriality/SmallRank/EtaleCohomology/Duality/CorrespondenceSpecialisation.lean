import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable (Λ : Type) [Field Λ] (l : ℕ)
def StU : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X U : SmallScheme₂⦄ (f : X ⟶ Sp κ), IsProj f →
  ∀ (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ) [SmoothOfRelativeDimension n (j ≫ f)] (T : Set U), IsClosed T →
  ∀ (t : ℕ) (m : ℤ), TrLe (j ≫ f) T t → 2 * t + m < 2 * n → ∀ (P : D Λ U), Bd P →
  (∀ x : GPt U, x.pt ∈ T → ((derivedEtalePullback Λ x.x).obj P).IsLE m) → ∀ (τ : DerivedArrowOver (𝟙 U) 0 (done Λ U) P)
  ⦃V : SmallScheme₂⦄ (v : V ⟶ U) [IsOpenImmersion v], Set.range v = Tᶜ → (DerivedArrowOver.u v).comp τ v 0 = 0 → τ = 0
def CohomologySurjectiveOntoGenericFibre : Prop := ∀ (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] (ψ : R →+* K), Function.Injective ψ → (l : K) ≠ 0 →
  ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp R), IsProj f → ∀ (B : D Λ X), IsConstructibleComplex B → ∃ r : R, r ≠ 0 ∧
  ∀ (O : Type) [CommRing O] [Algebra O K] [Trait O K] (ρ : R →+* O), (algebraMap O K).comp ρ = ψ → IsUnit (ρ r) →
  ∀ ⦃XO XK : SmallScheme₂⦄ (a : XO ⟶ X) (fO : XO ⟶ Sp O), IsPullback a fO f (specMapOfRingHom₂ ρ) →
  ∀ (g : XK ⟶ XO) (fK : XK ⟶ Sp K), IsPullback g fK fO (specMapOfRingHom₂ (algebraMap O K)) →
  ∀ n : ℤ, Function.Surjective fun c : PullbackHypercohomologyAlong B a n => c.res g (g ≫ a)
def StS : Prop := ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [IsAlgClosed K] (ψ : R →+* K), Function.Injective ψ →
  (l : K) ≠ 0 → ∀ ⦃X U : SmallScheme₂⦄ (f : X ⟶ Sp R), IsProj f → ∀ (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ)
  [SmoothOfRelativeDimension n (j ≫ f)], ∃ r : R, r ≠ 0 ∧
  ∀ (O : Type) [CommRing O] [Algebra O K] [Trait O K] (ρ : R →+* O), (algebraMap O K).comp ρ = ψ → IsUnit (ρ r) →
  ∀ ⦃UO UK Us : SmallScheme₂⦄ (a : UO ⟶ U) (fO : UO ⟶ Sp O), IsPullback a fO (j ≫ f) (specMapOfRingHom₂ ρ) →
  ∀ (g : UK ⟶ UO) (fK : UK ⟶ Sp K), IsPullback g fK fO (specMapOfRingHom₂ (algebraMap O K)) →
  ∀ (i : Us ⟶ UO) (fs : Us ⟶ Sp (IsLocalRing.ResidueField O)), IsPullback i fs fO (specMapOfRingHom₂ (IsLocalRing.residue O)) →
  IsUnit (l : O) ∧ (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ UK) _).IsPush ∧ ∀ b : ℤ, Function.Injective (puL Λ i b)
def WeakLefschetzInjectivity : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), IsProj f →
  ∀ (Z Y : Set X) (U V : X.Opens), (U : Set X) = (Z ∪ Y)ᶜ → (V : Set X) = Yᶜ → IsAffineOpen V →
  ∀ (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ f)], TrLe f V n →
  (∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∈ Z ∩ Y → HasContractingEndomorphismAt l Z Y (x (IsLocalRing.closedPoint κ))) →
  ∀ ⦃X₀ : SmallScheme₂⦄ (j : X₀ ⟶ X) [IsOpenImmersion j], Set.range j = Zᶜ →
  ∀ ⦃Y₀ : SmallScheme₂⦄ (i : Y₀ ⟶ X₀) [IsClosedImmersion i], Set.range i = j ⁻¹' Y → ∀ b : ℤ, b < n → Function.Injective (puL Λ i b)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable (Λ : Type) [Field Λ] (l : ℕ)
def LocalRingGenericCohomology : Prop := ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [IsAlgClosed K] (ψ : R →+* K),
  Function.Injective ψ → IsUnit (l : R) → (∃ ζ : R, Prim l ζ) →
  ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp R), IsProj f → ∀ (B : D Λ X), IsConstructibleComplex B → ∃ r : R, r ≠ 0 ∧
  ∀ (O : Type) [CommRing O] [Algebra O K] [Trait O K] (ρ : R →+* O), (algebraMap O K).comp ρ = ψ → IsUnit (ρ r) →
  ∀ ⦃XO XK : SmallScheme₂⦄ (a : XO ⟶ X) (fO : XO ⟶ Sp O), IsPullback a fO f (specMapOfRingHom₂ ρ) →
  ∀ (g : XK ⟶ XO) (fK : XK ⟶ Sp K), IsPullback g fK fO (specMapOfRingHom₂ (algebraMap O K)) →
  ∀ n : ℤ, Function.Bijective fun c : PullbackHypercohomologyAlong B a n => c.res g (g ≫ a)
def StSc : Prop := ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [IsAlgClosed K] (ψ : R →+* K),
  Function.Injective ψ → IsUnit (l : R) → (∃ ζ : R, Prim l ζ) →
  ∀ ⦃X U : SmallScheme₂⦄ (f : X ⟶ Sp R), IsProj f → ∀ (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ)
  [SmoothOfRelativeDimension n (j ≫ f)], ∃ r : R, r ≠ 0 ∧
  ∀ (O : Type) [CommRing O] [Algebra O K] [Trait O K] (ρ : R →+* O), (algebraMap O K).comp ρ = ψ → IsUnit (ρ r) →
  ∀ ⦃UO Us : SmallScheme₂⦄ (a : UO ⟶ U) (fO : UO ⟶ Sp O), IsPullback a fO (j ≫ f) (specMapOfRingHom₂ ρ) →
  ∀ (i : Us ⟶ UO) (fs : Us ⟶ Sp (IsLocalRing.ResidueField O)), IsPullback i fs fO (specMapOfRingHom₂ (IsLocalRing.residue O)) →
  ∀ C : Set Us, IsClopen C → ∃ C' : Set UO, IsClopen C' ∧ i ⁻¹' C' = C
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TopologicalSpace
noncomputable section
namespace EtaleDuality
namespace TranscendenceDegreeSpecialization
theorem trdeg_le {κ R Ω L : Type} [Field κ] [CommRing R] [Field Ω] [Field L] [Algebra κ Ω] [Algebra κ L]
    (i : κ →+* R) (π : R →+* Ω) (φ : R →+* L) (hπ : Function.Surjective π)
    (hi : π.comp i = algebraMap κ Ω) (hφ : φ.comp i = algebraMap κ L)
    (hk : RingHom.ker φ ≤ RingHom.ker π) : Algebra.trdeg κ Ω ≤ Algebra.trdeg κ L := by
  let _ : Algebra κ R := i.toAlgebra
  let πa : R →ₐ[κ] Ω := { π with commutes' := fun r => RingHom.congr_fun hi r }
  let φa : R →ₐ[κ] L := { φ with commutes' := fun r => RingHom.congr_fun hφ r }
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ Ω
  choose r hr using fun y : s => hπ (y : Ω)
  have hind : AlgebraicIndependent κ (fun y : s => φa (r y)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    have h1 : φa (MvPolynomial.aeval r p) = 0 := by
      rw [MvPolynomial.comp_aeval_apply]; exact hp
    have h2 : πa (MvPolynomial.aeval r p) = 0 := hk h1
    rw [MvPolynomial.comp_aeval_apply] at h2
    have h3 : (fun y : s => πa (r y)) = ((↑) : s → Ω) := funext hr
    rw [h3] at h2
    exact (algebraicIndependent_iff.1 hs.1) p h2
  rw [← hs.cardinalMk_eq_trdeg]
  exact hind.cardinalMk_le_trdeg
theorem spec_trdeg {X : SmallScheme₂} {κ Ω L : Type} [Field κ] [Field Ω] [Field L] [Algebra κ Ω] [Algebra κ L]
    (f : X ⟶ Sp κ) (a : Sp Ω ⟶ X) (b : Sp L ⟶ X) (ha : a ≫ f = specMapOfRingHom₂ (algebraMap κ Ω))
    (hb : b ≫ f = specMapOfRingHom₂ (algebraMap κ L)) [SurjectiveOnStalks a]
    (h : b (IsLocalRing.closedPoint L) ⤳ a (IsLocalRing.closedPoint Ω)) :
    Algebra.trdeg κ Ω ≤ Algebra.trdeg κ L := by
  let i : CommRingCat.of κ ⟶ X.presheaf.stalk (a (IsLocalRing.closedPoint Ω)) :=
    Spec.preimage (X.fromSpecStalk _ ≫ f)
  let π : X.presheaf.stalk (a (IsLocalRing.closedPoint Ω)) ⟶ CommRingCat.of Ω := Scheme.stalkClosedPointTo a
  let φ : X.presheaf.stalk (a (IsLocalRing.closedPoint Ω)) ⟶ CommRingCat.of L :=
    X.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo b
  have e1 : Spec.map π ≫ X.fromSpecStalk _ = a := Scheme.Spec_stalkClosedPointTo_fromSpecStalk a
  have e2 : Spec.map φ ≫ X.fromSpecStalk _ = b := by
    simp only [φ, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk b
  have e0 : Spec.map i = X.fromSpecStalk _ ≫ f := Spec.map_preimage _
  have hi : i ≫ π = CommRingCat.ofHom (algebraMap κ Ω) := Spec.map_injective (by
    rw [Spec.map_comp, e0, ← Category.assoc, e1, ha])
  have hφ : i ≫ φ = CommRingCat.ofHom (algebraMap κ L) := Spec.map_injective (by
    rw [Spec.map_comp, e0, ← Category.assoc, e2, hb])
  have hs : Function.Surjective π.hom := by
    have h1 := a.stalkMap_surjective (IsLocalRing.closedPoint Ω)
    have h2 := (stalkClosedPointIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv.surjective
    exact h2.comp h1
  refine trdeg_le i.hom π.hom φ.hom hs (congrArg CommRingCat.Hom.hom hi) (congrArg CommRingCat.Hom.hom hφ) ?_
  have hm : (RingHom.ker π.hom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hs
  rw [IsLocalRing.eq_maximalIdeal hm]
  exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
theorem exists_spec {X U : SmallScheme₂} [IsLocallyNoetherian X] (j : U ⟶ X) [IsOpenImmersion j] {T0 : Set U}
    (hT : IsClosed T0) {z : X} (hz : z ∈ closure (j '' T0)) : ∃ u ∈ T0, j u ⤳ z := by
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have : NoetherianSpace (W : Set X) := noetherianSpace_of_isAffineOpen W hW
  let A : Set (W : Set X) := Subtype.val ⁻¹' (j '' T0)
  have hzA : (⟨z, hzW⟩ : (W : Set X)) ∈ closure A := by
    rw [closure_subtype, mem_closure_iff]
    intro o ho hzo
    obtain ⟨y, ⟨hyo, hyW⟩, hyT⟩ := mem_closure_iff.1 hz (o ∩ W) (ho.inter W.isOpen) ⟨hzo, hzW⟩
    exact ⟨y, hyo, ⟨y, hyW⟩, hyT, rfl⟩
  obtain ⟨S, hSf, hSc, hSi, hSe⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := A))
  have hB : IsClosed (⋃ Z ∈ {Z ∈ S | (Z ∩ A).Nonempty}, Z) :=
    (hSf.subset (Set.sep_subset _ _)).isClosed_biUnion fun Z hZ => hSc Z hZ.1
  have hAB : A ⊆ ⋃ Z ∈ {Z ∈ S | (Z ∩ A).Nonempty}, Z := by
    intro w hw
    have : w ∈ ⋃₀ S := hSe ▸ subset_closure hw
    obtain ⟨Z, hZ, hwZ⟩ := this
    exact Set.mem_biUnion (⟨hZ, w, hwZ, hw⟩ : Z ∈ {Z ∈ S | (Z ∩ A).Nonempty}) hwZ
  have hz2 := closure_minimal hAB hB hzA
  obtain ⟨Z, ⟨hZS, w, hwZ, hwA⟩, hzZ⟩ := Set.mem_iUnion₂.1 hz2
  have hZA : Z ⊆ closure A := hSe ▸ Set.subset_sUnion_of_mem hZS
  have hirr : IsIrreducible (Subtype.val '' Z : Set X) := (hSi Z hZS).image _ continuous_subtype_val.continuousOn
  have hg := hirr.isGenericPoint_genericPoint_closure
  have hrange : IsOpen (Set.range j) := j.isOpenEmbedding.isOpen_range
  obtain ⟨u, hu⟩ : hirr.genericPoint ∈ Set.range j := by
    rw [hg.mem_open_set_iff hrange]
    obtain ⟨u, -, hu⟩ := hwA
    exact ⟨w.1, subset_closure ⟨w, hwZ, rfl⟩, u, hu⟩
  have hcl : closure (Subtype.val '' Z : Set X) ⊆ closure (j '' T0) := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨y, hy, rfl⟩
    have h1 : y ∈ closure A := hZA hy
    rw [closure_subtype] at h1
    exact closure_mono (Set.image_preimage_subset _ _) h1
  have hu' : u ∈ T0 := by
    have h1 : u ∈ closure T0 := by
      rw [j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
      change j u ∈ closure (j '' T0)
      rw [hu]; exact hcl hg.mem
    rwa [hT.closure_eq] at h1
  exact ⟨u, hu', hu ▸ hg.specializes (subset_closure ⟨_, hzZ, rfl⟩)⟩
end TranscendenceDegreeSpecialization
open TranscendenceDegreeSpecialization
theorem trCl {κ : Type} [Field κ] {X U : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (j : U ⟶ X)
    [IsOpenImmersion j] {T0 : Set U} (hT : IsClosed T0) (t : ℕ) (h : TrLe (j ≫ f) T0 t) :
    TrLe f (closure (j '' T0)) t := by
  intro Ω _ _ x hx hpre hr
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨u, hu, hs⟩ := exists_spec j hT (hr ⟨IsLocalRing.closedPoint Ω, rfl⟩)
  let g : CommRingCat.of κ ⟶ U.residueField u := Spec.preimage (U.fromSpecResidueField u ≫ j ≫ f)
  let _ : Algebra κ (U.residueField u) := g.hom.toAlgebra
  have hy : U.fromSpecResidueField u ≫ j ≫ f = specMapOfRingHom₂ (algebraMap κ (U.residueField u)) := (Spec.map_preimage _).symm
  have h1 := h (U.residueField u) (U.fromSpecResidueField u) hy inferInstance
    (by rw [Scheme.range_fromSpecResidueField]; exact Set.singleton_subset_iff.2 hu)
  refine le_trans (spec_trdeg (L := U.residueField u) f x (U.fromSpecResidueField u ≫ j) hx
    ((Category.assoc _ _ _).trans hy) ?_) h1
  have e : (U.fromSpecResidueField u ≫ j) (IsLocalRing.closedPoint (U.residueField u)) = j u := by
    exact congrArg j (Scheme.fromSpecResidueField_apply (X := U) u _)
  rw [e]; exact hs
end EtaleDuality
end
end
