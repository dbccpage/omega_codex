import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.CohomologyPart
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DegreeDecomposition.DoubleCosetProducts
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.ConvolutionOperator
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.TranslationAveraging
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.GaloisOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorSign
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)
open ArtinGaloisProofs.LocalLevelHeckeOperator (IsPlaceOutsideP TameLocalLevelSubgroup adelicRestrictToPlaces localComponent_adelicRestrictToPlaces)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {U : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
  {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}

abbrev adjacentDegreeEndPair (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) :
    Module.End ℂ (HcV D U σ (D.β + 1)) × Module.End ℂ (HcV D U σ D.β) :=
  (CohomologyEndomorphism₂ D U σ φ (D.β + 1), CohomologyEndomorphism₂ D U σ φ D.β)

theorem hecke_adjacentDegreeEndPair_mem_adjoin (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S)
    (hone : ∀ w ∈ S, ∀ g φ, IsDoubleCosetHeckeOperator₃ D U σ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) φ → adjacentDegreeEndPair D U σ φ ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A))
    (T : Finset (RamanujanSelberg.Pl D.K)) (hT : ↑T ⊆ S) : ∀ (t : FiniteAdelicGL₁₁ D), (∀ w ∉ T, atW D w t = 1) →
      ∀ φ, IsDoubleCosetHeckeOperator₃ D U σ t φ → adjacentDegreeEndPair D U σ φ ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A) := by
  induction T using Finset.induction_on with
  | empty =>
    intro t ht φ hφ
    have h1 : t ∈ U := by
      have e : t = 1 := ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w => by rw [ht w (by simp), map_one]
      subst e
      exact U.one_mem
    rw [show adjacentDegreeEndPair D U σ φ = 1 from Prod.ext (LinearMap.ext (ArtinGaloisProofs.DoubleCosetDisjointPlaces.cohomologyEnd_apply_of_mem_level h1 hφ _))
      (LinearMap.ext (ArtinGaloisProofs.DoubleCosetDisjointPlaces.cohomologyEnd_apply_of_mem_level h1 hφ _))]
    exact one_mem _
  | insert w T hw ih =>
    intro t ht φ hφ
    let t1 : FiniteAdelicGL₁₁ D := ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w t)
    have h1 : ∀ v, v ≠ w → atW D v t1 = 1 := fun v hv => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hv _
    have hs : atW D w t1 = atW D w t := ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w) _
    have h2 : atW D w (t1⁻¹ * t) = 1 := by rw [map_mul, map_inv, hs, inv_mul_cancel]
    obtain ⟨ψ1, hψ1⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL t1
    obtain ⟨ψ2, hψ2⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL (t1⁻¹ * t)
    have h := ArtinGaloisProofs.DoubleCosetDisjointPlaces.isHecke_mul₂ hL w t1 _ h1 h2 hψ1 hψ2
    rw [mul_inv_cancel_left] at h
    rw [ArtinGaloisProofs.DoubleCosetDisjointPlaces.isHecke_unique hφ h,
      show adjacentDegreeEndPair D U σ (ψ2 ≫ ψ1) = adjacentDegreeEndPair D U σ ψ1 * adjacentDegreeEndPair D U σ ψ2 from
        Prod.ext (LinearMap.ext (ArtinGaloisProofs.DoubleCosetDisjointPlaces.cohomologyEnd_comp ψ2 ψ1 _)) (LinearMap.ext (ArtinGaloisProofs.DoubleCosetDisjointPlaces.cohomologyEnd_comp ψ2 ψ1 _))]
    refine mul_mem (hone w (hT (Finset.mem_insert_self w T)) _ _ hψ1)
      (ih (fun v hv => hT (Finset.mem_insert_of_mem hv)) _ (fun v hv => ?_) ψ2 hψ2)
    by_cases hvw : v = w
    · subst hvw; exact h2
    · rw [map_mul, map_inv, h1 v hvw, inv_one, one_mul, ht v (by simp [hv, hvw])]

theorem exists_operator_adjacentDegreeEndPair_mem_adjoin (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) (hloc : ∀ u ∈ LocalLevelProductSet D, u ∈ U)
    (hmask : ∀ u ∈ U, adelicRestrictToPlaces D (IsPlaceOutsideP D) u ∈ LocalLevelProductSet D) (hCS : ∀ w, IsPlaceOutsideP D w → w ∈ S)
    (hone : ∀ w ∈ S, ∀ g φ, IsDoubleCosetHeckeOperator₃ D U σ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) φ → adjacentDegreeEndPair D U σ φ ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A))
    (hh : RamifiedHeckeFunction D c W0) : ∃ ψ, IsHeckeElementOperator D U σ (fun a : c.O => B.iC (a : Ql B.p)) hh ψ ∧
      adjacentDegreeEndPair D U σ ψ ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A) := by
  let ok : Finset (FiniteAdelicGL₁₁ D) → Prop := fun Rs =>
    (∀ x ∈ Rs, hh.h x ≠ 0) ∧ ∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D
  have hcomb : ∀ (ι : Type) (s : Finset ι) (a : ι → ℂ) (φ : ι → (Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ))),
      (∀ q ∈ s, adjacentDegreeEndPair D U σ (φ q) ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A)) → ∃ ψ,
        adjacentDegreeEndPair D U σ ψ ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A) ∧ ∀ F g,
          ((ψ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : FiniteAdelicGL₁₁ D → V) g =
            ∑ q ∈ s, a q • (((φ q).hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : FiniteAdelicGL₁₁ D → V) g := by
    intro ι s a φ hφ
    obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.LatticeCohomologyEigenspace.exists_comb s a φ
    refine ⟨ψ, ?_, fun F g => ?_⟩
    · have : adjacentDegreeEndPair D U σ ψ = ∑ q ∈ s, a q • adjacentDegreeEndPair D U σ (φ q) := by
        refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_) <;>
          simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, LinearMap.sum_apply, LinearMap.smul_apply] <;>
          exact ArtinGaloisProofs.LatticeCohomologyEigenspace.cohomologyMap_sum_smul ψ s a φ hψ _ x
      rw [this]
      exact Subalgebra.sum_mem _ fun q hq => Subalgebra.smul_mem _ (hφ q hq) _
    · rw [hψ F]
      simp only [Submodule.coe_sum, Finset.sum_apply]
      rfl
  by_cases hex : ∃ Rs, ok Rs
  swap
  · obtain ⟨ψ, hψ, -⟩ := hcomb (FiniteAdelicGL₁₁ D) ∅ 0 (fun _ => 𝟙 _) (by simp)
    exact ⟨ψ, fun Rs h1 h2 => absurd ⟨Rs, h1, h2⟩ hex, hψ⟩
  obtain ⟨Rs, hR1, hR2⟩ := hex
  have hsupp : ∀ x ∈ Rs, ∀ w, ¬ IsPlaceOutsideP D w → atW D w x = 1 := fun x hx w hw => hh.supp x (hR1 x hx) w hw
  choose φ hφ using fun x : FiniteAdelicGL₁₁ D => ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL x
  have hinj : ∀ x ∈ Rs, ∀ x' ∈ Rs, (x : FiniteAdelicGL₁₁ D ⧸ U) = (x' : FiniteAdelicGL₁₁ D ⧸ U) → x = x' := by
    intro x hx x' hx' e
    rw [QuotientGroup.eq] at e
    have h1 : adelicRestrictToPlaces D (IsPlaceOutsideP D) (x⁻¹ * x') = x⁻¹ * x' := ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w => by
      rw [localComponent_adelicRestrictToPlaces]
      split_ifs with hw
      · rfl
      · rw [map_mul, map_inv, hsupp x hx w hw, hsupp x' hx' w hw, inv_one, one_mul]
    have h2 := hmask _ e
    rw [h1] at h2
    exact (hR2 x' (hR1 x' hx')).unique ⟨hx, h2⟩ ⟨hx', by rw [inv_mul_cancel]; exact (TameLocalLevelSubgroup D).one_mem⟩
  have horb : ∀ x ∈ Rs, ∀ q ∈ MulAction.orbit U (x : FiniteAdelicGL₁₁ D ⧸ U), ∃ x' ∈ Rs, q = (x' : FiniteAdelicGL₁₁ D ⧸ U) ∧ hh.h x' = hh.h x := by
    rintro x hx _ ⟨u, rfl⟩
    set m := adelicRestrictToPlaces D (IsPlaceOutsideP D) (u : FiniteAdelicGL₁₁ D) with hm
    have hy : hh.h (m * x) = hh.h x := ArtinGaloisProofs.LocalLevelHeckeOperator.h_left D hh (hmask _ u.2) x
    obtain ⟨x', ⟨hx', hx2⟩, -⟩ := hR2 (m * x) (by rw [hy]; exact hR1 x hx)
    refine ⟨x', hx', ?_, ?_⟩
    · show (((u : FiniteAdelicGL₁₁ D) * x : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = _
      have hc : (u : FiniteAdelicGL₁₁ D) * x = m * x * (m⁻¹ * u) := ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w => by
        simp only [map_mul, map_inv, hm, localComponent_adelicRestrictToPlaces]
        split_ifs with hw
        · group
        · rw [hsupp x hx w hw]; group
      rw [QuotientGroup.eq, show ((u : FiniteAdelicGL₁₁ D) * x)⁻¹ * x' = (m⁻¹ * (u : FiniteAdelicGL₁₁ D))⁻¹ * (x'⁻¹ * (m * x))⁻¹ by rw [hc]; group]
      exact mul_mem (inv_mem (mul_mem (inv_mem (hloc _ (hmask _ u.2))) u.2)) (inv_mem (hloc _ hx2))
    · rw [← hy]
      have := hh.binv x' 1 _ (TameLocalLevelSubgroup D).one_mem hx2
      rw [one_mul, mul_inv_cancel_left] at this
      exact this.symm
  let K : FiniteAdelicGL₁₁ D → Finset (FiniteAdelicGL₁₁ D) := fun x => Rs.filter fun x' => (x' : FiniteAdelicGL₁₁ D ⧸ U) ∈ MulAction.orbit U (x : FiniteAdelicGL₁₁ D ⧸ U)
  let s : FiniteAdelicGL₁₁ D → ℂ := fun x => B.iC ((hh.h x : c.O) : Ql B.p)
  obtain ⟨ψ, hψA, hψ⟩ := hcomb (FiniteAdelicGL₁₁ D) Rs (fun x => ((K x).card : ℂ)⁻¹ * s x) φ fun x hx =>
    hecke_adjacentDegreeEndPair_mem_adjoin hL hone (Rs.biUnion fun _ => ((hL.2.1).toFinset.filter fun w => IsPlaceOutsideP D w))
      (fun w hw => by
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_filter] at hw
        obtain ⟨-, -, hw⟩ := hw
        exact hCS w hw.2)
      x (fun w hw => hsupp x hx w fun h => hw (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 (hCS w h), h⟩⟩))
      _ (hφ x)
  refine ⟨ψ, fun Rs' h1 h2 F g => ?_, hψA⟩
  let Φ : FiniteAdelicGL₁₁ D → V := fun x => (F : FiniteAdelicGL₁₁ D → V) (g * x)
  have hΦ : ∀ x y : FiniteAdelicGL₁₁ D, (x : FiniteAdelicGL₁₁ D ⧸ U) = (y : FiniteAdelicGL₁₁ D ⧸ U) → Φ x = Φ y := by
    intro x y e
    rw [QuotientGroup.eq] at e
    have := F.2 _ e (g * x)
    rw [mul_assoc, mul_inv_cancel_left] at this
    exact this.symm
  have hone' : ∀ x ∈ Rs, (((φ x).hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : FiniteAdelicGL₁₁ D → V) g = ∑ x' ∈ K x, Φ x' := by
    intro x hx
    rw [hφ x F g]
    have himg : MulAction.orbit U (x : FiniteAdelicGL₁₁ D ⧸ U) = ↑((K x).image fun x' : FiniteAdelicGL₁₁ D => (x' : FiniteAdelicGL₁₁ D ⧸ U)) := by
      ext q
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, K, Finset.mem_filter]
      constructor
      · intro hq
        obtain ⟨x', hx', rfl, -⟩ := horb x hx q hq
        exact ⟨x', ⟨hx', hq⟩, rfl⟩
      · rintro ⟨x', ⟨-, h⟩, rfl⟩
        exact h
    rw [himg, finsum_mem_coe_finset, Finset.sum_image fun a ha b hb e =>
      hinj a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 e]
    exact Finset.sum_congr rfl fun x' _ => hΦ _ _ (QuotientGroup.out_eq' _)
  have hK : ∀ x ∈ Rs, ∀ x' ∈ K x, K x' = K x ∧ s x' = s x := by
    intro x hx x' hx'
    obtain ⟨hx'R, hx'o⟩ := Finset.mem_filter.1 hx'
    refine ⟨Finset.filter_congr fun y _ => by rw [MulAction.orbit_eq_iff.2 hx'o], ?_⟩
    obtain ⟨z, hz, e, he⟩ := horb x hx _ hx'o
    simp only [s, hinj x' hx'R z hz e, he]
  have hsymm : ∀ x ∈ Rs, ∀ x' ∈ Rs, (x' ∈ K x ↔ x ∈ K x') := by
    intro x hx x' hx'
    simp only [K, Finset.mem_filter, hx, hx', true_and]
    exact MulAction.mem_orbit_symm
  calc _ = ∑ x ∈ Rs, ∑ x' ∈ K x, (((K x).card : ℂ)⁻¹ * s x) • Φ x' := by
        rw [hψ F g]
        exact Finset.sum_congr rfl fun x hx => by rw [hone' x hx, Finset.smul_sum]
    _ = ∑ x' ∈ Rs, ∑ x ∈ K x', (((K x').card : ℂ)⁻¹ * s x') • Φ x' := by
        rw [Finset.sum_comm' (t' := Rs) (s' := K) fun x x' => ⟨fun ⟨hx, hx'⟩ =>
            ⟨(hsymm x hx x' (Finset.mem_filter.1 hx').1).1 hx', (Finset.mem_filter.1 hx').1⟩,
          fun ⟨hx, hx'⟩ => ⟨(Finset.mem_filter.1 hx).1, (hsymm x' hx' x (Finset.mem_filter.1 hx).1).1 hx⟩⟩]
        refine Finset.sum_congr rfl fun x' hx' => Finset.sum_congr rfl fun x hx => ?_
        rw [(hK x' hx' x hx).1, (hK x' hx' x hx).2]
    _ = ∑ x' ∈ Rs, s x' • Φ x' := Finset.sum_congr rfl fun x' hx' => by
        have hne : ((K x').card : ℂ) ≠ 0 := Nat.cast_ne_zero.2
          (Finset.card_ne_zero.2 ⟨x', Finset.mem_filter.2 ⟨hx', MulAction.mem_orbit_self _⟩⟩)
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ hne]
    _ = _ := by
        refine ArtinGaloisProofs.LocalLevelHeckeOperator.sum_reindex D hh ⟨hR1, hR2⟩ ⟨h1, h2⟩ (TameLocalLevelSubgroup D).one_mem (fun x => s x • Φ x)
          (fun x => s x • Φ x) fun x _ x' _ hm => ?_
        rw [one_mul] at hm
        have hs : hh.h x' = hh.h x := by
          have := hh.binv x' 1 _ (TameLocalLevelSubgroup D).one_mem hm
          rw [one_mul, mul_inv_cancel_left] at this
          exact this.symm
        rw [show s x = s x' by simp only [s, hs], hΦ x' x (QuotientGroup.eq.2 (hloc _ hm))]

end ArtinGaloisProofs.GaloisOperatorSign
