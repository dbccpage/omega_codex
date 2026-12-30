import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.NormalFaces.FacesNormal
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.NormalFaces.NormalityAscent
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YNice
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal nonZeroDivisors
open scoped TensorProduct

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']

theorem flat_quotient (F : Ideal R) : Module.Flat (R ⧸ F) (R' ⧸ F.map (algebraMap R R')) := by
  have : IsScalarTower R (R ⧸ F) (R' ⧸ F.map (algebraMap R R')) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : (R ⧸ F) ⊗[R] R' ≃ₗ[R] R' ⧸ F.map (algebraMap R R') :=
    (TensorProduct.comm R _ _).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R' F).symm.toLinearEquiv.restrictScalars R)
  exact Module.Flat.of_linearEquiv (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective).symm

theorem surjective_frobenius_residue (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [IsLocalRing S]
    [PerfectField (ResidueField S)] [CharP (ResidueField S) p] :
    Function.Surjective (frobenius (ResidueField S) p) :=
  surjective_frobenius (ResidueField S) p

theorem charP_of_mem (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S] (h : (p : S) = 0) : CharP S p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 h

variable {p : ℕ} [Fact p.Prime] {I : Ideal R} {n e : ℕ} {t : Fin n → R}

theorem normal_fibre_flat [IsCNL R] [IsCNL R'] [PerfectField (ResidueField R')] (h : IsNice p I t e)
    (hm : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') :
    IsDomain (R' ⧸ (I ⊔ fc p t Finset.univ).map (algebraMap R R')) ∧
      IsIntegrallyClosed (R' ⧸ (I ⊔ fc p t Finset.univ).map (algebraMap R R')) := by
  classical
  set F := I ⊔ fc p t Finset.univ with hF
  obtain ⟨hAd, hAn⟩ := normal_fibre h
  have hFne : F ≠ ⊤ := ne_top h Finset.univ
  have hFm : F ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hFne
  let A := R ⧸ F
  let B := R' ⧸ F.map (algebraMap R R')
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal R').ne_top
    ((Ideal.map_mono hFm).trans hm.le))
  have hA : IsCNL A := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk F) Ideal.Quotient.mk_surjective
  have hB : IsCNL B := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hp : (p : R) ∈ F := Ideal.mem_sup_right (Ideal.subset_span ⟨none, by simp, rfl⟩)
  have hpA : (p : A) = 0 := by rw [← map_natCast (Ideal.Quotient.mk F)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  have hpB : (p : B) = 0 := by rw [← map_natCast (algebraMap A B), hpA, map_zero]
  have := charP_of_mem p hpA
  have := charP_of_mem p hpB
  have : CharP (ResidueField A) p := charP_of_mem p (by rw [← map_natCast (residue A), hpA, map_zero])
  have : CharP (ResidueField B) p := charP_of_mem p (by rw [← map_natCast (residue B), hpB, map_zero])
  have hmA : (maximalIdeal R).map (Ideal.Quotient.mk F) = maximalIdeal A :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmB : (maximalIdeal R').map (Ideal.Quotient.mk (F.map (algebraMap R R'))) = maximalIdeal B :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmAB : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
    rw [← hmA, ← hmB, ← hm, Ideal.map_map, Ideal.map_map]
    congr 1
  have := resFin_of_cut h.cut
  have : Finite (ResidueField R) := by
    have := ResFin.finite p R
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at this
    exact this
  have hlA : IsLocalHom (Ideal.Quotient.mk F) := Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  have hlB : IsLocalHom (Ideal.Quotient.mk (F.map (algebraMap R R'))) := Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  have : Finite (ResidueField A) := Finite.of_surjective (ResidueField.map (Ideal.Quotient.mk F)) fun x => by
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨residue R x, rfl⟩
  have : PerfectField (ResidueField A) := inferInstance
  have : CharP (ResidueField R') p := by
    refine charP_of_mem p ?_
    rw [← map_natCast (residue R'), residue_eq_zero_iff, ← hm, ← map_natCast (algebraMap R R')]
    exact Ideal.mem_map_of_mem _ (hFm hp)
  have hkB : Function.Surjective (frobenius (ResidueField B) p) := fun x => by
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := surjective_frobenius_residue p (residue R' x)
    refine ⟨ResidueField.map (Ideal.Quotient.mk (F.map (algebraMap R R'))) y, ?_⟩
    rw [frobenius_def, ← map_pow, ← frobenius_def, hy]
    rfl
  have : PerfectRing (ResidueField B) p := PerfectRing.ofSurjective _ p hkB
  have : PerfectField (ResidueField B) := PerfectRing.toPerfectField _ p
  have hfA : (frobenius A p).Finite := by simpa using CA.finite_iterateFrobenius p A 1
  have hfB : (frobenius B p).Finite := by simpa using CA.finite_iterateFrobenius p B 1
  have : Module.Flat A B := flat_quotient F
  have hs := relPhi_surjective p hmAB hkB hfB
  have hi := relPhi_injective p hmAB (surjective_frobenius_residue p) hfA hs
  exact normal_of_relPerfect p hi hs hfA

theorem normal_flat [IsCNL R] [IsCNL R'] [PerfectField (ResidueField R')] (h : IsNice p I t e)
    (hm : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (c : Finset (Option (Fin n))) :
    IsDomain (R' ⧸ (I ⊔ fc p t c).map (algebraMap R R')) ∧
      IsIntegrallyClosed (R' ⧸ (I ⊔ fc p t c).map (algebraMap R R')) := by
  classical
  induction hk : (Finset.univ \ c).card generalizing c with
  | zero =>
    obtain rfl : c = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      exact Finset.univ_subset_iff.1 hk
    exact normal_fibre_flat h hm
  | succ k ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ \ c).card)
    have hac : a ∉ c := (Finset.mem_sdiff.1 ha).2
    obtain ⟨hd, hn⟩ := ih (insert a c) (by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem ha, hk]; omega)
    let K := (I ⊔ fc p t c).map (algebraMap R R')
    let x := algebraMap R R' (a.elim (p : R) t)
    let u := Ideal.Quotient.mk K x
    have hKne : K ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R').ne_top
      ((Ideal.map_mono (IsLocalRing.le_maximalIdeal (ne_top h c))).trans hm.le)
    have := Ideal.Quotient.nontrivial_iff.2 hKne
    have := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
    let E : (R' ⧸ K) ⧸ Ideal.span {u} ≃+* R' ⧸ (I ⊔ fc p t (insert a c)).map (algebraMap R R') :=
      (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton])).trans
        ((DoubleQuot.quotQuotEquivQuotSup K (Ideal.span {x})).trans
          (Ideal.quotEquivOfEq (by rw [faceIdeal_insert, ← sup_assoc, Ideal.map_sup _ (I ⊔ fc p t c), Ideal.map_span, Set.image_singleton])))
    have := E.toMulEquiv.isDomain _
    have := IsIntegrallyClosed.of_equiv E.symm
    obtain ⟨hd₀, -⟩ := ArtinAllFieldsProofs.YNice.normal h c
    have hP : (I ⊔ fc p t c).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hd₀
    have hna : a.elim (p : R) t ∉ I ⊔ fc p t c := by
      have := notMem_minimal h hac (z := Point.ofPrime (I ⊔ fc p t c))
        (by rw [Point.ker_ofPrime]; exact ⟨⟨hP, le_rfl⟩, fun Q hQ _ => hQ.2⟩)
      rwa [Point.ker_ofPrime] at this
    have hu : u ∈ nonZeroDivisors (R' ⧸ K) := by
      refine mem_nonZeroDivisors_iff_left.2 fun y hy => ?_
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
      exact Ideal.Quotient.eq_zero_iff_mem.2 (FlatColon.prime hP hna hy)
    have := isDomain_of_quotient hu
    exact ⟨this, isIntegrallyClosed_of_quotient u⟩

end ArtinAllFieldsProofs.YNice
