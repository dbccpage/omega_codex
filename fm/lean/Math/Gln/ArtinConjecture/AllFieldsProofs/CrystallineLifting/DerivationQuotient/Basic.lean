import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DerivationQuotient
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing

section Lift
set_option linter.unusedSectionVars false
variable {n : ℕ} {G R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

theorem eq_one_of_idem {A : Mat n R} (h : IsResiduallyTrivial A) (hA : A * A = A) : A = 1 := by
  have h1 : (residue R).mapMatrix A = 1 := by
    ext i j
    have : residue R ((A - 1) i j) = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 (h i j))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, this, Matrix.one_apply]
    split <;> simp
  have h2 : IsUnit A.det := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, RingHom.map_det, h1, Matrix.det_one]
    exact one_ne_zero
  exact ((Matrix.isUnit_iff_isUnit_det _).2 h2).mul_left_cancel (hA.trans (mul_one A).symm)

theorem lift_one [Group G] [TopologicalSpace G] {x : G → Mat n R} (h : IsLift x) : x 1 = 1 :=
  eq_one_of_idem (h.res 1) (by rw [← h.mul, mul_one])

theorem smul_entry {I : Ideal R} {N : Submodule R (Mat n R)} {M : Mat n R} (h : M ∈ I • N) (i j : Fin (n + 1)) :
    M i j ∈ I := by
  refine Submodule.smul_induction_on h (fun r hr m _ => ?_) (fun x y hx hy => ?_)
  · simpa [Matrix.smul_apply, smul_eq_mul] using I.mul_mem_right (m i j) hr
  · simpa using I.add_mem hx hy

theorem cont_entry [Group G] [TopologicalSpace G] {x : G → Mat n R} (h : IsLift x) (K : ℕ) :
    ∀ᶠ t in nhds (1 : G), ∀ i j, (x t - 1) i j ∈ maximalIdeal R ^ K := by
  obtain ⟨N, -, -, hN⟩ := h.cont
  filter_upwards [hN K 1] with t ht
  rw [lift_one h, IsLocalRing.ringJacobson_eq_maximalIdeal] at ht
  exact smul_entry ht

theorem lift_map [Group G] [TopologicalSpace G] {x : G → Mat n R} (h : IsLift x) (f : R →+* S)
    (hf : (maximalIdeal R).map f ≤ maximalIdeal S) : IsLift fun g => (x g).map f := by
  refine ⟨fun g k => ?_, ?_, fun g i k => ?_⟩
  · rw [h.mul, Matrix.map_mul]
  · obtain ⟨N, -, -, hN⟩ := h.cont
    refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun m t => ?_⟩
    filter_upwards [hN m t] with t' ht
    have key : ∀ M ∈ Ring.jacobson R ^ m • N, (M.map f : Mat n S) ∈ Ring.jacobson S ^ m • (⊤ : Submodule S (Mat n S)) := by
      intro M hM
      refine Submodule.smul_induction_on hM (fun r hr b _ => ?_) (fun a b ha hb => ?_)
      · have e : ((r • b).map f : Mat n S) = f r • b.map f := by ext; simp
        rw [e]
        refine Submodule.smul_mem_smul ?_ trivial
        simp only [IsLocalRing.ringJacobson_eq_maximalIdeal] at hr ⊢
        have := Ideal.mem_map_of_mem f hr
        rw [Ideal.map_pow] at this
        exact Ideal.pow_right_mono hf m this
      · rw [Matrix.map_add _ (map_add f)]
        exact Submodule.add_mem _ ha hb
    simpa [Matrix.map_sub _ (map_sub f)] using key _ ht
  · rw [← mem_nonunits_iff, ← mem_maximalIdeal]
    have h0 : (x g - 1) i k ∈ maximalIdeal R := (mem_maximalIdeal _).2 (h.res g i k)
    have := hf (Ideal.mem_map_of_mem f h0)
    convert this using 1
    simp [Matrix.one_apply, apply_ite f]

end Lift

variable {p : ℕ} [Fact p.Prime]

theorem res_inj (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p) : Function.Injective (PadicHodge.res j) := ((PadicHodge.trans p).inj j).1

theorem der_quot {E : LocalLiftingRing.Cf p} (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (y : FramedDeformation.OPt R) (D : R.R →ₗ[LocalLiftingRing.OE E] PadicHodge.Qp p)
    (hD : ∀ a b, D (a * b) = (y a : PadicHodge.Qp p) * D b + (y b : PadicHodge.Qp p) * D a) :
    ∃ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (v₁ v₂ : R.R →ₐ[LocalLiftingRing.OE E] B.R), (∀ b : B.R, (p : B.R) * b = 0 → b = 0) ∧
      ∀ a, v₁ a = v₂ a ↔ D a = 0 := by
  have h1 : D 1 = 0 := by
    have := hD 1 1
    simpa using this
  have hc : ∀ o : LocalLiftingRing.OE E, D (algebraMap (LocalLiftingRing.OE E) R.R o) = 0 := fun o => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  let J : Ideal R.R :=
    { carrier := {a | y a = 0 ∧ D a = 0}
      zero_mem' := ⟨map_zero y, map_zero D⟩
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun r a ha => ⟨by rw [smul_eq_mul, map_mul, ha.1, mul_zero], by
        rw [smul_eq_mul, hD, ha.1, ha.2]; simp⟩ }
  have hJ : J ≤ maximalIdeal R.R := by
    refine le_maximalIdeal ((Ideal.ne_top_iff_one _).2 fun h => ?_)
    exact one_ne_zero ((map_one y).symm.trans h.1)
  refine ⟨LocalLiftingRing.A.quotientCompleteLocal R J hJ, (Algebra.ofId (LocalLiftingRing.OE E) (LocalLiftingRing.A.quotientCompleteLocal R J hJ).R).comp y, Ideal.Quotient.mkₐ _ J, ?_, ?_⟩
  · intro b hb
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : (p : R.R) * b ∈ J := by
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      rw [map_mul, map_natCast]
      exact hb
    have hp : (p : PadicHodge.Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy : y b = 0 := by
      have := congrArg (fun x : LocalLiftingRing.OE E => (x : PadicHodge.Qp p)) hb'.1
      simp only [map_mul, map_natCast, Subring.coe_mul, ZeroMemClass.coe_zero] at this
      exact Subtype.ext (by simpa [hp] using this)
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨hy, ?_⟩
    have := hb'.2
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hp
  · intro a
    have e : (algebraMap (LocalLiftingRing.OE E) (R.R ⧸ J) (y a)) = Ideal.Quotient.mk J (algebraMap (LocalLiftingRing.OE E) R.R (y a)) := rfl
    show algebraMap (LocalLiftingRing.OE E) (R.R ⧸ J) (y a) = Ideal.Quotient.mk J a ↔ _
    rw [e, Ideal.Quotient.eq]
    constructor
    · intro h
      have := h.2
      rwa [map_sub, hc, zero_sub, neg_eq_zero] at this
    · intro h
      exact ⟨by simp, by rw [map_sub, hc, h, sub_zero]⟩

end ArtinAllFieldsProofs.DerivationQuotient
