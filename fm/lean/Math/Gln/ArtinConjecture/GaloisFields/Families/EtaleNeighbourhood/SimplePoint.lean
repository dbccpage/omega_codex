import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.Neighbourhood
import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.NormalBases
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63u
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

theorem core (hC : C.FamilyComplexHypotheses) (hfin : HeckeSupportFiniteOverBase) (het : SeparableResidueExtEtaleLift) (hred : EtaleBaseChangeReduced) (hdesc : EtaleDescentAlongEtale) (huni : EtaleOverNormalUnibranch)
    (hF : OccurringPointsClosed) (h62 : SimplePointLifting)
    (UD : ∀ {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (y : bT D c →+* L),
      C.IsUnobstructed₂ D.β (ι.comp y) → C.IsUnobstructed₂ D.β y)
    (b : Bse D c) (L : Type) [Field L] [CharZero L] (y : b.X C →+* L) (hs : C.Simple D.β (b.pt C y))
    (hyp : C.IsUnobstructed₂ D.β (b.pt C y) ∨ ∃ Q ∈ minimalPrimes (b.X C), Q ≤ RingHom.ker y ∧
      Function.Injective ((Ideal.Quotient.mk Q).comp (algebraMap b.A (b.X C)))) :
    ∃ g : b.X C, y g ≠ 0 ∧ Algebra.Etale b.A (Localization.Away g) ∧
      ∀ (L' : Type) [Field L'] (y' : b.X C →+* L'), y' g ≠ 0 →
        C.Simple D.β (b.pt C y') ∧ (C.IsUnobstructed₂ D.β (b.pt C y) → C.IsUnobstructed₂ D.β (b.pt C y')) := by
  classical
  obtain ⟨hNo, hDo, hIC⟩ := base_normal b
  haveI : Module.Finite b.A (b.X C) := hfin B D c H C hC b
  haveI hXr : IsReduced (b.X C) := X_reduced C b
  haveI h𝔮 : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨ι, hι⟩ := res_lift (RingHom.ker y) y (fun _ => RingHom.mem_ker)
  letI := Localization.AtPrime.algebraOfLiesOver ((RingHom.ker y).under b.A) (RingHom.ker y)
  haveI : CharZero (RingHom.ker y).ResidueField :=
    ⟨fun m n h => by have := congrArg ι h; simpa using this⟩
  haveI : CharZero ((RingHom.ker y).under b.A).ResidueField :=
    ⟨fun m n h => by
      have := congrArg (algebraMap ((RingHom.ker y).under b.A).ResidueField (RingHom.ker y).ResidueField) h
      simpa using this⟩
  have htow : ∀ a : b.A, algebraMap ((RingHom.ker y).under b.A).ResidueField (RingHom.ker y).ResidueField
      (algebraMap b.A _ a) = algebraMap (b.X C) (RingHom.ker y).ResidueField (algebraMap b.A (b.X C) a) := by
    intro a; rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  set res := algebraMap (b.X C) (RingHom.ker y).ResidueField with hres
  obtain ⟨A1, _, _, _, ρ1, hgen, hρ1⟩ := het b.A ((RingHom.ker y).under b.A) (RingHom.ker y).ResidueField
  haveI : (RingHom.ker ρ1).IsPrime := RingHom.ker_isPrime ρ1
  obtain ⟨j0, hj0⟩ := res_lift (RingHom.ker ρ1) ρ1 (fun _ => RingHom.mem_ker)
  have hj0s : Function.Surjective j0 := by
    intro z
    obtain ⟨a, a', ha', rfl⟩ := hgen z
    refine ⟨algebraMap A1 _ a / algebraMap A1 _ a', ?_⟩
    rw [map_div₀, ← RingHom.comp_apply j0, ← RingHom.comp_apply j0, hj0]
  let J := RingEquiv.ofBijective j0 ⟨j0.injective, hj0s⟩
  have hJ : ∀ z, J z = j0 z := fun _ => rfl
  set y1 : bT D c →+* (RingHom.ker ρ1).ResidueField := (J.symm : _ →+* _).comp (b.pt C res) with hy1
  have hpty : b.pt C y = ι.comp (b.pt C res) := by rw [← pt_comp, hι]
  have hsimp1 : C.Simple D.β y1 := by
    rw [hy1, simple_comp C hC]
    rw [hpty, simple_comp C hC] at hs
    exact hs
  set s1 : bS D c →+* A1 := (algebraMap b.A A1).comp b.s with hs1
  have hcomp : y1.comp (levelwiseAlgebraMap D c) = (algebraMap A1 (RingHom.ker ρ1).ResidueField).comp s1 := by
    refine RingHom.ext fun s => J.injective ?_
    simp only [RingHom.comp_apply, hy1, hs1]
    rw [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, hJ, ← RingHom.comp_apply j0, hj0,
      ← RingHom.comp_apply ρ1, hρ1, RingHom.comp_apply, htow]
    show res (Ideal.Quotient.mk (b.OccurringPointsIdeal C) (b.incl (levelwiseAlgebraMap D c s))) = _
    rw [mk_incl_levelwiseAlgebraMap]
  obtain ⟨A2, _, _, _, ρ2, hρ2, r, I, hI, θ, e, hr, hθS, hθy, hesum, hab, hc⟩ :=
    h62 B D c H C hC A1 s1 (RingHom.ker ρ1) y1 hcomp hsimp1
  have hb : ∀ (K : Type) [Field K] (yt : bT D c →+* K) (yb : A2 →+* K),
      yt.comp (levelwiseAlgebraMap D c) = yb.comp ((algebraMap A1 A2).comp s1) →
      (e.map fun p => yb p.2 * yt p.1).sum ≠ 0 →
      (C.OccursInDegree D.β yt ↔ PointFactorsThroughQuotient θ yt yb) ∧ (PointFactorsThroughQuotient θ yt yb → C.Simple D.β yt) := by
    obtain ⟨rD, dD, f, g, -, -, -, -, -, -, -, -, -, hlast⟩ := hab
    intro K _ yt yb h1 h2
    have := (hlast 0).2 K yt yb h1 h2
    exact ⟨this.1, fun hf => (this.2 hf).1⟩
  letI : Algebra b.A A2 := ((algebraMap A1 A2).comp (algebraMap b.A A1)).toAlgebra
  haveI : IsScalarTower b.A A1 A2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale b.A A2 := Algebra.Etale.comp b.A A1 A2
  haveI : (RingHom.ker ρ2).IsPrime := RingHom.ker_isPrime ρ2
  obtain ⟨h2, hh2, hdom⟩ := huni b.A A2 (RingHom.ker ρ2)
  have hh2' : IsUnit (ρ2 h2) := isUnit_iff_ne_zero.2 fun h => hh2 (RingHom.mem_ker.2 h)
  have hAB : ∀ a : b.A, algebraMap b.A (Localization.Away h2) a =
      algebraMap A2 (Localization.Away h2) (algebraMap A1 A2 (algebraMap b.A A1 a)) := fun a =>
    IsScalarTower.algebraMap_apply b.A A2 (Localization.Away h2) a
  have hs2 : ∀ s, algebraMap A2 (Localization.Away h2) (((algebraMap A1 A2).comp s1) s) =
      algebraMap b.A (Localization.Away h2) (b.s s) := fun s => by rw [hAB]; rfl
  have hbHB : SectionHypotheses C θ e ((algebraMap A1 A2).comp s1) := fun K _ yt yb h1 h2 => hb K yt yb h1 h2
  set ρ' : Localization.Away h2 →+* (RingHom.ker ρ1).ResidueField := IsLocalization.Away.lift h2 hh2'
  have hρ' : ∀ x, ρ' (algebraMap A2 (Localization.Away h2) x) = ρ2 x := fun x => IsLocalization.Away.lift_eq h2 hh2' x
  have hfB : ∀ a : b.A, J (ρ' (algebraMap b.A (Localization.Away h2) a)) = algebraMap b.A (RingHom.ker y).ResidueField a := by
    intro a
    rw [hAB, hρ', ← RingHom.comp_apply ρ2, hρ2, hJ, ← RingHom.comp_apply j0, hj0, ← RingHom.comp_apply ρ1, hρ1,
      RingHom.comp_apply, htow, ← IsScalarTower.algebraMap_apply]
  let fB : Localization.Away h2 →ₐ[b.A] (RingHom.ker y).ResidueField :=
    { (J : _ →+* _).comp ρ' with commutes' := fun a => hfB a }
  let fX : b.X C →ₐ[b.A] (RingHom.ker y).ResidueField := IsScalarTower.toAlgHom b.A (b.X C) _
  let z0a : Localization.Away h2 ⊗[b.A] b.X C →ₐ[b.A] (RingHom.ker y).ResidueField :=
    Algebra.TensorProduct.lift fB fX (fun _ _ => Commute.all _ _)
  have hz0l : ∀ u, z0a (Algebra.TensorProduct.includeLeft (R := b.A) (S := Localization.Away h2) u) = J (ρ' u) := by
    intro u
    show z0a (u ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  have hz0r : ∀ x, z0a (Algebra.TensorProduct.includeRight x) = res x := by
    intro x
    show z0a (1 ⊗ₜ x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  have hz0 : z0a.toRingHom (Eel C b (algebraMap A2 (Localization.Away h2)) e) ≠ 0 := by
    have : z0a.toRingHom (Eel C b (algebraMap A2 (Localization.Away h2)) e) =
        J (Ideal.Quotient.lift I ρ2 (fun _ ha => RingHom.mem_ker.mp (hI ha))
          ((e.map fun p => (Ideal.Quotient.mk I) p.2 * θ p.1).sum)) := by
      rw [Eel, map_list_sum, map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hz0l, hz0r, hρ', Ideal.Quotient.lift_mk]
      congr 1
      have := congrArg (fun f => f p.1) hθy
      simp only [RingHom.comp_apply] at this
      rw [this, hy1]
      simp [Bse.pt]
    rw [this, hesum, map_one, map_one]; exact one_ne_zero
  have hU1 : C.IsUnobstructed₂ D.β (b.pt C y) → C.IsUnobstructed₂ D.β y1 := fun h => by
    rw [hpty] at h
    rw [hy1]; exact unobstructed_comp C _ _ D.β hC (UD ι _ h)
  have hI0 : ∀ x ∈ I, algebraMap A2 (Localization.Away h2) x = 0 := by
    rcases hyp with hU | ⟨Q, hQmin, hQle, hinj⟩
    · intro x hx
      rw [(hc (hU1 hU)).1, Ideal.mem_bot] at hx
      rw [hx, map_zero]
    · haveI : Q.IsPrime := hQmin.1.1
      refine dom_I0 hC hF hs2 hbHB _ z0a.toRingHom hz0 Q (fun x hx => ?_) hinj
      show z0a (Algebra.TensorProduct.includeRight x) = 0
      rw [hz0r]
      have : y x = 0 := hQle hx
      rw [← hι, RingHom.comp_apply] at this
      exact (map_eq_zero_iff ι ι.injective).1 this
  haveI : IsReduced (Localization.Away h2 ⊗[b.A] b.X C) := hred b.A (Localization.Away h2) (b.X C) hXr
  obtain ⟨g, hg, hXg, hnb⟩ := assemble hC hF hdesc hs2 hbHB hI0 hθS hesum UD _ z0a.toRingHom hz0
  refine ⟨g, ?_, hXg, fun L' _ y' hy' => ?_⟩
  · have : res g ≠ 0 := by rw [← hz0r]; exact hg
    rw [← hι, RingHom.comp_apply]
    exact (map_ne_zero ι).2 this
  · obtain ⟨h1, h2'⟩ := hnb L' y' hy'
    exact ⟨h1, fun hU => h2' fun K _ ψ => (hc (hU1 hU)).2 K ψ⟩

end ArtinGaloisProofs.f6_63u
