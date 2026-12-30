import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.TowerInduction

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantCyclicDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam

theorem conj_fix {L : Fld} [NumberField L] {g x : AbsGaloisRat} (hg : ∀ z ∈ L, g z ∈ L) (hx : x ∈ Gal L) : g * x * g⁻¹ ∈ Gal L :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => by
    have e : x (g⁻¹ z) = g⁻¹ z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx _ (ArtinGaloisProofs.F8_pol.pres_inv hg z hz)
    show g (x (g⁻¹ z)) = z
    rw [e]; exact g.apply_symm_apply z

theorem normal_of {A L : Fld} [NumberField L] (h : ∀ g ∈ Gal A, ∀ z ∈ L, g z ∈ L) : ((Gal L).subgroupOf (Gal A)).Normal :=
  ⟨fun n hn g => conj_fix (h g.1 g.2) hn⟩

theorem relIndex_eq {A L : Fld} [NumberField A] [NumberField L] (le : A ≤ L) {f : ℕ}
    (h : Module.finrank ℚ L = f * Module.finrank ℚ A) : (Gal L).relIndex (Gal A) = f := by
  have e := IntermediateField.finrank_bot_mul_relfinrank le
  rw [h, mul_comm f] at e
  exact ((TotallyRealFunctoriality.QuadraticStepLifting.rf le).symm.trans (Nat.eq_of_mul_eq_mul_left Module.finrank_pos e))

theorem pow_rel {A L : Fld} [NumberField L] (h : ∀ g ∈ Gal A, ∀ z ∈ L, g z ∈ L) {g : AbsGaloisRat} (hg : g ∈ Gal A) :
    g ^ (Gal L).relIndex (Gal A) ∈ Gal L := by
  have := normal_of h
  exact Subgroup.pow_index_mem ((Gal L).subgroupOf (Gal A)) ⟨g, hg⟩

theorem theta {K K' : Fld} [NumberField K] [NumberField K'] {f : ℕ} (hf : 0 < f) (hC : ArtinGalois.Data.CycExt f K K') {γ : AbsGaloisRat}
    (hγ : γ ∈ Gal K) (hgen : ∀ g ∈ Gal K, ∃ m : ℕ, (γ ^ m)⁻¹ * g ∈ Gal K') :
    ∃ Θ : Gal K →* ℂˣ, (∀ g : Gal K, Θ g = 1 ↔ g.1 ∈ Gal K') ∧ orderOf (Θ ⟨γ, hγ⟩) = f ∧
      ∀ g : Gal K, ∃ m : ℕ, Θ g = Θ ⟨γ, hγ⟩ ^ m := by
  let N := (Gal K').subgroupOf (Gal K)
  have hN : N.Normal := normal_of hC.2.2.2.1
  have hcard : Nat.card (Gal K ⧸ N) = f := relIndex_eq hC.1 hC.2.2.1
  let a : Gal K ⧸ N := QuotientGroup.mk ⟨γ, hγ⟩
  have hg : ∀ x : Gal K ⧸ N, ∃ m : ℕ, a ^ m = x := fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨m, hm⟩ := hgen g.1 g.2
    exact ⟨m, (QuotientGroup.eq (a := ((⟨γ, hγ⟩ : Gal K) ^ m)) (b := g)).2 hm⟩
  have hgz : ∀ x : Gal K ⧸ N, x ∈ Subgroup.zpowers a := fun x => by
    obtain ⟨m, rfl⟩ := hg x
    exact Subgroup.npow_mem_zpowers a m
  have : IsCyclic (Gal K ⧸ N) := ⟨⟨a, hgz⟩⟩
  have : NeZero (Nat.card (Gal K ⧸ N)) := ⟨by omega⟩
  let e := zmodCyclicMulEquiv (G := Gal K ⧸ N) inferInstance
  let T : Gal K ⧸ N →* ℂˣ :=
    ((Circle.toUnits).comp (ZMod.toCircle (N := Nat.card (Gal K ⧸ N))).toMonoidHom).comp e.symm.toMonoidHom
  have hT : Function.Injective T := by
    intro x y h
    refine e.symm.injective ?_
    have h' : ((ZMod.toCircle (N := Nat.card (Gal K ⧸ N))).toMonoidHom (e.symm x) : ℂ) =
        ((ZMod.toCircle (N := Nat.card (Gal K ⧸ N))).toMonoidHom (e.symm y) : ℂ) := congrArg Units.val h
    exact Multiplicative.toAdd.injective (ZMod.injective_toCircle (Subtype.ext h'))
  refine ⟨T.comp (QuotientGroup.mk' N), fun g => ?_, ?_, fun g => ?_⟩
  · show T (QuotientGroup.mk g) = 1 ↔ _
    rw [← map_one T, hT.eq_iff, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_subgroupOf
  · show orderOf (T a) = f
    rw [orderOf_injective T hT, orderOf_eq_card_of_forall_mem_zpowers hgz, hcard]
  · obtain ⟨m, hm⟩ := hg (QuotientGroup.mk g)
    refine ⟨m, ?_⟩
    show T (QuotientGroup.mk g) = T a ^ m
    rw [← hm, map_pow]

end ArtinGaloisProofs.InvariantCyclicDescent
