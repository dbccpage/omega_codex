import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.StabiliserHeckeOperator
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.TorsionFreeLevels
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open ArtinGalois.Fam

section rep
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)

def stab (v : V) : Subgroup G where
  carrier := {g | π g v = v}
  mul_mem' {a b} ha hb := by
    show π (a * b) v = v
    rw [map_mul, Module.End.mul_apply, show π b v = v from hb, show π a v = v from ha]
  one_mem' := by simp
  inv_mem' {a} ha := by
    show π a⁻¹ v = v
    conv_lhs => rw [← show π a v = v from ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

lemma nontriv (h : π.IsIrreducible) : ∃ v : V, v ≠ 0 := by
  by_contra hc
  push Not at hc
  haveI : Subsingleton V := ⟨fun a b => (hc a).trans (hc b).symm⟩
  obtain ⟨a, b, hab⟩ := h.exists_pair_ne
  exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

variable (U : Subgroup G) (t : G)

lemma fix_sum {v : V} (hv : ∀ g ∈ U, π g v = v) (hfin : (MulAction.orbit U (t : G ⧸ U)).Finite) :
    ∀ u ∈ U, π u (∑ᶠ h ∈ MulAction.orbit U (t : G ⧸ U), π (Quotient.out h) v) =
      ∑ᶠ h ∈ MulAction.orbit U (t : G ⧸ U), π (Quotient.out h) v := by
  intro u hu
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
  refine Finset.sum_bij' (fun h _ => (⟨u, hu⟩ : U) • h) (fun h _ => (⟨u, hu⟩ : U)⁻¹ • h) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    rw [Set.Finite.mem_toFinset] at hh ⊢
    exact MulAction.mem_orbit_of_mem_orbit _ hh
  · intro h hh
    rw [Set.Finite.mem_toFinset] at hh ⊢
    exact MulAction.mem_orbit_of_mem_orbit _ hh
  · intro h _; exact inv_smul_smul _ _
  · intro h _; exact smul_inv_smul _ _
  · intro h _
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u * Quotient.out h)
    have e : (⟨u, hu⟩ : U) • h = ((u * Quotient.out h : G) : G ⧸ U) := by
      conv_lhs => rw [← QuotientGroup.out_eq' h]
      rfl
    rw [e, hk, map_mul, Module.End.mul_apply, hv _ k.2, ← Module.End.mul_apply, ← map_mul]

end rep

variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}

lemma mem_Fix {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {U : Subgroup (GL (Fin n) x.K)} {v : σ.V} :
    v ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U ↔ ∀ g ∈ U, σ.π g v = v := by
  simp [ArtinGalois.CohomologicalHeckeSystems.Fix, Submodule.mem_iInf, sub_eq_zero]

def tLoc (U : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (t : GL (Fin D.N) (w.adicCompletion D.K))
    (hfin : (MulAction.orbit U (t : GL (Fin D.N) (w.adicCompletion D.K) ⧸ U)).Finite) :
    ArtinGalois.CohomologicalHeckeSystems.Fix σ U →ₗ[ℂ] ArtinGalois.CohomologicalHeckeSystems.Fix σ U where
  toFun v := ⟨∑ᶠ h ∈ MulAction.orbit U (t : GL (Fin D.N) (w.adicCompletion D.K) ⧸ U), σ.π (Quotient.out h) v.1,
    mem_Fix.2 (fix_sum σ.π U t (mem_Fix.1 v.2) hfin)⟩
  map_add' a b := Subtype.ext (by
    simp only [Submodule.coe_add, map_add, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_add_distrib])
  map_smul' c a := Subtype.ext (by
    simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.smul_sum])

lemma tLoc_isLocalHeckeOperator (U : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (t : GL (Fin D.N) (w.adicCompletion D.K))
    (hfin : (MulAction.orbit U (t : GL (Fin D.N) (w.adicCompletion D.K) ⧸ U)).Finite) :
    ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ U t (tLoc (σ := σ) U t hfin) := fun _ => rfl

lemma Ufix_le_KO_and_isOpen (i c : ℕ) (ϖ : (w.adicCompletion D.K)ˣ) (v : σ.V) :
    VectorStabiliserInLevel σ i c ϖ v ≤ RamanujanSelberg.KO w D.N ∧ IsOpen (VectorStabiliserInLevel σ i c ϖ v : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · have h : ArtinGalois.ParahoricJacquetModule.ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (n := D.N) i c ϖ ≤ RamanujanSelberg.KO w D.N := (Subgroup.closure_le _).2 fun a ha => ha.1
    exact h hg.1
  · have hJ : IsOpen (ArtinGalois.ParahoricJacquetModule.ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (n := D.N) i c ϖ : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
      refine Subgroup.isOpen_mono (H₁ := cong D w (min (Valued.v ((ϖ : w.adicCompletion D.K) ^ c)) 1)) (fun g hg => ?_)
        (cong_open D w _ ?_)
      · refine Subgroup.subset_closure ⟨hg.1, fun a b ha hb => ?_⟩
        have hab : a ≠ b := fun e => by subst e; omega
        have h := hg.2 a b
        rw [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero] at h
        exact h.trans (min_le_left _ _)
      · rcases min_choice (Valued.v ((ϖ : w.adicCompletion D.K) ^ c)) 1 with e | e <;> rw [e]
        · exact Valued.v.ne_zero_iff.2 (pow_ne_zero _ ϖ.ne_zero)
        · exact one_ne_zero
    exact IsOpen.inter hJ (σ.smooth v)

end ArtinGaloisProofs.EigenvalueIntegrality
