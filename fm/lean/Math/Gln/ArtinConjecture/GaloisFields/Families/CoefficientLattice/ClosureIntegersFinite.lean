import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.GaloisClosure
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeFiniteness
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.LatticeIntegralStability

variable {B : Base} {D : Datum B}

lemma fdM (c : Coef B) : FiniteDimensional ℚ_[B.p] ((CoefficientGaloisClosure D c).restrictScalars ℚ_[B.p]) := by
  haveI : FiniteDimensional ℚ_[B.p] c.Ep := c.fin
  have : Module.Finite ℚ_[B.p] (CoefficientGaloisClosure D c) := Module.Finite.trans c.Ep (CoefficientGaloisClosure D c)
  exact this

lemma finM (c : Coef B) : ∃ T : Finset (Ql B.p), ∀ z : Ql B.p, z ∈ CoefficientGaloisClosure D c → z ∈ Zbp B →
    z ∈ Submodule.span c.O (T : Set (Ql B.p)) := by
  let E : LocalLiftingRing.Cf B.p := c.Ep
  let E' : LocalLiftingRing.Cf B.p := (CoefficientGaloisClosure D c).restrictScalars ℚ_[B.p]
  have h : E ≤ E' := fun x hx => (CoefficientGaloisClosure D c).algebraMap_mem ⟨x, hx⟩
  have fd : FiniteDimensional ℚ_[B.p] E := c.fin
  have fd' : FiniteDimensional ℚ_[B.p] E' := fdM c
  letI : Algebra (LocalLiftingRing.OE E) (LocalLiftingRing.OE E') :=
    (Subring.inclusion (S := LocalLiftingRing.OE E) (T := LocalLiftingRing.OE E') fun o ho => ⟨h ho.1, ho.2⟩).toAlgebra
  have := LocalLiftingRing.complO fd (a := (B.p : LocalLiftingRing.OE E)) (by simpa using LocalLiftingRing.l_ne) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  have := LocalLiftingRing.complO fd' (a := algebraMap (LocalLiftingRing.OE E) (LocalLiftingRing.OE E') B.p) (by simpa using LocalLiftingRing.l_ne) (by simpa using LocalLiftingRing.norm_l)
  obtain ⟨s, hs⟩ := LocalLiftingRing.net fd' (norm_pos_iff.2 (LocalLiftingRing.l_ne (l := B.p)))
  have hfin : Module.Finite (LocalLiftingRing.OE E) (LocalLiftingRing.OE E') := LocalLiftingRing.A.fin_of (B.p : LocalLiftingRing.OE E) (Submodule.span _ s) ⟨s, rfl⟩ fun b =>
    (hs b).imp fun t h => ⟨Submodule.subset_span h.1, Ideal.mem_span_singleton.2
      (LocalLiftingRing.dvd_of_norm (by simpa using LocalLiftingRing.l_ne) (by simpa using h.2.le))⟩
  obtain ⟨T0, hT0⟩ := hfin.fg_top
  refine ⟨T0.image (fun y : LocalLiftingRing.OE E' => (y.1 : Ql B.p)), fun z hz1 hz2 => ?_⟩
  suffices H : ∀ y ∈ Submodule.span (LocalLiftingRing.OE E) (T0 : Set (LocalLiftingRing.OE E')),
      (y.1 : Ql B.p) ∈ Submodule.span c.O ((T0.image (fun y : LocalLiftingRing.OE E' => (y.1 : Ql B.p)) : Finset (Ql B.p)) : Set (Ql B.p)) from
    H ⟨z, hz1, hz2⟩ (by rw [hT0]; trivial)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : ((r • x : LocalLiftingRing.OE E') : Ql B.p) = (⟨r.1, r.2⟩ : c.O) • (x : Ql B.p) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

end ArtinGaloisProofs.CoefficientLatticeFiniteness
