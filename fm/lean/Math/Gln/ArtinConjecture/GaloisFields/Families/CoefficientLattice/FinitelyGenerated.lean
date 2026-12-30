import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.Spanning
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.InvariantCoordinates
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.ClosureIntegersFinite
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeFiniteness
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.LatticeIntegralStability

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

lemma descendedBasicLattice_fg : (DescendedBasicLattice c W0).FG := by
  haveI : IsNoetherianRing c.O := LocalLiftingRing.noethO c.fin
  haveI := Fintype.ofFinite (Fac D)
  obtain ⟨T, hT⟩ := finM (D := D) c
  let X := Fac D → ∀ j : Fin W0.m ⊕ Unit, κ D.N j
  let Φ : AmbientWeightTensorSpace (WFb W0) →ₗ[c.O] (X → Ql B.p) :=
    { toFun := fun v K => (bV W0).repr v K
      map_add' := fun v w => by funext K; simp
      map_smul' := fun r v => by
        funext K
        simp only [RingHom.id_apply, Pi.smul_apply]
        rw [Subring.smul_def, map_smul, Finsupp.smul_apply, Subring.smul_def] }
  have hinj : Function.Injective Φ := fun v w h => (bV W0).repr.injective (Finsupp.ext fun K => congrFun h K)
  let Q : Submodule c.O (X → Ql B.p) := Submodule.span c.O
    ((Finset.univ.biUnion fun K : X => T.image fun t => (Pi.single K t : X → Ql B.p) : Finset (X → Ql B.p)) : Set (X → Ql B.p))
  have hQ : Q.FG := ⟨_, rfl⟩
  have hsingle : ∀ (K : X) (a : Ql B.p), a ∈ Submodule.span c.O (T : Set (Ql B.p)) → (Pi.single K a : X → Ql B.p) ∈ Q := by
    intro K a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨K, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx)⟩))
    | zero => rw [Pi.single_zero]; exact Q.zero_mem
    | add x y _ _ hx hy => rw [Pi.single_add]; exact Q.add_mem hx hy
    | smul r x _ hx =>
      have e : (Pi.single K (r • x) : X → Ql B.p) = r • (Pi.single K x : X → Ql B.p) :=
        (LinearMap.single c.O (fun _ : X => Ql B.p) K).map_smul r x
      rw [e]; exact Q.smul_mem r hx
  have hle : (DescendedBasicLattice c W0).map Φ ≤ Q := by
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 fun x hx => ?_
    show Φ x ∈ Q
    rw [← Finset.univ_sum_single (Φ x)]
    exact Q.sum_mem fun K _ => hsingle K _ (hT _ (coord_mem hx.2 K) (bV_repr_mem_Zbp_of_mem_Vlam hx.1 K))
  exact Submodule.fg_of_fg_map_injective Φ hinj (Submodule.FG.of_le hQ hle)

lemma descendedBasicLattice_le_restrictScalars : DescendedBasicLattice c W0 ≤ (WeylModuleTensorSpan (WFb W0)).restrictScalars c.O := by
  refine Submodule.span_le.2 fun x hx => ?_
  have h : WeylModuleLattice (Zbp B) (WFb W0) ≤ (WeylModuleTensorSpan (WFb W0)).restrictScalars (Zbp B) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    exact Submodule.subset_span ⟨f, fun i =>
      (Submodule.span_le (p := ((WFb W0 i.tau).S).restrictScalars (Zbp B))).2 (fun y hy => hy.1) (hf i), rfl⟩
  exact h hx.1

end ArtinGaloisProofs.CoefficientLatticeFiniteness

namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGaloisProofs.CoefficientLatticeFiniteness

theorem descendedLatticeFreeSpanning_holds {B : Base} : DescendedLatticeFreeSpanning (B := B) := by
  intro D c W0
  haveI : IsPrincipalIdealRing c.O := DworkFamily.StableLatticeBoundedMonoid.pid c.Ep c.fin
  haveI hfin : Module.Finite c.O (DescendedBasicLattice c W0) := Module.Finite.iff_fg.2 descendedBasicLattice_fg
  haveI : Module.IsTorsionFree c.O (DescendedBasicLattice c W0) := ⟨fun r hr m1 m2 hm => by
    have hr0 : (r : Ql B.p) ≠ 0 := fun h0 => hr.ne_zero (Subtype.ext h0)
    have h' : (r : Ql B.p) • (m1 : AmbientWeightTensorSpace (WFb W0)) = (r : Ql B.p) • (m2 : AmbientWeightTensorSpace (WFb W0)) := congrArg Subtype.val hm
    exact Subtype.ext (smul_right_injective _ hr0 h')⟩
  refine ⟨Module.free_of_finite_type_torsion_free' (R := c.O) (M := DescendedBasicLattice c W0), hfin, le_antisymm ?_ ?_⟩
  · exact Submodule.span_le.2 fun x hx => descendedBasicLattice_le_restrictScalars hx
  · exact VS_le_of_tprod_mem _ fun y hy => low hy

theorem descendedLatticeFreeSpanningAllBases_holds : DescendedLatticeFreeSpanningAllBases := fun B => descendedLatticeFreeSpanning_holds (B := B)

end ArtinGalois.Fam
