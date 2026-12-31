import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
set_option autoImplicit false
open NumberField Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open DworkFamily.St (Ql)
open ArtinGalois.Fam

variable {B : Base} {D : Datum B}

theorem weightLattice_fg₂ (c : Coef B) {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : (WeylModuleLattice (CoeffIntegerSubring c) W).FG := by
  haveI : IsNoetherianRing c.O := LocalLiftingRing.noethO c.fin
  haveI := Fintype.ofFinite (Fac D)
  let b := Basis.piTensorProduct (fun i : Fac D => ArtinGaloisProofs.CoefficientLatticeFiniteness.bT (Ql B.p) D.N (W i.tau).m)
  let X := ∀ i : Fac D, ∀ j : Fin (W i.tau).m ⊕ Unit, ArtinGaloisProofs.CoefficientLatticeFiniteness.κ D.N j
  let Φ : AmbientWeightTensorSpace W →ₗ[c.O] (X → Ql B.p) :=
    { toFun := fun v K => b.repr v K
      map_add' := fun v w => by funext K; simp
      map_smul' := fun r v => by
        funext K
        simp only [RingHom.id_apply, Pi.smul_apply]
        rw [Subring.smul_def, map_smul, Finsupp.smul_apply, Subring.smul_def] }
  have hinj : Function.Injective Φ := fun v w h => b.repr.injective (Finsupp.ext fun K => congrFun h K)
  let Q : Submodule c.O (X → Ql B.p) := Submodule.span c.O (Set.range fun K : X => (Pi.single K 1 : X → Ql B.p))
  have hQ : Q.FG := Submodule.fg_span (Set.finite_range _)
  have hle : (WeylModuleLattice (CoeffIntegerSubring c) W).map Φ ≤ Q := by
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨f, hf, rfl⟩ := hx
    show Φ _ ∈ Q
    have hK : ∀ K : X, Φ (PiTensorProduct.tprod (Ql B.p) f) K ∈ CoeffIntegerSubring c := by
      intro K
      show b.repr (PiTensorProduct.tprod (Ql B.p) f) K ∈ CoeffIntegerSubring c
      rw [Basis.piTensorProduct_repr_tprod_apply]
      refine prod_mem fun i _ => ArtinGaloisProofs.CoefficientLatticeFiniteness.bT_repr_mem_of_mem_tensorPowerLattice _ ?_ (K i)
      exact Submodule.span_le.2 (fun y hy => hy.2) (hf i)
    rw [← Finset.univ_sum_single (Φ (PiTensorProduct.tprod (Ql B.p) f))]
    refine Q.sum_mem fun K _ => ?_
    have e : (Pi.single K (Φ (PiTensorProduct.tprod (Ql B.p) f) K) : X → Ql B.p) =
        (⟨_, hK K⟩ : c.O) • (Pi.single K 1 : X → Ql B.p) := by
      funext K'
      by_cases h : K' = K
      · subst h; simp [Subring.smul_def]
      · simp [Pi.single_apply, h]
    rw [e]
    exact Q.smul_mem _ (Submodule.subset_span ⟨K, rfl⟩)
  exact Submodule.fg_of_fg_map_injective Φ hinj (Submodule.FG.of_le hQ hle)

theorem moduleFinite_Vlam (c : Coef B) {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : Module.Finite c.O (WeylModuleLattice (CoeffIntegerSubring c) W) :=
  Module.Finite.iff_fg.2 (weightLattice_fg₂ c W)

theorem moduleFree_Vlam (c : Coef B) {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : Module.Free c.O (WeylModuleLattice (CoeffIntegerSubring c) W) := by
  haveI : IsPrincipalIdealRing c.O := DworkFamily.StableLatticeBoundedMonoid.pid c.Ep c.fin
  haveI := moduleFinite_Vlam c W
  haveI : Module.IsTorsionFree c.O (WeylModuleLattice (CoeffIntegerSubring c) W) := ⟨fun r hr m1 m2 hm => by
    have hr0 : (r : Ql B.p) ≠ 0 := fun h0 => hr.ne_zero (Subtype.ext h0)
    have h' : (r : Ql B.p) • (m1 : AmbientWeightTensorSpace W) = (r : Ql B.p) • (m2 : AmbientWeightTensorSpace W) := congrArg Subtype.val hm
    exact Subtype.ext (smul_right_injective _ hr0 h')⟩
  exact Module.free_of_finite_type_torsion_free' (R := c.O) (M := WeylModuleLattice (CoeffIntegerSubring c) W)

end ArtinGaloisProofs.WeightModuleCoefficientChange
