import Gln.ArtinConjecture.GaloisFields.Families.CohomologyLattice.TorsionCoefficients
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.IntegralCohomologyLattice
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.InvariantCoordinates
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.Spanning
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MiddleDegreeIrreducibility.IntegralHeckeFunctions
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CohomologyLatticeFinite
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.CoefficientLatticeFiniteness

instance valuationRing_padicIntegralClosure (B : Base) : ValuationRing (Zbp B) :=
  inferInstanceAs (ValuationRing ↥((Valued.v : Valuation (Ql B.p) NNReal).valuationSubring))

variable {B : Base}

instance tfree (X : Type) [AddCommGroup X] [Module (Ql B.p) X] : IsTorsionFree (Zbp B) X where
  isSMulRegular r hr x y h := by
    have h0 : (r : Ql B.p) ≠ 0 := fun e => hr.ne_zero (Subtype.ext e)
    exact (smul_right_injective X h0) h

variable {D : Datum B} (W0 : BasicWeightData D)

theorem tensorPowerLattice_fg (n m : ℕ) : (TensorPowerLattice (Ql B.p) n m (Zbp B)).FG := by
  have e : TensorPowerLattice (Ql B.p) n m (Zbp B) = Submodule.span (Zbp B) (Set.range (bT (Ql B.p) n m)) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [← (bT (Ql B.p) n m).sum_repr x]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ (⟨_, bT_repr_mem_of_mem_tensorPowerLattice (Zbp B) hx k⟩ : Zbp B) (Submodule.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      refine Submodule.subset_span ⟨fun j => bj (Ql B.p) n m j (k j), fun q r => ?_, ?_,
        Basis.piTensorProduct_apply _ _⟩
      · show (Pi.basisFun (Ql B.p) (Fin n) (show Fin n from k (.inl q))) r ∈ Zbp B
        generalize (show Fin n from k (.inl q)) = c
        rw [Pi.basisFun_apply, Pi.single_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _
      · show (Basis.singleton Unit (Ql B.p)) (show Unit from k (.inr ())) ∈ Zbp B
        rw [Basis.singleton_apply]
        exact one_mem _
  exact ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset, e]⟩

theorem lat_fg : (W0.lat (Zbp B)).FG := by
  have e : W0.lat (Zbp B) = (LinearMap.ker ((W0.S.mkQ.restrictScalars (Zbp B)).domRestrict
      (TensorPowerLattice (Ql B.p) D.N W0.m (Zbp B)))).map (Submodule.subtype _) := by
    refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) ?_
    · exact ⟨⟨x, hx.2⟩, (Submodule.Quotient.mk_eq_zero _).2 hx.1, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨(Submodule.Quotient.mk_eq_zero _).1 hx, x.2⟩
  have : Module.Finite (Zbp B) (TensorPowerLattice (Ql B.p) D.N W0.m (Zbp B)) := Module.Finite.iff_fg.2 (tensorPowerLattice_fg _ _)
  rw [e]
  exact (ker_fg _).map _

theorem coefficient_lattice_fg : (WeylModuleLattice (Zbp B) (WFb W0)).FG := by
  have := Fintype.ofFinite (Fac D)
  obtain ⟨r, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (lat_fg W0)
  let tp : MultilinearMap (Zbp B) (fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m) (AmbientWeightTensorSpace (WFb W0)) :=
    (PiTensorProduct.tprod (Ql B.p) (s := fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m)).restrictScalars (Zbp B)
  have e : WeylModuleLattice (Zbp B) (WFb W0) = Submodule.span (Zbp B) (Set.range fun K : Fac D → Fin r => tp fun i => a (K i)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨f, hf, rfl⟩
      have hc : ∀ i, ∃ c : Fin r → Zbp B, ∑ j, c j • a j = f i := fun i =>
        (Submodule.mem_span_range_iff_exists_fun _).1 (ha.ge (hf i))
      choose c hc using hc
      have h : tp (fun i => ∑ j, c i j • a j) ∈
          Submodule.span (Zbp B) (Set.range fun K : Fac D → Fin r => tp fun i => a (K i)) := by
        rw [MultilinearMap.map_sum]
        refine Submodule.sum_mem _ fun K _ => ?_
        rw [MultilinearMap.map_smul_univ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, rfl⟩)
      rw [show (fun i => ∑ j, c i j • a j) = f from funext hc] at h
      exact h
    · rintro _ ⟨K, rfl⟩
      exact Submodule.subset_span ⟨fun i => a (K i), fun i => ha.le (Submodule.subset_span ⟨K i, rfl⟩), rfl⟩
  exact ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset, e]⟩

theorem exists_smul_mem_Vlam_of_mem_VS {y : AmbientWeightTensorSpace (WFb W0)} (hy : y ∈ WeylModuleTensorSpan (WFb W0)) :
    ∃ a : Zbp B, a ≠ 0 ∧ a • y ∈ WeylModuleLattice (Zbp B) (WFb W0) := by
  have h : y ∈ Submodule.span (Ql B.p) (WeylModuleLattice (Zbp B) (WFb W0) : Set (AmbientWeightTensorSpace (WFb W0))) := by
    refine VS_le_of_tprod_mem _ (fun z hz => ?_) hy
    exact Submodule.subset_span (Submodule.subset_span ⟨z, fun i => Submodule.subset_span ⟨(hz i).1, (hz i).2.2⟩, rfl⟩)
  have key : ∃ k, ∀ m, k ≤ m → (B.p : Ql B.p) ^ m • y ∈ WeylModuleLattice (Zbp B) (WFb W0) := by
    clear hy
    induction h using Submodule.span_induction with
    | mem x hx => exact ⟨0, fun m _ => ArtinGaloisProofs.TensorFactorIrreducibility.smul_mem_Vlam (Subring.pow_mem _ (natCast_mem _ _) m) hx⟩
    | zero => exact ⟨0, fun m _ => by rw [smul_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨max k l, fun m hm => by
        rw [smul_add]; exact add_mem (hk m (le_of_max_le_left hm)) (hl m (le_of_max_le_right hm))⟩
    | smul r x _ hx =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := ArtinGaloisProofs.TensorFactorIrreducibility.pow_int r
      refine ⟨k + l, fun m hm => ?_⟩
      have e : (B.p : Ql B.p) ^ m • r • x = ((B.p : Ql B.p) ^ (m - k) * r) • (B.p : Ql B.p) ^ k • x := by
        rw [smul_smul, smul_smul, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [e]
      exact ArtinGaloisProofs.TensorFactorIrreducibility.smul_mem_Vlam (hl _ (by omega)) (hk k le_rfl)
  obtain ⟨k, hk⟩ := key
  refine ⟨(B.p : Zbp B) ^ k, pow_ne_zero _ ?_, ?_⟩
  · intro h0
    exact Nat.cast_ne_zero.2 B.fp.out.ne_zero (congrArg (Subtype.val : Zbp B → Ql B.p) h0)
  · show ((((B.p : Zbp B) ^ k : Zbp B) : Ql B.p)) • y ∈ _
    push_cast
    exact hk k le_rfl

end ArtinGaloisProofs.CohomologyLatticeFinite
