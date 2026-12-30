import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.Basic
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.ZpModules
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.UniversalProperty
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusInvariants

theorem ker_mapDomain_le {R E : Type} [CommRing R] [CommGroup E] (H : Subgroup E) :
    RingHom.ker (MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' H)) ≤
      Ideal.span {x : MonoidAlgebra R E | ∃ h ∈ H, x = MonoidAlgebra.of R E h - 1} := by
  set I := Ideal.span {x : MonoidAlgebra R E | ∃ h ∈ H, x = MonoidAlgebra.of R E h - 1}
  have key : ∀ x : MonoidAlgebra R E, x - MonoidAlgebra.mapDomain (Quotient.out : E ⧸ H → E)
      (MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' H) x) ∈ I := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, MonoidAlgebra.mapDomain_add, ← sub_add_sub_comm]
      exact I.add_mem hx hy
    | single e r =>
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H e
      have e1 : (QuotientGroup.mk' H e : E ⧸ H) = (QuotientGroup.mk e : E ⧸ H) := rfl
      rw [e1, hh]
      have e2 : MonoidAlgebra.single (e * (h : E)) r = MonoidAlgebra.single e r * MonoidAlgebra.of R E h := by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one]
      rw [e2]
      have e3 : MonoidAlgebra.single e r - MonoidAlgebra.single e r * MonoidAlgebra.of R E h =
          -(MonoidAlgebra.single e r * (MonoidAlgebra.of R E h - 1)) := by ring
      rw [e3]
      exact I.neg_mem (I.mul_mem_left _ (Ideal.subset_span ⟨h, h.2, rfl⟩))
  intro x hx
  have := key x
  rwa [RingHom.mem_ker.1 hx, MonoidAlgebra.mapDomain_zero, sub_zero] at this

theorem coefficientRing_pComplete₂ {B : Base} (hO : CoefficientRingProperties) (c : Coef B) : ArtinSoluble.PComplete B.p c.O := by
  obtain ⟨⟨_, _, hc, -, hu, -⟩, -⟩ := hO B c
  refine ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.O) ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu]
  have h : ‖((B.p : c.O) : Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
    rw [Subring.coe_natCast, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap', Padic.norm_p]
  rw [h, inv_eq_one]
  exact_mod_cast B.fp.out.ne_one

theorem zW {B : Base} (hS : WeightRingProperties) (D : Datum B) (c : Coef B) : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := by
  obtain ⟨m, ⟨e⟩⟩ := (hS B D c).1
  exact ArtinSoluble.IsFiniteZpModule.of_equiv e

section freeq
variable {B : Base} (D : Datum B) (c : Coef B)

def PrimePowerImageOpenSubgroup [ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D)] (j : ℕ) : OpenSubgroup (WeightGroup D) where
  toSubgroup := (powMonoidHom (B.p ^ j) : WeightGroup D →* WeightGroup D).range
  isOpen' := ArtinSoluble.IsFiniteZpModule.isOpen_range_pow (G := WeightGroup D) j

def PrimePowerImageSubgroup (n j : ℕ) : Subgroup (DiamondGroupModPow D n) := (powMonoidHom (B.p ^ j) : DiamondGroupModPow D n →* DiamondGroupModPow D n).range

variable [ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D)] (n j : ℕ)

abbrev PrimePowerLevelAlgebra : Type := ArtinSoluble.Iwasawa.Level c.O (PrimePowerImageOpenSubgroup D j)
abbrev Tq : Type := MonoidAlgebra (PrimePowerLevelAlgebra D c j) (DiamondGroupModPow D n ⧸ PrimePowerImageSubgroup D n j)

def fF : LevelWeightDiamondAlgebra D c n →+* MonoidAlgebra (PrimePowerLevelAlgebra D c j) (DiamondGroupModPow D n) :=
  MonoidAlgebra.mapRingHom (DiamondGroupModPow D n) (ArtinSoluble.Iwasawa.proj (A := c.O) (PrimePowerImageOpenSubgroup D j)).toRingHom

def groupAlgebraQuotientHom : MonoidAlgebra (PrimePowerLevelAlgebra D c j) (DiamondGroupModPow D n) →+* Tq D c n j :=
  MonoidAlgebra.mapDomainRingHom (PrimePowerLevelAlgebra D c j) (QuotientGroup.mk' (PrimePowerImageSubgroup D n j))

def Φq : LevelWeightDiamondAlgebra D c n →+* Tq D c n j := (groupAlgebraQuotientHom D c n j).comp (fF D c n j)

theorem alg_eq (x : WeightIwasawaAlgebra D c) :
    algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x = (MonoidAlgebra.single 1 x : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) := rfl

theorem of_eq (d : DiamondGroupModPow D n) : LevelWeightDiamondAlgebra.of D c d = (MonoidAlgebra.single d 1 : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) := rfl

theorem fF_single_eq_single_proj (d : DiamondGroupModPow D n) (x : WeightIwasawaAlgebra D c) :
    fF D c n j (MonoidAlgebra.single d x : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) =
      MonoidAlgebra.single d (ArtinSoluble.Iwasawa.proj (A := c.O) (PrimePowerImageOpenSubgroup D j) x) :=
  MonoidAlgebra.map_single (M := DiamondGroupModPow D n) ((ArtinSoluble.Iwasawa.proj (A := c.O) (PrimePowerImageOpenSubgroup D j)).toRingHom : WeightIwasawaAlgebra D c →+ PrimePowerLevelAlgebra D c j) x d

theorem gG_single_eq_single_mk (d : DiamondGroupModPow D n) (l : PrimePowerLevelAlgebra D c j) :
    groupAlgebraQuotientHom D c n j (MonoidAlgebra.single d l) = MonoidAlgebra.single (QuotientGroup.mk d) l :=
  MonoidAlgebra.mapDomain_single

theorem Φq_single (d : DiamondGroupModPow D n) (x : WeightIwasawaAlgebra D c) :
    Φq D c n j (MonoidAlgebra.single d x : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) =
      MonoidAlgebra.single (QuotientGroup.mk d) (ArtinSoluble.Iwasawa.proj (A := c.O) (PrimePowerImageOpenSubgroup D j) x) := by
  exact (congrArg (groupAlgebraQuotientHom D c n j) (fF_single_eq_single_proj D c n j d x)).trans (gG_single_eq_single_mk D c n j d _)

theorem proj_surj : Function.Surjective (ArtinSoluble.Iwasawa.proj (A := c.O) (PrimePowerImageOpenSubgroup D j)) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)⟩
  | single q r =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨r • ArtinSoluble.Iwasawa.of c.O g, ?_⟩
    exact (map_smul (ArtinSoluble.Iwasawa.proj (A := c.O) (PrimePowerImageOpenSubgroup D j)) r (ArtinSoluble.Iwasawa.of c.O g)).trans
      ((MonoidAlgebra.smul_single' r _ 1).trans (congrArg _ (mul_one r)))

theorem fF_surjective₂ : Function.Surjective (fF D c n j) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)⟩
  | single d l =>
    obtain ⟨x, rfl⟩ := proj_surj D c j l
    exact ⟨_, fF_single_eq_single_proj D c n j d x⟩

theorem gG_surjective : Function.Surjective (groupAlgebraQuotientHom D c n j) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)⟩
  | single q l =>
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨_, gG_single_eq_single_mk D c n j d l⟩

theorem Φq_surj : Function.Surjective (Φq D c n j) := (gG_surjective D c n j).comp (fF_surjective₂ D c n j)

set_option maxHeartbeats 800000 in
theorem aFree_le_ker : aFree D c n j ≤ RingHom.ker (Φq D c n j) := by
  rw [aFree, Ideal.span_le]
  rintro x (⟨g, rfl⟩ | ⟨d, rfl⟩)
  · have hm : ((g ^ B.p ^ j : WeightGroup D) : WeightGroup D ⧸ (PrimePowerImageOpenSubgroup D j).toSubgroup) = 1 :=
      (QuotientGroup.eq_one_iff _).2 ⟨g, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    refine (Φq_single D c n j 1 _).trans ?_
    exact (congrArg₂ (fun (a : DiamondGroupModPow D n ⧸ PrimePowerImageSubgroup D n j) (b : WeightGroup D ⧸ (PrimePowerImageOpenSubgroup D j).toSubgroup) =>
      (MonoidAlgebra.single a (MonoidAlgebra.single b (1 : c.O)) : Tq D c n j)) (QuotientGroup.mk_one (PrimePowerImageSubgroup D n j)) hm).trans rfl
  · have hm : ((d ^ B.p ^ j : DiamondGroupModPow D n) : DiamondGroupModPow D n ⧸ PrimePowerImageSubgroup D n j) = 1 :=
      (QuotientGroup.eq_one_iff _).2 ⟨d, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    refine (Φq_single D c n j (d ^ B.p ^ j) 1).trans ?_
    exact (congrArg₂ (fun (a : DiamondGroupModPow D n ⧸ PrimePowerImageSubgroup D n j) (b : PrimePowerLevelAlgebra D c j) => (MonoidAlgebra.single a b : Tq D c n j))
      hm (map_one (ArtinSoluble.Iwasawa.proj (A := c.O) (PrimePowerImageOpenSubgroup D j)))).trans rfl

set_option maxHeartbeats 800000 in
theorem ker_le_freeQuotientIdeal [ArtinSoluble.PComplete B.p c.O] : Ideal.comap (fF D c n j) ⊥ ≤ aFree D c n j := by
  intro x hx
  have hx' : fF D c n j x = 0 := by rwa [Ideal.mem_comap, Ideal.mem_bot] at hx
  let y : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) := x
  have hc : ∀ d, y.coeff d ∈ ArtinSoluble.Iwasawa.augIdeal c.O ((PrimePowerImageOpenSubgroup D j : Set (WeightGroup D))) := by
    intro d
    rw [← ArtinSoluble.Iwasawa.ker_proj, RingHom.mem_ker]
    have h1 := congrArg (fun z : MonoidAlgebra (PrimePowerLevelAlgebra D c j) (DiamondGroupModPow D n) => z.coeff d) hx'
    exact ((MonoidAlgebra.coeff_mapRingHom _ y d).symm.trans h1).trans rfl
  have hJ : Ideal.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)) (ArtinSoluble.Iwasawa.augIdeal c.O ((PrimePowerImageOpenSubgroup D j : Set (WeightGroup D)))) ≤
      aFree D c n j := by
    rw [Ideal.map_le_iff_le_comap, ArtinSoluble.Iwasawa.augIdeal_le]
    rintro g ⟨h, rfl⟩
    rw [Ideal.mem_comap, map_sub, map_one]
    exact Ideal.subset_span (Or.inl ⟨h, rfl⟩)
  have hx2 : x = ∑ d ∈ y.coeff.support, LevelWeightDiamondAlgebra.of D c d * algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (y.coeff d) := by
    refine (MonoidAlgebra.sum_coeff_single y).symm.trans ?_
    exact Finset.sum_congr rfl fun d _ => (by
      exact (show (MonoidAlgebra.single d 1 * MonoidAlgebra.single 1 (y.coeff d) : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) =
        MonoidAlgebra.single d (y.coeff d) by rw [MonoidAlgebra.single_mul_single, mul_one, one_mul]).symm)
  rw [hx2]
  exact Ideal.sum_mem _ fun d _ => Ideal.mul_mem_left _ _ (hJ (Ideal.mem_map_of_mem _ (hc d)))

set_option maxHeartbeats 800000 in
theorem ker_le_aFree [ArtinSoluble.PComplete B.p c.O] : RingHom.ker (Φq D c n j) ≤ aFree D c n j := by
  intro x hx
  have hfx : fF D c n j x ∈ RingHom.ker (groupAlgebraQuotientHom D c n j) := hx
  have h1 := ker_mapDomain_le (R := PrimePowerLevelAlgebra D c j) (PrimePowerImageSubgroup D n j) hfx
  let A2 : Ideal (LevelWeightDiamondAlgebra D c n) := Ideal.span {x | ∃ d : DiamondGroupModPow D n, x = LevelWeightDiamondAlgebra.of D c (d ^ (B.p ^ j)) - 1}
  have hmap : Ideal.span {y : MonoidAlgebra (PrimePowerLevelAlgebra D c j) (DiamondGroupModPow D n) | ∃ h ∈ PrimePowerImageSubgroup D n j, y = MonoidAlgebra.of _ _ h - 1} ≤
      Ideal.map (fF D c n j) A2 := by
    rw [Ideal.span_le]
    rintro y ⟨h, ⟨d, rfl⟩, rfl⟩
    have e : fF D c n j (LevelWeightDiamondAlgebra.of D c (d ^ B.p ^ j) - 1) =
        (MonoidAlgebra.single (d ^ B.p ^ j) 1 : MonoidAlgebra (PrimePowerLevelAlgebra D c j) (DiamondGroupModPow D n)) - 1 := by
      rw [map_sub, map_one]
      exact congrArg (· - 1) ((fF_single_eq_single_proj D c n j _ 1).trans (congrArg _ (map_one _)))
    have := Ideal.mem_map_of_mem (fF D c n j)
      (Ideal.subset_span ⟨d, rfl⟩ : LevelWeightDiamondAlgebra.of D c (d ^ B.p ^ j) - 1 ∈ A2)
    exact (congrArg (· ∈ Ideal.map (fF D c n j) A2) e).mp this
  have h3 : x ∈ Ideal.comap (fF D c n j) (Ideal.map (fF D c n j) A2) := hmap h1
  rw [Ideal.comap_map_of_surjective _ (fF_surjective₂ D c n j)] at h3
  refine (sup_le ?_ (ker_le_freeQuotientIdeal D c n j)) h3
  rw [aFree]
  exact Ideal.span_mono Set.subset_union_right

set_option maxHeartbeats 800000 in
theorem Φq_alg (a : c.O) : Φq D c n j (algebraMap c.O (LevelWeightDiamondAlgebra D c n) a) = algebraMap c.O (Tq D c n j) a :=
  (Φq_single D c n j 1 (algebraMap c.O (WeightIwasawaAlgebra D c) a)).trans
    (congrArg₂ (fun (q : DiamondGroupModPow D n ⧸ PrimePowerImageSubgroup D n j) (b : PrimePowerLevelAlgebra D c j) => (MonoidAlgebra.single q b : Tq D c n j))
      (QuotientGroup.mk_one _) ((ArtinSoluble.Iwasawa.proj (A := c.O) (PrimePowerImageOpenSubgroup D j)).commutes a))

end freeq
end ArtinGaloisProofs.NebentypusInvariants

namespace ArtinGaloisProofs.NebentypusInvariants
open ArtinGalois.Fam
set_option maxHeartbeats 800000 in
theorem quotient_freeIdeal_free_and_finite (hO : CoefficientRingProperties) (hS : WeightRingProperties) : ∀ (B : Base) (D : Datum B) (c : Coef B) (n j : ℕ),
    Module.Free c.O (LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j) ∧ Module.Finite c.O (LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j) := by
  intro B D c n j
  haveI : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := zW hS D c
  haveI : ArtinSoluble.PComplete B.p c.O := coefficientRing_pComplete₂ hO c
  have hk : aFree D c n j = RingHom.ker (Φq D c n j) :=
    le_antisymm (aFree_le_ker D c n j) (ker_le_aFree D c n j)
  let ΦA : LevelWeightDiamondAlgebra D c n →ₐ[c.O] Tq D c n j := { Φq D c n j with commutes' := Φq_alg D c n j }
  have hk' : aFree D c n j = RingHom.ker ΦA := hk
  let e := ((Ideal.quotientEquivAlgOfEq c.O hk').trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := ΦA) (Φq_surj D c n j))).toLinearEquiv
  haveI : NeZero (B.p ^ n) := ⟨pow_ne_zero _ B.fp.out.ne_zero⟩
  haveI : Module.Free c.O (PrimePowerLevelAlgebra D c j) := Module.Free.of_equiv (MonoidAlgebra.coeffLinearEquiv c.O).symm
  haveI : Module.Finite c.O (PrimePowerLevelAlgebra D c j) := Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv c.O).symm
  haveI : Module.Free c.O (Tq D c n j) := Module.Free.of_equiv (MonoidAlgebra.coeffLinearEquiv c.O).symm
  haveI : Module.Finite c.O (Tq D c n j) := Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv c.O).symm
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
end ArtinGaloisProofs.NebentypusInvariants
