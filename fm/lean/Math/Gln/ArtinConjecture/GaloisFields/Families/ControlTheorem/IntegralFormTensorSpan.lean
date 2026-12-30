import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.IntegralFormControl
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.InvariantCoordinates
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.WeightLatticeComparison
open ArtinGalois.Fam ArtinGaloisProofs.CoefficientLatticeFiniteness Module
open DworkFamily.St (Ql)

section ring
variable {B : Base}

theorem mem_O (c : Coef B) (x : Ql B.p) :
    x ∈ CoeffIntegerSubring c ↔ x ∈ c.Ep ∧ (Valued.v : Valuation (Ql B.p) NNReal) x ≤ 1 := by
  show x ∈ Oof B c.Ep ↔ _
  unfold Oof
  rw [Subring.mem_inf]
  exact Iff.rfl

instance oVal (c : Coef B) : ValuationRing (CoeffIntegerSubring c) where
  cond' a b := by
    by_cases ha : (a : Ql B.p) = 0
    · exact ⟨0, Or.inr (Subtype.ext (by simp [ha]))⟩
    by_cases hle : (Valued.v : Valuation (Ql B.p) NNReal) (b : Ql B.p) ≤ (Valued.v : Valuation (Ql B.p) NNReal) (a : Ql B.p)
    · refine ⟨⟨(b : Ql B.p) / a, (mem_O c _).2 ⟨div_mem ((mem_O c _).1 b.2).1 ((mem_O c _).1 a.2).1, ?_⟩⟩, Or.inl ?_⟩
      · rw [map_div₀]
        exact div_le_one_of_le₀ hle zero_le
      · exact Subtype.ext (show (a : Ql B.p) * ((b : Ql B.p) / a) = b by field_simp)
    · push Not at hle
      have hb : (b : Ql B.p) ≠ 0 := by
        intro h
        rw [h, map_zero] at hle
        exact (not_lt.2 zero_le) hle
      refine ⟨⟨(a : Ql B.p) / b, (mem_O c _).2 ⟨div_mem ((mem_O c _).1 a.2).1 ((mem_O c _).1 b.2).1, ?_⟩⟩, Or.inr ?_⟩
      · rw [map_div₀]
        exact div_le_one_of_le₀ hle.le zero_le
      · exact Subtype.ext (show (b : Ql B.p) * ((a : Ql B.p) / b) = a by field_simp)

instance oFlat (c : Coef B) : Module.Flat (CoeffIntegerSubring c) (Ql B.p) := by
  refine (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 ?_
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h0 : ((a : CoeffIntegerSubring c) : Ql B.p) ≠ 0 := fun e => nonZeroDivisors.coe_ne_zero a (Subtype.ext e)
  have h1 : ((a : CoeffIntegerSubring c) : Ql B.p) * x = 0 := ha
  exact (Submodule.mem_bot _).2 ((mul_eq_zero.1 h1).resolve_left h0)
end ring

section basis
variable {L : Type} [Field L] {n m : ℕ}

lemma bT_mem_tensorPowerLattice (O : Subring L) (k : ∀ j : Fin m ⊕ Unit, κ n j) : bT L n m k ∈ TensorPowerLattice L n m O := by
  refine Submodule.subset_span ⟨fun j => bj L n m j (k j), fun q r => ?_, ?_, Basis.piTensorProduct_apply _ _⟩
  · show (Pi.basisFun L (Fin n) (show Fin n from k (.inl q))) r ∈ O
    generalize (show Fin n from k (.inl q)) = c
    rw [Pi.basisFun_apply, Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · show (Basis.singleton Unit L) (show Unit from k (.inr ())) ∈ O
    rw [Basis.singleton_apply]
    exact one_mem _

lemma int_of_coord (O : Subring L) {x : TensorPowerDetModel L n m} (hx : ∀ k, (bT L n m).repr x k ∈ O) :
    x ∈ TensorPowerLattice L n m O := by
  rw [← (bT L n m).sum_repr x]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem (TensorPowerLattice L n m O) (⟨_, hx k⟩ : O) (bT_mem_tensorPowerLattice O k)

variable [CharZero L] {a : Fin n → ℤ}

lemma S_le_span (W' : WeylData L n a) (O : Subring L) :
    W'.S ≤ Submodule.span L (W'.lat O : Set (TensorPowerDetModel L n W'.m)) := by
  intro y0 hy0
  rw [W'.rat] at hy0
  refine (Submodule.span_le.2 ?_) hy0
  intro y hy
  obtain ⟨hyS, hyQ⟩ := hy
  have hyQ' : y ∈ Submodule.span ℚ (TensorPowerLattice L n W'.m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n W'.m)) := hyQ
  have hc : ∀ k, (bT L n W'.m).repr y k ∈ (algebraMap ℚ L).range := by
    intro k
    clear hyS hyQ
    induction hyQ' using Submodule.span_induction with
    | mem x hx => exact bT_repr_mem_of_mem_tensorPowerLattice _ hx k
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, Finsupp.add_apply]; exact add_mem hx hz
    | smul q x _ hx =>
      rw [← algebraMap_smul L q x, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem ⟨q, rfl⟩ hx
  choose q hq using fun k => RingHom.mem_range.1 (hc k)
  let d : ℕ := ∏ k, (q k).den
  have hd : (d : L) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ => (q k).den_nz)
  have hint : ∀ k, ∃ z : ℤ, (d : ℚ) * q k = z := by
    intro k
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun k => (q k).den) (Finset.mem_univ k)
    refine ⟨e * (q k).num, ?_⟩
    have h1 : (d : ℚ) = ((q k).den : ℚ) * e := by exact_mod_cast he
    have h2 := Rat.mul_den_eq_num (q k)
    rw [h1]
    push_cast
    linear_combination (e : ℚ) * h2
  have hdy : (d : L) • y ∈ W'.lat O := by
    refine Submodule.subset_span ⟨W'.S.smul_mem _ hyS, int_of_coord O fun k => ?_⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hq k]
    obtain ⟨z, hz⟩ := hint k
    have h3 : (d : L) * algebraMap ℚ L (q k) = (z : L) := by
      rw [show (d : L) = algebraMap ℚ L (d : ℚ) by simp, ← map_mul, hz]
      simp
    rw [h3]
    exact intCast_mem O z
  have e : y = (d : L)⁻¹ • ((d : L) • y) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hdy)
end basis

section vq
variable {B : Base} {D : Datum B} {lam : RegularWeightTuple D}

noncomputable instance fintype_fac : Fintype (Fac D) := Fintype.ofFinite _

abbrev Idx (W : LowestWeightDataChoice D lam) : Type := ∀ i : Fac D, ∀ j : Fin (W i.tau).m ⊕ Unit, κ D.N j

def piTensorStandardBasis (W : LowestWeightDataChoice D lam) : Basis (Idx W) (Ql B.p) (AmbientWeightTensorSpace W) :=
  Basis.piTensorProduct (fun i : Fac D => bT (Ql B.p) D.N (W i.tau).m)

lemma piTensorStandardBasis_repr_mem (O : Subring (Ql B.p)) (W : LowestWeightDataChoice D lam) {x : AmbientWeightTensorSpace W} (hx : x ∈ WeylModuleLattice O W) (K : Idx W) :
    (piTensorStandardBasis W).repr x K ∈ O := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [piTensorStandardBasis, Basis.piTensorProduct_repr_tprod_apply]
    exact prod_mem fun i _ => bT_repr_mem_of_mem_tensorPowerLattice _ (Submodule.span_le.2 (fun y hy => hy.2) (hf i)) (K i)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem a.2 hx

lemma tprod_mem_span (O : Subring (Ql B.p)) (W : LowestWeightDataChoice D lam) (f : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N (W i.tau).m)
    (hf : ∀ i, f i ∈ (W i.tau).S) :
    PiTensorProduct.tprod (Ql B.p) f ∈ Submodule.span (Ql B.p) (WeylModuleLattice O W : Set (AmbientWeightTensorSpace W)) := by
  have h : ∀ i, ∃ (n : ℕ) (a : Fin n → Ql B.p) (g : Fin n → ((W i.tau).lat O : Set (TensorPowerDetModel (Ql B.p) D.N (W i.tau).m))),
      ∑ j, a j • (g j : TensorPowerDetModel (Ql B.p) D.N (W i.tau).m) = f i :=
    fun i => Submodule.mem_span_set'.1 (S_le_span (W i.tau) O (hf i))
  choose n a g hg using h
  have e : f = fun i => ∑ j, a i j • (g i j : TensorPowerDetModel (Ql B.p) D.N (W i.tau).m) := funext fun i => (hg i).symm
  rw [e, MultilinearMap.map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span
    ⟨fun i => (g i (r i) : TensorPowerDetModel (Ql B.p) D.N (W i.tau).m), fun i => (g i (r i)).2, rfl⟩))

theorem Vlam_integral_form_of_tensor_span (c : Coef B) (W : LowestWeightDataChoice D lam) : FullO2 c (WeylModuleLattice (CoeffIntegerSubring c) W) := by
  refine ⟨?_, ?_⟩
  · let Φ : WeylModuleLattice (CoeffIntegerSubring c) W →ₗ[CoeffIntegerSubring c] (Idx W → CoeffIntegerSubring c) :=
      { toFun := fun x K => ⟨(piTensorStandardBasis W).repr x K, piTensorStandardBasis_repr_mem _ W x.2 K⟩
        map_add' := fun x y => funext fun K => Subtype.ext (by
          show (piTensorStandardBasis W).repr ((x : AmbientWeightTensorSpace W) + y) K = (piTensorStandardBasis W).repr x K + (piTensorStandardBasis W).repr y K
          rw [map_add, Finsupp.add_apply])
        map_smul' := fun r x => funext fun K => Subtype.ext (by
          show (piTensorStandardBasis W).repr ((r : Ql B.p) • (x : AmbientWeightTensorSpace W)) K = (r : Ql B.p) * (piTensorStandardBasis W).repr x K
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]) }
    have hΦ : Function.Injective Φ := fun x y h => Subtype.ext ((piTensorStandardBasis W).repr.injective
      (Finsupp.ext fun K => congrArg Subtype.val (congrFun h K)))
    have key : ∀ z, (piTensorStandardBasis W).equivFun (LinearMap.liftBaseChange (Ql B.p) (WeylModuleLattice (CoeffIntegerSubring c) W).subtype z) =
        TensorProduct.piScalarRight (CoeffIntegerSubring c) (Ql B.p) (Ql B.p) (Idx W) (Φ.lTensor (Ql B.p) z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a x =>
        funext K
        rw [LinearMap.liftBaseChange_tmul, LinearMap.lTensor_tmul, TensorProduct.piScalarRight_apply,
          TensorProduct.piScalarRightHom_tmul, map_smul, Basis.equivFun_apply]
        show a * (piTensorStandardBasis W).repr x K = (piTensorStandardBasis W).repr x K * a
        exact mul_comm _ _
      | add x y hx hy => simp only [map_add, hx, hy]
    intro z1 z2 h
    have h1 := congrArg (piTensorStandardBasis W).equivFun h
    rw [key, key] at h1
    exact Module.Flat.lTensor_preserves_injective_linearMap Φ hΦ
      ((TensorProduct.piScalarRight (CoeffIntegerSubring c) (Ql B.p) (Ql B.p) (Idx W)).injective h1)
  · rw [LinearMap.range_liftBaseChange, Submodule.range_subtype]
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      have hx' : x ∈ Submodule.span (CoeffIntegerSubring c) {x | ∃ f : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N (W i.tau).m,
          (∀ i, f i ∈ (W i.tau).lat (CoeffIntegerSubring c)) ∧ x = PiTensorProduct.tprod (Ql B.p) f} := hx
      refine (Submodule.span_le (p := (Submodule.span (Ql B.p) {x : AmbientWeightTensorSpace W | ∃ f : (i : Fac D) → TensorPowerDetModel (Ql B.p) D.N (W i.tau).m,
        (∀ i, f i ∈ (W i.tau).S) ∧ x = PiTensorProduct.tprod (Ql B.p) f}).restrictScalars (CoeffIntegerSubring c))).2 ?_ hx'
      rintro _ ⟨f, hf, rfl⟩
      exact Submodule.subset_span ⟨f, fun i => (Submodule.span_le (p := (W i.tau).S.restrictScalars (CoeffIntegerSubring c))).2
        (fun y hy => hy.1) (hf i), rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨f, hf, rfl⟩
      exact tprod_mem_span (CoeffIntegerSubring c) W f hf
end vq
end ArtinGaloisProofs.WeightLatticeComparison
