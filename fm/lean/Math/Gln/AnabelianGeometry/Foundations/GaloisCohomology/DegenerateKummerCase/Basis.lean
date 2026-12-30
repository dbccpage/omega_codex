import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelUnits
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.WitnessReduction

noncomputable section

namespace PadicSections
namespace G

theorem finiteKummerKernelBasis_of_kernel_laws (hA1 : KummerKerClosedInFieldElement) (hA2 : KummerKerClosedInGroupElement) (hA3 : KummerKerLevelIndependent)
    (hA4 : AlgebraicIndependentCardBound) : FiniteKummerKernelBasis := by
  classical
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo hP0
  have hClp : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have hOmp : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have hOm : HE.OmAx l D := hR.2.1
  have h1 : kummerKerFieldSubgroupHyp p l D := hA1 p l hp hl hpl ka K hK D hR io ch hKo
  have h2 : kummerKerGaloisSubgroupHyp p l D := hA2 p l hp hl hpl ka K hK D hR io ch hKo
  have h3 : kummerKerLevelIndepHyp p l D := hA3 p l hp hl hpl ka K hK D hR io ch hKo
  obtain ⟨r, x, hrel⟩ := exists_family_int_relation_kummerClassOfUnit p l D hp hOm h1 h2 h3 hP0 hA4
  have hmono : Monotone D.Omm := hOm.2.1
  have hKmono : Monotone D.Km := hOm.2.2.2.2.2.2.1
  let lev : Fin r → ℕ := fun i => Classical.choose (hOm.2.2.1 ((x i : D.Om)))
  have hlev : ∀ i, ((x i : D.Om)) ∈ D.Omm (lev i) :=
    fun i => Classical.choose_spec (hOm.2.2.1 ((x i : D.Om)))
  have hxm : ∀ i, ((x i : D.Om)) ∈ D.Omm (Finset.univ.sup lev) :=
    fun i => hmono (Finset.le_sup (Finset.mem_univ i)) (hlev i)
  refine ⟨Finset.univ.sup lev, Finset.univ.image (fun i => ((x i : D.Om))), ?_, ?_⟩
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨hxm i, (x i).ne_zero⟩
  intro g hg hgx n m' hmm y hy hy0 γ hγ
  set m := Finset.univ.sup lev with hmdef
  have hxg : ∀ i, HE.InKummerKernel p l D m (x i) g :=
    fun i => hgx _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hNorm : ∀ k, (D.Km k).fixingSubgroup.Normal := fun k => by
    have : Normal K (D.Km k) := (hOm.2.2.2.2.2.2.2.1 k).2.to_normal
    rw [← IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  have hγm : γ ∈ (D.Km m).fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone (hKmono hmm) hγ
  have hginv : g⁻¹ ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup :=
    ⟨Subgroup.inv_mem _ hg.1, fun y hy => by
      conv_lhs => rw [← hg.2 y hy]
      exact AlgEquiv.symm_apply_apply g y⟩
  have hxgk : ∀ i k, HE.InKummerKernel p l D m (x i) (g ^ k) := by
    intro i k
    have h2i := h2 m (x i) (hxm i) (x i).ne_zero
    induction k with
    | zero =>
      have := h2i.1 g hg g⁻¹ hginv (hxg i) (h2i.2.1 g hg (hxg i))
      rwa [mul_inv_cancel] at this
    | succ k ih =>
      rw [pow_succ]
      exact h2i.1 _ (pow_of_mem_barPart p D m g hg k) g hg ih (hxg i)
  have hgnb := pow_of_mem_barPart p D m g hg n
  have hinvb : (g ^ n)⁻¹ ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup :=
    ⟨Subgroup.inv_mem _ hgnb.1, fun y hy => by
      conv_lhs => rw [← hgnb.2 y hy]
      exact AlgEquiv.symm_apply_apply (g ^ n) y⟩
  have hconjb : γ * g ^ n * γ⁻¹ ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup :=
    ⟨(hNorm m).conj_mem _ hgnb.1 γ, fun y hy => by
      simp only [AlgEquiv.mul_apply]
      have hy1 : γ⁻¹ y ∈ HE.kSet (K := K) p := apply_mem_kSet p _ y hy
      rw [hgnb.2 _ hy1]
      exact AlgEquiv.apply_symm_apply γ y⟩
  have hce : (g ^ n)⁻¹ * γ * g ^ n * γ⁻¹ = (g ^ n)⁻¹ * (γ * g ^ n * γ⁻¹) := by
    simp only [mul_assoc]
  have hcb' : (g ^ n)⁻¹ * γ * g ^ n * γ⁻¹ ∈ HE.barPart (K := K) p (D.Km m').fixingSubgroup := by
    refine ⟨?_, fun y hy => ?_⟩
    · have h1' := (hNorm m').conj_mem γ hγ (g ^ n)⁻¹
      rw [inv_inv] at h1'
      exact Subgroup.mul_mem _ h1' (Subgroup.inv_mem _ hγ)
    · rw [hce, AlgEquiv.mul_apply, hconjb.2 y hy, hinvb.2 y hy]
  have hxc : ∀ i, HE.InKummerKernel p l D m' (x i) ((g ^ n)⁻¹ * γ * g ^ n * γ⁻¹) := by
    intro i
    have h2i := h2 m (x i) (hxm i) (x i).ne_zero
    have hk := h2i.1 _ hinvb _ hconjb (h2i.2.1 _ hgnb (hxgk i n))
      (h2i.2.2.2 γ hγm _ hgnb (hxgk i n))
    rw [← hce] at hk
    exact (h3 m m' hmm _ (hxm i) (x i).ne_zero _ hcb').1 hk
  let G' := kummerKerUnitsAt p l D h1 m' _ hcb'
  have hxG : ∀ i, x i ∈ G' := fun i => ⟨hmono hmm (hxm i), hxc i⟩
  obtain ⟨a, ha, cc, hr⟩ := hrel (Units.mk0 y hy0)
  have hprodG : ∏ i, x i ^ cc i ∈ G' :=
    Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (hxG i) _
  have hku : kummerClassOfUnit p l D hOm h1 h3 ((Units.mk0 y hy0) ^ a * ∏ i, x i ^ cc i) = 0 := by
    rw [kummerClassOfUnit_mul, kummerClassOfUnit_zpow]
    have e : kummerClassOfUnit p l D hOm h1 h3 (∏ i, x i ^ cc i) =
        ∑ i, cc i • kummerClassOfUnit p l D hOm h1 h3 (x i) := by
      rw [show kummerClassOfUnit p l D hOm h1 h3 (∏ i, x i ^ cc i) =
        (kummerPrimeFieldTwoValueDatum p l D hp hOm h1 h3).ka (∏ i, x i ^ cc i) from rfl, kummer_unitHomTrivialOnConstants_ka_prod]
      exact Finset.sum_congr rfl fun i _ => kummerClassOfUnit_zpow p l D hOm h1 h3 _ _
    rw [e]; exact hr
  have huZ := (kummerClassOfUnit_zero p l D hOm h1 h3 _).1 hku
  have hum : (((Units.mk0 y hy0) ^ a * ∏ i, x i ^ cc i : D.Omˣ) : D.Om) ∈ D.Omm m' := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.coe_prod, Units.val_mk0]
    refine (D.Omm m').mul_mem (zpow_mem hy _) (prod_mem fun i _ => ?_)
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem (hmono hmm (hxm i)) _
  have huK := ((mem_kummerTrivialUnits_iff p l D hOm h1 h2 h3 _ m' hum).1 huZ) _ hcb'
  have huG : (Units.mk0 y hy0) ^ a * ∏ i, x i ^ cc i ∈ G' := ⟨hum, huK⟩
  have hyaG : (Units.mk0 y hy0) ^ a ∈ G' := by
    have e : (Units.mk0 y hy0) ^ a = ((Units.mk0 y hy0) ^ a * ∏ i, x i ^ cc i) *
        (∏ i, x i ^ cc i)⁻¹ := by rw [mul_inv_cancel_right]
    rw [e]; exact Subgroup.mul_mem _ huG (Subgroup.inv_mem _ hprodG)
  have hyNG : (Units.mk0 y hy0) ^ a.natAbs ∈ G' := by
    rcases Int.natAbs_eq a with e | e
    · rw [e, zpow_natCast] at hyaG; exact hyaG
    · rw [e, zpow_neg, zpow_natCast] at hyaG; exact (Subgroup.inv_mem_iff _).1 hyaG
  have hyN := hyNG.2
  rw [Units.val_pow_eq_pow_val, Units.val_mk0] at hyN
  exact (h1 m' _ hcb').2.2.1 y hy hy0 a.natAbs (Int.natAbs_pos.2 ha) hyN

end G
end PadicSections
