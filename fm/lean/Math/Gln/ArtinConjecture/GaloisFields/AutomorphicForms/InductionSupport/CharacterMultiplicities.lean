import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
open NumberField Filter Polynomial
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.l3b
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction (Chr ov ch)
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem dd1 {K : Fld} [NumberField K] : dualI (dualI ({BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm K} : Isob K)) = {BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm K} := by
  show ({cf (BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm K).f.dual.dual _} : Isob K) = _
  rw [AutomorphicRepresentationsGL.Cusp.dual_dual]; rfl

theorem tens_one (s : Multiset ℂ) : tens s {1} = s := by
  induction s using Multiset.induction_on <;> simp_all [tens]

theorem cnt {h : k ≤ k'} (π : CF k) (p : CF k') (u : π.f.Unitary) (u' : p.f.Unitary)
    (e : ∀ᶠ v in cofinite, ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (satI {p} w)) = eulerPolynomial₂ (satI {π} v))
    (v : AutomorphicTensorProduct.Pl k) (μ : Chr (ptV k v)) (hμ : Continuous μ) :
    (isobaricSupport {π} v).count (ch μ) = ∑ w ∈ ov h v, (isobaricSupport {p} w).count (ch (BaseChangeAndInduction.cN h w μ)) := by
  have U : AutomorphicTensorProduct.Unit ({π} : Isob k) := BaseChangeAndInduction.LocalBaseChange₃.unit_single u
  have U' : AutomorphicTensorProduct.Unit ({p} : Isob k') := BaseChangeAndInduction.LocalBaseChange₃.unit_single u'
  obtain ⟨c, c0, hc⟩ := BaseChangeAndInduction.LocalBaseChange₃.pairs BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob (h := h) (A' := {p}) (B' := dualI {BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm k'})
    (X := {π}) (Y := dualI {BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm k}) U' (by rw [dd1]; exact BaseChangeAndInduction.LocalBaseChange₃.unitary_trivialCuspForm) U
    (by rw [dd1]; exact BaseChangeAndInduction.LocalBaseChange₃.unitary_trivialCuspForm)
    (e.mono fun v ev => by simp only [dd1, BaseChangeAndInduction.LocalBaseChange₃.isobaricSatake_trivialCuspForm, tens_one]; exact ev)
  have H := hc v μ⁻¹ hμ.inv
  simp only [dd1, BaseChangeAndInduction.LocalBaseChange₃.isobaricSupport_trivialCuspForm, Multiset.map_singleton, BaseChangeAndInduction.twist_charClass, BaseChangeAndInduction.LocalBaseChange₃.mul_one'] at H
  have cu : ∀ w ∈ ov h v, Continuous (BaseChangeAndInduction.cN h w μ⁻¹) := fun w hw => BaseChangeAndInduction.continuous_compNorm (BaseChangeAndInduction.mem_placesOver₆.1 hw) hμ.inv
  have hS : BaseChangeAndInduction.AllCuspidal (isobaricSupport {π} v) := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global BaseChangeAndInduction.Main.glob _ _
  have hT : BaseChangeAndInduction.AllCuspidal ({ch (x := ptV k v) μ⁻¹} : Multiset _) := fun b m => by
    rw [Multiset.mem_singleton.1 m]; exact BaseChangeAndInduction.cuspidal_charClass hμ.inv
  have hS' : ∀ w, BaseChangeAndInduction.AllCuspidal (isobaricSupport {p} w) := fun w => BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global BaseChangeAndInduction.Main.glob _ _
  have hT' : ∀ w ∈ ov h v, BaseChangeAndInduction.AllCuspidal ({ch (x := ptV k' w) (BaseChangeAndInduction.cN h w μ⁻¹)} : Multiset _) := fun w hw b m => by
    rw [Multiset.mem_singleton.1 m]; exact BaseChangeAndInduction.cuspidal_charClass (cu w hw)
  have d := BaseChangeAndInduction.G.gammaOrderProperties_of_allCuspidal (WeilDeligneTheory.F.psi_good (ptV k v)) hS hT
  have d' := fun w (hw : w ∈ ov h v) => BaseChangeAndInduction.G.gammaOrderProperties_of_allCuspidal (WeilDeligneTheory.F.psi_good (ptV k' w)) (hS' w) (hT' w hw)
  have ord : ∀ (t : Finset (AutomorphicTensorProduct.Pl k')), t ⊆ ov h v → ∀ s : ℂ,
      meromorphicOrderAt (fun s => ∏ w ∈ t, BaseChangeAndInduction.multisetGammaFactor (isobaricSupport {p} w) {ch (BaseChangeAndInduction.cN h w μ⁻¹)} (ψv w) s) s =
      ((∑ w ∈ t, (BaseChangeAndInduction.FF (isobaricSupport {p} w) {ch (BaseChangeAndInduction.cN h w μ⁻¹)} s : ℤ) -
        ∑ w ∈ t, (BaseChangeAndInduction.FF (isobaricSupport {p} w) {ch (BaseChangeAndInduction.cN h w μ⁻¹)} (s - 1) : ℤ) : ℤ)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ s; simp [meromorphicOrderAt_const]
    | insert a t ha ih =>
      intro hsub s
      rw [Finset.insert_subset_iff] at hsub
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      rw [BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero.order_mul (BaseChangeAndInduction.meromorphic_gamM_of_cuspidal (WeilDeligneTheory.F.psi_good _) (hS' a) (hT' a hsub.1))
        (BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero.prod t fun w hw => BaseChangeAndInduction.meromorphic_gamM_of_cuspidal (WeilDeligneTheory.F.psi_good _) (hS' w) (hT' w (hsub.2 hw))) s,
        ih hsub.2 s, (d' a hsub.1).1 s, ← WithTop.coe_add]
      congr 1; ring
  have key : (fun s => ∑ w ∈ ov h v, BaseChangeAndInduction.FF (isobaricSupport {p} w) {ch (BaseChangeAndInduction.cN h w μ⁻¹)} s) =
      fun s => BaseChangeAndInduction.FF (isobaricSupport {π} v) {ch μ⁻¹} s := by
    refine BaseChangeAndInduction.eq_of_sub_shift_eq_of_bounded_support ?_ d.2.1 fun s => ?_
    · choose B hB using fun w (hw : w ∈ ov h v) => (d' w hw).2.1
      refine ⟨∑ w ∈ (ov h v).attach, |B w.1 w.2|, fun s hs => ?_⟩
      obtain ⟨w, hw, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      exact ((hB w hw s h0).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun w => |B w.1 w.2|) (fun _ _ => abs_nonneg _) (Finset.mem_attach _ ⟨w, hw⟩))
    · have h1 := ord (ov h v) (Finset.Subset.refl _) s
      rw [H.order s, BaseChangeAndInduction.LocalBaseChange₃.meromorphicOrderAt_const_mul (BaseChangeAndInduction.meromorphic_gamM_of_cuspidal (WeilDeligneTheory.F.psi_good _) hS hT) (c0 v) s, d.1 s] at h1
      push_cast
      exact_mod_cast h1.symm
  have k0 := congrFun key 0
  simp only [BaseChangeAndInduction.rankinSelbergPoleOrder_zero, Multiset.map_singleton] at k0
  simp only [BaseChangeAndInduction.classDual_character, BaseChangeAndInduction.characterCompNorm_inv, BaseChangeAndInduction.LocalBaseChange₃.classScalarProduct_singleton_right] at k0
  exact k0.symm

end ArtinGaloisProofs.l3b
end
