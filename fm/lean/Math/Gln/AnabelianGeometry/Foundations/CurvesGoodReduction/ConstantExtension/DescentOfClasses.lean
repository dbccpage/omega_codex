import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DescentOfClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

universe u

namespace PadicSections
namespace V

open B

def FixedPlaceOverDegreeOne : Prop := ∀ (K k F₀ F : Type u) [Field K] [PerfectField K] [Field k]
  [IsAlgClosed k] [Field F₀] [Field F] [Algebra K k] [Algebra k F] [Algebra F₀ F] [Algebra K F₀]
  [Algebra K F] [IsScalarTower K k F] [IsScalarTower K F₀ F],
  IsAlgebraicConstantExtension K k F₀ F → IsFunField K F₀ → IsFunField k F →
  ∀ V₀ : HPlace K F₀, V₀.deg = 1 → ∃ (P : HPlace k F) (t : F), IsUnif P t ∧
    ∀ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s → HPlace.push s P = P ∧ s.σ t = t

theorem CPDesc_all : CurveBasicProperties.{u} → FixedPlaceOverDegreeOne.{u} → FixedClassDescent.{u} := by
  intro hBase hPl K k F₀ F _ _ _ _ _ _ _ _ _ _ _ _ _ hC hF₀ hF V₀ hV₀ c hc
  classical
  obtain ⟨⟨g, hG⟩, hU, hDiv, hL, -, hdeg, -⟩ := hBase k F hF
  obtain ⟨P, t, ht, hPt⟩ := hPl K k F₀ F hC hF₀ hF V₀ hV₀
  obtain ⟨D₀, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hex : ∀ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s → ∃ q : F, q ≠ 0 ∧
      IsDivOf k F q (HDiv.push s D₀ - D₀) ∧ CPDesc_Lead P t q 1 := by
    intro s hs
    have h1 := hc s hs
    change (QuotientAddGroup.mk (HDiv.push s D₀) : Pic k F) = QuotientAddGroup.mk D₀ at h1
    rw [QuotientAddGroup.eq_iff_sub_mem] at h1
    obtain ⟨q, hq, hqD⟩ := h1
    obtain ⟨a, ha⟩ := CPDesc_lead_exists (hdeg P) ht hqD
    refine ⟨q * algebraMap k F a⁻¹, mul_ne_zero hq ((map_ne_zero _).2 (inv_ne_zero ha.1)), ?_, ?_⟩
    · have := CPDesc_div_mul hqD (CPDesc_div_const (F := F) a⁻¹ (inv_ne_zero ha.1))
      rwa [add_zero] at this
    · have := CPDesc_lead_mul ht ha (CPDesc_lead_const P t a⁻¹ (inv_ne_zero ha.1))
      rwa [mul_inv_cancel₀ ha.1] at this
  choose! gf hgf0 hgfD hgfL using hex
  have hcoc : ∀ x y : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) x → GaloisFixesBaseFunctionField₂ (F₀ := F₀) y →
      gf (CPDesc_comp x y) = gf x * x.σ (gf y) := by
    intro x y hx hy
    have hxy := CPDesc_gal_comp hx hy
    have hq0 : gf x * x.σ (gf y) ≠ 0 :=
      mul_ne_zero (hgf0 x hx) (by simpa using hgf0 y hy)
    have hqD : IsDivOf k F (gf x * x.σ (gf y)) (HDiv.push (CPDesc_comp x y) D₀ - D₀) := by
      have := CPDesc_div_mul (hgfD x hx) (CPDesc_div_push x (hgfD y hy))
      convert this using 1
      rw [CPDesc_dpush_comp, map_sub]
      abel
    have hr := CPDesc_div_mul (hgfD _ hxy) (CPDesc_div_inv hqD)
    rw [add_neg_cancel] at hr
    obtain ⟨a, ha⟩ := exists_eq_const_of_isDivOf_zero hL hr
    have heq : gf (CPDesc_comp x y) = algebraMap k F a * (gf x * x.σ (gf y)) := by
      rw [← ha, inv_mul_cancel_right₀ hq0]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at heq
      exact hgf0 _ hxy heq
    have hlq : CPDesc_Lead P t (gf x * x.σ (gf y)) 1 := by
      have := CPDesc_lead_mul ht (hgfL x hx)
        (CPDesc_lead_push x (hPt x hx).1 (hPt x hx).2 (hgfL y hy))
      rwa [← CPDesc_tauHom_apply, map_one, mul_one] at this
    have hl2 := CPDesc_lead_mul ht (CPDesc_lead_const P t a ha0) hlq
    rw [mul_one, ← heq] at hl2
    have := CPDesc_lead_unique ht (hgfL _ hxy) hl2
    rw [← this, map_one, one_mul] at heq
    exact heq
  have hpole : ∀ Q : HPlace k F, ∃ (h : F) (E : HDiv k F), h ≠ 0 ∧ IsDivOf k F h E ∧ E Q < 0 ∧
      ∀ V, V ≠ Q → 0 ≤ E V := CPDesc_pole hU hDiv hL hG hdeg
  choose hQ EQ hQ0 hQE hQneg hQPositive using hpole
  have hlev : ∀ Q : HPlace k F, ∃ A : Finset k, ∀ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s →
      (∀ a ∈ A, CPDesc_tau s a = a) → s.σ (hQ Q) = hQ Q := fun Q => CPDesc_level hC.2.1 (hQ Q)
  choose AQ hAQ using hlev
  set A : Finset k := D₀.support.biUnion AQ with hAdef
  have hfixD : ∀ n : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) n → (∀ a ∈ A, CPDesc_tau n a = a) →
      HDiv.push n D₀ = D₀ := by
    intro n hn hnA
    apply CPDesc_fix_div
    intro Q hQs
    apply CPDesc_fix_place hU (hQE Q) (hQneg Q) (hQPositive Q) n
    apply hAQ Q n hn
    intro a ha
    exact hnA a (Finset.mem_biUnion.mpr ⟨Q, hQs, ha⟩)
  have hgf1 : ∀ n : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) n → (∀ a ∈ A, CPDesc_tau n a = a) →
      gf n = 1 := by
    intro n hn hnA
    have h1 := hgfD n hn
    rw [hfixD n hn hnA, sub_self] at h1
    obtain ⟨a, ha⟩ := exists_eq_const_of_isDivOf_zero hL h1
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [map_zero] at ha; exact hgf0 n hn ha
    have hl := hgfL n hn
    rw [ha] at hl
    have := CPDesc_lead_unique ht (CPDesc_lead_const P t a ha0) hl
    rw [ha, this, map_one]
  have hfin := CPDesc_finite (K := K) (F := F) (F₀ := F₀) hC.1 A
  set T := {φ : A → k | ∃ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s ∧
    ∀ a : A, φ a = CPDesc_tau s a} with hTdef
  haveI : Fintype T := hfin.fintype
  have hrep : ∀ φ : T, ∃ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s ∧
      ∀ a : A, φ.1 a = CPDesc_tau s a := fun φ => φ.2
  choose rep hrepG hrepτ using hrep
  let Mn := Algebra.adjoin K (A : Set k)
  let χ : T → (Mn →* F) := fun φ =>
    { toFun := fun m => algebraMap k F (CPDesc_tau (rep φ) (m : k))
      map_one' := by simp [← CPDesc_tauHom_apply]
      map_mul' := fun a b => by simp [← CPDesc_tauHom_apply] }
  have hχinj : Function.Injective χ := by
    intro φ ψ h
    apply Subtype.ext
    funext a
    have := DFunLike.congr_fun h ⟨(a : k), Algebra.subset_adjoin a.2⟩
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk] at this
    rw [hrepτ φ a, hrepτ ψ a]
    exact (algebraMap k F).injective this
  have hli : LinearIndependent F (fun φ : T => (χ φ : Mn → F)) :=
    (linearIndependent_monoidHom Mn F).comp χ hχinj
  let φid : T := ⟨fun a => CPDesc_tau CPDesc_id a, CPDesc_id, CPDesc_gal_id (F₀ := F₀),
    fun a => rfl⟩
  have hm : ∃ m : Mn, ∑ φ : T, χ φ m * gf (rep φ) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h := Fintype.linearIndependent_iff.mp hli (fun φ => gf (rep φ)) (by
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hcon m]
      exact Finset.sum_congr rfl fun φ _ => mul_comm _ _)
    exact hgf0 _ (hrepG φid) (h φid)
  obtain ⟨m, hm0⟩ := hm
  set w : F := ∑ φ : T, χ φ m * gf (rep φ) with hwdef
  have hkey : ∀ z : ConstantPreservingAut₃ k F, ∀ hz : GaloisFixesBaseFunctionField₂ (F₀ := F₀) z,
      algebraMap k F (CPDesc_tau z m) * gf z =
        χ ⟨fun a => CPDesc_tau z a, z, hz, fun a => rfl⟩ m *
          gf (rep ⟨fun a => CPDesc_tau z a, z, hz, fun a => rfl⟩) := by
    intro z hz
    set ψ : T := ⟨fun a => CPDesc_tau z a, z, hz, fun a => rfl⟩ with hψ
    set r := rep ψ with hrdef
    have hr := hrepG ψ
    have hagree : ∀ a : A, CPDesc_tau r a = CPDesc_tau z a := fun a => (hrepτ ψ a).symm
    set n := CPDesc_comp r.inv z with hndef
    have hn : GaloisFixesBaseFunctionField₂ (F₀ := F₀) n := CPDesc_gal_comp (CPDesc_gal_inv hr) hz
    have hnA : ∀ a ∈ A, CPDesc_tau n a = a := by
      intro a ha
      rw [hndef, CPDesc_tau_comp, ← hagree ⟨a, ha⟩, ← CPDesc_tau_comp, CPDesc_inv_comp,
        CPDesc_tau_id]
    have hzr : z = CPDesc_comp r n := by
      rw [hndef, ← CPDesc_comp_assoc, CPDesc_comp_inv, CPDesc_id_comp]
    have hgz : gf z = gf r := by
      rw [hzr, hcoc r n hr hn, hgf1 n hn hnA, map_one, mul_one]
    have hτz : CPDesc_tau z m = CPDesc_tau r m := by
      rw [hzr, CPDesc_tau_comp, CPDesc_tau_fix_adjoin (K := K) hn hnA m.2]
    rw [hgz, hτz]
    rfl
  have hfixw : ∀ y : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) y → gf y * y.σ w = w := by
    intro y hy
    have h1 : gf y * y.σ w = ∑ φ : T, algebraMap k F (CPDesc_tau (CPDesc_comp y (rep φ)) m) *
        gf (CPDesc_comp y (rep φ)) := by
      rw [hwdef, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [hcoc y (rep φ) hy (hrepG φ), CPDesc_tau_comp]
      show gf y * y.σ (algebraMap k F (CPDesc_tau (rep φ) m) * gf (rep φ)) = _
      rw [map_mul, CPDesc_tau_spec]
      ring
    let π : T → T := fun φ => ⟨fun a => CPDesc_tau (CPDesc_comp y (rep φ)) a,
      CPDesc_comp y (rep φ), CPDesc_gal_comp hy (hrepG φ), fun a => rfl⟩
    have hπ : Function.Injective π := by
      intro φ φ' h
      apply Subtype.ext
      funext a
      have := congrFun (congrArg Subtype.val h) a
      simp only [π, CPDesc_tau_comp] at this
      rw [hrepτ φ a, hrepτ φ' a]
      exact CPDesc_tau_injective y this
    rw [h1]
    exact Fintype.sum_bijective π (Finite.injective_iff_bijective.mp hπ) _ _
      fun φ => hkey _ (CPDesc_gal_comp hy (hrepG φ))
  have hw0 : w ≠ 0 := hm0
  obtain ⟨E, hE⟩ := hDiv w hw0
  refine ⟨D₀ + E, ?_, fun y hy => ?_⟩
  · rw [QuotientAddGroup.eq_iff_sub_mem, add_sub_cancel_left]
    exact ⟨w, hw0, hE⟩
  · have h1 := CPDesc_div_mul (hgfD y hy) (CPDesc_div_push y hE)
    rw [hfixw y hy] at h1
    have h2 := CPDesc_div_unique hU h1 hE
    have h3 : HDiv.push y D₀ + HDiv.push y E =
        D₀ + (HDiv.push y D₀ - D₀ + HDiv.push y E) := by abel
    rw [map_add, h3, h2]

theorem CPDesc_main : CurveBasicProperties.{0} → FixedPlaceOverDegreeOne.{0} → FixedClassDescent.{0} := CPDesc_all.{0}

end V
end PadicSections
