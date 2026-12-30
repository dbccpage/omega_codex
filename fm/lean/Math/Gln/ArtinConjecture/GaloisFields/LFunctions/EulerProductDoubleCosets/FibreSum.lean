import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductDoubleCosets.LocalOrbits
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6eul
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} (Λ : Lvl X)
  (F : ∀ w : RamanujanSelberg.Pl K, GL (Fin N) (w.adicCompletion K) → ℂ) (s : ℂ)

def phi (w : RamanujanSelberg.Pl K) (y : LocalLevelQuotient Λ w) : ℂ := F w y.out * ((‖y.out.val.det‖ : ℝ) : ℂ) ^ s

variable {F}

theorem F_out_o (hJ : ∀ w g, ∀ j ∈ Λ.J w, F w (g * j) = F w g) (w : RamanujanSelberg.Pl K) : F w (o Λ w).out = F w 1 := by
  have : (o Λ w).out ∈ Λ.J w := (mk_eq_o Λ _).1 (QuotientGroup.out_eq' _)
  have h := hJ w 1 _ this
  rw [one_mul] at h; exact h

theorem phi_o (hJ : ∀ w g, ∀ j ∈ Λ.J w, F w (g * j) = F w g) (h1 : ∀ w ∉ Λ.S, F w 1 = 1) (w : RamanujanSelberg.Pl K)
    (hw : w ∉ Λ.S) : phi Λ F s w (o Λ w) = 1 := by
  have hm : (o Λ w).out ∈ Λ.J w := (mk_eq_o Λ _).1 (QuotientGroup.out_eq' _)
  rw [phi, F_out_o Λ hJ, h1 w hw, norm_det_eq_one_of_mem_J Λ hm]; simp

theorem cpow_prod {ι : Type} (T : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : ℂ) :
    ∏ i ∈ T, ((f i : ℝ) : ℂ) ^ s = (((∏ i ∈ T, f i : ℝ)) : ℂ) ^ s := by
  refine Finset.induction_on T ?_ ?_
  · simp
  · intro a T ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf a) (Finset.prod_nonneg fun i _ => hf i)]

theorem fiber_val (hJ : ∀ w g, ∀ j ∈ Λ.J w, F w (g * j) = F w g) (h1 : ∀ w ∉ Λ.S, F w 1 = 1)
    (c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) :
    ∑' a : (fun a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => DoubleCoset.mk X.U X.U a.out) ⁻¹' {c},
        ∏ᶠ w, phi Λ F s w (θ Λ a.1.out w) =
      (Setup.adet c.out : ℂ) ^ s * ∏ᶠ w, ∑ᶠ g ∈ MulAction.orbit (Λ.J w)
        ((cpt w c.out : GL (Fin N) (w.adicCompletion K)) : _ ⧸ Λ.J w), F w g.out := by
  let T : Finset (RamanujanSelberg.Pl K) := Λ.S ∪ (θ_fin Λ c.out).toFinset
  have hT : ∀ w ∉ T, θ Λ c.out w = o Λ w ∧ w ∉ Λ.S := by
    intro w hw
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have horbT : ∀ w ∉ T, Orb Λ c.out w = {o Λ w} := fun w hw => by
    show MulAction.orbit (Λ.J w) (θ Λ c.out w) = {o Λ w}
    rw [(hT w hw).1]; exact orb_o Λ
  have hc : DoubleCoset.mk X.U X.U c.out = c := CompatibilityTheory.DoubleCoset.out_eq' _ _ c
  have hmem : ∀ a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, DoubleCoset.mk X.U X.U a.out = c ↔ ∀ w, θ Λ a.out w ∈ Orb Λ c.out w := by
    intro a; constructor
    · intro h; exact (doubleCoset_eq_iff_forall_mem_orbit Λ a.out c.out).1 (h.trans hc.symm)
    · intro h; exact ((doubleCoset_eq_iff_forall_mem_orbit Λ a.out c.out).2 h).trans hc
  have hoff : ∀ a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, DoubleCoset.mk X.U X.U a.out = c → ∀ w ∉ T, θ Λ a.out w = o Λ w := by
    intro a ha w hw
    have := (hmem a).1 ha w
    rw [horbT w hw] at this; exact this
  have hfin : ((fun a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => DoubleCoset.mk X.U X.U a.out) ⁻¹' {c}).Finite := fiber_fin c
  have := hfin.fintype
  rw [tsum_fintype]
  let O' : ∀ w, Finset (LocalLevelQuotient Λ w) := fun w => (orb_fin Λ c.out w).toFinset
  let ext : (∀ w ∈ T, LocalLevelQuotient Λ w) → ∀ w, LocalLevelQuotient Λ w := fun p w => if h : w ∈ T then p w h else o Λ w
  have hext : ∀ p, {w | ext p w ≠ o Λ w}.Finite := fun p => T.finite_toSet.subset fun w hw => by
    by_contra h
    exact hw (by simp only [ext, dif_neg (show w ∉ T from h)])
  have key : ∑ a : ↑((fun a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => DoubleCoset.mk X.U X.U a.out) ⁻¹' {c}),
      ∏ᶠ w, phi Λ F s w (θ Λ a.1.out w) =
      ∑ p ∈ T.pi O', ∏ x ∈ T.attach, phi Λ F s x.1 (p x.1 x.2) := by
    refine Finset.sum_bij' (fun a _ => fun w (_ : w ∈ T) => θ Λ a.1.out w)
      (fun p hp => ⟨lift Λ (ext p), ?_⟩) ?_ ?_ ?_ ?_ ?_
    · show DoubleCoset.mk X.U X.U (lift Λ (ext p)).out = c
      rw [hmem, θ_lift Λ _ (hext p)]
      intro w
      by_cases h : w ∈ T
      · simp only [ext, dif_pos h]
        exact (orb_fin Λ c.out w).mem_toFinset.1 (Finset.mem_pi.1 hp w h)
      · simp only [ext, dif_neg h, horbT w h]; exact Set.mem_singleton _
    · intro a _
      exact Finset.mem_pi.2 fun w _ => (orb_fin Λ c.out w).mem_toFinset.2 ((hmem a.1).1 a.2 w)
    · intro p _; exact Finset.mem_univ _
    · intro a _
      apply Subtype.ext
      apply quot_ext Λ
      rw [θ_lift Λ _ (hext _)]
      funext w
      by_cases h : w ∈ T
      · simp only [ext, dif_pos h]
      · simp only [ext, dif_neg h]; exact (hoff a.1 a.2 w h).symm
    · intro p _
      funext w hw
      show θ Λ (lift Λ (ext p)).out w = p w hw
      rw [θ_lift Λ _ (hext p)]; simp only [ext, dif_pos hw]
    · intro a _
      rw [Finset.prod_attach T (fun w => phi Λ F s w (θ Λ a.1.out w))]
      apply finprod_eq_prod_of_mulSupport_subset
      intro w hw
      by_contra h
      apply hw
      show phi Λ F s w (θ Λ a.1.out w) = 1
      rw [hoff a.1 a.2 w h]; exact phi_o Λ s hJ h1 w (hT w h).2
  rw [key, ← Finset.prod_sum]
  have hloc : ∀ w, ∑ y ∈ O' w, phi Λ F s w y = ((‖(cpt w c.out).val.det‖ : ℝ) : ℂ) ^ s *
      ∑ᶠ g ∈ MulAction.orbit (Λ.J w) ((cpt w c.out : GL (Fin N) (w.adicCompletion K)) : _ ⧸ Λ.J w), F w g.out := by
    intro w
    have e1 : MulAction.orbit (Λ.J w) ((cpt w c.out : GL (Fin N) (w.adicCompletion K)) : _ ⧸ Λ.J w) =
        ((O' w : Finset (LocalLevelQuotient Λ w)) : Set (LocalLevelQuotient Λ w)) := (orb_fin Λ c.out w).coe_toFinset.symm
    rw [e1, finsum_mem_coe_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [phi, norm_det_eq_of_mem_orbit Λ c.out y ((orb_fin Λ c.out w).mem_toFinset.1 hy)]; ring
  rw [Finset.prod_congr rfl fun w _ => hloc w, Finset.prod_mul_distrib]
  congr 1
  · rw [cpow_prod T _ (fun w => norm_nonneg _)]
    congr 2
    unfold Setup.adet
    symm
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    by_contra h
    apply hw
    show ‖(cpt w c.out).val.det‖ = 1
    exact norm_det_eq_one_of_mem_J Λ ((mk_eq_o Λ _).1 (hT w h).1)
  · symm
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    by_contra h
    apply hw
    have e2 : MulAction.orbit (Λ.J w) ((cpt w c.out : GL (Fin N) (w.adicCompletion K)) : _ ⧸ Λ.J w) =
        {o Λ w} := horbT w h
    show (∑ᶠ g ∈ MulAction.orbit (Λ.J w) ((cpt w c.out : GL (Fin N) (w.adicCompletion K)) : _ ⧸ Λ.J w),
      F w g.out) = 1
    rw [e2, finsum_mem_singleton, F_out_o Λ hJ, h1 w (hT w h).2]

end ArtinGaloisProofs.z6eul
