import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.PoleBound
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Z2c2
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L]

theorem sum_single_one_eq_one (P : HPlace K L) : (Finsupp.single P (1:ℤ)).sum (fun _ m => m) = 1 :=
  Finsupp.sum_single_index rfl

theorem sub_single_one_le {X : Type} (A : X →₀ ℤ) (P : X) : A - Finsupp.single P 1 ≤ A := by
  rw [Finsupp.le_def]; intro R
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

theorem LtL_Z2c_main (hy : IsConstantFieldExtension₂ k F K L) (hCR : ConstantReductionOfDivisors) (hA : DivisorOfReduction)
    {o : HPlace k F} {o' : HPlace K L} (ho : o'.1.comap (algebraMap F L) = o.1) (N : ℤ) (n : ℕ) :
    ∀ E : HDiv K L, 0 ≤ E → E.sum (fun _ m => m) = (n : ℤ) → ∃ X : Finset K, (∀ x ∈ X, x ≠ 0) ∧
      ∀ V : ValuationSubring K, IsRationalValuationSubring (k := k) V → (∀ x ∈ X, V.valuation x = 1) →
        ∀ E' : HDiv k F, IsDivisorReduction₂ V E E' →
          Module.finrank k (LSp (N • Finsupp.single o (1:ℤ) - E')) ≤
            Module.finrank K (LSp (N • Finsupp.single o' (1:ℤ) - E)) := by
  have hy0 := hy
  obtain ⟨hk, hK, hF, hL, hCS, hc, hW, hQ⟩ := hy
  haveI := hk; haveI := hK
  obtain ⟨⟨g, hg⟩, huF, hdivF, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨⟨g', hg'⟩, huL, hdivL, -⟩ := PadicSections.V.CBaseT_base K L hL
  have hrm : ∀ V : ValuationSubring K, IsRationalValuationSubring (k := k) V → ∃ r : HPlace K L → HPlace k F,
      ∀ R P, IsCompositePlace V R P ↔ r R = P := by
    intro V hV
    have h1 := (hCR k K F L hk hK hF hL hCS hc V hV.1 hV.2.1 hV.2.2).1
    choose r hr using fun R => (h1 R).exists
    exact ⟨r, fun R P => ⟨fun h => (h1 R).unique (hr R) h, fun h => h ▸ hr R⟩⟩
  induction n with
  | zero =>
    intro E hE hs
    have hEv : ∀ R, 0 ≤ E R := fun R => by have := hE R; simpa using this
    have hE0 : E = 0 := by
      ext R
      have h1 : ∀ R ∈ E.support, E R = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => hEv R)).1 (by simpa [Finsupp.sum] using hs)
      by_cases hR : R ∈ E.support
      · simpa using h1 R hR
      · simpa using hR
    subst hE0
    refine ⟨∅, by simp, fun V hV _ E' hE' => ?_⟩
    have : E' = 0 := by ext P; rw [hE' P]; simp
    subst this
    rw [sub_zero, sub_zero]; exact finrank_riemannRochSpace_smul_single_le hy0 ho N
  | succ n ih =>
    intro E hE hs
    have hEv : ∀ R, 0 ≤ E R := fun R => by have := hE R; simpa using this
    have hne : E ≠ 0 := by intro h; rw [h] at hs; simp at hs; omega
    obtain ⟨P, hP⟩ : ∃ P, E P ≠ 0 := by
      by_contra h; push Not at h; exact hne (Finsupp.ext h)
    have hP1 : 1 ≤ E P := by have := hEv P; omega
    set E0 := E - Finsupp.single P (1:ℤ) with hyp131
    have hEE : E = E0 + Finsupp.single P 1 := (sub_add_cancel E _).symm
    have hE0 : 0 ≤ E0 := by
      rw [Finsupp.le_def]; intro R
      simp only [E0, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · have := hEv R; omega
    have hs0 : E0.sum (fun _ m => m) = (n : ℤ) := by
      have h1 : E.sum (fun _ m => m) = E0.sum (fun _ m => m) + 1 := by
        rw [hEE, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_one_eq_one]
      rw [hs] at h1; push_cast at h1; omega
    obtain ⟨X0, hX0, hX0'⟩ := ih E0 hE0 hs0
    set A := N • Finsupp.single o' (1:ℤ) - E0 with hAdef
    have hAE : N • Finsupp.single o' (1:ℤ) - E = A - Finsupp.single P 1 := by rw [hEE, hAdef]; abel
    haveI hfA : FiniteDimensional K (LSp A) := (hg'.1 A).1
    haveI hfAP : FiniteDimensional K (LSp (A - Finsupp.single P 1)) := (hg'.1 _).1
    have hle : LSp (A - Finsupp.single P 1) ≤ LSp A := PadicSections.K.riemannRochSpace_mono₈ (sub_single_one_le A P)
    have hdrop : Module.finrank K (LSp A) ≤ Module.finrank K (LSp (A - Finsupp.single P 1)) + 1 := by
      have := PadicSections.K.riemann_roch_one_point_step K L hL (A - Finsupp.single P 1) P
      rwa [sub_add_cancel] at this
    by_cases hd : Module.finrank K (LSp (A - Finsupp.single P 1)) = Module.finrank K (LSp A)
    · refine ⟨X0, hX0, fun V hV hXV E' hE' => ?_⟩
      obtain ⟨r, hr⟩ := hrm V hV
      have hE'm := (divisor_reduction_iff_eq_mapDomain V r hr E E').1 hE'
      set E0' := E0.mapDomain r
      have hE0' : IsDivisorReduction₂ V E0 E0' := (divisor_reduction_iff_eq_mapDomain V r hr E0 E0').2 rfl
      have h1 := hX0' V hV hXV E0' hE0'
      have hE'0 : E' = E0' + Finsupp.single (r P) 1 := by
        rw [hE'm, hEE, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      haveI : FiniteDimensional k (LSp (N • Finsupp.single o (1:ℤ) - E0')) := (hg.1 _).1
      have he : N • Finsupp.single o (1:ℤ) - E' = (N • Finsupp.single o (1:ℤ) - E0') - Finsupp.single (r P) 1 := by
        rw [hE'0]; abel
      have h2 : Module.finrank k (LSp (N • Finsupp.single o (1:ℤ) - E')) ≤
          Module.finrank k (LSp (N • Finsupp.single o (1:ℤ) - E0')) := by
        rw [he]; exact Submodule.finrank_mono (PadicSections.K.riemannRochSpace_mono₈ (sub_single_one_le _ _))
      rw [hAE]; omega
    · have hlt : Module.finrank K (LSp (A - Finsupp.single P 1)) < Module.finrank K (LSp A) :=
        lt_of_le_of_ne (Submodule.finrank_mono hle) hd
      have hnle : ¬ LSp A ≤ LSp (A - Finsupp.single P 1) := fun h => by
        have := Submodule.finrank_mono h; omega
      obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnle
      have hf0 : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
      obtain ⟨Dg, hDg⟩ := hdivL f hf0
      have h1 : 0 ≤ Dg + A := (mem_riemannRochSpace_iff_nonneg huL hDg).1 (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hf)
      have h2 : ¬ 0 ≤ Dg + (A - Finsupp.single P 1) := fun h =>
        hf' (PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 ((mem_riemannRochSpace_iff_nonneg huL hDg).2 h))
      set E2 := Dg + A with hE2
      have hE2v : ∀ R, 0 ≤ E2 R := fun R => by have := h1 R; simpa using this
      have hE2P : E2 P = 0 := by
        by_contra hne2
        apply h2
        rw [Finsupp.le_def]; intro R
        have h3 := hE2v R
        simp only [E2, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply,
          Pi.sub_apply, Finsupp.single_apply] at h3 hne2 ⊢
        split_ifs with h
        · subst h; omega
        · omega
      have hB := placesSeparateUnderReduction k F K L hy0
      let XB : HPlace K L → Finset K := fun R' => if h : P ≠ R' then Classical.choose (hB P R' h) else ∅
      have hXB : ∀ R' (h : P ≠ R'), (∀ x ∈ XB R', x ≠ 0) ∧ ∀ V : ValuationSubring K, IsRationalValuationSubring (k := k) V →
          (∀ x ∈ XB R', V.valuation x = 1) → ∀ P₁ P₂ : HPlace k F, IsCompositePlace V P P₁ →
            IsCompositePlace V R' P₂ → P₁ ≠ P₂ :=
        fun R' h => by simp only [XB, dif_pos h]; exact Classical.choose_spec (hB P R' h)
      refine ⟨X0 ∪ E2.support.biUnion XB, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hX0 x hx
        · obtain ⟨R', -, hx'⟩ := Finset.mem_biUnion.1 hx
          by_cases h : P ≠ R'
          · exact (hXB R' h).1 x hx'
          · exact absurd hx' (by simp [XB, not_not.1 h])
      · intro V hV hXV E' hE'
        obtain ⟨r, hr⟩ := hrm V hV
        have hE'm := (divisor_reduction_iff_eq_mapDomain V r hr E E').1 hE'
        set E0' := E0.mapDomain r
        have hE0' : IsDivisorReduction₂ V E0 E0' := (divisor_reduction_iff_eq_mapDomain V r hr E0 E0').2 rfl
        have hIH := hX0' V hV (fun x hx => hXV x (Finset.mem_union_left _ hx)) E0' hE0'
        have hE'0 : E' = E0' + Finsupp.single (r P) 1 := by
          rw [hE'm, hEE, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        obtain ⟨f', D', hD', hRd⟩ := hA k F K L hy0 V hV f Dg ⟨hf0, hDg⟩
        have hD'm := (divisor_reduction_iff_eq_mapDomain V r hr Dg D').1 hRd
        have hro : r o' = o := (hr o' o).1 (LtL_Z2c_cm_o hy0 hV ho)
        set A' := N • Finsupp.single o (1:ℤ) - E0' with hA'def
        have hsum : D' + A' = E2.mapDomain r := by
          rw [hD'm, hE2, hAdef, hA'def, Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.smul_single,
            Finsupp.smul_single, Finsupp.mapDomain_single, hro]
        have hsum0 : 0 ≤ D' + A' := by
          rw [hsum]; exact nonneg_of_divisor_reduction ((divisor_reduction_iff_eq_mapDomain V r hr E2 _).2 rfl) h1
        have hsumP : (D' + A') (r P) = 0 := by
          rw [hsum, (divisor_reduction_iff_eq_mapDomain V r hr E2 _).2 rfl (r P)]
          refine Finset.sum_eq_zero fun R' hR' => ?_
          obtain ⟨hR's, hR'c⟩ := Finset.mem_filter.1 hR'
          have hPR : P ≠ R' := fun h => (Finsupp.mem_support_iff.1 hR's) (h ▸ hE2P)
          exfalso
          exact (hXB R' hPR).2 V hV (fun x hx => hXV x (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨R', hR's, hx⟩))) (r P) (r P) ((hr P (r P)).2 rfl) hR'c rfl
        have hin : f' ∈ LSp A' := PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 ((mem_riemannRochSpace_iff_nonneg huF hD'.2).2 hsum0)
        have hnin : f' ∉ LSp (A' - Finsupp.single (r P) 1) := fun h => by
          have h3 := (mem_riemannRochSpace_iff_nonneg huF hD'.2).1 (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 h) (r P)
          have h4 : (D' + (A' - Finsupp.single (r P) (1:ℤ)) : HDiv k F) (r P) = (D' + A' : HDiv k F) (r P) - 1 := by
            rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same]; ring
          have h5 : (0 : HDiv k F) (r P) ≤ (D' + (A' - Finsupp.single (r P) (1:ℤ)) : HDiv k F) (r P) := h3
          rw [h4, hsumP] at h5; simp at h5
        haveI : FiniteDimensional k (LSp A') := (hg.1 _).1
        have hlt' : Module.finrank k (LSp (A' - Finsupp.single (r P) 1)) < Module.finrank k (LSp A') :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (PadicSections.K.riemannRochSpace_mono₈ (sub_single_one_le _ _))
            (fun h => hnin (h ▸ hin)))
        have he : N • Finsupp.single o (1:ℤ) - E' = A' - Finsupp.single (r P) 1 := by
          rw [hE'0, hA'def]; abel
        rw [he, hAE]; omega
end Z2c2

theorem reductionDimensionBound_of_divisorOfReduction (hCR : ConstantReductionOfDivisors) (hA : DivisorOfReduction) : ReductionDimensionBound := by
  intro k F K L _ _ _ _ _ _ _ _ hy o o' ho N E hE
  have hn : 0 ≤ E.sum (fun _ m => m) := by
    unfold Finsupp.sum; exact Finset.sum_nonneg fun R _ => by have := hE R; simpa using this
  exact LtL_Z2c_main hy hCR hA ho N (E.sum (fun _ m => m)).toNat E hE (Int.toNat_of_nonneg hn).symm
end PadicSections.G.LocalCurveModels
