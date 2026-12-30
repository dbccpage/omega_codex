import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.EilenbergZilber
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.CellDomain
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

variable {K : Type} [Field K] [NumberField K] {N : ℕ}


theorem int_simp_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (n : ℕ) (hn : n = 0)
    (f : (Fin n → ℝ) → F) : ∫ t in Setup.simp n, f t = f 0 := by
  subst hn
  have hs : Setup.simp 0 = Set.univ := by
    ext t; simp [Setup.simp]
  rw [hs, Measure.restrict_univ, show (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 from
    Measure.pi_of_empty _ 0, integral_dirac]

theorem pair_eq (tool : DifferentialFormLemmas) (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) (h4 : PullbackHasSum) (hG : GaussRay) (hC : PairFormDerivative)
    (hL : SideLE) (hE : EilenbergZilberPrism) (hS : ShuffleSumRecursive) (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (o : X.ι ≃ Fin (X.q + X.q' + 1)) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (hP : X.IsPol P) (hφ : X.IsTest φ) (κ : ℤˣ)
    (hκ : ∀ α : Frac X.ι, Good α → ∀ V : Fin (X.q + X.q' + 1) → X.ι → X.ι → ℂ, (∀ k, V k ∈ Dom X.ι) →
      ∫ u in Setup.simp (X.q + X.q'), ray ((eb X b).symm none) α (affineSimplexMap V u)
        (fun i => (eb X b i).elim 0 fun m => V m.succ - V 0) = (κ : ℂ) * gauss (fun i => Matrix.of (V (o i))) α)
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v : X.δ → ℂ)
    (hc' : ∀ i, c'.2 i ∈ X.cone) (hc : ∀ i, c.2 i ∈ X.cone)
    (β : (X.ι → X.ι → ℂ) → (X.ι → X.ι → ℂ) [⋀^Fin (X.q + X.q')]→L[ℝ] ℂ)
    (hβ1 : ContDiffOn ℝ ∞ β (Dom X.ι)) (hβ2 : ∀ H ∈ Dom X.ι, extDeriv β H = 0)
    (hβ3 : ∀ H ∈ Dom X.ι, ∀ w, β H w = fractionRayForm X b (X.frac P φ c'.1 c.1 v' v) H w) :
    sgn X * rayCell X b P φ c' c v' v - ((pullbackSign X * κ : ℤˣ) : ℂ) * shuffleSummand X o P φ c' v' c v =
      (if 0 < X.q then ∑ i : Fin (X.q + 1), (-1) ^ i.val *
        (((-sgn X) • TlR X b P φ c v c'.1 (c'.2 ∘ i.succAbove)) ⬝ᵥ v') else 0) +
      (if 0 < X.q' then ∑ j : Fin (X.q' + 1), (-1) ^ j.val *
        (((-(sgn X * (-1) ^ X.q)) • TrR X b P φ c' v' c.1 (c.2 ∘ j.succAbove)) ⬝ᵥ v) else 0) := by
  have hpull := (h4 K N X).2 P φ c'.1 c.1 v' v hP hφ
  obtain ⟨hl1, hl2, -, -⟩ := hL h1 h2 h3 h4 K N X b P φ hP hφ
  by_cases hpos : 0 < X.q + X.q'
  · have hm : X.q + X.q' = X.q + X.q' - 1 + 1 := by omega
    have hEZ := hE tool.2.2.1 tool.2.1 X.H (X.ι → X.ι → ℂ) (Dom X.ι) X.cone ArtinGaloisProofs.ThetaSmoothness.dom_open (convex_dom _)
      (convex_cone X) (fun p => F0 X p.1 p.2)
      (fun x hx x' hx' => ⟨(hC K N X x hx x' hx').1, (hpull.2 x hx x' hx').1⟩) X.q X.q' (X.q + X.q' - 1) hm β hβ1 hβ2
      c'.2 c.2 hc' hc
    rw [rayCell_eq hC h4 X b P φ hP hφ c' c v' v hc' hc β hβ3, hEZ,
      gauss_sum hS h4 X b o P φ hP hφ κ hκ c' v' c v hc' hc β hβ3, ArtinGaloisProofs.EilenbergZilberSlant.sh_cob, ArtinGaloisProofs.EilenbergZilberSlant.cob_ofFn,
      ArtinGaloisProofs.EilenbergZilberSlant.cob_ofFn, List.length_ofFn, List.length_ofFn, if_neg (by omega), add_zero]
    have hPl : ∀ k : Fin (X.q + 1), ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn (c'.2 ∘ k.succAbove)) (List.ofFn c.2)
        (fun l => prism (hm ▸ β) (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l)) =
        TlR X b P φ c v c'.1 (c'.2 ∘ k.succAbove) ⬝ᵥ v' := by
      intro k
      rw [hl1 hpos c v c'.1 (c'.2 ∘ k.succAbove) v' hc (fun i => hc' _)]
      refine sh_congr' (fun p => p.1 ∈ X.cone ∧ p.2 ∈ X.cone) _ _ _ _ ?_ ?_
      · intro x hx y hy
        simp only [List.mem_ofFn, Set.mem_range, Function.comp_apply] at hx hy
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        exact ⟨hc' _, hc j⟩
      · intro l hlen hl
        simp only [List.length_ofFn] at hlen
        exact prism_eq h4 X b P φ hP hφ c'.1 c.1 v' v hpos β hβ3 hm l (by omega) hl
    have hPr : ∀ k : Fin (X.q' + 1), ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn c'.2) (List.ofFn (c.2 ∘ k.succAbove))
        (fun l => prism (hm ▸ β) (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l)) =
        TrR X b P φ c' v' c.1 (c.2 ∘ k.succAbove) ⬝ᵥ v := by
      intro k
      rw [hl2 hpos c' v' c.1 (c.2 ∘ k.succAbove) v hc' (fun i => hc _)]
      refine sh_congr' (fun p => p.1 ∈ X.cone ∧ p.2 ∈ X.cone) _ _ _ _ ?_ ?_
      · intro x hx y hy
        simp only [List.mem_ofFn, Set.mem_range, Function.comp_apply] at hx hy
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        exact ⟨hc' i, hc _⟩
      · intro l hlen hl
        simp only [List.length_ofFn] at hlen
        exact prism_eq h4 X b P φ hP hφ c'.1 c.1 v' v hpos β hβ3 hm l (by omega) hl
    simp only [hPl, hPr]
    have hTl : (if 0 < X.q then ∑ i : Fin (X.q + 1), (-1) ^ i.val *
        (((-sgn X) • TlR X b P φ c v c'.1 (c'.2 ∘ i.succAbove)) ⬝ᵥ v') else 0) =
        -sgn X * ∑ i : Fin (X.q + 1), (-1) ^ i.val * (TlR X b P φ c v c'.1 (c'.2 ∘ i.succAbove) ⬝ᵥ v') := by
      split_ifs with hq
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_dotProduct, smul_eq_mul]; ring
      · have h0 : ∀ i : Fin (X.q + 1), TlR X b P φ c v c'.1 (c'.2 ∘ i.succAbove) = 0 := by
          intro i
          unfold TlR
          rw [dif_pos hpos]
          funext k
          rw [List.eq_nil_of_length_eq_zero (by simp; omega : (List.ofFn (c'.2 ∘ i.succAbove)).length = 0),
            ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left]
          rfl
        simp [h0]
    have hTr : (if 0 < X.q' then ∑ j : Fin (X.q' + 1), (-1) ^ j.val *
        (((-(sgn X * (-1) ^ X.q)) • TrR X b P φ c' v' c.1 (c.2 ∘ j.succAbove)) ⬝ᵥ v) else 0) =
        -(sgn X * (-1) ^ X.q) * ∑ j : Fin (X.q' + 1), (-1) ^ j.val * (TrR X b P φ c' v' c.1 (c.2 ∘ j.succAbove) ⬝ᵥ v) := by
      split_ifs with hq
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_dotProduct, smul_eq_mul]; ring
      · have h0 : ∀ i : Fin (X.q' + 1), TrR X b P φ c' v' c.1 (c.2 ∘ i.succAbove) = 0 := by
          intro i
          unfold TrR
          rw [dif_pos hpos]
          funext k
          rw [List.eq_nil_of_length_eq_zero (by simp; omega : (List.ofFn (c.2 ∘ i.succAbove)).length = 0),
            ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right]
          rfl
        simp [h0]
    rw [hTl, hTr]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Units.val_mul, Int.cast_mul, ← sgn_eq]
    ring
  · have hq : X.q = 0 := by omega
    have hq' : X.q' = 0 := by omega
    haveI : IsEmpty (Fin X.q) := ⟨fun i => by have := i.isLt; omega⟩
    haveI : IsEmpty (Fin X.q') := ⟨fun i => by have := i.isLt; omega⟩
    rw [if_neg (by omega), if_neg (by omega), add_zero]
    have hnone : ∀ i, i = j0 X b := by
      intro i
      rw [← eb_symm_none, Equiv.eq_symm_apply]
      rcases h : eb X b i with _ | k
      · rfl
      · exact absurd k.isLt (by omega)
    have hR : rayCell X b P φ c' c v' v = ray (j0 X b) (X.frac P φ c'.1 c.1 v' v) (F0 X (c'.2 0) (c.2 0)) 0 := by
      unfold rayCell
      rw [int_simp_zero _ hq, int_simp_zero _ hq']
      have h1 : X.pt c'.2 0 = c'.2 0 := by simp [Setup.pt]
      have h2 : X.pt c.2 0 = c.2 0 := by simp [Setup.pt]
      rw [h1, h2]
      exact ray_congr _ _ _ _ _ fun i hi => absurd (hnone i) hi
    have hSh : shuffleSummand X o P φ c' v' c v = gauss (fun _ => X.form (c'.2 0) (c.2 0)) (X.frac P φ c'.1 c.1 v' v) := by
      unfold shuffleSummand
      rw [show Finset.powersetCard X.q (Finset.range (X.q + X.q')) = {∅} by rw [hq, hq']; simp,
        Finset.sum_singleton]
      simp only [Finset.filter_empty, Finset.card_empty, Finset.product_empty, pow_zero, one_mul, Nat.sub_zero]
      congr 1
      funext i
      have : (o i).val = 0 := by have := (o i).isLt; omega
      rw [this]
      simp [Setup.vx]
    have hK := hκ _ hpull.1 (fun _ => F0 X (c'.2 0) (c.2 0)) (fun _ => (hpull.2 _ (hc' 0) _ (hc 0)).1)
    rw [int_simp_zero _ (by omega)] at hK
    have hK' : ray (j0 X b) (X.frac P φ c'.1 c.1 v' v) (F0 X (c'.2 0) (c.2 0)) 0 =
        (κ : ℂ) * gauss (fun _ => X.form (c'.2 0) (c.2 0)) (X.frac P φ c'.1 c.1 v' v) := by
      have e : (fun _ : X.ι => X.form (c'.2 0) (c.2 0)) = (fun _ => Matrix.of (F0 X (c'.2 0) (c.2 0))) := rfl
      rw [e, ← hK, eb_symm_none]
      simp only [affineSimplexMap, sub_self, smul_zero, Finset.sum_const_zero, add_zero]
      exact ray_congr _ _ _ _ _ fun i hi => absurd (hnone i) hi
    rw [hR, hSh, hK']
    simp only [Units.val_mul, Int.cast_mul, ← sgn_eq]
    ring

theorem sideRay_of (tool : DifferentialFormLemmas) (hB : SmoothClosedRayForm) (hG : GaussRay) (hC : PairFormDerivative) (hL : SideLE) (hE : EilenbergZilberPrism) (hS : ShuffleSumRecursive) :
    SideRay := by
  intro h1 h2 h3 h4 K _ _ N X₀ b₀' o₀
  have hG' := hG h1 h2 h3
  refine ⟨pullbackSign X₀ * κΦ hG' X₀.Φ X₀.q X₀.q' b₀' o₀, fun X b o hF hb ho P φ hP hφ => ?_⟩
  have hε : pullbackSign X₀ * κΦ hG' X₀.Φ X₀.q X₀.q' b₀' o₀ = pullbackSign X * κΦ hG' X.Φ X.q X.q' b o := by
    obtain ⟨hΦ, hq, hq', -, -⟩ := hF
    rw [κΦ_congr hG' X.Φ X₀.Φ X.q X₀.q X.q' X₀.q' b b₀' o o₀ hΦ hq hq' hb ho]
    simp [pullbackSign, hΦ]
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hL h1 h2 h3 h4 K N X b P φ hP hφ
  refine ⟨fun c v a y => (-sgn X) • TlR X b P φ c v a y,
    fun c' v' a y => (-(sgn X * (-1) ^ X.q)) • TrR X b P φ c' v' a y, ?_, ?_, ?_⟩
  · intro c v hc g a u hu y hy
    simp only
    rw [hl3 c v hc g a u hu y hy, Matrix.mulVec_smul]
  · intro c' v' hc' g a u hu y hy
    simp only
    rw [hl4 c' v' hc' g a u hu y hy, Matrix.mulVec_smul]
  · intro c' v' c v hc' hc
    rw [hε]
    have hgood := ((h4 K N X).2 P φ c'.1 c.1 v' v hP hφ).1
    obtain ⟨β, hβ1, hβ2, hβ3⟩ := hB h1 h2 h3 X.ι _ hgood (X.q + X.q') (eb X b)
    exact pair_eq tool h1 h2 h3 h4 hG hC hL hE hS X b o P φ hP hφ _
      (Classical.choose_spec (hG' X.ι (X.q + X.q') (rayFormSlotEquiv b) o)) c' v' c v hc' hc β hβ1 hβ2
      (fun H hH w => by rw [hβ3 H hH w, fractionRayForm, eb_symm_none])


theorem cyc2P_of (hB : SmoothClosedRayForm) (hG : GaussRay) (hC : PairFormDerivative) (hL : SideLE) : ArtinGalois.Z.LinearConeReplacementOfFormLemmas := by
  unfold ArtinGalois.Z.LinearConeReplacementOfFormLemmas
  intro tool
  exact cyc2M_of_sideRay (sideRay_of tool hB hG hC hL eilenbergZilber_shuffle_holds shuffleSumRecursive_holds)


theorem cyc2P_of3 (hB : SmoothClosedRayForm) (hG : GaussRay) (hL : SideLE) : ArtinGalois.Z.LinearConeReplacementOfFormLemmas :=
  cyc2P_of hB hG pairFormDerivative_holds hL


theorem cyc2P_of4 (hB : SmoothClosedRayForm) (hG : GaussRay) (hl : SideLin) (he : SideEqv) : ArtinGalois.Z.LinearConeReplacementOfFormLemmas :=
  cyc2P_of3 hB hG (sideLE_of hl he)

end ArtinGaloisProofs.z6cyc2
