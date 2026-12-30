import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FiniteProductMean.TruncatedExpansion
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FinitePlacesProduct
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGaloisProofs.LocalTraceVariables

theorem localFactor_eq_one {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (v : B.V) (a : B.P → ℂ) (ha : ∀ p, pl p = v → a p = 0)
    (g : W.K) : LocalExponentialFactor₂ W i v a g = 1 := by
  unfold LocalExponentialFactor₂
  have e1 : ∀ p : {p : B.P // pl p = v}, a p * W.x i p g = 0 := fun p => by rw [ha p.1 p.2, zero_mul]
  have e2 : ∀ p : {p : B.P // pl p = v}, a p * a (bar p) = 0 := fun p => by rw [ha p.1 p.2, zero_mul]
  simp only [e1, e2, tsum_zero, zero_div, sub_zero, Complex.exp_zero]

theorem diff_prod {ι Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (U : Set Z) (s : Finset ι)
    (g : ι → Z → ℂ) (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) U) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ s, g i z) U := by
  induction s using Finset.induction_on with
  | empty => simpa using differentiableOn_const (c := (1 : ℂ))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem a_bound {τ : Type} (P : Finset τ) (T : Finset (P → ℕ)) (J : (v : P) → Finset ℕ)
    (hT : T = Fintype.piFinset J) (q : τ → ℝ) (hq : ∀ v, 1 ≤ q v) (dg : τ → ℕ → ℕ) (x : ℝ)
    {Z : Type} (c : τ → ℕ → Z → ℂ) (z : Z) (K Cs : ℝ) (hK : 0 ≤ K)
    (hCs : ∑ v ∈ P, q v ^ (-2 : ℝ) ≤ Cs)
    (hbd : ∀ v (s : Finset ℕ), ∑ j ∈ s, ‖c v j z‖ ^ 2 * q v ^ (-2 * x * dg v j) ≤ 1 + K * q v ^ (-2 : ℝ)) :
    ∑ t ∈ T, ‖∏ v : P, c v (t v) z‖ ^ 2 / (∏ v : P, q v ^ dg v (t v)) ^ (2 * x) ≤ Real.exp (K * Cs) := by
  have hq0 : ∀ v, 0 < q v := fun v => lt_of_lt_of_le one_pos (hq v)
  have e : ∀ t : P → ℕ, ‖∏ v : P, c v (t v) z‖ ^ 2 / (∏ v : P, q v ^ dg v (t v)) ^ (2 * x) =
      ∏ v : P, (‖c v (t v) z‖ ^ 2 * q v ^ (-2 * x * dg v (t v))) := by
    intro t
    rw [norm_prod, ← Finset.prod_pow, ← Real.finsetProd_rpow _ _ (fun v _ => by have := hq0 v; positivity),
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Real.rpow_natCast (q v) (dg v (t v)), ← Real.rpow_mul (hq0 v).le, div_eq_mul_inv,
      ← Real.rpow_neg (hq0 v).le]
    congr 2
    ring
  simp only [e]
  rw [hT, ← Finset.prod_univ_sum (t := J) (f := fun (v : P) j => ‖c v j z‖ ^ 2 * q v ^ (-2 * x * dg v j))]
  calc ∏ v : P, ∑ j ∈ J v, ‖c v j z‖ ^ 2 * q v ^ (-2 * x * dg v j)
      ≤ ∏ v : P, (1 + K * q v ^ (-2 : ℝ)) :=
        Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun j _ => by have := hq0 v; positivity)
          fun v _ => hbd v (J v)
    _ ≤ Real.exp (∑ v : P, K * q v ^ (-2 : ℝ)) :=
        prod_le_exp _ _ fun v _ => by have := hq0 v; positivity
    _ ≤ Real.exp (K * Cs) := by
        refine Real.exp_le_exp.2 ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [Finset.sum_coe_sort P (fun v => q v ^ (-2 : ℝ))]
        exact hCs

theorem finiteProductMean_gluing {B : Base} (W : TowerWithFamilies B) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (hq : ∀ v, 2 ≤ B.q v)
    (hfinP : ∀ l : ℝ, {v : B.V | (B.q v : ℝ) ≤ l}.Finite)
    (Csum : ℝ) (hCsum : ∀ P : Finset B.V, ∑ v ∈ P, ((B.q v : ℝ) ^ (-2 : ℝ)) ≤ Csum)
    (i : W.Fam) (l : ℝ) (hl : 1 ≤ l) (hfb : ∀ f ∈ W.LenK i l, ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C)
    (φ : (v : B.V) → ℕ → grp W.n (B.split v) → ℂ) (dg : B.V → ℕ → ℕ)
    (hφc : ∀ v j, Continuous (φ v j)) (hφb : ∀ v j, ∃ C : ℝ, ∀ g, ‖φ v j g‖ ≤ C)
    (hon : ∀ v j k, ∫ g, φ v j g * conj (φ v k g) ∂W.hμ v = if j = k then 1 else 0)
    (hfd : ∀ v e, {j | dg v j ≤ e}.Finite)
    (horth : ∀ v e, ∀ h ∈ LocPoly W.n (B.split v) (W.ζ i v : ℂ) e, ∀ j, e < dg v j → ∫ g, h g * φ v j g ∂W.hμ v = 0)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (U : Set Z) (a : Z → B.P → ℂ) (R0 : Z → Prop)
    (Rs : ℝ → Z → Prop) (c : B.V → ℕ → Z → ℂ) (O K₁ : ℝ) (hO : 0 ≤ O) (hK : 0 ≤ K₁)
    (hSz : ∀ z v, v ∈ W.S → ∀ p, pl p = v → a z p = 0)
    (hcd : ∀ v j, DifferentiableOn ℂ (c v j) U)
    (hag : ∀ z, R0 z → ∀ v, v ∉ W.S → ∃ cc : PlaceSide (B.split v) → ℕ+ → ℂ, (∀ s k, a z (mkP v s k) = cc s k) ∧
       (Summable fun sk : PlaceSide (B.split v) × ℕ+ => ‖cc sk.1 sk.2‖) ∧
       ∀ e, ∀ h ∈ LocPoly W.n (B.split v) (W.ζ i v : ℂ) e,
         ∫ g, h g * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v : ℂ) cc g ∂W.hμ v = ∑' j, c v j z * ∫ g, h g * φ v j g ∂W.hμ v)
    (hbd : ∀ σ z, 0 ≤ σ → Rs σ z → ∀ v (s : Finset ℕ),
      ∑ j ∈ s, ‖c v j z‖ ^ 2 * (B.q v : ℝ) ^ (-2 * (σ + O) * dg v j) ≤ 1 + K₁ * (B.q v : ℝ) ^ (-2 : ℝ))
    (f : W.K → ℂ) (hf : f ∈ W.LenK i l) :
    ∃ F : Z → ℂ, DifferentiableOn ℂ F U ∧ (∀ z, R0 z → F z = TruncatedProductMean W i l f (a z)) ∧
      ∀ σ z, 0 ≤ σ → Rs σ z → ‖F z‖ ≤ Real.sqrt (Real.exp (K₁ * Csum)) * l ^ (σ + O) * W.integralLpNorm 2 f := by
  have := hp
  have hq1 : ∀ v, (1 : ℝ) ≤ B.q v := fun v => by have := hq v; exact_mod_cast (by omega : 1 ≤ B.q v)
  set Pl : Finset B.V := (hfinP l).toFinset.filter (fun v => v ∉ W.S) with hPldef
  have hPm : ∀ v, v ∈ Pl ↔ (B.q v : ℝ) ≤ l ∧ v ∉ W.S := fun v => by
    simp [Pl]
  have hP : ∀ v, (B.q v : ℝ) ≤ l → v ∉ W.S → v ∈ Pl := fun v h1 h2 => (hPm v).2 ⟨h1, h2⟩
  let J : (v : Pl) → Finset ℕ := fun v => (hfd v ⌊l⌋₊).toFinset
  have hJ : ∀ (v : Pl) j, j ∉ J v → ⌊l⌋₊ < dg v j := by
    intro v j hj
    simp only [J, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hj
    exact hj
  refine ⟨fun z => ∑ t ∈ Fintype.piFinset J, (∏ v : Pl, c v (t v) z) *
    ∫ g, f g * ∏ v : Pl, φ v (t v) (g v) ∂W.μK, ?_, ?_, ?_⟩
  · refine DifferentiableOn.fun_sum fun t _ => DifferentiableOn.mul_const ?_ _
    exact diff_prod U Finset.univ (fun (v : Pl) z => c v (t v) z) fun v _ => hcd v (t v)
  · intro z hz
    have hag' : ∀ v : Pl, ∃ cc : PlaceSide (B.split v) → ℕ+ → ℂ, (∀ s k, a z (mkP v s k) = cc s k) ∧
        (Summable fun sk : PlaceSide (B.split v) × ℕ+ => ‖cc sk.1 sk.2‖) ∧
        ∀ e, ∀ h ∈ LocPoly W.n (B.split v) (W.ζ i v : ℂ) e,
          ∫ g, h g * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v : ℂ) cc g ∂W.hμ v = ∑' j, c v j z * ∫ g, h g * φ v j g ∂W.hμ v :=
      fun v => hag z hz v ((hPm v).1 v.2).2
    choose cc hcc1 hcc2 hcc3 using hag'
    have hprod : ∀ g : W.K, (∏ᶠ (v : B.V) (_ : (B.q v : ℝ) ≤ l), LocalExponentialFactor₂ W i v (a z) g) =
        ∏ v : Pl, LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v : ℂ) (cc v) (g v) := by
      intro g
      have e1 : (∏ᶠ (v : B.V) (_ : (B.q v : ℝ) ≤ l), LocalExponentialFactor₂ W i v (a z) g) =
          ∏ v ∈ (hfinP l).toFinset, LocalExponentialFactor₂ W i v (a z) g :=
        finprod_mem_eq_finite_toFinset_prod (fun v => LocalExponentialFactor₂ W i v (a z) g) (hfinP l)
      rw [e1, ← Finset.prod_filter_of_ne (p := fun v => v ∉ W.S) (fun v _ hne hS =>
        hne (localFactor_eq_one W i v (a z) (fun p hp => hSz z v (by simpa using hS) p hp) g))]
      rw [← Finset.prod_coe_sort]
      exact Finset.prod_congr rfl fun v _ => localFactor_eq_onLocalGroup W i v (a z) (cc v) (hcc1 v) g
    unfold TruncatedProductMean
    simp only [hprod]
    exact (agree_w W hp hq i l hfb Pl hP φ dg hφc hφb horth cc hcc2 (fun v j => c v j z) hcc3 J hJ f hf).symm
  · intro σ z hσ hz
    have hx : 0 ≤ σ + O := by linarith
    have hnrm : 0 ≤ W.integralLpNorm 2 f := by unfold TowerWithFamilies.integralLpNorm; positivity
    have h := cs_bound (Fintype.piFinset J) (fun t => ∏ v : Pl, c v (t v) z)
      (fun t => ∫ g, f g * ∏ v : Pl, φ v (t v) (g v) ∂W.μK)
      (fun t => (∏ v : Pl, ((B.q v : ℝ) ^ dg v (t v))) ^ (2 * (σ + O))) ?_ (l ^ (σ + O))
      (Real.exp (K₁ * Csum)) (W.integralLpNorm 2 f ^ 2) (by positivity) ?_ ?_
      (bessel_w W hp i l hfb Pl φ hφc hφb hon _ f hf)
    · rw [Real.sqrt_sq hnrm] at h
      calc _ ≤ l ^ (σ + O) * Real.sqrt (Real.exp (K₁ * Csum)) * W.integralLpNorm 2 f := h
        _ = _ := by ring
    · intro t
      refine Real.rpow_pos_of_pos (Finset.prod_pos fun v _ => by have := hq1 v; positivity) _
    · intro t _ hb
      have hle : ∏ v : Pl, ((B.q v : ℝ) ^ dg v (t v)) ≤ l := by
        by_contra hlt
        push Not at hlt
        exact hb (coef_zero W hp hq i l hfb Pl hP φ dg hφc hφb horth t hlt f hf)
      calc (∏ v : Pl, ((B.q v : ℝ) ^ dg v (t v))) ^ (2 * (σ + O)) ≤ l ^ (2 * (σ + O)) :=
            Real.rpow_le_rpow (Finset.prod_nonneg fun v _ => by have := hq1 v; positivity) hle (by linarith)
        _ = (l ^ (σ + O)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1
            push_cast
            ring
    · exact a_bound Pl _ J rfl (fun v => (B.q v : ℝ)) hq1 dg (σ + O) c z K₁ Csum hK (hCsum Pl)
        (fun v s => by simpa [mul_assoc] using hbd σ z hσ hz v s)
end ArtinGaloisProofs.FinitePlacesProduct
