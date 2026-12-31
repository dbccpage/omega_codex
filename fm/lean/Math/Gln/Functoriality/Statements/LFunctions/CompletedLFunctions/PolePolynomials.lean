import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.EntireFunctionZeros
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.GammaDecay
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.PolePolynomials
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam)
open CompletedLFunctionTheory.EntireFunctionGluing (pol_zero pol_cons pol_ne pol_diff)

theorem multiset_map_coe_ofReal (g : ℂ → ℂ) (T : Multiset ℝ) : Multiset.map g (do let a ← T; pure (a : ℂ)) = T.map fun t : ℝ => g t := by
  rw [CompletedLFunctionTheory.VerticalStripDecay.cst, Multiset.map_map]
  rfl

theorem pol_add (p q : Multiset ℂ) (s : ℂ) : pol (p + q) s = pol p s * pol q s := by
  simp [pol]

theorem pol_edge (T : Multiset ℝ) (s : ℂ) : pol (edge T) s =
    pol (T.map fun t : ℝ => (t : ℂ) * I) s * pol (T.map fun t : ℝ => 1 + (t : ℂ) * I) s := by
  induction T using Multiset.induction_on with
  | empty => simp [pol, edge]
  | cons t T ih =>
    have e : edge (t ::ₘ T) = ((t : ℂ) * I) ::ₘ (1 + (t : ℂ) * I) ::ₘ edge T := by
      simp [edge, Multiset.insert_eq_cons]
      exact Multiset.cons_swap _ _ _
    rw [e, pol_cons, pol_cons, ih, Multiset.map_cons, Multiset.map_cons, pol_cons, pol_cons]
    ring

theorem pol_edge' (T : Multiset ℝ) (s : ℂ) : pol (edge T) (1 - s) =
    pol (T.map fun t : ℝ => -((t : ℂ) * I)) s * pol ((T.map (-·)).map fun t : ℝ => 1 + (t : ℂ) * I) s := by
  induction T using Multiset.induction_on with
  | empty => simp [pol, edge]
  | cons t T ih =>
    have e : edge (t ::ₘ T) = ((t : ℂ) * I) ::ₘ (1 + (t : ℂ) * I) ::ₘ edge T := by
      simp [edge, Multiset.insert_eq_cons]
      exact Multiset.cons_swap _ _ _
    rw [e, pol_cons, pol_cons, ih, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, pol_cons, pol_cons]
    push_cast
    ring

theorem lin_poly (z : ℂ) : RankinSelbergTheory.Poly fun s => s - z := fun a b => by
  refine ⟨|a| + |b| + ‖z‖ + 1, 1, fun s h1 h2 => ?_⟩
  have e1 : ‖s - z‖ ≤ ‖s‖ + ‖z‖ := norm_sub_le _ _
  have e2 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
  have e3 : |s.re| ≤ |a| + |b| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  have e4 := abs_nonneg s.im
  have e5 := norm_nonneg z
  have e6 := abs_nonneg a
  have e7 := abs_nonneg b
  rw [pow_one]
  nlinarith [mul_nonneg (add_nonneg (add_nonneg e6 e7) e5) e4]

theorem pol_poly (p : Multiset ℂ) : RankinSelbergTheory.Poly (pol p) := by
  induction p using Multiset.induction_on with
  | empty =>
    intro a b
    exact ⟨1, 0, fun s _ _ => by simp [pol]⟩
  | cons z p ih =>
    have : pol (z ::ₘ p) = fun s => (s - z) * pol p s := funext fun s => pol_cons z p s
    rw [this]
    exact CompletedLFunctionTheory.VerticalStripDecay.polyMul (lin_poly z) ih

section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {σ : k ≃+* K} {n : ℕ}
variable {ε : LocalCorrespondence.EpsilonFactorFunction} {A : Aux K} {χ : Fam K n} {χ₀ : TotallyRealAndCMFunctoriality.Fam k}

theorem fin_prod {s y : ℂ} (hL : ∀ v, InverseLocalLFactor₂ A χ (.inl v) s = LF χ₀ (plE σ v) s)
    (hy : HasProd (fun v => (LF χ₀ v s)⁻¹) y) : HasProd (fun v => (InverseLocalLFactor₂ A χ (.inl v) s)⁻¹) y := by
  have e : (fun v => (InverseLocalLFactor₂ A χ (.inl v) s)⁻¹) = (fun v => (LF χ₀ v s)⁻¹) ∘ plE σ :=
    funext fun v => by simp [hL v]
  rw [e]
  exact ((plE σ).hasProd_iff (f := fun v => (LF χ₀ v s)⁻¹) (a := y)).2 hy

theorem lam_of {s y : ℂ} (hL : ∀ v, InverseLocalLFactor₂ A χ (.inl v) s = LF χ₀ (plE σ v) s) (hI : InfiniteLFactorInv A χ s = LI χ₀ s)
    (hy : HasProd (fun v => (LF χ₀ v s)⁻¹) y) : HasCompletedEulerProduct A χ s (y * (LI χ₀ s)⁻¹) := by
  refine HasProd.sum (fin_prod hL hy) ?_
  have h := hasProd_fintype ((fun v => (InverseLocalLFactor₂ A χ v s)⁻¹) ∘ (Sum.inr : InfinitePlace K → _))
  have e : ∏ w, ((fun v => (InverseLocalLFactor₂ A χ v s)⁻¹) ∘ (Sum.inr : InfinitePlace K → _)) w = (LI χ₀ s)⁻¹ := by
    rw [← hI, InfiniteLFactorInv, ← Finset.prod_inv_distrib]
    rfl
  rwa [e] at h

theorem eps_cof {c : kˣ} (hε : ∀ v, epsAt ε A χ (.inl v) = eF c χ₀ (plE σ v))
    (h : ∀ᶠ v in cofinite, eF c χ₀ v = 1) : ∀ᶠ v in cofinite, epsAt ε A χ v = 1 := by
  have h1 : {v | epsAt ε A χ (.inl v) ≠ 1}.Finite := by
    have := Set.Finite.preimage (f := plE σ) (plE σ).injective.injOn (Filter.eventually_cofinite.1 h)
    refine this.subset fun v hv => ?_
    simpa [hε v] using hv
  have h2 : (Sum.inl '' {v | epsAt ε A χ (.inl v) ≠ 1} ∪ Set.range (Sum.inr : InfinitePlace K → _)).Finite :=
    (h1.image _).union (Set.finite_range _)
  refine Filter.eventually_cofinite.2 (h2.subset ?_)
  rintro (v | w) hv
  · exact Or.inl ⟨v, hv, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

theorem eps_eq {c : kˣ} {s : ℂ} (hε : ∀ v, epsAt ε A χ (.inl v) = eF c χ₀ (plE σ v))
    (h : ∀ᶠ v in cofinite, eF c χ₀ v = 1) (hI : ∏ w, epsAt ε A χ (.inr w) s = eI c χ₀ s) :
    globalEpsilon ε A χ s = eG c χ₀ s := by
  have h1 : {v | epsAt ε A χ (.inl v) s ≠ 1}.Finite := by
    have := Set.Finite.preimage (f := plE σ) (plE σ).injective.injOn (Filter.eventually_cofinite.1 h)
    refine this.subset fun v hv => ?_
    intro e
    apply hv
    have : epsAt ε A χ (.inl v) = 1 := by rw [hε v]; exact e
    rw [this]; rfl
  have e1 : ∏ᶠ v, eF c χ₀ v s = ∏ᶠ v, epsAt ε A χ (.inl v) s := by
    rw [← finprod_comp_equiv (plE σ)]
    exact finprod_congr fun v => by rw [hε v]
  rw [eG, ← hI, e1, globalEpsilon, finprod_eq_prod_of_mulSupport_subset (s := h1.toFinset) (f := fun v => epsAt ε A χ (.inl v) s)
      (fun v hv => by simpa using hv),
    finprod_eq_prod_of_mulSupport_subset (s := h1.toFinset.disjSum Finset.univ), Finset.prod_disjSum]
  · rintro (v | w) hv
    · simpa using hv
    · simp
end
end CompletedLFunctionTheory.PolePolynomials
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.PolePolynomials
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam)
open CompletedLFunctionTheory.EntireFunctionGluing (pol_zero pol_cons pol_ne pol_diff)
section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {σ : k ≃+* K} {n : ℕ}
variable {ε : LocalCorrespondence.EpsilonFactorFunction} {A : Aux K} {χ χ' : Fam K n} {χ₀ : TotallyRealAndCMFunctoriality.Fam k}

theorem functional_equation_of_completed {T : Multiset ℝ} {f f' E E' : ℂ → ℂ} {X X' r : Multiset ℂ} {c : ℂ → ℂ}
    (hL : ∀ v s, InverseLocalLFactor₂ A χ (.inl v) s = LF χ₀ (plE σ v) s) (hI : ∀ s, InfiniteLFactorInv A χ s = LI χ₀ s)
    (hL' : ∀ v s, InverseLocalLFactor₂ A χ' (.inl v) s = LF (dualF χ₀) (plE σ v) s) (hI' : ∀ s, InfiniteLFactorInv A χ' s = LI (dualF χ₀) s)
    (h0 : ∀ z, LI χ₀ z = 0 → z.re < 1) (h0' : ∀ z, LI (dualF χ₀) z = 0 → z.re < 1)
    (hf : EuI 1 χ₀ (pol (T.map fun t : ℝ => 1 + (t : ℂ) * I)) f)
    (hf' : EuI 1 (dualF χ₀) (pol ((T.map (-·)).map fun t : ℝ => 1 + (t : ℂ) * I)) f')
    (hX : ∀ s, LI χ₀ s = gam X s) (hX' : ∀ s, LI (dualF χ₀) s = gam X' s)
    (dE : Differentiable ℂ E) (dE' : Differentiable ℂ E') (gE : Growth E 0) (gE' : Growth E' 0)
    (hE : ∀ s, E s * gam X s = pol r s * (pol (T.map fun t : ℝ => (t : ℂ) * I) s * f s))
    (hE' : ∀ s, E' s * gam X' s = pol r (1 - s) * (pol (T.map fun t : ℝ => -((t : ℂ) * I)) s * f' s))
    (hEE : ∀ s, E s = c s * E' (1 - s)) (hn : ∀ s : ℂ, s.re ≤ 0 ∨ 1 ≤ s.re → E s ≠ 0)
    (hc : ∀ᶠ v in cofinite, epsAt ε A χ v = 1) (he : ∀ s, globalEpsilon ε A χ s = c s) :
    CompletedFunctionalEquation₃ ε A χ χ' (edge T + r) := by
  refine ⟨E, E', dE, dE', gE, gE', fun s hs => ?_, hc, fun s => by rw [he, hEE], hn⟩
  obtain ⟨y, hy, ey⟩ := hf s hs
  obtain ⟨y', hy', ey'⟩ := hf' s hs
  have n1 : LI χ₀ s ≠ 0 := fun h => by have := h0 s h; linarith
  have n2 : LI (dualF χ₀) s ≠ 0 := fun h => by have := h0' s h; linarith
  refine ⟨y * (LI χ₀ s)⁻¹, y' * (LI (dualF χ₀) s)⁻¹, lam_of (fun v => hL v s) (hI s) hy,
    lam_of (fun v => hL' v s) (hI' s) hy', ?_, ?_⟩
  · have h := hE s
    rw [← hX, ey] at h
    rw [pol_add, pol_edge, (by rw [mul_assoc, mul_inv_cancel₀ n1, mul_one] : E s = E s * LI χ₀ s * (LI χ₀ s)⁻¹), h]
    ring
  · have h := hE' s
    rw [← hX', ey'] at h
    rw [pol_add, pol_edge',
      (by rw [mul_assoc, mul_inv_cancel₀ n2, mul_one] : E' s = E' s * LI (dualF χ₀) s * (LI (dualF χ₀) s)⁻¹), h]
    ring
end
end CompletedLFunctionTheory.PolePolynomials
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam)
open CompletedLFunctionTheory.EntireFunctionGluing (pol_zero pol_cons pol_ne pol_diff)
open CompletedLFunctionTheory.PolePolynomials

theorem wK : CompletedLFunctionReduction := by
  intro hD hGl hGX hDF hDI hDD a ε rec hIs k _ K _ _ σ n χ χ₀ T hn hp hpre hE1
  obtain ⟨f, f', a0, B, ⟨hfd, hfp, hfE, hfn⟩, ⟨hfd', hfp', hfE', hfn'⟩, ha, hB, hc, hfe⟩ := hpre
  simp only [multiset_map_coe_ofReal] at hfE hfE' hfe
  obtain ⟨hG1, -⟩ := hGX k χ₀ 1
  obtain ⟨hDu, h0, ⟨X, hX, hXr, hXn⟩, -⟩ := hG1 hE1
  obtain ⟨hG2, -⟩ := hGX k (dualF χ₀) 1
  obtain ⟨-, h0', ⟨X', hX', hXr', -⟩, -⟩ := hG2 hDu
  obtain ⟨hSm, hne, -, hDI1⟩ := hDI k K σ n χ χ₀ hp
  have hDp := (hDD k K σ n χ χ₀ hp).1
  have hXne : X ≠ 0 := hXn (by
    obtain ⟨t, ht⟩ := hne hn
    exact ⟨t, ht⟩)
  have hneF : ∀ s : ℂ, 1 ≤ s.re → pol (T.map fun t : ℝ => (t : ℂ) * I) s ≠ 0 := fun s hs =>
    pol_ne _ _ fun z hz e => by
      obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hz
      have := congrArg Complex.re e
      simp at this
      linarith
  have hneF' : ∀ s : ℂ, 1 ≤ s.re → pol (T.map fun t : ℝ => -((t : ℂ) * I)) s ≠ 0 := fun s hs =>
    pol_ne _ _ fun z hz e => by
      obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hz
      have := congrArg Complex.re e
      simp at this
      linarith
  obtain ⟨r, E, E', hr, dE, dE', gE, gE', hE, hE', hEE, hEn⟩ := hGl hD X X'
    (fun s => pol (T.map fun t : ℝ => (t : ℂ) * I) s * f s)
    (fun s => pol (T.map fun t : ℝ => -((t : ℂ) * I)) s * f' s) a0 B hXne
    (fun u hu => by simpa using hXr u hu) (fun u hu => by simpa using hXr' u hu)
    ((pol_diff _).mul hfd) ((pol_diff _).mul hfd') (CompletedLFunctionTheory.VerticalStripDecay.polyMul (pol_poly _) hfp) ha hB
    (fun s hs => ⟨mul_ne_zero (hneF s hs) (hfn s hs), mul_ne_zero (hneF' s hs) (hfn' s hs)⟩)
    (fun s => by
      have := hfe s
      rw [hX, hX'] at this
      simpa only [mul_assoc] using this)
  have hEps : ∀ A : Aux K, globalEpsilon ε A χ = eG (cOf σ A) χ₀ := fun A => funext fun s =>
    eps_eq (σ := σ) (fun v => funext fun s => (hDF a ε rec hIs k K σ A n χ χ₀ hp v s).2) (hc _).1
      ((hDI1 A s).2.2 ε)
  have hFE : ∀ (A : Aux K) χ', IsDualParameterFamily χ χ' → CompletedFunctionalEquation₃ ε A χ χ' (edge T + r) := fun A χ' hd => by
    have hp' := hDp χ' hd
    obtain ⟨-, -, -, hDI2⟩ := hDI k K σ n χ' (dualF χ₀) hp'
    exact functional_equation_of_completed (σ := σ) (c := fun s => a0 * (B : ℂ) ^ s) (χ₀ := χ₀) (X := X) (X' := X') (f := f) (f' := f')
      (fun v s => (hDF a ε rec hIs k K σ A n χ χ₀ hp v s).1) (fun s => (hDI1 A s).2.1)
      (fun v s => (hDF a ε rec hIs k K σ A n χ' (dualF χ₀) hp' v s).1) (fun s => (hDI2 A s).2.1)
      (by simpa using h0) (by simpa using h0') hfE hfE' hX hX' dE dE' gE gE' hE hE' hEE hEn
      (eps_cof (σ := σ) (fun v => funext fun s => (hDF a ε rec hIs k K σ A n χ χ₀ hp v s).2) (hc _).1)
      (fun s => by rw [hEps A]; exact (hc _).2 s)
  have hr0 : Small χ → r = 0 := fun hS => by
    have hE2 := hSm.1 hS
    obtain ⟨hG3, -⟩ := hGX k χ₀ (1 / 2)
    obtain ⟨hDu3, z3, -, -⟩ := hG3 hE2
    obtain ⟨hG4, -⟩ := hGX k (dualF χ₀) (1 / 2)
    obtain ⟨-, z4, -, -⟩ := hG4 hDu3
    refine Multiset.eq_zero_of_forall_notMem fun z hz => ?_
    obtain ⟨-, -, e1, e2⟩ := hr z hz
    have l1 := z3 z (by rw [hX]; exact e1)
    have l2 := z4 (1 - z) (by rw [hX']; exact e2)
    simp at l2
    linarith
  refine ⟨⟨fun A χ' hd => ⟨⟨r, fun z hz => ?_, hFE A χ' hd⟩, ?_⟩, fun hS A χ' hd => ?_⟩, hEps⟩
  · obtain ⟨l1, l2, e1, e2⟩ := hr z hz
    obtain ⟨-, -, -, hDI2⟩ := hDI k K σ n χ' (dualF χ₀) (hDp χ' hd)
    exact ⟨l1, l2, by rw [(hDI1 A z).2.1, hX]; exact e1, by rw [(hDI2 A _).2.1, hX']; exact e2⟩
  · choose C N hCN using hfp
    refine ⟨f, N, hfd, fun x y => ⟨C x y, hCN x y⟩, fun s hs => ?_⟩
    obtain ⟨y, hy, ey⟩ := hfE s hs
    exact ⟨y, fin_prod (σ := σ) (fun v => (hDF a ε rec hIs k K σ A n χ χ₀ hp v s).1) hy, ey⟩
  · have := hFE A χ' hd
    rwa [hr0 hS, add_zero] at this
end CompletedLFunctionTheory
end
end
