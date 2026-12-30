import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.WhittakerBounds
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.BohrMean
section
open NumberField Filter MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.LaurentConverseDatum
open BaseChangeAndInduction BaseChangeAndInduction.Cp BaseChangeAndInduction.LocalWhittakerBounds₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
open Complex (I)
variable {k : Fld} [NumberField k]
def pol {S : Finset (AutomorphicTensorProduct.Pl k)} (c : (S → ℤ) →₀ ℂ) (μ : Hecke k) (s : ℂ) : ℂ :=
  c.sum fun n a => a * ∏ u : S, ((μ.loc u.1 (SymplecticTransfer.unif u.1) : ℂ) * (SymplecticTransfer.qv u.1 : ℂ) ^ (-s)) ^ n u
structure Dat (k : Fld) [NumberField k] where
  S : Finset (AutomorphicTensorProduct.Pl k)
  φ : CD S 2
  ω : Hecke k
  α : ℝ
  x₀ : ℝ
  𝒲R : RP k → Set (GL (Fin 2) ℝ → ℂ)
  𝒲C : CP k → Set (GL (Fin 2) ℂ → ℂ)
  γR : RP k → ℕ → ℝ → ℂ → ℂ
  γC : CP k → ℤ → ℝ → ℂ → ℂ
  ne : S.Nonempty
  a0 : 0 ≤ α
  a1 : α < 1 / 2
  uh : UH ω
  loc : ∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v
  re : ∀ w, LocW (ω.re w) α (𝒲R w) ∧ ∀ e (t : ℝ), FEk α (𝒲R w) (chR e (t * I)) (chR e (-(t * I))) (γR w e t)
  co : ∀ w, LocW (ω.co w) α (𝒲C w) ∧ ∀ l (t : ℝ), FEk α (𝒲C w) (chC l (t * I)) (chC (-l) (-(t * I))) (γC w l t)
  WR : RP k → GL (Fin 2) ℝ → ℂ
  WC : CP k → GL (Fin 2) ℂ → ℂ
  hWR : ∀ w, WR w ∈ 𝒲R w ∧ WR w 1 ≠ 0
  hWC : ∀ w, WC w ∈ 𝒲C w ∧ WC w 1 ≠ 0
  c : (S → ℤ) →₀ ℂ
  c' : (S → ℤ) →₀ ℂ
  n₀ : S → ℤ
  hc : c n₀ ≠ 0
  R : ℕ
  τ : kˣ
  hτ : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u (τ : k)‖ ≤ SymplecticTransfer.qv u ^ (-(R : ℤ))
  hR : ∀ n ∈ c.support, ∀ u, -(R : ℤ) ≤ n u - n₀ u
  nice : ∀ (μ : Hecke k) e t l r, UH μ → (∀ u ∈ S, μ.Unr u) → AtInf μ e t l r →
    ∃ E Ed : ℂ → ℂ, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧ ∀ P Pd ε, φ.LE μ.cusp P Pd ε →
    (∀ s : ℂ, x₀ ≤ s.re → ∃ a b,
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) a ∧ E s = pol c μ s * a ∧
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) b ∧ Ed s = pol c' (μ.pow (-1)) s * b) ∧
    ∀ s : ℂ, α < s.re → s.re < 1 - α → E s = (∏ w, γR w (e w) (t w) s) * (∏ w, γC w (l w) (r w) s) *
      (∏ᶠ v : {v // v ∉ S}, ((φ.D v).map fun a => ε v a s).prod) * Ed (1 - s)
def GlobalWhittakerGL2 (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ := ((∏ w, D.WR w (g.1.1 w)) * ∏ w, D.WC w (g.1.2 w)) * ξ g.2
def U0 (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ := ∑' a : SU D.S, GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)
theorem maj (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) {Ω : Set (UnitaryConverseTheorem.GLFiniteAdeles k 2)}
    (hΩ : IsCompact Ω) : ∃ (A₀ : ℝ) (d : 𝓞 k), d ≠ 0 ∧
    (∀ x, ∀ g ∈ Ω, UnitaryConverseTheorem.productOutside W (dA x * g) ≠ 0 → ∀ v ∉ D.S, ‖AdelicSymplecticBasics.toV v (d : k)‖ * ‖ev v x.val‖ ≤ 1) ∧
    ∀ A, A₀ ≤ A → ∀ N : ℕ, ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ (a : IdeleGroup₃ k) (g : G2 k), g.2 ∈ Ω →
      ‖GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (dI a * g)‖ ≤ C * UnitaryConverseTheorem.hI g ^ B * (∏ w, mj A N ‖(a.1.1 w : ℝ)‖) * (∏ w, mj A N ‖(a.1.2 w : ℂ)‖) *
        nS D.S a.2 ^ (-A) := by
  choose AR hR using fun w => arch_bd (D.re w).1 (D.hWR w).1
  choose AC hC using fun w => arch_bd (D.co w).1 (D.hWC w).1
  obtain ⟨AF, d, d0, hs, hf⟩ := exists_bound_finite_whittaker_product D.φ hF hW hΩ
  have sR : 0 ≤ ∑ w, |AR w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have sC : 0 ≤ ∑ w, |AC w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ w, |AR w|) + (∑ w, |AC w|) + |AF|, d, d0, hs, fun A hA N => ?_⟩
  have lR : ∀ w, AR w ≤ A := fun w => by
    have := (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |AR w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
    have := abs_nonneg AF
    linarith
  have lC : ∀ w, AC w ≤ A := fun w => by
    have := (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |AC w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
    have := abs_nonneg AF
    linarith
  have lF : AF ≤ A := by
    have := le_abs_self AF
    linarith
  choose CR BR cR bR using fun w => hR w A (lR w) N
  choose CC BC cC bC using fun w => hC w A (lC w) N
  obtain ⟨CF, cF, bF⟩ := hf A lF
  refine ⟨(∏ w, CR w) * (∏ w, CC w) * CF * 4 ^ ((∑ w, BR w) + ∑ w, BC w), (∑ w, BR w) + ∑ w, BC w,
    mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun w _ => cR w) (Finset.prod_nonneg fun w _ => cC w)) cF)
      (by positivity), fun a g hg => ?_⟩
  have H0 := hI_one_le g
  have pR := prod_bd (f := fun w => ‖D.WR w (SymplecticTransfer.dg ![a.1.1 w, 1] * g.1.1 w)‖) (C := CR) (B := BR)
    (m := fun w => mj A N ‖(a.1.1 w : ℝ)‖) (h := fun w => hG (g.1.1 w)) (H := 4 * UnitaryConverseTheorem.hI g) (fun _ => norm_nonneg _) cR
    (fun _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)) (fun w => by linarith [hG_one_le (g.1.1 w)]) (hG_re g) fun w => bR w _ _
  have pC := prod_bd (f := fun w => ‖D.WC w (SymplecticTransfer.dg ![a.1.2 w, 1] * g.1.2 w)‖) (C := CC) (B := BC)
    (m := fun w => mj A N ‖(a.1.2 w : ℂ)‖) (h := fun w => hG (g.1.2 w)) (H := 4 * UnitaryConverseTheorem.hI g) (fun _ => norm_nonneg _) cC
    (fun _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)) (fun w => by linarith [hG_one_le (g.1.2 w)]) (hG_co g) fun w => bC w _ _
  have pF := bF a.2 g.2 hg
  have e : ‖GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (dI a * g)‖ = (∏ w, ‖D.WR w (SymplecticTransfer.dg ![a.1.1 w, 1] * g.1.1 w)‖) *
      (∏ w, ‖D.WC w (SymplecticTransfer.dg ![a.1.2 w, 1] * g.1.2 w)‖) * ‖UnitaryConverseTheorem.productOutside W (dA a.2 * g.2)‖ := by
    simp only [GlobalWhittakerGL2, norm_mul, norm_prod]; rfl
  rw [e]
  have n0 : 0 ≤ nS D.S a.2 ^ (-A) := Real.rpow_nonneg (finprod_nonneg fun _ => norm_nonneg _) _
  have mR : 0 ≤ ∏ w, mj A N ‖(a.1.1 w : ℝ)‖ := Finset.prod_nonneg fun _ _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)
  have mC : 0 ≤ ∏ w, mj A N ‖(a.1.2 w : ℂ)‖ := Finset.prod_nonneg fun _ _ => mj_nonneg_of_nonneg _ _ (norm_nonneg _)
  have c1 : 0 ≤ ∏ w, CR w := Finset.prod_nonneg fun w _ => cR w
  have c2 : 0 ≤ ∏ w, CC w := Finset.prod_nonneg fun w _ => cC w
  have H1 : 0 ≤ 4 * UnitaryConverseTheorem.hI g := by linarith
  calc _ ≤ ((∏ w, CR w) * (4 * UnitaryConverseTheorem.hI g) ^ (∑ w, BR w) * ∏ w, mj A N ‖(a.1.1 w : ℝ)‖) *
        ((∏ w, CC w) * (4 * UnitaryConverseTheorem.hI g) ^ (∑ w, BC w) * ∏ w, mj A N ‖(a.1.2 w : ℂ)‖) * (CF * nS D.S a.2 ^ (-A)) := by
        gcongr
    _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
theorem norm_globalWhittaker_sUnit_translate_le (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) {Ω : Set (UnitaryConverseTheorem.GLFiniteAdeles k 2)}
    (hΩ : IsCompact Ω) : ∃ (t : SU D.S → ℝ) (C : ℝ) (B : ℕ), Summable t ∧ (∀ a, 0 ≤ t a) ∧ 0 ≤ C ∧
      ∀ (a : SU D.S) (g : G2 k), g.2 ∈ Ω →
        ‖GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖ ≤ C * UnitaryConverseTheorem.hI g ^ B * t a := by
  obtain ⟨A₀, d, d0, hs, hm⟩ := maj D hF hW hΩ
  obtain ⟨A, hA₀, hA⟩ : ∃ A : ℝ, A₀ ≤ A ∧ 0 ≤ A := ⟨max A₀ 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M, hMk⟩ : ∃ M : ℝ, M = (Module.finrank ℚ k : ℝ) + 1 := ⟨_, rfl⟩
  have hM : (Module.finrank ℚ k : ℝ) < M := by linarith
  have M0 : 0 ≤ M := (Nat.cast_nonneg _).trans hM.le
  obtain ⟨C, B, c0, hb⟩ := hm A hA₀ ⌈M + A⌉₊
  let cond : SU D.S → Prop := fun a => ∀ v ∉ D.S, ‖AdelicSymplecticBasics.toV v (d : k)‖ * ‖AdelicSymplecticBasics.toV v ((a : kˣ) : k)‖ ≤ 1
  let t : SU D.S → ℝ := fun a => if cond a then Pw ((a : kˣ) : k) ^ (-M) else 0
  have t0 : ∀ a, 0 ≤ t a := fun a => by
    simp only [t]; split_ifs
    · exact Real.rpow_nonneg (by linarith [one_le_Pw ((a : kˣ) : k)]) _
    · exact le_rfl
  refine ⟨t, C, B, ?_, t0, c0, fun a g hg => ?_⟩
  · have int : ∀ a : {a // cond a}, ∃ z : 𝓞 k, (z : k) = d * ((a.1 : kˣ) : k) := fun a => by
      refine LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of fun v => ?_
      by_cases hv : v ∈ D.S
      · rw [map_mul, norm_mul, show ‖AdelicSymplecticBasics.toV v ((a.1 : kˣ) : k)‖ = 1 from a.1.2 v hv, mul_one]
        exact SymplecticTransfer.norm_toCompletion_integer_le_one d
      · rw [map_mul, norm_mul]; exact a.2 v hv
    choose z hz using int
    have s := summable_rpow_neg_of_finrank_lt d (fun a : {a // cond a} => ((a.1 : kˣ) : k)) z hz d0 (fun a => Units.ne_zero _)
      (fun a b e => Subtype.ext (Subtype.ext (Units.ext e))) hM
    rw [← (Subtype.val_injective (p := cond)).summable_iff (f := t) fun x hx => by
      have : ¬ cond x := fun c => hx ⟨⟨x, c⟩, rfl⟩
      simp only [t, if_neg this]]
    refine s.congr fun a => ?_
    simp only [Function.comp, t, if_pos a.2]
  · rw [rationalPoint_diagOne]
    by_cases e : GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (dI (principalIdele₂ k (a : kˣ)) * g) = 0
    · rw [e, norm_zero]
      exact mul_nonneg (mul_nonneg c0 (pow_nonneg (by linarith [hI_one_le g]) _)) (t0 a)
    have hx : UnitaryConverseTheorem.productOutside W (dA (principalIdele₂ k (a : kˣ)).2 * g.2) ≠ 0 := right_ne_zero_of_mul e
    have c : cond a := fun v hv => hs _ _ hg hx v hv
    have ht : t a = Pw ((a : kˣ) : k) ^ (-M) := if_pos c
    rw [ht]
    have l := hb (principalIdele₂ k (a : kˣ)) g hg
    have T := T_le (S := D.S) (A := A) (M := M) (N := ⌈M + A⌉₊) a.2 hA (Nat.le_ceil _) M0
    have p : 0 ≤ C * UnitaryConverseTheorem.hI g ^ B := mul_nonneg c0 (pow_nonneg (by linarith [hI_one_le g]) _)
    refine l.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left T p))
    ring
theorem continuous_globalWhittakerGL2 (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) : Continuous (GlobalWhittakerGL2 D ξ) := by
  refine ((continuous_finsetProd _ fun w _ => ?_).mul (continuous_finsetProd _ fun w _ => ?_)).mul ?_
  · exact ((D.re w).1.cont _ (D.hWR w).1).comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
  · exact ((D.co w).1.cont _ (D.hWC w).1).comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))
  · exact (UnitaryConverseTheorem.fsmooth_Pif hF hξ).isLocallyConstant.continuous.comp continuous_snd
theorem cont_pure (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    Continuous (U0 D (UnitaryConverseTheorem.productOutside W)) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := norm_globalWhittaker_sUnit_translate_le D hF hW (isCompact_singleton (x := g₀.2))
  have hs : SymplecticTransfer.FSmooth (UnitaryConverseTheorem.productOutside W) := UnitaryConverseTheorem.fsmooth_Pif hF hW.mem
  let O : Set (G2 k) := {g | SymplecticTransfer.rt (g₀.2⁻¹ * g.2) (UnitaryConverseTheorem.productOutside W) = UnitaryConverseTheorem.productOutside W} ∩ {g | UnitaryConverseTheorem.hI g < UnitaryConverseTheorem.hI g₀ + 1}
  have oO : IsOpen O := (hs.preimage (continuous_const.mul continuous_snd)).inter (isOpen_lt hI_cont continuous_const)
  have mO : g₀ ∈ O := ⟨by simp, by simp⟩
  have bd : ∀ (a : SU D.S) g, g ∈ O →
      ‖GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖ ≤ C * (UnitaryConverseTheorem.hI g₀ + 1) ^ B * t a := fun a g hg => by
    have e : GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g) =
        GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * (g.1, g₀.2)) := by
      have := congrFun hg.1 ((rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k))).2 * g₀.2)
      rw [SymplecticTransfer.rightTranslate_apply₂, mul_assoc, mul_inv_cancel_left] at this
      simp only [GlobalWhittakerGL2]
      congr 1
    have h1 : UnitaryConverseTheorem.hI ((g.1, g₀.2) : G2 k) = UnitaryConverseTheorem.hI g := hI_congr rfl
    rw [e]
    refine (hb a (g.1, g₀.2) rfl).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c0) (t0 a))
    rw [h1]
    exact pow_le_pow_left₀ (by linarith [hI_one_le g]) hg.2.le _
  have co : ContinuousOn (U0 D (UnitaryConverseTheorem.productOutside W)) O := continuousOn_tsum
    (fun a => ((continuous_globalWhittakerGL2 D hF hW.mem).comp (continuous_const.mul continuous_id)).continuousOn)
    (ts.mul_left _) bd
  exact co.continuousAt (oO.mem_nhds mO)
theorem moderateGrowth_whittakerSum_of_pure (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U0 D (UnitaryConverseTheorem.productOutside W)) := by
  intro Ω hΩ
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := norm_globalWhittaker_sUnit_translate_le D hF hW hΩ
  refine ⟨C * ∑' a, t a, B, fun g hg => ?_⟩
  have l := tsum_of_norm_bounded (ts.mul_left (C * UnitaryConverseTheorem.hI g ^ B)).hasSum fun a => hb a g hg
  rw [tsum_mul_left] at l
  rw [Real.rpow_natCast]
  calc ‖U0 D (UnitaryConverseTheorem.productOutside W) g‖ ≤ C * UnitaryConverseTheorem.hI g ^ B * ∑' a, t a := l
    _ = C * (∑' a, t a) * UnitaryConverseTheorem.hI g ^ B := by ring
theorem sum_pure (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (g : G2 k) :
    Summable fun a : SU D.S => ‖GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖ := by
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := norm_globalWhittaker_sUnit_translate_le D hF hW (isCompact_singleton (x := g.2))
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hb a g rfl) (ts.mul_left _)
theorem globalWhittakerGL2_add (D : Dat k) (x y : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g) : GlobalWhittakerGL2 D (x + y) g = GlobalWhittakerGL2 D x g + GlobalWhittakerGL2 D y g := by
  simp [GlobalWhittakerGL2, mul_add]
theorem globalWhittakerGL2_smul (D : Dat k) (c : ℂ) (x : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g) : GlobalWhittakerGL2 D (c • x) g = c * GlobalWhittakerGL2 D x g := by
  simp [GlobalWhittakerGL2]; ring
theorem globalWhittakerGL2_zero (D : Dat k) (g) : GlobalWhittakerGL2 D 0 g = 0 := by simp [GlobalWhittakerGL2]
theorem conv_of (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) :
    (∀ g, Summable fun a : SU D.S => ‖GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖) ∧
      Continuous (U0 D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U0 D ξ) := by
  refine UnitaryConverseTheorem.Pif_ind (p := fun ξ => (∀ g, Summable fun a : SU D.S => ‖GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖) ∧
      Continuous (U0 D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U0 D ξ)) (fun W hW => ⟨sum_pure D hF hW, cont_pure D hF hW, moderateGrowth_whittakerSum_of_pure D hF hW⟩)
    ?_ ?_ ?_ hξ
  · have e : U0 D 0 = 0 := funext fun g => by simp [U0, globalWhittakerGL2_zero]
    refine ⟨fun g => by simp [globalWhittakerGL2_zero, summable_zero], by rw [e]; exact continuous_zero, ?_⟩
    rw [e]
    exact fun Ω _ => ⟨0, 0, fun a _ => by simp⟩
  · rintro x - y - ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    have e : U0 D (x + y) = fun g => U0 D x g + U0 D y g := funext fun g => by
      simp only [U0, globalWhittakerGL2_add]
      exact (a1 g).of_norm.tsum_add (b1 g).of_norm
    refine ⟨fun g => ?_, by rw [e]; exact a2.add b2, by rw [e]; exact moderateGrowth_add a3 b3⟩
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) ((a1 g).add (b1 g))
    rw [globalWhittakerGL2_add]; exact norm_add_le _ _
  · rintro c x - ⟨a1, a2, a3⟩
    have e : U0 D (c • x) = fun g => c * U0 D x g := funext fun g => by
      simp only [U0, globalWhittakerGL2_smul]
      exact tsum_mul_left
    refine ⟨fun g => ?_, by rw [e]; exact continuous_const.mul a2, by rw [e]; exact moderateGrowth_smul c a3⟩
    simpa only [globalWhittakerGL2_smul, norm_mul] using (a1 g).mul_left ‖c‖
end CyclicBaseChange.E.LaurentConverseDatum
end
end
section
open NumberField Filter MeasureTheory Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.LaurentConverseDatum
open BaseChangeAndInduction BaseChangeAndInduction.Cp BaseChangeAndInduction.LocalWhittakerBounds₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]

def ex {S : Finset (AutomorphicTensorProduct.Pl k)} (n : S → ℤ) (v : AutomorphicTensorProduct.Pl k) : ℤ := if h : v ∈ S then n ⟨v, h⟩ else 0
theorem ex_mem {S : Finset (AutomorphicTensorProduct.Pl k)} (n : S → ℤ) {u : AutomorphicTensorProduct.Pl k} (h : u ∈ S) : ex n u = n ⟨u, h⟩ := dif_pos h
def hf {S : Finset (AutomorphicTensorProduct.Pl k)} (n : S → ℤ) : ℂ := ∏ u : S, ((SymplecticTransfer.qv u.1 : ℂ) ^ (-(1 / 2 : ℂ))) ^ n u
def UnitsOfValuation (S : Finset (AutomorphicTensorProduct.Pl k)) (m : AutomorphicTensorProduct.Pl k → ℤ) : Set kˣ := {a | ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u (a : k)‖ = SymplecticTransfer.qv u ^ (-m u)}
def wt {ι : Type} (J : Finset ι) (x : ι → ℂ) (A : ι → Set kˣ) (a : kˣ) : ℂ := ∑ i ∈ J, if a ∈ A i then x i else 0
section wt
variable {ι : Type} {J : Finset ι} {x : ι → ℂ} {A : ι → Set kˣ}
theorem wt_mul (f : kˣ → ℂ) (a : kˣ) : wt J x A a * f a = ∑ i ∈ J, x i * (A i).indicator f a := by
  rw [wt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a ∈ A i <;> simp [h]
theorem wt_sum {f : kˣ → ℂ} (hs : ∀ i ∈ J, Summable fun a : A i => ‖f a‖) :
    Summable (fun a => ‖wt J x A a * f a‖) ∧ ∑' a, wt J x A a * f a = ∑ i ∈ J, x i * ∑' a : A i, f a := by
  have s1 : ∀ i ∈ J, Summable ((A i).indicator f) := fun i hi =>
    summable_subtype_iff_indicator.1 (hs i hi).of_norm
  have s2 : ∀ i ∈ J, Summable ((A i).indicator fun a => ‖f a‖) := fun i hi =>
    summable_subtype_iff_indicator.1 (hs i hi)
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) (summable_sum fun i hi => (s2 i hi).mul_left ‖x i‖)
    rw [wt_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_indicator_eq_indicator_norm]
  · simp only [wt_mul]
    rw [Summable.tsum_finsetSum fun i hi => (s1 i hi).mul_left _]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [tsum_mul_left, tsum_subtype]
theorem wt_ne {a : kˣ} (h : wt J x A a ≠ 0) : ∃ i ∈ J, a ∈ A i := by
  obtain ⟨i, hi, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, hi, by_contra fun c => n (if_neg c)⟩
end wt
def w (D : Dat k) : kˣ → ℂ := wt D.c.support (fun n => D.c n * hf n) fun n => UnitsOfValuation D.S (ex n - ex D.n₀)
def wd (D : Dat k) : kˣ → ℂ := wt D.c'.support (fun n => D.c' n * hf n) fun n => UnitsOfValuation D.S (-(ex n + ex D.n₀))
def U1 (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ := ∑' a : kˣ, w D a * GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 (a : k)) * g)
def U (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ := U1 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 (D.τ : k)) * g)
def toSU (S : Finset (AutomorphicTensorProduct.Pl k)) (m : AutomorphicTensorProduct.Pl k → ℤ) (β : kˣ) (hβ : β ∈ UnitsOfValuation S m) : UnitsOfValuation S m ≃ SU S where
  toFun x := ⟨x.1 * β⁻¹, fun u hu => by
    have q : SymplecticTransfer.qv u ^ (-m u) ≠ 0 := (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _).ne'
    rw [Units.val_mul, map_mul, norm_mul, x.2 u hu, Units.val_inv_eq_inv_val, map_inv₀, norm_inv, hβ u hu, mul_inv_cancel₀ q]⟩
  invFun x := ⟨x.1 * β, fun u hu => by
    rw [Units.val_mul, map_mul, norm_mul, x.2 u hu, one_mul, hβ u hu]⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
theorem Wg_ratG_toSU_mul (D : Dat k) (ξ) {m} {β : kˣ} (hβ : β ∈ UnitsOfValuation D.S m) (a : UnitsOfValuation D.S m) (g : G2 k) :
    GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 (((toSU D.S m β hβ a) : kˣ) : k)) * (rationalToAdelicGL₄ k (Fin 2) (dk1 (β : k)) * g)) =
      GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g) := by
  rw [← mul_assoc, ← map_mul, diagOne_mul (Units.ne_zero _) β.ne_zero]
  congr 4
  show (((a : kˣ) * β⁻¹ : kˣ) : k) * β = _
  simp
theorem moderateGrowth_mul_left (γ : G2 k) {f : G2 k → ℂ} (hM : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth f) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth fun g => f (γ * g) := by
  intro Ω hΩ
  have cc : Continuous fun x : UnitaryConverseTheorem.GLFiniteAdeles k 2 => γ.2 * x := continuous_const.mul continuous_id
  obtain ⟨C, A, h⟩ := hM _ (hΩ.image cc)
  set c : ℝ := 1 + 2 * UnitaryConverseTheorem.nI γ + 2 * UnitaryConverseTheorem.nI γ⁻¹
  have hc1 : 1 ≤ c := by have := archNorm_nonneg₂ γ; have := archNorm_nonneg₂ γ⁻¹; simp only [c]; linarith
  refine ⟨|C| * c ^ |A|, |A|, fun a ha => ?_⟩
  have hb : UnitaryConverseTheorem.hI (γ * a) ≤ c * UnitaryConverseTheorem.hI a := hI_mul _ a
  have hb1 := hI_ge (γ * a)
  have ha1 := hI_ge a
  calc ‖f (γ * a)‖ ≤ C * UnitaryConverseTheorem.hI (γ * a) ^ A := h _ ⟨a.2, ha, rfl⟩
    _ ≤ |C| * UnitaryConverseTheorem.hI (γ * a) ^ |A| := mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self _)) (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    _ ≤ |C| * (c * UnitaryConverseTheorem.hI a) ^ |A| := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hb (abs_nonneg _)) (abs_nonneg _)
    _ = |C| * c ^ |A| * UnitaryConverseTheorem.hI a ^ |A| := by
        rw [Real.mul_rpow (by linarith) (by linarith), mul_assoc]
theorem moderateGrowth_finset_sum {ι : Type} (J : Finset ι) (x : ι → ℂ) {f : ι → G2 k → ℂ} (h : ∀ i ∈ J, UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (f i)) :
    UnitaryConverseTheorem.HasLocallyUniformModerateGrowth fun a => ∑ i ∈ J, x i * f i a := by
  induction J using Finset.induction_on with
  | empty => exact fun Ω _ => ⟨0, 0, fun a _ => by simp⟩
  | insert i J n ih =>
    simp only [Finset.sum_insert n]
    exact moderateGrowth_add (moderateGrowth_smul _ (h i (Finset.mem_insert_self _ _))) (ih fun j m => h j (Finset.mem_insert_of_mem m))
theorem moderateGrowth_tsum_unitsOfValuation (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (m) :
    (∀ g, Summable fun a : UnitsOfValuation D.S m => ‖GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)‖) ∧
      Continuous (fun g => ∑' a : UnitsOfValuation D.S m, GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)) ∧
      UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (fun g => ∑' a : UnitsOfValuation D.S m, GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)) := by
  rcases isEmpty_or_nonempty (UnitsOfValuation D.S m) with n | ⟨⟨β⟩⟩
  · refine ⟨fun _ => .of_finite, ?_, fun Ω _ => ⟨0, 0, fun a _ => by simp⟩⟩
    simpa using continuous_const
  obtain ⟨a1, a2, a3⟩ := conv_of D hF hξ
  have e : (fun g => ∑' a : UnitsOfValuation D.S m, GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g)) =
      fun g => U0 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 (β.1 : k)) * g) := funext fun g => by
    rw [U0, ← (toSU D.S m β.1 β.2).tsum_eq]
    exact tsum_congr fun a => (Wg_ratG_toSU_mul D ξ β.2 a g).symm
  rw [e]
  refine ⟨fun g => ?_, a2.comp (continuous_const.mul continuous_id), moderateGrowth_mul_left _ a3⟩
  refine ((toSU D.S m β.1 β.2).summable_iff.2 (a1 (rationalToAdelicGL₄ k (Fin 2) (dk1 (β.1 : k)) * g))).congr fun a => ?_
  simp only [Function.comp]
  rw [Wg_ratG_toSU_mul]
theorem summable_weighted_globalWhittakerGL2 (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) :
    (∀ g, Summable fun a : kˣ => ‖w D a * GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 (a : k)) * g)‖) ∧
      Continuous (U1 D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U1 D ξ) := by
  have H := fun g => wt_sum (J := D.c.support) (x := fun n => D.c n * hf n) (A := fun n => UnitsOfValuation D.S (ex n - ex D.n₀))
    (f := fun a : kˣ => GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 (a : k)) * g)) fun n _ => (moderateGrowth_tsum_unitsOfValuation D hF hξ _).1 g
  have e : U1 D ξ = fun g => ∑ n ∈ D.c.support, (D.c n * hf n) *
      ∑' a : UnitsOfValuation D.S (ex n - ex D.n₀), GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((a : kˣ) : k)) * g) := funext fun g => (H g).2
  refine ⟨fun g => (H g).1, ?_, ?_⟩
  · rw [e]; exact continuous_finset_sum _ fun n _ => continuous_const.mul (moderateGrowth_tsum_unitsOfValuation D hF hξ _).2.1
  · rw [e]; exact moderateGrowth_finset_sum _ _ fun n _ => (moderateGrowth_tsum_unitsOfValuation D hF hξ _).2.2
theorem U1_add (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ η} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (hη : η ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (g) :
    U1 D (ξ + η) g = U1 D ξ g + U1 D η g := by
  unfold U1
  simp only [globalWhittakerGL2_add, mul_add]
  exact ((summable_weighted_globalWhittakerGL2 D hF hξ).1 g).of_norm.tsum_add ((summable_weighted_globalWhittakerGL2 D hF hη).1 g).of_norm
theorem U1_smul (D : Dat k) (c : ℂ) (ξ g) : U1 D (c • ξ) g = c * U1 D ξ g := by
  unfold U1
  simp only [globalWhittakerGL2_smul, mul_left_comm _ c]
  exact tsum_mul_left
theorem U1_zero (D : Dat k) (g) : U1 D 0 g = 0 := by simp [U1, globalWhittakerGL2_zero]
theorem globalWhittakerGL2_upperUnipotent_mul (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (q : k) (hq : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u q‖ ≤ 1)
    (h : G2 k) : GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (nU q) * h) = GlobalWhittakerGL2 D ξ h := by
  have hR : ∀ w, D.WR w ((rationalToAdelicGL₄ k (Fin 2) (nU q) * h).1.1 w) =
      cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w q) : ℝ)) * D.WR w (h.1.1 w) := fun w => by
    show D.WR w (Matrix.GeneralLinearGroup.map (reE w) (nU q) * h.1.1 w) = _
    rw [map_upperUnipotent]; exact ((D.re w).1.wh _ (D.hWR w).1 _ _)
  have hC : ∀ w, D.WC w ((rationalToAdelicGL₄ k (Fin 2) (nU q) * h).1.2 w) =
      cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w q) : ℝ)) * D.WC w (h.1.2 w) := fun w => by
    show D.WC w (Matrix.GeneralLinearGroup.map (coE w) (nU q) * h.1.2 w) = _
    rw [map_upperUnipotent]; exact ((D.co w).1.wh _ (D.hWC w).1 _ _)
  have hf : ξ (rationalToAdelicGL₄ k (Fin 2) (nU q) * h).2 = _ := whittaker_apply_ratG_unipotent_mul_eq_finprod_character_mul D.φ hξ q h.2
  rw [GlobalWhittakerGL2, GlobalWhittakerGL2, Finset.prod_congr rfl fun w _ => hR w, Finset.prod_congr rfl fun w _ => hC w, hf,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have g := psi_glob (S := D.S) q hq
  rw [psiInf] at g
  calc _ = ((∏ w : RP k, cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w q) : ℝ))) *
        (∏ w : CP k, cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w q) : ℝ))) *
        ∏ᶠ v : SymplecticTransfer.Pf k D.S, ((ψv v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ)) *
        (((∏ w, D.WR w (h.1.1 w)) * ∏ w, D.WC w (h.1.2 w)) * ξ h.2) := by ring
    _ = _ := by rw [g, one_mul]

theorem weightedWhittakerSum_upperUnipotent_mul (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (b : k)
    (hb : ∀ a : kˣ, w D a ≠ 0 → ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u ((a : k) * b)‖ ≤ 1) (g : G2 k) :
    U1 D ξ (rationalToAdelicGL₄ k (Fin 2) (nU b) * g) = U1 D ξ g := by
  unfold U1
  refine tsum_congr fun a => ?_
  by_cases h : w D a = 0
  · simp [h]
  rw [← mul_assoc, ← map_mul, diagOne_mul_upperUnipotent a.ne_zero, map_mul, mul_assoc, globalWhittakerGL2_upperUnipotent_mul D hξ _ (hb a h)]
theorem w_int (D : Dat k) {a : kˣ} (h : w D a ≠ 0) {u} (hu : u ∈ D.S) : ‖AdelicSymplecticBasics.toV u ((a : k) * D.τ)‖ ≤ 1 := by
  obtain ⟨n, hn, m⟩ := wt_ne h
  have q := SymplecticTransfer.residueCard_pos₃ u
  rw [map_mul, norm_mul, m u hu]
  refine (mul_le_mul_of_nonneg_left (D.hτ u hu) (zpow_pos q _).le).trans ?_
  rw [← zpow_add₀ q.ne']
  refine zpow_le_one_of_nonpos₀ (SymplecticTransfer.one_lt_residueCard₇ u).le ?_
  have := D.hR n hn ⟨u, hu⟩
  simp only [Pi.sub_apply, ex_mem _ hu]
  omega
theorem whittakerSeries_upperUnipotent_mul (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (b : k) (hb : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u b‖ ≤ 1) (g : G2 k) :
    U D ξ (rationalToAdelicGL₄ k (Fin 2) (nU b) * g) = U D ξ g := by
  unfold U
  rw [← mul_assoc, ← map_mul, diagOne_mul_upperUnipotent D.τ.ne_zero, map_mul, mul_assoc, weightedWhittakerSum_upperUnipotent_mul D hξ _ fun a h u hu => ?_]
  rw [← mul_assoc, map_mul, norm_mul]
  exact mul_le_one₀ (w_int D h hu) (norm_nonneg _) (hb u hu)
theorem mul_mem_SV_iff {S : Finset (AutomorphicTensorProduct.Pl k)} {m} {a a0 : kˣ} (h : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u (a0 : k)‖ = 1) : a * a0 ∈ UnitsOfValuation S m ↔ a ∈ UnitsOfValuation S m := by
  refine forall₂_congr fun u hu => ?_
  rw [Units.val_mul, map_mul, norm_mul, h u hu, mul_one]
theorem w_mul (D : Dat k) {a a0 : kˣ} (h : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u (a0 : k)‖ = 1) : w D (a * a0) = w D a := by
  simp only [w, wt, mul_mem_SV_iff h]
theorem weightedWhittakerSum_diagonal_mul (D : Dat k) (ξ) (a : k) (ha : a ≠ 0) (hu : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u a‖ = 1) (g : G2 k) :
    U1 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * g) = U1 D ξ g := by
  unfold U1
  refine (tsum_congr fun x => ?_).trans ((Equiv.mulRight (Units.mk0 a ha)).tsum_eq
    (fun x : kˣ => w D x * GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 (x : k)) * g)))
  simp only [Equiv.coe_mulRight]
  rw [w_mul D (a0 := Units.mk0 a ha) hu, ← mul_assoc, ← map_mul, diagOne_mul x.ne_zero ha]
  rfl
theorem whittakerSeries_diagonal_mul (D : Dat k) (ξ) (a : k) (ha : a ≠ 0) (hu : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u a‖ = 1) (g : G2 k) :
    U D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * g) = U D ξ g := by
  unfold U
  rw [← mul_assoc, ← map_mul, diagOne_mul D.τ.ne_zero ha, mul_comm, ← diagOne_mul ha D.τ.ne_zero, map_mul, mul_assoc, weightedWhittakerSum_diagonal_mul D ξ a ha hu]
theorem weightedWhittakerSum_rightTranslate (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (h : UnitaryConverseTheorem.GLFiniteAdeles k 2) (x : G2 k) :
    U1 D (SymplecticTransfer.rt h ξ) x = U1 D ξ (x * ((1, h) : G2 k)) := by
  unfold U1 GlobalWhittakerGL2
  refine tsum_congr fun a => ?_
  simp only [SymplecticTransfer.rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, mul_one, mul_assoc]
theorem whittakerSeries_rightTranslate₂ (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (h : UnitaryConverseTheorem.GLFiniteAdeles k 2) (x : G2 k) :
    U D (SymplecticTransfer.rt h ξ) x = U D ξ (x * ((1, h) : G2 k)) := by
  unfold U; rw [weightedWhittakerSum_rightTranslate, mul_assoc]
theorem conv (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) :
    Continuous (U D ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ) :=
  ⟨(summable_weighted_globalWhittakerGL2 D hF hξ).2.1.comp (continuous_const.mul continuous_id), moderateGrowth_mul_left _ (summable_weighted_globalWhittakerGL2 D hF hξ).2.2⟩
end CyclicBaseChange.E.LaurentConverseDatum
end
end
