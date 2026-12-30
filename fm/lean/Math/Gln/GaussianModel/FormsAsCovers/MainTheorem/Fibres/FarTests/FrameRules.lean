import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.ProfileTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.TameSheafPolynomials

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open Filter NumberField MeasureTheory
open Grand (HasField Fld frank fdeg Arith thetaCode)
open Grand.Limit (Divisors IsConvex units majorant)
open FormsAsCovers.Graph (Pair IsGauss IsChains)
open FormsAsCovers.Infinity.True (IsFamily)

variable {P₀ P P' : Type} [Divisors P₀] [Divisors P] [Divisors P'] {d₀ d d' : ℕ} {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {X' : Summit.Model P' d'} {ρ : P' → P}

set_option backward.isDefEq.respectTransparency false in
open Products.Lat in
theorem exists_bounds_shift [NeZero d] {ι : Type} {H} (F : Products.Lat.Frame ι X H) {w : Point} (pos : 0 < w .one) :
    ∃ C : ℝ, ∀ {τ A}, F.Bounds w τ A → F.Bounds w (fun n => τ n ∘ₗ Products.Rough.shift (F.one.deg n)) (C * A) := by
  obtain ⟨_, -, all⟩ := Products.Rough.exists_shift d
  obtain ⟨K, one, large⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_id.atTop_mul_const (NNRat.cast_pos.2 pos)).eventually_ge_atTop 1)).exists
  obtain ⟨C, pC, all⟩ := all K one
  refine ⟨C, fun {τ A} h => ⟨h.plain, mul_nonneg pC h.nonneg, h.le.mono fun m le κ pκ ε pε => ?_⟩⟩
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pε C
  filter_upwards [le _ (lt_min pκ one_pos) δ pδ] with n le
  have part (i) : IsConvex ((F.deg (w + reciprocalStep m) n).1 - ((w + reciprocalStep m) i : ℝ) • (F.dir i n).1) := by
    rw [Products.Lat.Frame.deg, Submodule.coe_sum, Fintype.sum_eq_add_sum_compl i, Submodule.coe_smul, add_sub_cancel_left]
    exact (convex P).Convex.sum_mem fun j _ => (F.convex_dir j n).const_mul (NNRat.cast_nonneg _)
  have nef := F.convex_deg (w + reciprocalStep m) n
  have slim : 0 < ((w + reciprocalStep m) .rest : ℝ) := by simp [Products.Lat.reciprocalStep]; positivity
  obtain ⟨c, pc, ample⟩ := F.ample n
  have := all (h := F.deg (w + Products.Lat.reciprocalStep m) n) (k := F.deg (w + Products.Lat.reciprocalStep m) n) (g := F.one.deg n) (D := ∅) F.big nofun ⟨lt_min pκ one_pos, min_le_right ..⟩
    ⟨_, mul_pos slim pc, show IsConvex ((F.deg _ n).1 - (_ * c) • H.1) from ((part .rest).add (ample.const_mul slim.le)).congr fun _ => by dsimp [Products.Lat.Frame.dir]; ring⟩
    nef ((nef.const_mul (sub_nonneg.2 one)).congr (by simp [sub_mul])) (.of_nef (F.convex_dir .one n) (((part .one).const_mul (zero_le_one.trans one)).add
      ((F.convex_dir .one n).const_mul (c := K * ((w + Products.Lat.reciprocalStep m) .one : ℝ) - 1) (sub_nonneg.2 (large.trans (by dsimp; gcongr; simp)))) |>.congr fun _ => by
        dsimp [Products.Lat.Frame.dir]; ring)) (Products.Rough.isTestOn_empty.2 ⟨⟨h.nonneg, pδ.le⟩, le⟩)
  have := OnTame.mono (X := X) (Products.Rough.isTestOn_empty.1 this).bounded 1 (min_le_left κ 1) (B := C * A) (ε' := ε) (by simp) (by simpa using small.le)
  rwa [one_smul] at this

theorem bounds_mono {ι : Type} {H} {F : Products.Lat.Frame ι X H} {w τ A B} (h : F.Bounds w τ A) (le : A ≤ B) : F.Bounds w τ B :=
  ⟨h.plain, h.nonneg.trans le, h.le.mono fun _ k κ x ε y => (k κ x ε y).mono fun _ k _ _ _ a b =>
    (k a b).trans (add_le_add (mul_le_mul_of_nonneg_right le (Transport.size_nonneg ..)) le_rfl)⟩

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem Lifting.family (k : Lifting X X' ρ) {pr : P → Pair n} (h : IsFamily pr) : IsFamily (pr <| ρ ·) := by
  obtain ⟨M, -, size⟩ := k.pulls.size
  have up {m : ℕ} [HasField m] {c : P → Grand.Chain m} (h : IsChains c) : IsChains (c <| ρ ·) := ⟨fun _ => h.1 _, fun f => k.unit _ (h.2 f), h.3.imp fun _ ⟨C, l⟩ =>
    ⟨C * M, fun f p => (l f _).trans ((mul_le_mul_of_nonneg_left (size p)
      (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (l f (ρ p))) (Grand.Limit.majorant_pos _))).trans_eq (by ring))⟩⟩
  exact ⟨up h.1, up h.2, h.3.imp fun _ => .imp_right fun l _ => l _⟩

theorem Lifting.factors (k : Lifting X X' ρ) {pr : P₀ → Pair n} {σ l spare} (h : FactorBandData.AreFactors pr σ l spare) :
    FactorBandData.AreFactors pr (σ ∘ ρ) (l.map fun x => (x.1 ∘ ρ, x.2)) (spare.map (· ∘ ρ)) :=
  ⟨h.pulls.comp k.pulls, k.family h.family, List.forall_mem_map.2 fun _ i => k.unit _ (h.unit _ i), List.forall_mem_map.2 fun x i =>
    let ⟨a, b, c, d, e⟩ := h.each x i; ⟨a.comp k.pulls, k.unit _ b, k.family c, fun _ => d _, e⟩⟩

variable [IsGauss (Fld n)] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {Z : GaussianFoundations.Flow} {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)}
  {Fr : GaussianFoundations.Ideles.DegOne (Fld n) → Close.flow Λ} {S : Finset (GaussianFoundations.Ideles.Place (Fld n))} {pr : P → Pair n} (R : NestedBandPair (n := Graph.base n) (fun p => (pr p).det) S)

theorem NestedBandPair.hasCompactSupport_window (e) : HasCompactSupport (R.window e) :=
  .intro (isCompact_Icc (a := -R.η) (b := R.η)) fun _ => not_imp_comm.1 (abs_le.1 <| R.window_near ·)

theorem NestedBandPair.window_nonneg (e) : 0 ≤ R.window e := fun _ => mul_nonneg (R.nonneg.1 _) (Real.exp_pos _).le

theorem NestedBandPair.integral_window_pos (e) : 0 < ∫ t, R.window e t :=
  (R.continuous_window e).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (R.hasCompactSupport_window e) (R.window_nonneg e) (by simpa [window] using R.pos.ne')

theorem TowerBands.isProfile_window (B : TowerBands Fr S pr) (e y) : B.IsProfile (|y| + 1) fun z => (∫ t, R.window e t)⁻¹ * R.window e ((Close.flow Λ).pos z - y) := by
  have pos := R.integral_window_pos e
  refine ⟨⟨0, fun z => (∫ t, R.window e t)⁻¹ * R.window e (GaussianFoundations.Flow.pos _ z - y), by have := (Close.flow (B.C 0).labels).continuous_pos; fun_prop, R.compact_window ..,
    by simp [Function.comp_def, (B.C 0).restricts.pos]⟩, fun _ => mul_nonneg (inv_pos.2 pos).le (R.window_nonneg e _), ?_, fun z ne => ?_⟩
  · rw [integral_const_mul, inv_mul_eq_one₀ pos.ne', ← integral_sub_right_eq_self _ y, ← (Close.flow Λ).measurePreserving_pos.map_eq,
      integral_map (Close.flow Λ).continuous_pos.aemeasurable (by fun_prop)]
  linarith [R.window_near (right_ne_zero_of_mul ne), R.small, abs_sub_abs_le_abs_sub ((Close.flow Λ).pos z) y]

end FormsAsCovers.Summit.Fibres
