import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.StandardConditionLevels
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.ScalarMatrixAction
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HighTwistNarrow

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Regular FormsAsCovers.GenericFibreTheory.Rational

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} (d : Divisible 𝔸) (R : Type) [Ring R] [BigLength R]

theorem exists_scalars (a δ : ℚ) : ∃ (k : ℕ) (x : Fin k → Subring.center B), (∀ i, (x i).1 ∈ 𝒜 (d.deg a)) ∧ (0 < a → 0 < δ →
    ∀ (R : Type) [Ring R] [BigLength R] ⦃X Q⦄ (q : (𝔸.twist R (d.deg a)).obj X ⟶ Q), (∀ i, X.times (x i) _ ≫ q = 0) →
      (∀ b ∈ Set.Icc (-δ) a, ∀ j ≥ (1 : ℤ), Perp (((𝔸.twist R (d.deg b)).obj X)⟦j⟧) Q) → q = 0) := by
  by_cases h : 0 < a ∧ 0 < δ; swap; exact ⟨0, 0, by simp, fun a b => (h ⟨a, b⟩).elim⟩
  obtain ⟨p, pos⟩ := h; revert a
  refine small_induction (ε := (δ / (r + 1) : ℚ)) (by positivity) (fun a p l => ?_) fun a p ⟨k, x, mem, h⟩ => ?_
  · obtain ⟨x, mem, no⟩ := d.sections a p
    replace l := (le_div_iff₀ (by positivity)).1 (Rat.cast_le.1 l)
    refine ⟨_, x, mem, fun _ _ R _ _ X Q q z far => eq_zero_of_sections d.deg mem no q z fun i lt => ?_⟩
    have : (i : ℚ) ≤ r + 1 := mod_cast lt.le
    exact far _ ⟨by nlinarith, (neg_nonpos.2 (by positivity)).trans p.le⟩
  have two : d.deg a + d.deg a = d.deg (2 * a) := by rw [two_mul, map_add]
  refine ⟨k * k, fun i => x (finProdFinEquiv.symm i).1 * x (finProdFinEquiv.symm i).2, fun _ => two ▸ SetLike.mul_mem_graded (mem _) (mem _), fun _ _ R _ _ X Q q z far =>
    zero_of_epi_comp ((𝔸.twistAdd R _ _ _ two).hom.app X) (h p pos R (X := (𝔸.twist R (d.deg a)).obj X) _
      (fun j => h p pos R _ (fun i => ?_) fun b m => far b ⟨m.1, by linarith [m.2]⟩) fun b ⟨_, _⟩ j l =>
        (far (a + b) ⟨by linarith, by linarith⟩ j l).of_iso (Functor.mapIso _ ((𝔸.twistAdd R _ _ _ (map_add ..).symm).app X).symm) (.refl _))⟩
  specialize z (finProdFinEquiv (i, j))
  simp only [Equiv.symm_apply_apply] at z
  rwa [reassoc_of% 𝔸.toTwist_twist R (x j) X two, ← Category.assoc, times, 𝔸.toTwist_comp (R := R) (h := mem i)]

def centralSectionMatrices : Stock where
  𝒞 := Mat_ (Deg 𝒜)
  sums := hasBinaryBiproducts_of_finite_biproducts _
  O a := (Mat_.embedding _).obj ⟨d.deg (1 * a)⟩
  k a δ := (exists_scalars d (1 * a) δ).choose
  sec a δ i := (Mat_.embedding (Deg 𝒜)).map ⟨(exists_scalars d (1 * a) δ).choose_spec.choose i,
    show _ ∈ 𝒜 (d.deg (1 * a) - d.deg (1 * 0)) by rw [mul_zero, map_zero, sub_zero]; exact (exists_scalars d (1 * a) δ).choose_spec.choose_spec.1 i⟩

def action : Action (centralSectionMatrices d) (d.setting R one_pos) where
  Φ := onMod 𝔸 R
  additive := inferInstanceAs (onMod 𝔸 R).Additive
  iso a := onModIso 𝔸 R ⟨_⟩
  zero A _ := onMod_zero A
  nine x _ _ _ := onMod_nine x
  span a p δ pos X Q q z far := ObjectProperty.hom_ext _ <| (exists_scalars d (1 * a) δ).choose_spec.choose_spec.2 (by simpa) pos R q.hom
    (fun i => by
      have e := (Category.assoc ..).symm.trans (((onModIso_comm _ X).symm =≫ q.hom).trans ((Category.assoc ..).trans (congrArg (·.hom) (z i))))
      replace e := zero_of_epi_comp ((isFin _).ι.map ((onModIso 𝔸 R _).hom.app X)) e
      have k := 𝔸.toTwist_comp (R := R) (E := X.obj) (x := 1) (a := d.deg (1 * 0)) (b := d.deg (1 * a))
        (y := (exists_scalars d (1 * a) δ).choose_spec.choose i) (by simpa using SetLike.one_mem_graded 𝒜)
      rw [one_mul (M := Subring.center B)] at k
      exact (k.symm =≫ _).trans ((Category.assoc ..).trans ((_ ≫= e).trans comp_zero)))
    fun b m j l => one_mul b ▸ (FinPart.perp_iff.1 (far b (by simpa using m) j l)).of_iso (FinPart.shiftIso ..) (.refl _)

theorem hasKoszul : HasKoszul (d.setting R one_pos) := fun a p P zero step X => by
  obtain ⟨x, mem, no⟩ := d.sections (1 * a) (by simpa)
  exact koszul_induction mem no (P := fun n E => ∀ f, P n ⟨E, f⟩) (fun _ z _ => zero _ (FinPart.isZero_iff.2 z))
    (fun i E C _ t k f => step i _ ⟨C, t.isExt.fin₃ f (KeepsFin.fin f)⟩ (FinPart.isExt_iff.2 t.isExt) (k _)) _ X.2

structure Coeffs where
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]

attribute [instance] Coeffs.ring Coeffs.algebra Coeffs.big

theorem ordinary_ranks [NeZero r] (l : Levels 𝔸) : ∃ (K C : ℝ) (τ : ∀ c : Coeffs, Stability (l.divisible.setting c.R one_pos).D),
    (∀ c, Regular.Good (τ c) (ideal r) K) ∧ (∀ c (X : 𝔸.Mod c.R), (τ c).mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * (τ c).mass X) ∧
    (∀ c (X : 𝔸.Mod c.R), (∀ᶠ a in .atTop, ∀ j ≠ 0, X.obj.hl (l.deg a) j = 0) → HighTwistAnglesNear (τ c) (-(2 * (r + 1) * π)) 1 X) ∧
    ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∃ V : Construction (centralSectionMatrices l.divisible), ∃ N > (0 : ℝ), ∀ c, Computes (τ c) θ ε fun X => h₀ ((action l.divisible c.R).apply V X) / N := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r l.g
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + 1⟩
  by_cases moment : 0 < ∑ n, (s.coef n).im * n.1; swap
  ·
    have z (c : Coeffs) (X : 𝔸.Mod c.R) : IsZero X := FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => let ⟨M, e, _⟩ := X.obj.exists_module j
      by_contra fun n => moment (moment_pos s ⟨M.obj a, (e a ▸ cohomologyLength_ne_top₂ X.2 a j).lt_top⟩ (e a ▸ n)))
    have m (c : Coeffs) (σ : Stability (𝔸.Mod c.R)) (X) := σ.mass_zero (z c X)
    obtain ⟨K, -, good⟩ := good_standard s (by simp [s]) one_pos
    choose τ g using fun c : Coeffs => (⟨_, good l.divisible (std s v.le_succ 𝔸 l.regular c.R).choose_spec⟩ :
      ∃ τ : Stability (l.divisible.setting c.R one_pos).D, Regular.Good τ (scaled s ((1 : ℚ) : ℝ)⁻¹) K)
    have χ (c : Coeffs) (X) := (l.divisible.setting c.R one_pos).additive.zero (z c X)
    exact ⟨_, 0, τ, fun c => ⟨fun X => by rw [χ, map_zero]; exact (τ c).additive.zero (z c X), (g c).complete, le_rfl, fun X => by rw [χ, m]; simp, (g c).rough⟩,
      fun c X => by simpa [m] using (std s v.le_succ 𝔸 l.regular c.R).choose_spec.norm_le X, 
      fun c _ _ => .of_forall fun _ => ⟨.zero (z c _), .zero (z c _)⟩, fun _ _ _ _ => ⟨⟨[], by simp⟩, 1, one_pos, fun c X J => by
        have k (θ) : (τ c).rk θ X = 0 := (((τ c).rk_le_mass ..).trans (m ..).le).antisymm (Stability.rk_nonneg ..)
        simp [m, k, (isLength_h₀ l.divisible).zero (z c _)]⟩⟩
  obtain ⟨K, C, τ, good, mass, base, main⟩ := exists_explicit (fun c : Coeffs => action l.divisible c.R) (H := fun _ => h₀) (ν := fun c (X : 𝔸.Mod c.R) => ‖X‖) (fun _ => hasKoszul _ _)
    (fun _ => isLength_h₀ _) (fun z _ => l.Centred z) fun δ pos e p e' p' => by
    obtain ⟨z, near, adm, K, K0, W, W0, h⟩ := l.exists_base s (by simp [s]) moment (fun 𝔸' => std s v.le_succ 𝔸') pos {e, e'} (by simp [p, p'])
    exact ⟨z, near, adm, K, K0, W, W0, fun c => (h c.R).imp fun _ ⟨a, b, m⟩ => ⟨a, b e (by simp), b e' (by simp), m⟩⟩
  refine ⟨K, C, τ, good, mass, fun c X h => ?_, main⟩
  obtain ⟨σ, z, _, K0, _, pos, ⟨p, narrow⟩, g, adm, turns⟩ := base c
  exact HighTwistAnglesNear.ideal (σ := σ) ((narrow X h).mono fun _ b => b.mono) g K0 adm (fun v d => by simp [p v d]) (good c) pos turns

end FormsAsCovers.Hall.Angles.Ordinary
