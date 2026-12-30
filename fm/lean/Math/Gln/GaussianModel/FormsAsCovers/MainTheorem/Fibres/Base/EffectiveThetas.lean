import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.ProfileEquations

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers.Bands FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.Link FormsAsCovers.Cover.GraphMeasures Real Filter Topology MeasureTheory NumberField
open Grand.Limit (Divisors units)
open FormsAsCovers.Period.Fast (incl)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {θ ψ : flow Γ → ℝ} {Θ : ℝ → ℝ} {ε : ℝ} {𝓕 : Set (flow Γ → ℝ)} {𝔼 : Submodule ℝ (Triple L' Z)}
variable [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] {P : Type} [Divisors P] {c : P → Chain n} {τ : P → (Z → ℝ) →ₗ[ℝ] ℝ}
  {w : P → Triple L' Z →ₗ[ℝ] ℝ}

theorem AreOrders.thetas (h : AreOrders R Γ 𝔼 c τ w) (half : IsHalf Γ.group) (r : Ready R (trueEquationBands R n 𝔼) 𝓕 Θ)
    (wide : ∃ Ω ∈ trueEquationBands R n 𝔼 ⊓ (mild _).map (profileDivisor Γ), IsTheta R.curve.square Ω ∧ ∀ u ∈ Γ.group, slow Z 1 u ≤ Ω u) : HasThetaClasses c (τ · ∘ₗ profileDivisor Γ) := by
  have key {f} (m : f ∈ trueEquationBands R n 𝔼) (pos : 0 ≤ f) : IsThetaClass c (w · (f, 0, 0)) (Rules.comass f) :=
    let ⟨u, unit, e⟩ := h.exists_unit m
    ⟨(h.nonneg · m pos), integral_nonneg fun u => mul_nonneg (Z.exp_pos u).le (pos u), Rules.mass f, integral_nonneg pos,
      Set.mem_of_eq_of_mem (funext fun p => by linarith [e p]) unit⟩
  refine ⟨fun {ψ} a ε e => ?_, fun {ψ} m => ?_⟩
  · have above {θ} (m co) := GraphMeasures.Covers.exists_comass (R := R) (Θ := Θ) (θ := θ) (𝓔 := trueEquationBands R n 𝔼 ⊓ (mild _).map (profileDivisor Γ))
      ⟨r.1, fun m => ⟨⟨(r.signed m).1.mem, _, mem_mild_of_weightDominated (r.signed m).2, rfl⟩, (r.signed m).2⟩,
      r.fast, r.pos, fun j => ⟨⟨(r.bump j).1, _, fast_mild (r.fast.move j)⟩, (r.bump j).2⟩, wide⟩ inf_le_left half m co (half_pos e)
    obtain ⟨⟨f, x, l, near⟩, g, y, k, near'⟩ := And.intro (above (mem_weightDominated a) a.2) (above (neg_mem (mem_weightDominated a)) a.2.neg)
    obtain ⟨named, θ, m, eq⟩ := add_mem x y
    rw [integral_neg'] at near'
    refine ⟨_, _, _, _, key x.1 (l.trans' (by simpa using profileDivisor_mono (Γ := Γ) (φ := 0) a.1)), key named (by simpa using add_le_add l k), by linarith, ?_, θ, m, fun p z => ?_⟩
    · rw [show Rules.comass (f + g) = Rules.comass f + Rules.comass g by simpa [Triple.deg₂] using (hasDegrees_of_mem x.1.1).deg₂_add (hasDegrees_of_mem y.1.1)]; linarith [le_of_abs_le near, le_of_abs_le near']
    obtain ⟨s, e⟩ := h.spreads p z
    have := s.le (neg_mem (mem_weightDominated a)) y.1 k
    simp only [← e _ named, ← e _ x.1, LinearMap.comp_apply, eq, map_add, map_neg] at this ⊢
    exact ⟨trivial, s.le (mem_weightDominated a) x.1 l, by linarith⟩
  obtain ⟨⟨_, ⟨named, θ, k, rfl⟩, theta, big⟩, M, pos, l⟩ := And.intro wide (exists_mild m)
  have := Link.field_degree_pos (n := n)
  replace named := map_smul (profileDivisor (n := n) Γ) (fdeg n * M) θ ▸ Submodule.smul_mem _ (fdeg n * M) named
  refine ⟨_, _, key named (by rw [map_smul]; exact smul_nonneg (by positivity) theta.nonneg), _, Submodule.smul_mem _ (fdeg n * M) k, fun p z => ?_⟩
  simp only [← (h.spreads p z).2 _ named]
  refine ⟨rfl, h.lies.mono m (Submodule.smul_mem _ _ k) fun y => ?_⟩
  have := big (incl Γ y) (incl_mem y)
  rw [profileDivisor_incl, slow, pos_incl] at this
  replace := mul_le_mul_of_nonneg_right this (exp_pos ((flow Γ).pos y)).le
  rw [← exp_add, exp_neg] at this
  grw [le_of_abs_le (l y), show exp _ ≤ _ from this.trans' (exp_le_exp.2 (by linarith))]; dsimp; field_simp; rfl

theorem AreOrders.unit_fibre (h : AreOrders R Γ 𝔼 c τ w) {J : Fibre R n} (has : HasFibre 𝔼 J) :
    (fun p => w p (0, J.div, 0) / (fdeg n * ∫ v, J.div v) - (c p).z / fdeg n) ∈ units P := by
  have := Link.field_degree_pos (n := n); have : 0 < ∫ v, J.div v := J.pos
  convert Submodule.smul_mem _ (fdeg n * ∫ v, J.div v)⁻¹ (h.unit has.div) using 2 with p
  simp only [Triple.deg₁, Triple.deg₂]
  generalize ∫ v, J.div v = a at this; simp; field_simp

end FormsAsCovers.Summit.Cover
