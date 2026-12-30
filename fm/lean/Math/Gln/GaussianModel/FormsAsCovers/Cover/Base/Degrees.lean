import Gln.GaussianModel.FormsAsCovers.Cover.Base.Main

namespace FormsAsCovers.Cover.IsTrue
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Close GraphMeasures Filter Topology MeasureTheory NumberField Real
open Grand.Limit (units Divisors)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {P : Type} [Divisors P] {E : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z}
  {x : P → Pair n × (ℕ → ℝ)} {A : Set (Fibre R (base n))} {𝒯 : AddSubmonoid (flow Γ → ℝ)} {D : Period.Base ((boxes (n := base n) R Γ).only A) (total P) 𝒯}
  (h : IsTrue E x D) {θ : flow Γ → ℝ}
include h

theorem integrable (m : θ ∈ D.thetas) : Integrable θ := integrable_of_mem (h.orders.thetas m).1 (h.orders.continuous m)

theorem tendsto_mass : Tendsto (fun j => ∫ y, D.slack j y) atTop (𝓝 0) := by
  refine squeeze_zero (fun j => integral_nonneg (D.slack_mem j).2) (fun j => ?_)
    (zero_mul (∫ y, 2 * exp (-|(flow Γ).pos y| / 8)) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _)
  obtain ⟨W, -, e, l⟩ := h.slack j
  rw [← integral_const_mul]
  exact integral_mono (h.integrable (D.slack_mem j).1) (((integrable_weight _).const_mul _).const_mul _) fun y => by
    rw [e, two_nsmul]; dsimp; linarith [l ((flow Γ).pos y)]

theorem exists_unit (unit : ∀ χ, (fun p => Over.extra (x p).2 χ) ∈ units P) (m : θ ∈ D.thetas) {ε : ℝ} (e : 0 < ε) :
    ∃ u ∈ units P, ∃ a, |a - ∫ y, θ y| ≤ ε ∧ ∀ p, (x p).1.det.z = 0 → D.order p θ ≤ u p + a * (x p).1.det.mirror.z := by
  obtain ⟨f, V, v, l, near⟩ := h.above (h.orders.thetas m).1 (h.orders.continuous m) ε e
  obtain ⟨χ, -, eq⟩ := v.2
  exact ⟨_, unit χ, _, near, fun p z => by simpa [eq, z, Triple.deg₂] using h.le (h.orders.thetas m).1 v l z⟩

end FormsAsCovers.Cover.IsTrue
