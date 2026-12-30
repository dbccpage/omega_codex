import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Relations
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Convergence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

namespace Theta
variable {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ} {τ : Matrix n n ℂ}
  {u u' : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}

theorem eventually_bounded (ψ : ℚ_[p] → ℂ) (hϑ : ϑ ≠ 0) :
    ∃ C, ∀ᶠ ϑ' in 𝓝 ϑ, IsThetaNull ψ ϑ' → ∀ y, ‖ϑ' y‖ ≤ C := by
  have hc (y) : Tendsto (fun ϑ' : (n ⊕ n → ℚ_[p]) → ℂ => ‖ϑ' y‖) (𝓝 ϑ) (𝓝 ‖ϑ y‖) :=
    ((continuous_apply y).tendsto ϑ).norm
  have h₁ : (1 : ℝ) < p := mod_cast hp.out.one_lt
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hϑ
  obtain ⟨ε, hε, hz⟩ := exists_between (norm_pos_iff.2 hz)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖z‖ h₁
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : n ⊕ n → ℚ_[p]) (p ^ (j + 2))).induction_on
    (p := fun S => ∃ m, ∀ᶠ ϑ' in 𝓝 ϑ, IsThetaNull ψ ϑ' → ∀ y ∈ S, ‖ϑ' y‖ ≤ m) (by simp)
    (fun S T hST ⟨m, H⟩ => ⟨m, H.mono fun _ H h y hy => H h y (hST hy)⟩)
    (fun S T ⟨m, H⟩ ⟨m', H'⟩ => ⟨max m m', (H.and H').mono fun _ H h y hy =>
      le_max_iff.2 (hy.imp (H.1 h y) (H.2 h y))⟩)
    fun x _ => ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x one_pos), ‖ϑ x‖ + 1,
      ((hc x).eventually_le_const (lt_add_one _)).mono fun ϑ' H h y hy => by
        rw [← add_sub_cancel x y, h.add_integral x (mem_closedBall_iff_norm.1 hy)]
        obtain ⟨_, _, -, ⟨_, -, hψ⟩, -⟩ := h
        simpa [hψ]⟩
  refine ⟨max 1 (p ^ (4 * Fintype.card n) * m ^ p ^ 2 / ε), ?_⟩
  filter_upwards [hm, (hc z).eventually_const_le hz] with ϑ' hm hz h y
  have H : ‖(p : ℂ)‖ ^ (2 * Fintype.card n) * ‖ϑ' y‖ ^ (p ^ 2 - 1) * ‖ϑ' z‖ ≤ _ :=
    (bound p n ℂ (.id ℂ) (NormedField.toAbsoluteValue ℂ) ψ ϑ' h j m
      (fun w hw => hm h w (by simpa)) y z (hj.le.trans (pow_le_pow_right₀ h₁.le j.le_succ))).1
  refine le_max_iff.2 ((le_total _ _).imp_right fun hy => (le_div_iff₀ hε).2 (le_trans ?_ H))
  gcongr
  exact (le_self_pow₀ hy (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt))).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simpa using hp.out.one_le)))

theorem isSimilitude_mul_inv (h' : IsMarking ψ u') (h : IsMarking ψ u) : IsSimilitude 1 (u' * u⁻¹) := by
  obtain ⟨⟨ν, hu, h⟩, ν', hu', h'⟩ := And.intro h h'
  obtain rfl : ν = ν' := by
    refine Units.ext (PadicInt.ext (by_contra fun hne => ?_))
    have (t : ℚ_[p]) : stdChar p ((((ν : ℤ_[p]) : ℚ_[p]) - (ν' : ℤ_[p])) * t) = 1 := by
      rw [sub_mul, AddChar.map_sub_eq_div, ← h, h', div_self (stdChar_ne_zero _)]
    obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm ℚ_[p]
    exact ht.not_ge (stdChar_eq_one_iff.1 (mul_div_cancel₀ t (sub_ne_zero.2 hne) ▸ this _))
  simpa using hu'.mul hu.inv

theorem hasPeriod_moebius (h : HasPeriod ψ ϑ τ u) {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ} (hγ : IsSimilitude 1 γ) :
    HasPeriod ψ ϑ (moebius γ τ) (γ.map (Int.cast : ℤ → ℤ_[p]) * u) := by
  obtain ⟨hτ, ⟨ν, hu, hψ⟩, κ, h⟩ := h
  obtain ⟨hτ', c, hc, -, -, H⟩ := transformation p n γ hγ τ hτ
  refine ⟨hτ', ⟨ν, by simpa using (isSimilitude_intCast hγ).mul hu, hψ⟩, κ / c, fun y => ?_⟩
  rw [act_mul, show theta _ (act (γ.map Int.cast) (act u y)) = _ from H _, h]
  field_simp

end Theta

variable (p n) in
theorem continuity : Continuity p n := by
  rintro ψ ϑ τ u hϑ ⟨hτ, hu, κ, h⟩ U hU
  have hκ : κ ≠ 0 := by rintro rfl; exact hϑ (funext (by simpa using h))
  have hdet : IsUnit u.det := (isUnit_iff_isUnit_det u).1 hu.choose_spec.1.isUnit
  choose σ w hw using fun k : {ϑ' : (n ⊕ n → ℚ_[p]) → ℂ // IsThetaNull ψ ϑ'} => k.2
  choose c hc using fun k => (hw k).eq
  obtain ⟨C, hC⟩ := Theta.eventually_bounded ψ hϑ
  have hv (k) := Theta.isSimilitude_mul_inv (hw k).marking hu
  have he (k y) : c k / κ * theta (σ k) (act (w k * u⁻¹) y) = k.1 (act u⁻¹ y) / κ := by
    rw [hc, Theta.act_mul]; ring
  have H : Theta.Converges (comap Subtype.val (𝓝 ϑ)) σ (w · * u⁻¹) (c · / κ) τ := by
    refine ⟨fun k => (hw k).mem, hv, hτ, ⟨_, (hC.comap Subtype.val).mono fun k hk =>
      Theta.mass_le (p := p) (C := C / ‖κ‖) (hw k).mem fun y => ?_⟩, fun y => ?_⟩
    · rw [← Theta.act_one y, ← Theta.self_mul_adjoint (hv k), Theta.act_mul, he, norm_div]
      gcongr
      exact hk k.2 _
    · have := (tendsto_pi_nhds.1 (tendsto_comap (f := Subtype.val (p := IsThetaNull ψ)) (x := 𝓝 ϑ))
        (act u⁻¹ y)).div_const κ
      rw [h, ← Theta.act_mul, mul_nonsing_inv u hdet, Theta.act_one, mul_div_cancel_left₀ _ hκ] at this
      simpa only [he] using this
  obtain ⟨γ, hγ, h₁, h₂⟩ := H.exists_tendsto
  have h₂ := h₂.mul_const u
  simp only [mul_assoc, nonsing_inv_mul u hdet, mul_one, one_mul] at h₂
  filter_upwards [eventually_comap.1 (hγ.and ((h₁.prodMk_nhds h₂).eventually_mem hU))] with ϑ' H h'
  obtain ⟨hγ, hU⟩ := H ⟨ϑ', h'⟩ rfl
  exact ⟨_, hU, Theta.hasPeriod_moebius (hw ⟨ϑ', h'⟩) hγ⟩

end MainClauses.AnabelianReciprocity.Forms.Siegel
