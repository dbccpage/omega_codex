import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Neighbourhoods
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Anticanonical

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable {R : Type} [CommRing R] [Algebra ℚ R] {ψ : ℚ_[p] → R} {θ : (n ⊕ n → ℚ_[p]) → R}

variable (θ) in
def IsDifferentialBounded (v : MulRingSeminorm R) (f g : R) (c : ℕ) : Prop :=
  ∀ (D : Derivation ℚ R R) (k : ℕ) (M : ℝ), 0 ≤ M → (∀ w, ‖w‖ ≤ p ^ (c + k) → v (D (θ w)) ≤ M) →
    p ^ (2 * k) * v (f * D g - g * D f) ≤ c * M

namespace IsDifferentialBounded
variable {v : MulRingSeminorm R} {f g f' g' : R} {c c' : ℕ}
omit [DecidableEq n]

theorem of_eq_mul (h : IsDifferentialBounded θ v f g c) {j : ℕ} (hj : 0 < j) (hc : j * c ≤ c')
    (e : ∀ D : Derivation ℚ R R, v (f' * D g' - g' * D f') = j * v (f * D g - g * D f)) :
    IsDifferentialBounded θ v f' g' c' := fun D k M h0 hM => by
  have := h D k M h0 fun w hw => hM w (hw.trans (pow_le_pow_right₀
    (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (by nlinarith)))
  grw [e, mul_left_comm, this, ← mul_assoc, ← Nat.cast_mul, hc]

theorem mono (h : IsDifferentialBounded θ v f g c) (hc : c ≤ c') : IsDifferentialBounded θ v f g c' :=
  h.of_eq_mul one_pos (by simpa) (by simp)

theorem symm (h : IsDifferentialBounded θ v f g c) : IsDifferentialBounded θ v g f c :=
  h.of_eq_mul one_pos (by simp) fun D => by simp [map_sub_rev v]

theorem add (hv : IsNonarchimedean v) (h : IsDifferentialBounded θ v f g c) (h' : IsDifferentialBounded θ v f g' c) :
    IsDifferentialBounded θ v f (g + g') c := fun D k M h0 hM => by
  rw [show f * D (g + g') - (g + g') * D f = (f * D g - g * D f) + (f * D g' - g' * D f) by simp; ring]
  grw [hv _ _, mul_max_of_nonneg _ _ (by positivity)]
  exact max_le (h D k M h0 hM) (h' D k M h0 hM)

end IsDifferentialBounded

variable [IsDomain R] [Countable R]

theorem IsThetaFamily.exists_isDifferentialBounded (h : IsThetaFamily ψ θ) {z} (hz : θ z = 1) (B : R → ℝ) (y) :
    ∃ c, ∀ v : MulRingSeminorm R, IsNonarchimedean v → v p = (p : ℝ)⁻¹ → (∀ f, v f ≤ B f) →
      IsDifferentialBounded θ v (θ z) (θ y) c := by
  have hp : p.Prime := Fact.out
  by_contra! bad
  choose v hv hvp hB bad using bad
  obtain ⟨r, hr, estimate⟩ := anticanonical_expansion p n
  obtain ⟨θ', a, b, ht, near⟩ := h.exists_translate_eventually hz (hyperfilter ℕ) hv hvp hB hr
  let N (f : R) : AddSubmonoid R :=
    { carrier := {g | ∃ c, ∀ᶠ i in hyperfilter ℕ, IsDifferentialBounded θ (v i) f g c}
      zero_mem' := ⟨0, .of_forall fun _ _ _ _ _ _ => by simp⟩
      add_mem' := fun ⟨c, hc⟩ ⟨c', hc'⟩ => ⟨c + c', (hc.and hc').mono fun i hi =>
        (hi.1.mono le_self_add).add (hv i) (hi.2.mono le_add_self)⟩ }
  have recover (f : R) : (∀ w, θ' w ∈ N f) → ∀ y, θ y ∈ N f := by
    refine ht.recover _ (fun t g ⟨c, hc⟩ => ⟨c, hc.mono fun i hi => hi.of_eq_mul one_pos (by simp) fun D => ?_⟩)
      fun j g ⟨c, hc⟩ => ⟨_, hc.mono fun i hi => hi.of_eq_mul (pow_pos hp.pos j) le_rfl fun D => ?_⟩
    · rw [show f * D (ψ t * g) - ψ t * g * D f = ψ t * (f * D g - g * D f) by simp [h.derivation_char]; ring]
      simp [h.seminorm_char]
    · rw [show f * D (p ^ j * g) - p ^ j * g * D f = p ^ j * (f * D g - g * D f) by simp; ring]
      simp [hvp, hp.ne_zero]
  have base (y z) : θ' y ∈ N (θ' z) := by
    obtain ⟨c, C, hC⟩ := estimate R ψ θ' ht.family a b y z
    obtain ⟨d, hd⟩ := ht.combines
    generalize withChar ψ ((descend ψ)^[3] θ') a b = s at hC near
    obtain ⟨j, hj⟩ := exists_nat_ge (|C| * B s)
    refine ⟨c + d + j, near.mono fun i hi D k M h0 hM => (hC _ (hv i) (hvp i) hi.1 hi.2 D k M ?_).trans ?_⟩
    · refine hd ⟨⟨{f | v i (D f) ≤ M}, fun {f g} hf hg => ?_⟩, by simpa⟩ (fun t f hf => ?_) _ fun w hw =>
        hM w (hw.trans (pow_le_pow_right₀ (Nat.one_le_cast.2 hp.pos) (by omega)))
      · simpa using (hv i (D f) (D g)).trans (max_le hf hg)
      · simpa [h.derivation_char, h.seminorm_char] using hf
    · gcongr ?_ * _
      exact (mul_le_mul (le_abs_self C) (hB i s) (apply_nonneg _ _) (abs_nonneg _)).trans
        (hj.trans (Nat.cast_le.2 le_add_self))
  obtain ⟨c, hc⟩ := recover (θ z)
    (fun w => Exists.imp (fun _ hc => hc.mono fun _ => IsDifferentialBounded.symm) (recover _ (base · w) z)) y
  obtain ⟨i, hi, hci⟩ := (hc.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop c))).exists
  exact bad i (hi.mono hci)

end MainClauses.AnabelianReciprocity.Forms.Siegel
