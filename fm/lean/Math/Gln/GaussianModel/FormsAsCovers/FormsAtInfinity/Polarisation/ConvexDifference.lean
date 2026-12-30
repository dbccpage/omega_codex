import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.DirichletRegion
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.CoarsePolarisation

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set Real MeasureTheory

variable {n : ℕ} {P : Type} [Divisors P]

def Usable (y₀ Z : ℝ) (a : Fin n × Fin n) (v : Invariants n) : Prop := Z⁻¹ ≤ (v.2 a a).re ∧ ∃ y, invar y = v ∧ Within Z y ∧ ‖yAt y‖ ≤ y₀

set_option maxHeartbeats 800000 in
theorem Labels.exists_pair [NeZero n] (L : Labels n P) : ∃ y₀ > 0, ∃ C : ℕ, ∀ (a) (E : ℕ) {ψ : Vec n → ℝ}, Bump ψ → ∀ᶠ ρ : ℝ in atTop, ∀ᶠ X : ℝ in atTop,
    ∀ {y χ h m R t} {M : ℕ} (κ), Region y a.2 χ (h / m) ρ X R → X ≤ R → 4 * R ^ 2 ≤ M → M ≤ X ^ E → 1 ≤ h → h ≤ R → 0 < m → m ≤ 1 → h / m ≤ X ^ E →
    Offset (Metric.ball y R⁻¹) (X ^ E) ((M : ℝ)⁻¹ • atomVec t) → ∃ W : P → Point n → ℝ, ∀ c, |c| ≤ 1 → ∃ V, IsConvex V ∧ SizeLE V (M ^ C) ∧
      ∀ p x, L.HasLabelModulo (2 * M) κ p x → ‖natural h m a (invar x) - y‖ < R⁻¹ / 2 → Usable y₀ (X ^ E) a (invar x) →
        V p = W p x + L.z p * (c * early (signOf χ) ψ (h / m) ((M : ℝ)⁻¹ • atomVec t) (log R) (natural h m a (invar x))) := by
  obtain ⟨y₀, y0, Cp, peaks⟩ := L.exists_peaks
  obtain ⟨Cg, green⟩ := L.green
  obtain ⟨ζ, uζ, eζ⟩ := L.exists_unit
  obtain ⟨S, sζ⟩ := (IsConvex.of_unit uζ).exists_size
  obtain ⟨C, hC⟩ := pol fun M => (M * M) ^ Cg * M + (M * M) ^ Cg * M + 2 * (1 * S) + 1
  refine ⟨y₀, y0, C, fun a E ψ bψ => ?_⟩
  obtain ⟨Cn, nat⟩ := exists_natural a
  obtain ⟨k, hk⟩ := pol fun Z => 2 * ((Z ^ 4 + 1) ^ Cn) ^ 2 * ((Z ^ 4 + 1) ^ 2 + 2 * Z * (Z ^ 4 + 1) ^ Cn) ^ Cp
  obtain ⟨J, N, β, σ, bβ, σ1, touch⟩ := exists_touch bψ E (E * k)
  filter_upwards [eventually_ge_atTop σ] with ρ σρ
  filter_upwards [touch, eventually_ge_atTop 2, eventually_family (P := P) bψ Cg J N, eventually_family (P := P) bβ Cg J N] with X ⟨w, _, touch⟩ X2 famψ famβ
  intro y χ h m R t M κ reg XR RM MZ h1 hR m0 m1 lZ off
  rw [pow_mul] at touch
  generalize X ^ E = Z at touch MZ lZ off
  have RM' : 2 * R ≤ M := by nlinarith only [RM, XR, X2]
  have Z2 : 2 ≤ Z := by linarith
  have R0 : 0 < R := by linarith
  have M0 : (0 : ℝ) < M := by linarith
  have z : M ≠ 0 := by exact_mod_cast M0.ne'
  have ZB : Z ≤ Z ^ 4 + 1 := le_add_of_le_of_nonneg (le_self_pow₀ (by linarith) four_ne_zero) zero_le_one
  have B1 : 1 ≤ (Z ^ 4 + 1) ^ Cn := one_le_pow₀ (by linarith)
  have hk := hk Z Z2
  have nat {v} (u : Usable y₀ Z a v) := nat _ (Z2.trans ZB) h m v (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (let ⟨_, e, w, _⟩ := u.2; by grw [← e, invar_le w (by linarith)]) ((inv_anti₀ (by linarith) ZB).trans u.1)
  generalize (Z ^ 4 + 1) ^ Cn = B at B1 hk nat
  obtain ⟨Q, Q₁, Q₂, hk⟩ : ∃ Q, (Z ^ 4 + 1) ^ 2 ≤ Q ∧ 2 * Z * B ≤ Q ∧ 2 * B ^ 2 * Q ^ Cp ≤ Z ^ k :=
    ⟨_, le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity), hk⟩
  have ZQ : 2 * Z ≤ Q := (le_mul_of_one_le_right (by linarith) B1).trans Q₂
  have Q₁ := inv_anti₀ (by positivity) Q₁
  obtain ⟨H, peaks⟩ := peaks Q (by linarith)
  obtain ⟨e, along⟩ := reg.along
  obtain ⟨G, addG, sizeG, eG⟩ := green M z (L.key (2 * M) κ) t χ ⟨e, along.odd⟩ (by
    have := off.le; rw [norm_smul, norm_of_nonneg (by positivity), inv_mul_le_iff₀ M0] at this; linarith)
  obtain ⟨G₀, addG₀, sizeG₀, eG₀⟩ := green M z (L.key (2 * M) κ) 0 χ ⟨e, along.odd⟩ (by simpa using M0)
  have r0 : 0 < h / M := by positivity
  have r1 : h / M ≤ 1 := (div_le_one M0).2 (by linarith)
  have Mr : (M : ℝ)⁻¹ ≤ h / M := by rw [← one_div]; gcongr
  have form {p x} (on : L.HasLabelModulo (2 * M) κ p x) (ne : outerProductEntry x a ≠ 0) (ε : Vec n) (c d : ℝ) :
      let f τ := c * ball (signOf χ) (pass J N ε ψ) (h / m) ((M : ℝ)⁻¹ • atomVec t) τ (natural h m a (invar x)) -
        d * centred (signOf χ) (pass J N ε β) (h / m) τ (natural h m a (invar x))
      Integrable f ∧ c * G (fun v => pass J N ε ψ ((h / M) • v)) p + -d * G₀ (fun v => pass J N ε β ((h / M) • v)) p =
        L.z p * ((∫ τ, f τ) - d * pass J N ε β 0 * delay m M a.1 x) := by
    have bump {φ : Vec n → ℝ} (b : Bump φ) := (((exists_small b b.exists_radius.choose_spec.2 0).choose_spec.2.pass ε J N).scale r0 r1).bump
    obtain ⟨ν, lab, key⟩ := on
    obtain ⟨i₁, e₁⟩ := (eG _ (bump bψ)).2 ν p x lab key
    obtain ⟨i₂, e₂⟩ := (eG₀ _ (bump bβ)).2 ν p x lab key
    obtain ⟨u, u1, eq⟩ := natural_invar (h := h) (m := m) ne
    have t0 : t ≠ 0 := fun z => absurd (off.ne y (Metric.mem_ball_self (by positivity))) (by simp [z])
    have s (t φ) := funext (eq ▸ signedBall_eq z (by linarith : 0 < h) m0 (left_ne_zero_of_mul ne) u1 χ t φ)
    obtain ⟨i₃, e₃⟩ := integral_step (delay m M a.1 x) (pass J N ε β 0)
    have e₄ := integral_sub i₂ i₃
    have i₄ := (i₂.sub' i₃).comp_add_right (delay m M a.1 x)
    have i₁ := i₁.comp_add_right (delay m M a.1 x)
    rw [e₃, eq_sub_iff_add_eq, ← integral_add_right_eq_self _ (delay m M a.1 x)] at e₄
    rw [← integral_add_right_eq_self _ (delay m M a.1 x)] at e₁
    rw [← e₄] at e₂
    simp only [s, t0, and_false, and_true, ↓reduceIte, sub_zero, sub_sub_sub_cancel_right, add_sub_cancel_right, atomVec_zero', smul_zero] at i₁ i₄ e₁ e₂
    refine ⟨(i₁.const_mul c).sub (i₄.const_mul d), ?_⟩
    simp only [centred, integral_sub (i₁.const_mul c) (i₄.const_mul d), integral_const_mul, e₁, e₂]; ring
  refine ⟨fun p x => (Z ^ k)⁻¹ * (2 * B ^ 2) * H p - L.z p * (w * delay m M a.1 x), fun c c1 => ?_⟩
  let I := {q : P × Point n // L.HasLabelModulo (2 * M) κ q.1 q.2 ∧ ‖natural h m a (invar q.2) - y‖ < R⁻¹ / 2 ∧ Usable y₀ Z a (invar q.2)}
  have ne (i : I) : outerProductEntry i.1.2 a ≠ 0 := invar_pos.1 (lt_of_lt_of_le (by positivity) i.2.2.2.1)
  have mem (i : I) {u} (l : ‖u - natural h m a (invar i.1.2)‖ ≤ Z⁻¹) : u ∈ Metric.ball y R⁻¹ := mem_ball_iff_norm.2 (by
    linarith [norm_sub_le_norm_sub_add_norm_sub u (natural h m a (invar i.1.2)) y, i.2.2.1, inv_anti₀ (by positivity) (RM'.trans MZ), mul_inv 2 R])
  have self (i : I) := mem i (u := natural h m a (invar i.1.2)) (by rw [sub_self, norm_zero]; positivity)
  have good : Good (Metric.ball y R⁻¹) (h / m) σ Z := Good.mono { reg.good with side := fun u m v η b => reg.good.side u m v η (b.trans σρ) } (by linarith)
  choose d d1 de cap using fun i : I => touch good off along lZ (by rw [exp_log R0]; linarith) fun u l => mem i (mem_closedBall_iff_norm.1 l)
  have form (i j : I) := form j.2.1 (ne j) (side (natural h m a (invar i.1.2)) (atomVec e) 0) c (d i)
  obtain ⟨err, U, cap, inU, eq⟩ : ∃ (err : I → Par n → ℝ) (U : I → Set (Par n)), (∀ i, Capped (U i) (natural h m a (invar i.1.2)) (err i) (Z ^ k)⁻¹) ∧
      (∀ i j : I, natural h m a (invar j.1.2) ∈ U i) ∧ ∀ i j : I,
      c * G (fun v => pass J N (side (natural h m a (invar i.1.2)) (atomVec e) 0) ψ ((h / M) • v)) j.1.1 +
        -d i * G₀ (fun v => pass J N (side (natural h m a (invar i.1.2)) (atomVec e) 0) β ((h / M) • v)) j.1.1 = L.z j.1.1 * (err i (natural h m a (invar j.1.2)) +
        c * early (signOf χ) ψ (h / m) ((M : ℝ)⁻¹ • atomVec t) (log R) (natural h m a (invar j.1.2)) - w * delay m M a.1 j.1.2) :=
    ⟨_, _, fun i => cap i c c1 (form i i).1, fun i j => ⟨self j, (form i j).1⟩, fun i j => by rw [(form i j).2, de, sub_add_cancel]⟩
  have ε1 (i : I) := (along.side _ (self i)).trans (inv_le_one_of_one_le₀ (by linarith))
  have tiny : (Z ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have fam := ((famψ (M := M) _ (fun _ : I => c) (by linarith) Mr r1 addG sizeG (fun φ b => (eG φ b).1) ε1 fun _ => c1).add
    (famβ (M := M) _ (-d ·) (by linarith) Mr r1 addG₀ sizeG₀ (fun φ b => (eG₀ φ b).1) ε1 fun i => (abs_neg _).trans_le (d1 i))).add
    (.of_dominates (c := 1) (a := fun i : I => -err i (natural h m a (invar i.1.2))) (IsConvex.zero.dominates_unit uζ) (.zero sζ.nonneg) sζ fun i =>
      abs_le.2 ⟨by linarith [(cap i).le _ (inU i i)], by linarith [(cap i).low]⟩)
  have z' : 2 * M ≠ 0 := by omega
  obtain ⟨V, cV, sV, eV⟩ := peaks (ε := (Z ^ k)⁻¹ * (2 * B ^ 2)) (κ := κ) (p := (·.1.1)) (x := (·.1.2))
    (G := fun j : I => L.z j.1.1 * (c * early (signOf χ) ψ (h / m) ((M : ℝ)⁻¹ • atomVec t) (log R) (natural h m a (invar j.1.2)) - w * delay m M a.1 j.1.2))
    (by positivity) (by have := sζ.nonneg; positivity) z' (by push_cast; linarith) fam <| by
      refine ⟨(·.2.1), fun i => i.2.2.2.2.imp fun _ u => ⟨u.1, u.2.1.mono (by linarith), u.2.2⟩, fun i j x ⟨ν, lab, key⟩ close => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
      · obtain ⟨pos, _, -, lip⟩ := nat i.2.2.2
        obtain ⟨μ, lab', key'⟩ := j.2.1
        obtain ⟨u₁, one₁, e₁⟩ := natural_invar (h := h) (m := m) (ne j)
        obtain ⟨u₂, one₂, e₂⟩ := natural_invar (h := h) (m := m) (invar_pos.1 (pos _ (close.trans Q₁)))
        have m₂ := mem i ((lip _ (close.trans Q₁)).1.trans (by grw [close, ← Q₂]; field_simp; norm_num))
        obtain ⟨γ, -, c, d, c1, d1, rfl⟩ := L.unique lab' lab z' (key'.trans key.symm)
        have : γ = 0 := reg.unique (M := 2 * M) (σ1.trans σρ) (by push_cast; linarith) c1 d1 (one₁.trans one₂.symm) (e₁ ▸ self j) (e₂ ▸ m₂)
        rw [this, smul_zero, add_zero, map_one, move_one]
        exact phase_invariant_invar _ _ (by simp [c1, d1]) _
      · simp only [eq, eζ _ i.2.1.pos]; ring
      · simp only [eq, eζ _ j.2.1.pos]
        linarith [mul_le_mul_of_nonneg_left (add_le_add ((cap i).le _ (inU i j)) (cap i).low) (L.z_nonneg j.1.1),
          mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) B1) (mul_nonneg (L.z_nonneg j.1.1) (by positivity : 0 ≤ (Z ^ k)⁻¹))]
      refine ((cap i).comp (nat i.2.2.2).2 B1).imp fun ℓ u => ⟨u.1, fun j close => ?_⟩
      simp only [eq, eζ _ j.2.1.pos]
      linarith [mul_le_mul_of_nonneg_left (u.2 _ (close.trans Q₁) (inU i j)) (L.z_nonneg j.1.1)]
  refine ⟨V, cV, sV.mono (le_trans ?_ (hC M (by linarith))), fun p x on near use => (eV ⟨(p, x), on, near, use⟩).trans (by ring)⟩
  grw [mul_assoc (Z ^ k)⁻¹, hk, inv_mul_le_one]

end FormsAsCovers.Infinity.Polar
