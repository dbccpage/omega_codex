import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
noncomputable section
open NumberField Filter Topology Set Asymptotics
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {g : (n → 𝔾.G) → ℂ_[p]} {r : ℕ} {ρ ε : ℝ}

theorem rad_le {x : n → 𝔾.G} : (𝔾.ProductDisc n).rad x ≤ ρ ↔ 0 ≤ ρ ∧ ∀ i, 𝔾.D.rad (x i) ≤ ρ := by
  simp only [Disc.ReciprocityFractions.rad_le]
  refine and_congr_right fun h => ((ix k n).forall_congr_right (q := fun s : Σ _ : n, Fin (Module.finrank ℚ k / 2) => ‖𝔾.D.T (x s.1) s.2 1‖ ≤ ρ)).trans ?_
  simp [h, Sigma.forall]

variable (𝔾) in
theorem exists_Q : ∃ q : ℕ, (q : ℂ_[p]) ≠ 0 ∧ ‖(q : ℂ_[p])‖ < 1 ∧ ∀ x, 𝔾.D.rad (q • x) ≤ 𝔾.D.rad x ^ 2 := by
  obtain ⟨_ | N, h⟩ := 𝔾.contract
  · refine ⟨p, Disc.ReciprocityFractions.p_ne, Disc.ReciprocityFractions.p_lt, fun x => le_trans ?_ (sq_nonneg _)⟩
    simp only [pow_zero, one_smul] at h
    nlinarith [h (p • x), 𝔾.D.rad_lt (p • x)]
  · exact ⟨_, by simpa using Disc.ReciprocityFractions.p_ne (p := p), by simpa using pow_lt_one₀ (norm_nonneg _) (Disc.ReciprocityFractions.p_lt (p := p)) N.succ_ne_zero, h⟩

variable (𝔾) in
def Q : ℕ := (exists_Q 𝔾).choose
variable (𝔾) in
theorem Q_ne : (Q 𝔾 : ℂ_[p]) ≠ 0 := (exists_Q 𝔾).choose_spec.1
variable (𝔾) in
theorem Q_lt : ‖(Q 𝔾 : ℂ_[p])‖ < 1 := (exists_Q 𝔾).choose_spec.2.1

theorem rad_Q (N : ℕ) (x : n → 𝔾.G) : (𝔾.ProductDisc n).rad (Q 𝔾 ^ N • x) ≤ (𝔾.ProductDisc n).rad x ^ 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul]
    exact rad_le.2 ⟨sq_nonneg _, fun i => ((exists_Q 𝔾).choose_spec.2.2 _).trans (pow_le_pow_left₀ (norm_nonneg _) ((rad_le.1 ih).2 i) _)⟩

theorem ev_nhd {P : (n → 𝔾.G) → Prop} : (∀ᶠ x in 𝔾.nhd n, P x) ↔ ∃ δ > 0, ∀ x, (𝔾.ProductDisc n).rad x ≤ δ → P x :=
  (Metric.nhds_basis_closedBall.comap _).eventually_iff.trans (by simp [Disc.rad])

theorem tendsto_smul (x : 𝔾.G) : Tendsto (fun (a : Af k) (_ : n) => a • x) (𝓝 0) (𝔾.nhd n) := tendsto_iff_eventually.2 fun _ h =>
  let ⟨δ, d, h⟩ := ev_nhd.1 h
  (𝔾.small _ (𝔾.D.rad_lt x) δ d).mono fun _ a => h _ (rad_le.2 ⟨d.le, fun _ => a x le_rfl⟩)

theorem bdd (hg : g ∈ (𝔾.ProductDisc n).hol) : g =O[𝔾.nhd n] fun _ => (1 : ℝ) :=
  let ⟨B, _, h⟩ := C.Rec.Ser.approx_bound (Disc.mem_holIn.1 hg) one_half_lt_one
  .of_bound B (ev_nhd.2 ⟨_, one_half_pos, by simpa using h⟩)

variable (Y) in
theorem q_mem (σ) (i : n) : (fun x => Y.q σ (x i)) ∈ (𝔾.ProductDisc n).hol :=
  Disc.IsMor.comp_mem (φ := fun x : n → 𝔾.G => x i) (fun j b => by
    convert Disc.T_mem (D := 𝔾.ProductDisc n) (R := ⊤) ((ix k n).symm ⟨i, j⟩) b using 2
    exact (congrArg (fun s : Σ _ : n, Fin _ => 𝔾.D.T (‹n → 𝔾.G› s.1) s.2 b) ((ix k n).apply_symm_apply ⟨i, j⟩)).symm) (Y.q_mem σ)

variable (Y n) in
theorem logs_le (h : ρ < 1) : ∃ B, ∀ x, (𝔾.ProductDisc n).rad x ≤ ρ → ‖(logs X Y · x)‖ ≤ B := by
  choose B _ H using fun i => C.Rec.Ser.approx_bound (Disc.mem_holIn.1 (q_mem Y (X.ord n i).2 (X.ord n i).1)) h
  exact ⟨‖B‖, fun x hx => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (H i x hx).trans ((le_abs_self _).trans (norm_le_pi_norm B i))⟩

variable (Y) in
abbrev Sm (r : ℕ) (g : (n → 𝔾.G) → ℂ_[p]) : Prop := g =O[𝔾.nhd n] fun x => ‖(logs X Y · x)‖ ^ r

theorem isBigO_one_of_small (h : Sm Y r g) : g =O[𝔾.nhd n] fun _ => (1 : ℝ) :=
  let ⟨B, H⟩ := logs_le n Y one_half_lt_one
  h.trans (.of_bound (B ^ r) (ev_nhd.2 ⟨_, one_half_pos, fun x hx => by simpa using pow_le_pow_left₀ (norm_nonneg _) (H x hx) r⟩))

theorem eventually_eq_zero_of_small (h : Sm Y (r + 1) g) : ∀ᶠ a : Af k in 𝓝 0, g (fun _ => a • Y.v) = 0 :=
  ((tendsto_smul Y.v).eventually h.eq_zero_imp).mono fun a h => h (by simp [logs, Y.q_smul, Y.q_v, Pi.zero_def])

def sc (N : ℕ) (g : (n → 𝔾.G) → ℂ_[p]) (x : n → 𝔾.G) : ℂ_[p] := ((Q 𝔾 : ℂ_[p]) ^ N)⁻¹ * g (Q 𝔾 ^ N • x)

theorem sc_le (h : Sm Y (r + 2) g) : ∃ B > 0, ∃ δ > 0, ∀ N x, (𝔾.ProductDisc n).rad x ^ 2 ^ N ≤ δ →
    ‖sc N g x‖ ≤ B * ‖(logs X Y · x)‖ ^ (r + 2) * ‖(Q 𝔾 : ℂ_[p])‖ ^ N := by
  obtain ⟨B, b, h⟩ := h.exists_pos
  obtain ⟨δ, d, h⟩ := ev_nhd.1 h.bound
  refine ⟨B, b, δ, d, fun N x hx => ?_⟩
  have e : (logs X Y · (Q 𝔾 ^ N • x)) = (Q 𝔾 : ℂ_[p]) ^ N • (logs X Y · x) := by ext; simp [logs]
  have t0 := pow_pos (norm_pos_iff.2 (Q_ne 𝔾)) N
  rw [sc, norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ t0]
  refine (h _ ((rad_Q N x).trans hx)).trans ?_
  rw [norm_pow, norm_norm, e, norm_smul, norm_pow, mul_pow]
  grw [pow_le_pow_of_le_one t0.le (pow_le_one₀ (norm_nonneg _) (Q_lt 𝔾).le) (Nat.le_add_left 2 r)]
  exact le_of_eq (by ring)

theorem decay (h : Sm Y (r + 2) g) (l : ρ < 1) (hε : 0 < ε) : ∀ᶠ N in atTop, ∀ x, (𝔾.ProductDisc n).rad x ≤ ρ → ‖sc N g x‖ ≤ ε := by
  obtain ⟨B, b, δ, d, h⟩ := sc_le h
  obtain ⟨E, hE⟩ := logs_le n Y l
  obtain ⟨s, s0, s1, s2⟩ := C.Rec.Ser.exists_rho l
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one s0.le s1).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_le_const d,
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Q_lt 𝔾)).const_mul (B * E ^ (r + 2))).eventually_le_const (u := ε) (by simpa)]
    with N h1 h2 x hx
  refine (h N x ((pow_le_pow_left₀ (norm_nonneg _) (hx.trans s2) _).trans h1)).trans (le_trans ?_ h2)
  gcongr; exact hE x hx

theorem tendsto_sc (h : Sm Y (r + 2) g) (x) : Tendsto (sc · g x) atTop (𝓝 0) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e =>
  (decay h ((𝔾.ProductDisc n).rad_lt x) e).mono fun _ h => by simpa using h x le_rfl

theorem exists_lin (hg : ∀ m : ℕ, (fun x => g (m • x)) ∈ (𝔾.ProductDisc n).hol) (h : Sm Y (r + 2) fun x => g (Q 𝔾 • x) - Q 𝔾 * g x) :
    ∃ l ∈ (𝔾.ProductDisc n).hol, (∀ x, Tendsto (sc · g x) atTop (𝓝 (l x))) ∧ Sm Y (r + 2) fun x => l x - g x := by
  obtain ⟨D, h, e⟩ : ∃ D, Sm Y (r + 2) D ∧ ∀ N x, sc N D x = sc (N + 1) g x - sc N g x := ⟨_, h.const_mul_left (Q 𝔾 : ℂ_[p])⁻¹, fun N x => by
    have := Q_ne 𝔾
    simp only [sc, pow_succ', mul_smul]; field_simp⟩
  choose l hl using fun x => cauchySeq_tendsto_of_complete
    (NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero (f := (sc · g x)) (by simpa only [e] using tendsto_sc h x))
  have key (N x ε) (H : ∀ M ≥ N, ‖sc M D x‖ ≤ ε) : ‖l x - sc N g x‖ ≤ ε := by
    refine le_of_tendsto ((hl x).sub_const _).norm (eventually_atTop.2 ⟨N, fun M hM => ?_⟩)
    induction M, hM using Nat.le_induction with
    | base => simpa using (norm_nonneg _).trans (H N le_rfl)
    | succ M hM ih => simpa [e] using C.Rec.Ser.add_le' (H M hM) ih
  refine ⟨l, Disc.Approx.mem fun ρ hρ ε hε => ?_, hl, ?_⟩
  · obtain ⟨N, H⟩ := eventually_atTop.1 (decay h hρ hε)
    exact ⟨sc N g, Disc.ReciprocityFractions.smul_mem_hol _ (hg _), fun x hx => key N x ε fun M hM => H M hM x hx⟩
  · obtain ⟨B, b, δ, d, h⟩ := sc_le h
    refine .of_bound B (ev_nhd.2 ⟨δ, d, fun x hx => ?_⟩)
    simpa [sc] using key 0 x _ fun M _ => (h M x ((pow_le_of_le_one (norm_nonneg _) ((𝔾.ProductDisc n).rad_lt x).le (by positivity)).trans hx)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (Q_lt 𝔾).le))

end ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
