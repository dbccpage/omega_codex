import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.JetsToValues.ExactJetsSmallHeight
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsOnBranches

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
open MumfordTateTateForms.LU.S (TruncatedSeriesHeightBound TruncatedSeriesPolynomial)
namespace SP
omit [Fact l.Prime] in
theorem blocks (J : c.Jets) {z : Φ.T} (hz : z ∈ c.Z) (o : BoxSides c.b (Fin n)) (a : BoxSides c.b Ax) (w : ℕ → Ax → PS n K) :
    ∃ (Ψ : c.cov.CoverModuleFamily ((c.Gx.mul o.ix).mul a.ix)) (φ : (∀ j, a.ix.ι j) → c.cov.CoverModuleFamily (c.Gx.mul o.ix)), ∀ q, IsJet z o (fun j u => w j u + ((q j u : ℕ) : PS n K)) (φ q) ∧
      ∀ j f x x' q', Ψ.ψ j f (x, q j) (x', q') = if q' = q j then (φ q).ψ j f x x' else 0 := by
  have D := fun q : Ax → ℕ => (J.ex z hz fun j u => w j u + (q u : PS n K)).some
  let E : ∀ q : ∀ j, a.ix.ι j, JD c z fun j u => w j u + ((q j u : ℕ) : PS n K) := fun q =>
    { Λ := fun j => (D (q j ·)).Λ j, T := fun j => (D (q j ·)).T j, ev := fun j => (D (q j ·)).ev j, ev_eq := fun j => (D _).ev_eq j, Λ_y := fun j => (D _).Λ_y j
      T_y := fun j => (D _).T_y j, T_em := fun j => (D _).T_em j, sheet := fun j => (D _).sheet j, unit := (D 0).unit }
  refine ⟨⟨fun j => (blockDiagonalRingHom _ _ _).comp (RingHom.pi fun q : a.ix.ι j => ((D (q ·)).mo o).ψ j), fun j r => ?_⟩, fun q => (E q).mo o,
    fun q => ⟨(J.jet (E q) o).1, fun j f x x' q' => if_congr eq_comm rfl rfl⟩⟩
  rw [← blockDiagonal_one, ← blockDiagonal_smul]
  exact congrArg blockDiagonal (funext fun q => ((D (q ·)).mo o).lin j r)
theorem num' {c C m τ κ Q B k L : ℕ} (a : m ^ 2 ≤ Q) (b : Q ≤ 2 ^ B * κ ^ B) (d : Q ≤ 2 ^ (4 * 1 * τ)) (e : 2 * (c + 1) * (8 * C + 1) * (τ ^ 2 + 1) ≤ κ) (f : κ ≤ m)
    (t : 2 * k + 4 * C + c + 3 ≤ τ) (hL : L = Nat.log 2 (m + 2 * k + 2)) : c * (C * (m + 2 * k + 1) * L + 1) ≤ κ ^ (2 * B) ∧
      c * κ * (C * (m + 2 * k + 1) * L + 1) ≤ m / τ * κ ^ 2 ∧ C * L + c ≤ τ ^ 2 := by
  obtain ⟨x, hx, x0⟩ : ∃ x, x = (c + 1) * (8 * C + 1) ∧ 0 < x := ⟨_, rfl, by positivity⟩
  rw [mul_assoc 2, ← hx] at e
  have t₂ : τ ≤ τ ^ 2 := Nat.le_self_pow two_ne_zero _
  have t₁ : τ ≤ κ := by nlinarith
  have l : L ≤ 4 * τ := hL ▸ (Nat.log_mono_right (show _ ≤ 2 ^ (4 * 1 * τ) by nlinarith)).trans_eq (Nat.log_pow one_lt_two _)
  have s : C * (m + 2 * k + 1) * L ≤ C * (2 * m) * (4 * τ) := by gcongr; omega
  have mt : 0 < m * τ := Nat.mul_pos (by omega) (by omega)
  have u : c * (C * (m + 2 * k + 1) * L + 1) ≤ x * τ * m := (Nat.mul_le_mul c.le_succ (show _ ≤ (8 * C + 1) * (m * τ) by nlinarith)).trans_eq (by rw [hx, c.succ_eq_add_one]; ring)
  have v : m ≤ 2 * τ * (m / τ) := by
    have := Nat.lt_mul_div_succ m (show 0 < τ by omega)
    have : 0 < m / τ := Nat.div_pos (by omega) (by omega)
    nlinarith
  refine ⟨u.trans (le_trans (Nat.mul_le_mul_right _ (show _ ≤ m by nlinarith)) ?_), ?_, by nlinarith⟩
  · rw [← sq, two_mul, pow_add]; exact a.trans (b.trans (by gcongr; omega))
  · calc _ = c * (C * (m + 2 * k + 1) * L + 1) * κ := by ring
      _ ≤ x * τ * (2 * τ * (m / τ)) * κ := Nat.mul_le_mul_right _ (u.trans (Nat.mul_le_mul_left _ v))
      _ = m / τ * (2 * x * τ ^ 2 * κ) := by ring
      _ ≤ _ := by rw [sq κ]; gcongr; nlinarith
theorem norm_le_exp_of_houseBound {a b : ℕ} {x : 𝓞 K} (h : MumfordTateTateForms.LU.S.HouseBound a x) (l : a ≤ b) (t : K →+* ℂ) : ‖t x‖ ≤ Real.exp b := (houseBound_mono₂ h l t).trans (by
  rw [← mul_one (b : ℝ), Real.exp_nat_mul]; gcongr; linarith [Real.add_one_le_exp 1])
end SP
open SP
theorem grid_jets_of_truncated_series (hJ : JetProperty) (hH : TruncatedSeriesHeightBound) (hP : TruncatedSeriesPolynomial) : JetGridPresentationStatement := fun n B => ⟨card (BoundedExponents₃ n (2 * B)), fun k A dg 𝒮 𝒮₁ => (hJ k A dg 𝒮 𝒮₁).mono fun _ hJ => by
  rintro K₀ n' g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ - N₀ e₀ - - - - rfl rfl s W m m' p _ io gd sz
  have fe : ∀ t, MumfordTateTateForms.LU.S.fl Φ (fun t => (2 * Real.pi * Complex.I) ^ δ * (s.e t : ℂ)) t = Φ.deRhamFormOfTensor s.e t := fun t => funext fun τ => by
    simp only [MumfordTateTateForms.LU.S.fl, deRhamFormOfTensor, MumfordTateTateForms.slotwiseTensorAction, Finset.mul_sum, mul_left_comm]
  obtain ⟨C, -, hT⟩ := hH _ _ _ l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 p δ io s.z _ s.z.2 s.cls.2.1 gd fun t => fe t ▸ s.cls.2.2.1 t
  choose T T₁ T₂ using hT
  have cT : ∀ M α (β : Fin n' →₀ ℕ), β.degree < M → (tn (T M) α).coeff β = MvPowerSeries.coeff β (s.f α) := fun M α β l => Subtype.ext (by
    refine Eq.trans ?_ (congrArg (MvPowerSeries.coeff β) (s.eq.2 α)).symm
    unfold tn; split_ifs
    · rw [T₁, if_pos l, fe]
    · simp)
  have bT : ∀ M, MumfordTateTateForms.LU.S.Bd (io.comp (algebraMap K ℂ)) _ _ (tn (T M)) := fun M => (T₂ M).imp fun N h => ⟨h.1, h.2.1, fun α => by
    unfold tn; split_ifs
    · exact h.2.2 _
    · exact ⟨by simp, fun β => ⟨by simp, 0, fun σ => by simp, by simp⟩⟩⟩
  obtain ⟨c₁, h⟩ := core (io.comp (algebraMap K ℂ)) hP s.y (fun i => (s.eq.1 i ▸ gd.2.1 i :)) (2 * k) _ ((equivFin _).toEmbedding.trans W)
  have nu := (sz.and (c.Q_le.and ((c.two_pow.and c.τ_pos).and ((c.τ_κ 2 _).and ((c.κ_le.and c.κ_pos).and (c.τ_top.eventually_ge_atTop _)))))).mono fun j a =>
    num' (c := c₁) (C := C) (k := k) a.1.2.2 a.2.1 (a.2.2.1.1.2.trans ((Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by norm_num) _).trans (by
      rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by have := a.2.2.1.2; omega)))) a.2.2.2.1
      ((Nat.le_self_pow (by have := c.E_pos; omega) _).trans (a.2.2.2.2.1.1.trans (a.1.1.trans a.1.2.1))) a.2.2.2.2.2 rfl
  have ex := ((c.κ_top.eventually h).and nu).mono fun j a => a.1 _ _ _ _ a.2.1 (bT (m' j + 2 * k))
  obtain ⟨d, ex⟩ := Filter.Eventually.choice ex
  obtain ⟨b, ex⟩ := Filter.Eventually.choice ex
  obtain ⟨w, ex⟩ := Filter.Eventually.choice ex
  obtain ⟨F, ex⟩ := Filter.Eventually.choice ex
  have q₀ : ∀ᶠ j in c.UU, 1 ≤ c.Q₀ j := (c.κ_le.and c.κ_pos).mono fun _ a => (pow_pos a.2 _).trans_le a.1
  obtain ⟨o, ho⟩ := c.ex_sd (Fin n') (m := m) (i := 1) ((sz.and q₀).mono fun j a => ⟨a.2.trans a.1.1, by nlinarith [a.1.2.1, a.1.2.2]⟩)
  obtain ⟨a, ha⟩ := c.ex_sd Ax (m := c.sc 1) (i := 1) ((c.num.and ((c.sc_top (i := 1) (by omega)).eventually_ge_atTop 1)).mono fun j a =>
    ⟨a.2, (Nat.div_le_self _ _).trans (a.1.2.2.1.2.trans_eq (pow_one _).symm)⟩)
  obtain ⟨Ψ, φ, bl⟩ := blocks (hJ _ _ _ Φ K l δ Ax c e₁ e₂ e₃ e₄ e₅) s.mem o a w
  have sb : ∀ u ∉ Set.range W, u ∉ Set.range ((equivFin (BoundedExponents₃ n' (2 * c.B))).toEmbedding.trans W) := fun u q ⟨_, t⟩ => q ⟨_, t⟩
  refine ⟨⟨o, a, ⟨ho, ha⟩, F, d, b, w, Ψ, φ, bl, ?_⟩, ?_, ex.mono fun j x u q => (x.2.1 u).2.2.2 (sb u q)⟩
  · filter_upwards [ex, nu, c.κ_pos] with j x y κ0
    have l : c.κ j ^ 4 ≤ c.κ j ^ 5 := Nat.pow_le_pow_right κ0 (by omega)
    refine ⟨x.1.1, fun u => ⟨(x.2.1 u).1, (x.2.1 u).2.1.trans y.2.1, ?_⟩, fun α => ⟨⟨(x.2.2 α).1.1.trans l, fun μ => ((x.2.2 α).1.2 μ).trans (pow_le_pow_right₀ one_le_two l)⟩,
      fun u q => (x.2.2 α).2.1 u (sb u q), fun γ γ' β a a' => ((x.2.2 α).2.2 γ γ' β a).trans (by rw [cT _ _ _ (by rw [map_add]; omega)]; convert rfl)⟩⟩
    rintro _ (rfl | ⟨β, rfl⟩)
    exacts [norm_le_exp_of_houseBound x.1.2 y.2.1, norm_le_exp_of_houseBound ((x.2.1 u).2.2.1 β).1 y.2.1]
  · filter_upwards [ex, nu] with j x y u β
    have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
    have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
    rw [norm_mul, norm_pow, np, inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm]
    exact ((x.2.1 u).2.2.1 β).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1 y.2.2) (norm_nonneg _))⟩

end TranscendenceDegreeOne.E
