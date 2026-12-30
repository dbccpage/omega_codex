import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.WildCokernelBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.ModulusBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.ComplexThickness

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open Transport Transport.Frame Filter Topology Set RamanujanBound Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open Long (HasModulus₂ IsUnder)
open FormsAsCovers.Summit.Far.Long (Traces)
open Robustness.Covers (Cvx In IsDeep)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {p g a h : Deg H} {D : Set (P → ℝ)} {E : Y.Cx H} {k K w : ℝ}

theorem exists_scaled (fine : IsFine D h E) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) p) (small : AreSmall Y D p) (l : d + 1 ≤ K) 
    (wide : Cvx (h - (26 * K + 1) • p)) (pos : 0 < w) :
    ∃ F : Y.flat.Cx H, IsFine D (K • p) F ∧ F.obj.chi = w • E.obj.chi ∧ Traces p ((d + 1) * (3 + cost d 1) * w) F E := by
  have neat := fine.isNearlyRegularComplex_of_isFine (k := (26 * K) • p) small (.of_nef am.nef (wide.congr (b := h - (26 * K) • p - p)))
  obtain ⟨F, fine', chi, traces⟩ := Long.IsLimit.exists_fine (γ := 1) (D := D) (K := K) (c := w) (Q := w • E.obj.chi) ⟨fun _ => w, fun _ => E, 0, fun _ => ⟨⟨pos, pos.le, le_rfl,
    fun _ z _ _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg z (size_nonneg ..))) pos.le⟩, by simpa using Fibres.Polytope.Along.neat_translatedDefects_one neat, fun _ _ => id⟩, tendsto_const_nhds⟩ big am fine.thick (T := .univ)
    (forall_mem_insert.2 ⟨Long.isDefect_turn (isDefect_field trivial), forall_mem_image.2 fun _ _ => isDefect_support (mem_univ _) _⟩) (small · · |>.1) l
  exact ⟨F, fine', by simpa [pos.ne', smul_smul] using congrArg (w • ·) (FormsAsCovers.Summit.Fibres.Polytope.chi_eq_of_range (F := fun _ : Unit => F) (E := E) (u := fun _ => w⁻¹)
    (am.smul (l.trans_lt' (by positivity))) fun a m => by simp [chi a m, pos.ne']).symm, traces⟩

theorem chi_jump (fine : IsFine D (k • p) E) (nef : p ∈ (Y.all.rich H).nef) (cv : IsConvex g.1) (x : Dom (Y.all.rich H) (k • p) a) (y : Dom (Y.all.rich H) (k • p) (a + g)) :
    E.obj.chi (a + g) ≤ E.obj.chi a + cost d k * thin (injective Y H) p g E := by
  obtain ⟨s, mem, unit⟩ := Y.exists_central cv
  have key := (abs_len_sub_le _).trans ((isoError_le_lossAt 0 a (a + g) (Y.all.of g s) E).trans ((cost_lossAt_le_const_mul_loss nef x ..).trans
    (mul_le_mul_of_nonneg_left (loss_le_thin (U := injective Y H) ⟨g, s, mem, unit, rfl⟩ (of_mem ..)) (cost_twist_constant_pos ..).le)))
  linarith only [abs_le.1 key, abs_le.1 ((Frame.abs_chi_le E a).trans (fine.regular.irreg x).le), abs_le.1 ((Frame.abs_chi_le E _).trans (fine.regular.irreg y).le)]

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_module (K0 : 0 ≤ K) : ∀ᶠ k : ℝ in atTop, ∀ s > 0, ∃ w > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ρ : Fibres.Polytope.Broad.Root), ∀ l ≥ (1 : ℝ), ∀ x ∈ Ioc (0 : ℝ) 1, ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
    ∀ {H} {Y : X.Over} {p h v : Deg H} {D m} {E : Y.Cx H}, X.IsBig H → IsAmple (X.self.all.rich H) p → AreSmall X.self D p → Cvx (h - k • p) → IsFine D h E →
    IsUnder X h v → HasModulus₂ h v (l * ρ.f ·) m E → x • p.1 ≤ v.1 → ∃ (F : Y.flat.Cx H) (M : Y.flat.Mod H), F.obj.chi = (w / m) • E.obj.chi ∧ (IsThick F ∧ size p F ≤ s) ∧ IsDeep p K ω D M s ∧
      (∀ ⦃a g : Deg H⦄, ∀ θ ∈ Icc (0 : ℝ) 1, In K p a → 0 ≤ g.1 → In θ p g → loss h g (Y.all.of g 1) E ≤ θ * m →
        Summit.Model.dim M a ≤ Summit.Model.reach M a (a + g) 1 + 2 * C * θ) ∧
      (∀ a, In K p a → Summit.Model.dim M a = F.obj.chi a ∧ Summit.Model.dim M a ≤ C) ∧
      ∀ ⦃a g : Deg H⦄, ∀ θ ∈ Ioc (0 : ℝ) 1, In K p a → Cvx g → Cvx ((θ / 2) • p - g) → g.1 ≤ (θ / 2) • v.1 →
        Summit.Model.Over.Kernels M a g (C * (l * ρ.f θ)) ∧ (In K p (a + g) → Summit.Model.dim M (a + g) ≤ Summit.Model.dim M a + C * (l * ρ.f θ)) := by
  obtain ⟨K', deep, long, more⟩ := ((Robustness.Covers.exists_deep X K0).and ((eventually_ge_atTop (d + 1 : ℝ)).and (eventually_ge_atTop K))).exists
  filter_upwards [eventually_ge_atTop (26 * K' + 1), eventually_ge_atTop 1] with k wide one s s0
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d K'
  obtain ⟨b, eb⟩ : ∃ b, b = (d + 1) * (3 + cost d 1) := ⟨_, rfl⟩
  obtain ⟨C, eC⟩ : ∃ C, C = 1 + cost d 1 + 1 := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [eb]; positivity
  have C1 : 1 ≤ C := eC ▸ le_add_of_nonneg_left (by positivity)
  refine ⟨s / (b * cost d 1), by positivity, cost d K' * (s * C), by positivity, fun ρ l l1 x ⟨x0, x1⟩ => ?_⟩
  let ω y := if y ≤ x / 2 then C * (l * ρ.f (2 / x * y)) else 1 + cost d 1
  have lim : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (2 / x * · : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (div_pos two_pos x0) (tendsto_id (x := 𝓝[>] (0 : ℝ)))
    exact .congr' (mem_of_superset (Ioc_mem_nhdsGT (half_pos x0)) fun _ m => (ite_eq_left m.2).symm) (by simpa using ((ρ.6.comp t).const_mul l).const_mul C)
  refine ⟨(s * ω ·), by simpa using lim.const_mul s, fun {H Y p h v D m E} big am small range fine under firm le => ?_⟩
  have m0 := firm.1
  have cp : Cvx p := am.nef
  have nef : p ∈ (Y.all.rich H).nef := am.nef
  replace range {y} (l : y ≤ k) : Cvx (h - y • p) := (range.add (cp.smul (sub_nonneg.2 l))).congr
  have ch : Cvx h := (range (zero_le_one.trans one)).congr
  obtain ⟨F, fine', chi, traces⟩ := exists_scaled (w := s / (b * cost d 1) / m) fine big am small long (range wide) (by positivity)
  rw [← eb] at traces
  have inner : Dom (Y.all.rich H) h p := .of_nef nef ((range one).congr (b := h - p))
  have size : size p E ≤ cost d 1 * m := by grw [size_le (K := 1) inner.nef inner.congr, firm.2]
  have short : Transport.size p F ≤ s := by grw [traces.small, size]; exact le_of_eq (by field_simp)
  have key {g θ} (i : θ ∈ Ioc (0 : ℝ) 1) (cv : Cvx g) (dom : Cvx ((θ / 2) • p - g)) (low : g.1 ≤ (θ / 2) • v.1) : thin (injective Y.flat H) p g F ≤ s * (C * (l * ρ.f θ)) := by
    obtain ⟨θ0, θ1⟩ := id i
    obtain ⟨δ, δ0, ample⟩ := am.smul (show 0 < θ / 2 * x by positivity)
    have cv' := cv.add (cp.smul (x := θ / 2 * x) (by positivity))
    have dom' : Cvx (θ • p - (g + (θ / 2 * x) • p)) := (dom.add (cp.smul (mul_nonneg (half_pos θ0).le (sub_nonneg.2 x1)))).congr
    have cw : Cvx v := under.1.nef
    grw [traces.thin (θ := θ) (g := g + (θ / 2 * x) • p) ⟨θ0.le, θ1⟩ δ0 cv (by rwa [add_sub_add_left_eq_sub]) (In.of cv' dom'), thin_le (K := 1) inner.nef inner.congr,
      WingBlurStep.thin_le_of_le (h := h) (g := θ • v) ch ((add_le_add low ((mul_smul ..).trans_le (smul_le_smul_of_nonneg_left le (half_pos θ0).le))).trans_eq
        (by push_cast; module)) (show In 1 h _ from ⟨((dom'.add (range (θ1.trans one))).add (cw.smul θ0.le)).congr,
          (((Cvx.of under.2).add (cw.smul (sub_nonneg.2 θ1))).add cv').congr⟩), firm.3 θ i, size,
      mul_le_mul_of_nonneg_right ((ρ.3 θ0.le θ1).trans (le_mul_of_one_le_left (θ0.le.trans (ρ.3 θ0.le θ1)) l1)) (mul_pos c₁ m0).le, eC]
    exact le_of_eq (by field_simp)
  obtain ⟨M, deep, dims, N, f, g, null, bij⟩ := deep (Y := Y.flat) (ω := ω) (s := s) big am fine' ⟨short, fun y ⟨y0, y1⟩ => by
    unfold ω; split_ifs with o
    · refine key ⟨by positivity, by grw [o]; exact le_of_eq (by field_simp)⟩ (cp.smul y0.le) ((cp.smul (mul_nonneg (div_pos y0 x0).le (sub_nonneg.2 x1))).congr
        (by match_scalars; field_simp)) (le_of_eq_of_le (by push_cast; match_scalars; field_simp) (smul_le_smul_of_nonneg_left le (by positivity)))
    grw [Long.thinAt_le_size (Y := Y.flat) am ⟨y0.le, y1⟩, short, mul_comm]⟩ lim
  have ker {a} (i : In K p a) (v) := Robustness.Covers.reach_of_loss (v := v) f g nef (i.mono cp more) null (bij _ (i.mono cp (by linarith only [d.cast_nonneg (α := ℝ)]))).1 (deep.finite _)
  refine ⟨F, M, chi, ⟨fine'.thick, short⟩, deep, fun a u θ i inside pos dom even => by
    have := i.1
    grw [ker inside u 1, traces.terms i dom (Long.Lifts.one pos) fun _ => le_refl (loss p u (Y.all.of u 1) E), loss_le (K := 1) inner.nef inner.congr, even, size, ← C1]
    exact le_of_eq (by field_simp; ring), fun a i => ⟨dims a i, by
    grw [dims a i, le_abs_self (F.obj.chi a), abs_chi_le_row, row_le (A := Y.flat.all.rich H) am.nef (i.mono cp more), short, ← C1, mul_one]⟩, fun a u θ i inside cv dom low => ?_⟩
  replace key := (mul_le_mul_of_nonneg_left (key i cv dom low) c₂.le).trans_eq (show _ = cost d K' * (s * C) * (l * ρ.f θ) by ring)
  refine ⟨fun t mem unit => by grw [ker inside u t, loss_le_thin (U := injective Y.flat H) ⟨u, t, mem, unit, rfl⟩ (of_mem ..), key], fun next => ?_⟩
  grw [dims _ next, dims _ inside, chi_jump fine' nef cv (inside.mono cp more) (next.mono cp more), key]

end FormsAsCovers.Summit.Far.Fine
