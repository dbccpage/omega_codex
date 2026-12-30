import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.Splitting

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open CategoryTheory RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Transport Filter Topology Robustness Robustness.Hodge Set
open Long (HasModulus₂ Caps IsUnder)
open Grand.Limit (Divisors IsConvex)
open Fibres.Polytope (smallRankExponent IsFaint isFaint_of)
open Fibres.Polytope.Broad (IsSlim Tamed Holds)
open FormsAsCovers.Tests.Filtration (of_mem)
open RamanujanBound RamanujanBound.Axes Transport Filter Topology Robustness.Hodge Robustness.InteriorAlongRays Polytopes
open Fibres.Polytope (smallRankExponent)
open Fibres.Polytope.Broad (Root)
open Far.Fine (along_le_thin)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

theorem exists_root (r : Root) (c : ℝ) : ∃ θ ∈ Ioc (0 : ℝ) 1, c * r.f θ ≤ 1 := (Eventually.and (Ioc_mem_nhdsGT one_pos) ((r.lim.const_mul c).eventually_le_const (by simp))).exists

theorem caps_of_deep (r : Root) {l : Filter ι} {H : ι → _} {h v : ∀ i, Deg (H i)} {t D} {a₀ a x k : ℝ} (deep : Transport.Deep X l t D h a₀) (z : 0 ≤ a₀) (lt : a₀ < a) (x0 : x ∈ Ioc 0 1)
    (one : 1 ≤ k) (u : ∀ᶠ i in l, IsUnder X (h i) (v i) ∧ IsConvex (v i - x • h i).1) : ∀ᶠ i in l, Caps X (t i) (D i) (h i) (v i) (k * r.f ·) a := by
  have p := half_pos (sub_pos.2 lt)
  obtain ⟨J, _, b, y, w, sum, bound⟩ := deep (ω := fun y => (1 + cost d 1) * (k * r.f (y / x)) + y)
    (by simpa [div_eq_inv_mul] using (((r.lim.comp (by simpa using Filter.TendstoNhdsWithinIoi.const_mul (inv_pos.2 x0.1) (tendsto_id (x := 𝓝[>] (0 : ℝ))))).const_mul k).const_mul
      (1 + cost d 1)).add (tendsto_id.mono_left nhdsWithin_le_nhds)) _ (lt_min p one_pos)
  filter_upwards [bound, u] with i bound u Y E m fine firm _
  have m0 := firm.pos
  have : gauges (h i) b y E ≤ min ((a - a₀) / 2) 1 * m := by
    grw [← sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have := w.nonneg j; have := w.pos j
    grw [Transport.gauge, (firm.broad u.1 one).thinAt_le x0 u.2 ⟨this, (w.le j).trans (min_le_right ..)⟩, firm.small]; linarith only
  grw [bound fine]; dsimp only
  grw [this, firm.small, min_le_left]; linarith only

variable (X) [NeZero d]

set_option maxHeartbeats 1600000 in
theorem exists_caps_le {K G : ℝ} (K0 : 0 ≤ K) (wide : smallRankExponent d + 1 ≤ G) : ∃ C > 0, ∀ r : Root, ∀ K₁ ≥ (0 : ℝ), ∀ k ≥ 1, ∃ θ > (0 : ℝ), ∀ K' ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∃ k' ≥ 1,
    ∀ {H} {q Ω w w' v : Deg H} {t D a Δ}, letI R := X.self.all.rich H; X.IsBig H → IsUnder X q v → IsConvex Ω.1 → 0 ≤ Ω.1 → Dom R (K₁ • q) Ω → D.Finite →
    AreSmall X.self D ((Hecke.supportFrameCostConst d)⁻¹ • q) → IsConvex w.1 → w'.1 = w.1 ⊔ 0 → Dom R (K • q) w → Dom R (K' • q) w' → X.Effective (θ • v.1 - ((reach d : ℝ) • Ω.1 - w.1)⁺) →
    X.Effective (η • v.1 - (G • 0 - G • w.1)⁺) → 0 ≤ a → 0 ≤ Δ → Caps X t D (q + Ω) v (k' * r.f ·) a → Caps X t (insert w'.1 D) (q + Ω + G • w') v (k' * r.f ·) Δ →
      Caps X t D q v (k * r.f ·) (C * (a + cost d (G * K + 1 + K₁) * Δ)) := by
  obtain ⟨C, C0, split⟩ := Fibres.Polytope.Broad.exists_split_le d
  obtain ⟨B, B0, split⟩ := split 1
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) wide
  have M1 : 1 ≤ G * K + 1 := le_add_of_nonneg_left (by positivity)
  generalize hM : G * K + 1 = M at M1
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d (reach d + 2); have c₃ := cost_twist_constant_pos d M; have c₄ := hypersurfaceConstantCost_pos (r := d)
  refine ⟨C * cost d 1 * (cost d (reach d + 2) * (cost d M + 3 + cost d 1)) + 4 * B * cost d 1 + 1, by positivity, fun r K₁ z₁ k k1 => ?_⟩
  have c₅ := cost_one_le_constant d (M + K₁)
  obtain ⟨θ, mθ, small₁⟩ := exists_root r (cost d (M + K₁) * k)
  refine ⟨θ, mθ.1, fun K' z' => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = M + K₁ + G * (K' + K) := ⟨_, rfl⟩
  have rest : 0 ≤ G * (K' + K) := by positivity
  have c₆ := cost_one_le_constant d L; have c₇ := cost_twist_constant_pos d (L + 1)
  obtain ⟨η, mη, small₂⟩ := exists_root r (hypersurfaceConstantCost d * (cost d L * (1 + cost d (L + 1))) * k)
  have one := one_le_mul_of_one_le_of_one_le c₆ k1
  refine ⟨η, mη.1, _, one_le_mul_of_one_le_of_one_le c₅ one, fun {H q Ω w w' v t D a Δ} big under cΩ pos dΩ fin tiny cw ew' dw dw' eff eff' a0 Δ0 inner edge Y E m fine firm _ => ?_⟩
  obtain ⟨V, hV⟩ : ∃ V, V = G • (w' - w) := ⟨_, rfl⟩
  have am : IsAmple (Y.all.rich H) q := under.top
  have n := am.nef; have m0 := firm.pos
  have nΩ : Ω ∈ (Y.all.rich H).nef := cΩ
  have nw : w' ∈ (Y.all.rich H).nef := show IsConvex w'.1 from ew' ▸ Divisors.sup_mem cw (convex P).Convex.zero_mem
  have u : M • q + V - (q + G • w') ∈ (Y.all.rich H).nef := by convert (Y.all.rich H).nef.smul_mem G0.le dw.2 using 1; rw [← hM, hV]; module
  have more : M • q + V - q ∈ (Y.all.rich H).nef := by convert add_mem u ((Y.all.rich H).nef.smul_mem G0.le nw) using 1; module
  have most : M • q + V + Ω - q ∈ (Y.all.rich H).nef := by convert add_mem more nΩ using 1; module
  have am' := add_sub_cancel q (M • q + V) ▸ am.add more
  have dV : Dom (Y.all.rich H) ((G * (K' + K)) • q) V := hV ▸ ((dw'.sub dw).smul G0.le).congr
  have dM : Dom (Y.all.rich H) (M • q) (M • q) := .refl (am.smul (by positivity)).nef
  have d₁ : Dom (Y.all.rich H) ((M + K₁) • q) (M • q + Ω) := (dM.add dΩ).congr
  have small : Dom (Y.all.rich H) ((smallRankExponent d + 1 : ℝ)⁻¹ • (M • q + V)) w' := .of_le (x := G⁻¹) am'.nef (.of_nef nw (by
    convert (Y.all.rich H).nef.smul_mem (inv_pos.2 G0).le (add_mem u n) using 1; match_scalars <;> field_simp <;> ring)) (inv_anti₀ (by positivity) wide)
  have dθ : Dom (Y.all.rich H) ((1 : ℝ) • q) (θ • v) := .of_le n (under.dom mθ.1.le) mθ.2
  have slim := (firm.broad under k1).change (under.more most) ((d₁.add dV).congr (a := L • q) (by rw [hL]; module))
  replace dV := dV.of_le (y := L) n (by linarith only [hL, M1, z₁])
  have dL := d₁.of_le (y := L) n (by linarith only [hL, rest])
  have val : V.1 = (G • 0 - G • w.1)⁺ := by
    ext x; simp only [hV, Submodule.coe_smul, Submodule.coe_sub, ew', sup_sub, posPart_def]; simp [mul_max_of_nonneg _ _ G0.le, max_comm]
  have slight : hypersurfaceConstantCost d * loss (L • q) V (Y.all.of V 1) E ≤ m := by
    grw [loss_le n (.refl dV.nef), along_le_thin (v := η • v) n (val ▸ posPart_nonneg _) dV (under.1.smul mη.1).nef (.of_le n (under.dom mη.1.le) mη.2) (val ▸ eff'), firm.thin η mη]
    linarith only [mul_le_mul_of_nonneg_left small₂ m0.le]
  have sizes {g} (dom : Dom (Y.all.rich H) (L • q) g) : size (g + V) E ≤ size g E + m :=
    sub_le_iff_le_add'.1 ((le_of_abs_le (abs_size_sub_le (e := .of (Y.all.cen V 1) (of_mem V 1)) dV dom E)).trans slight)
  have thins : Transport.thin (injective Y H) (M • q + Ω + V) (θ • v) E ≤ m + (1 + cost d 1) * m := by
    refine thin_le_of (by positivity) fun s u mem => (loss_add_le (y := .of (Y.all.cen V 1) (of_mem V 1)) dV dL
      (dθ.of_le n (by linarith only [hL, M1, z₁, rest])) s _).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left slight (by positivity)))
    grw [loss_le n d₁, loss_le_thin u mem, firm.thin θ mθ]; linarith only [mul_le_mul_of_nonneg_left small₁ m0.le]
  have first := (inner.more (g := M • q + V + Ω) (am.add nΩ).nef (by rw [add_sub_add_right_eq_sub]; exact more)).broad (κ := ⟨r, v, _, one⟩) (ε := (cost d (M + K₁))⁻¹)
    (by positivity) (by positivity) (inv_mul_cancel_left₀ (by positivity) _).ge
  have second := (edge.more (g := M • q + V + Ω) ((am.add nΩ).add ((Y.all.rich H).nef.smul_mem G0.le nw)).nef
    (by rw [add_right_comm q, add_sub_add_right_eq_sub]; exact u)).broad (κ := ⟨r, v, _, one⟩) (by positivity) one_pos (by rw [one_mul]; exact le_mul_of_one_le_left (by positivity) c₅)
  refine (split (κ := ⟨r, v, _, one⟩) (ω := 2 * cost d (M + K₁) * m) (ε := cost d 1 * a * (cost d (M + K₁))⁻¹ + 2 * cost d 1 * Δ) big (am'.add nΩ) am (ew' ▸ le_sup_right)
    (by rw [one_mul]; exact (small.add (.zero ((Y.all.rich H).nef.smul_mem (show 0 ≤ (smallRankExponent d + 1 : ℝ)⁻¹ by positivity) nΩ))).congr)
    (first.mono le_rfl (le_add_of_nonneg_right (by positivity))) ⟨⟨le_rfl, by positivity⟩, fun _ F m f s => by
      have := s.nonneg; grw [second.le f s, s.size, ← sub_nonneg]; ring_nf; positivity⟩ ⟨fine.1, fine.2, fine.3.1, nofun⟩
    ⟨slim.1, by grw [add_right_comm, sizes dL, size_le n d₁, firm.small]; nlinarith only [c₅, m0], fun x i => (slim.3 i).trans (by
      have := Fibres.Polytope.Broad.root_nonneg r i.1.le; grw [← c₅, ← sub_nonneg]; ring_nf; positivity)⟩
    ⟨fin, (tiny · · |>.1), fun g m => by
      obtain ⟨z, g', e, dom⟩ := tiny _ m
      cases Subtype.ext e
      replace dom : Dom (Y.all.rich H) ((Hecke.supportFrameCostConst d)⁻¹ • q) g := dom
      refine ⟨(dom.of_le n (inv_le_one_of_one_le₀ (Hecke.one_le_supportFrameCostConst d))).mono (by rwa [one_smul]), ?_⟩
      rw [Hecke.supportFrameCostConst] at dom
      exact (Hecke.exists_supportFrameCostConst d).choose_spec.2 am z dom ⟨fine.1, fine.2, fine.3.1, fun _ e => fine.3.2 _ (e ▸ m)⟩⟩
    ((pow_one ((Y.all.cox H).form w')).symm ▸ isFaint_of nΩ pos (ew' ▸ le_sup_right) small (g := θ • v) (under.1.smul mθ.1).nef ((Dom.of_nef n more).trans dθ.congr)
      (eff.mono (sub_le_sub_left (posPart_mono (ew' ▸ sub_le_sub_left le_sup_left _)) _)) E)).trans ?_
  grw [add_right_comm _ V, thins, sizes (dM.of_le n (by linarith only [hL, z₁, rest])), size_le n dM, firm.small]
  have : B * cost d 1 * a * m * ((cost d (M + K₁))⁻¹ * cost d (M + K₁)) = B * cost d 1 * a * m := by rw [inv_mul_cancel₀ (by positivity), mul_one]
  linarith only [this, show 0 ≤ (2 * B * cost d 1 + 1) * a * m + (C * cost d 1 * (cost d (reach d + 2) * (cost d M + 3 + cost d 1)) + 1) * cost d (M + K₁) * Δ * m by positivity]

end FormsAsCovers.Summit.Far.WingBlurStep
