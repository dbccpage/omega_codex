import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.RayCover

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Covers

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite GaussianFoundations.Galois
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open Middle (Legs)
open Diagonal (flatGroundFieldEmbedding)
open Robustness.Inner (Slight)
open Summit.Products.Rough (HasLengths)
open scoped ENNReal Grand.Volume NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε κ δ a x y : ℝ}

namespace RayWindowData
open Setting
variable {A : Setting E H c T k 𝓣 ε} (V : RayWindowData κ A) (j : Bool) {q : E.I × ℕ} {D : Deg H} {v u o Z z α : E.I × ℕ → Deg H}

theorem areRows : AreRows (V.covers j A.still q) a (α q) (A.top α q) (A.bot V.W j a α q) (A.killed j α q) := have h := A.areRows V.W j (a := a) (α := α) (q := q); ⟨h.1, h.2, h.3, h.4⟩

theorem kernel_le {θ : ℝ} (m : θ ∈ Set.Ioc 0 1) (long : K + 1 ≤ c.K) (win : (V.covers j A.still q).InNefDegreeRange 0 K D) : letI C := V.covers j A.still q
    Rk (C.Γ.row D ⊓ C.Rel.row (D + θ • C.q)) (C.Rel.row D) ≤ .ofReal (deepModuleThinness d (c.range d) c.ω c.s θ) := by
  obtain ⟨K0, d0⟩ := And.intro c.K0 (d.cast_nonneg (α := ℝ))
  replace win := RayWindowData.win win
  have step := RayWindowData.win (((V.covers j A.still q).mem_interval_q.smul m.1.le).mono (w' := 0) (k' := θ) (by linarith [m.1])) m.1.le
  have x := (win.mono (w' := 0) (k' := c.K)).cvx
  have y := ((win.add step).mono (w' := 0) (k' := c.K) (b := by linarith [m.2])).cvx
  have range {D} (x : Cvx D ∧ Cvx (c.K • (A.g q).p - D)) : In (c.range d) (A.g q).p D := (In.of x.1 x.2).mono (A.g q).cp (by nlinarith)
  refine (Rk_site freeCoverPerm ((A.S q).upper.row (D + 0) ⊓ ((A.S q).lower j).row (D + θ • V.p q + 0)) (((A.S q).lower j).row (D + 0))).trans_le ?_
  rw [add_zero, add_zero, (A.S q).upper_eq ((V.W q).cvx x.1), (A.S q).lower_eq j ((V.W q).cvx x.1) x.2, (A.S q).lower_eq j ((V.W q).cvx y.1) y.2, add_sub_right_comm]
  refine ((A.S q).side j).shows.kernel_le (ample_of (A.g q).ample c.quarter ((V.W q).cvx x.1) _) ((A.S q).deep j).plain step.cvx.1 (smul_nonneg m.1.le (V.large q).nonneg) ?_
  rw [sub_add_cancel]
  exact (IsDeep.thin ((A.g q).ap _) (IsDeep.mono ((A.g q).ap _) ((A.S q).deep j) (by nlinarith)) (by nlinarith) (range x) (range y) m step.cvx.1 step.cvx.2).1

def extent (c : Numbers) (d K : ℕ) (κ L : ℝ) : ℝ := |L| + |c.m * κ * (2 * (K + 1) + 1) ^ d|

variable (X K) in
set_option maxHeartbeats 1600000 in
theorem exists_bound (long : 4 ≤ K) : ∃ L, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {V : RayWindowData κ A} {o Z j δ a x y v u z}, V.IsReady j K δ a x v u o Z z → y ∈ Set.Icc 0 (δ / 6) →
    ∀ᶠ q in E.T.𝒰, ∀ ⦃s t : ℝ⦄, s ≤ t → Rk ((A.top (V.aim o a y) q).row (s • v q)) ⊥ ≤ .ofReal (bound c d (extent c d K κ L) t) := by
  refine (Inner.exists_nested X K).imp fun L ⟨L0, nested⟩ _ _ _ c _ _ _ H κ E A V o Z j δ a x y v u z h my => ?_
  have ray := h.aimed my; have inner := h.inner A.still
  generalize V.aim (A.r · |>.Q) a y = α₀ at ray; generalize V.aim o a y = α at ray ⊢
  replace long : (4 : ℝ) ≤ K := mod_cast long
  have := inner.nonneg; have := inner.le; have := ray.small
  have cell := ray.isCell (K := K) (t := 1) (n := 1) (y := a / 4) (fun _ => by norm_num) inner.edge (by linarith) inner.nonneg (by nlinarith only [h.narrow, h.pos, long])
  let B q := Fine.centre (C := V.covers j A.still) v u α₀ 1 q + (a / 4) • (V.W q).e
  have win : ∀ᶠ q in E.T.𝒰, (V.covers j A.still q).InNefDegreeRange 32⁻¹ K (B q) := cell.1.mono fun _ w => (w.shift (x := a / 4) (by positivity)).mono
  filter_upwards [win, V.vol, ray.dom, nested (D' := B) inner.toIsCover (by simp) ((win.and cell.2.1).mono fun _ w => ⟨w.1, w.2, w.1.nef⟩) cell.2.3 (.of_nonpos (by simp))] with q win vol dom near s t le
  have one := le_max_right t 1
  have cv := cvx (ray.ample q)
  have first : Cvx ((1 : ℝ) • v q + α q) := (In.mono dom.1 cv (by linarith)).1
  rw [bound, ENNReal.ofReal_mul (by positivity)]
  refine (Rk.mono_left (top_mono (h.large q).nonneg (le_max_of_le_left le))).trans ((top_len (s := 1) (l := 2 * max t 1) (V.W q) cv (In.mono dom.1 cv this) (by norm_num) one (by linarith) (by linarith)).trans ?_)
  rw [A.top_eq V.W j A.still (add_zero _) first]
  have w := (RayWindowData.win (win.mono (w' := 0) (k' := K))).cvx
  have size : Rk ((V.covers j A.still q).Γ.row (B q)) ⊥ ≤ _ := (Rk_site _ ((A.S q).upper.row (B q + 0)) ⊥).trans_le
    ((ENNReal.le_ofReal_iff_toReal_le ((A.S q).upper.ne_top _ ⊥) (abs_nonneg _)).2 (((A.S q).upper_len (k := K) (V.W q) vol w.1.congr w.2.congr K.cast_nonneg).trans (le_abs_self _)))
  refine mul_le_mul_right ((Rk.triangle ..).trans ((add_le_add near.1 size).trans ?_)) _
  rw [← ENNReal.ofReal_add (mul_pos L0 inner.pos).le (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_add_of_le_of_nonneg ((add_le_add ((mul_le_of_le_one_right L0.le (by linarith)).trans (le_abs_self L)) le_rfl).trans (le_abs_self _))
    (by have := c.m0; positivity))

variable (X) in
set_option maxHeartbeats 1600000 in
theorem eventually_tame [NeZero d] (r : ℕ) : ∀ᶠ K : ℕ in atTop, ∃ Λ > (0 : ℝ≥0), ∃ s L, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {V : RayWindowData κ A} {o Z j a x y u z ρ}
    {δ : ℝ≥0} {ξ : ℝ} {C : Robustness.Whole.Charts X} (e : Turning X C.model H ρ) {p : E.I × ℕ → Deg H} (am : ∀ q, IsAmple (C.model.self.all.rich H) (p q)), Values.IsTurn e.shift →
    (∃ x ≥ (1 : ℝ), H.1 ∘ ρ ≤ x • H.1) → V.IsReady j K δ a x (e.deg <| p ·) u o Z z → y ∈ Set.Icc 0 (δ / 6 : ℝ) → ξ ∈ Set.Ioc 0 (δ : ℝ) → deepModuleThinness d (c.range d) c.ω c.s ξ ≤ δ →
    Slight E.T.𝒰 (V.covers j A.still) (fun q => ξ • ((e.deg (p q)).1 - (V.p q).1) - x • (V.W q).e.1) → ∀ᶠ q in E.T.𝒰,
    letI α := V.aim o a y; letI L := extent c d K κ L; letI S := e.side (A.top α q) (A.bot V.W j a α q); letI 𝕋 := Values.slowCopier (flatGroundFieldEmbedding (A.Y' q)) C
    (∀ t : ℝ, Rk (S.G.row (t • p q)) ⊥ ≤ .ofReal (bound c d L t)) ∧ S.IsRegular 𝕋 (am q) r ξ s (Λ * δ) ∧ ∀ ⦃𝒟 l R θ⦄ ⦃δ' : ℝ≥0⦄, R ∈ Set.Icc 1 r → θ ∈ Set.Icc 0 16⁻¹ →
      ((1 + 64 * θ) ^ d - 1) * bound c d L (2 * r + 2) ≤ δ' → (∀ z : Deg H, z.1 ∈ 𝒟 → e.deg z = z ∧ z.1 ∈ A.𝒵 q ∧ 0 ≤ z.1 ∧ In 1 (A.g q).p z) →
        S.IsTame 𝕋 (p q) 𝒟 l R r θ (bound c d L (d + 2)) δ' (Λ * δ) := by
  obtain ⟨m, hm⟩ : ∃ m, r + ((d + 2) * (d + 1 + 2) + (d + 1)) = m := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (m + 4 + Inner.room d 1)] with K long
  obtain ⟨⟨Λ₁, _, s, eased⟩, ⟨Λ₂, _, dense⟩, L, size⟩ := And.intro (exists_eventually_isNearlyRegularMod K X) (And.intro (exists_dense K X) (exists_bound (𝔠 := 𝔠) X K (by omega)))
  obtain ⟨Λ, ⟨Λ0, l₁⟩, l₂, l₃⟩ := (NNReal.tendsto_coe_atTop.2 tendsto_id |>.eventually (((eventually_gt_atTop 0).and (eventually_ge_atTop (Hodge.flawCostConstant d (d + 1) * Λ₁))).and
    ((eventually_ge_atTop Λ₂).and (eventually_ge_atTop Λ₁)))).exists
  refine ⟨Λ, Λ0, s, L, fun {_ _ _ c _ _ _ H κ E A V o Z j a x y u z ρ δ ξ C} e p am turn top h my mξ thin under => ?_⟩
  have ray := h.aimed my; have inner := h.inner A.still
  replace size := size h my
  generalize V.aim o a y = α at ray size ⊢
  have weak {Λ' : ℝ} (l : Λ' ≤ Λ) : Λ' * δ ≤ (Λ * δ : ℝ≥0) := mul_le_mul_of_nonneg_right l δ.2
  have small := ray.small
  replace eased := eased (n := m) ray inner (fun _ => V.areRows j) (by norm_cast; omega) (by norm_cast; omega) h.wide
  replace dense := dense (n := m) inner ray (fun _ => V.areRows j) (by norm_cast; omega) 
    (by nlinarith only [h.wide (y := 4), h.pos, show (m + 2 : ℝ) ≤ K by norm_cast; omega]) ⟨mξ.1.le, mξ.2⟩ (h.large · |>.nonneg) under fun q D win =>
    (V.kernel_le j ⟨mξ.1, by linarith only [mξ.2, small]⟩ h.long win).trans (ENNReal.ofReal_le_ofReal thin)
  refine ((size.and ray.dom).and (eased.and dense)).mono fun q ⟨⟨size, dom, _⟩, eased, dense⟩ => ?_
  have cv := cvx (ray.ample q)
  obtain ⟨Γ, _, -, free, of, dim, -⟩ := ((A.S q).frame.closed_plain_image.twist (α q - (A.g q).h)).exists_free renumbers (A.S q).closed (A.g q).big.nonneg
  exact ⟨fun t => size (le_refl t), e.isRegular (flatGroundFieldEmbedding (A.Y' q)) (A := A.top α q) eased (am q) dense (h.large q).nonneg (by positivity) ((mul_assoc ..).ge.trans (weak l₁)) (weak l₂) (Nat.cast_le.2 hm.le),
    fun 𝒟 l t θ δ' i mθ jump kills => ⟨fun _ => eased.1 _, inf_le_left, fun t i => (top_jump (V.W q) cv (In.mono dom cv small) (h.large q).nonneg mθ i.1 (size i.2)).trans (ENNReal.ofReal_le_coe.2 jump),
      e.hasBed turn top _ free of fun t i => (dim _).trans (ENNReal.toReal_le_of_le_ofReal bound_nonneg ((Rk_site freeCoverPerm _ ⊥).ge.trans (size i.2))),
      e.side_nearlyAnnihilatesRows (flatGroundFieldEmbedding (A.Y' q)) (A := A.top α q) eased (cast_mem i.1 (Nat.cast_le.2 ((le_add_right i.2).trans hm.le))) (weak l₃) fun z k =>
        have ⟨fix, k, pos, little⟩ := kills z k; ⟨fix, pos, fun t l => A.top_le j (V.W q) k pos little (In.mono dom cv (by linarith only [l, small])).1⟩⟩⟩

end RayWindowData

end FormsAsCovers.Summit.Robustness.Covers
