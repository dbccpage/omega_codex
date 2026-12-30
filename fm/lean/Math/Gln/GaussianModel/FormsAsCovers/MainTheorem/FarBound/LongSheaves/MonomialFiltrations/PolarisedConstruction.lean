import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.AsymptoticParameters
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.TorsionBound

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Supply

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Diagonal
open Second (native cover)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open Wild.Base (surface)
open Wide (acting IsLadder)
open scoped NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P Q E : Type} [Graph.Meets 1 P] [Divisors Q] [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {r : ℕ} [NeZero r] {X : Summit.Model Q r} {X₀ : Summit.Model P 2}
  {T : Steady.Strip Ω} {τ : Torus E X₀} (F : Steady.Foot T τ) {Y : X₀.Over} (π : Boxes.Link (surface Y ⊤) X) (μ : Torus E X) {𝓑 : Diagonal.Base X}
  {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel 𝓑 wide β F₀} {t : ℝ} (f : Subquotient₃.ScaledKernel κ t) (H Z tips : Q → ℝ)

structure Ground (𝓑 : Diagonal.Base X) (ν : P → ℝ) (C₀ : ℕ) : Prop where
  nonneg {D : Q → ℝ} : D ∈ 𝓑.cone → 0 ≤ D
  same (φ : Ω) : π.pull (τ.ord φ) = μ.ord φ
  base ⦃D : P → ℝ⦄ : IsConvex D → 0 ≤ D → π.pull D ∈ 𝓑.cone
  slow : IsConvex H ∧ IsLarge H
  mem : Z ∈ 𝓑.cone ∧ 0 ≤ tips
  flat : (IsConvex ν ∧ IsConvex (-ν)) ∧ majorant ≤ ν + F.A
  size : Z ≤ C₀ • (π.pull majorant + tips) ∧ π.pull majorant ≤ C₀ • Z

structure Input (T : Steady.Strip Ω) (t : ℝ) (C₀ c₁ c₂ c₃ S : ℕ) (δ : ℝ) (h : (convex Q).Convex) (N : Native X) where
  Γ : (Q → ℝ) → N.Sub
  rel : Deg h → N.Sub
  (o x x₁ b : Deg h)
  (a b₁ w D₀ D₁ : Q → ℝ)
  polar : h.1 = H + S • Z
  free : ∃ ρ, Boxes.IsFree N Γ ρ
  lattice : N.Lattice rel ∧ ∀ D, rel D ≤ Γ ↑(D + o)
  kills : ∃ g : Deg h, g.1 ≤ (c₃ * S) • (μ.ord T.y)⁺ ∧ ∀ D, Γ ↑(D - g + o) ≤ rel D
  convex : IsConvex w ∧ IsConvex D₀ ∧ IsConvex (x + o).1 ∧ IsConvex (x₁ + o).1 ∧ IsConvex D₁ ∧ IsConvex a ∧ IsConvex b₁
  room : ∃ θ > (0 : ℝ), IsConvex (b.1 - θ • h.1)
  nonneg : 0 ≤ (x + o).1 ∧ 0 ≤ b.1 ∧ x.1 ≤ x₁.1
  early : (x + o).1 + b.1 ≤ c₁ • h.1
  bundle : (c₁ + 2) • (H + (S * C₀) • tips) ≤ a ∧ a + b₁ ≤ c₂ • h.1
  margin : IsLarge w ∧ w ≤ δ • H ∧ w ≤ b₁ ∧ D₀ + (2 + 2 * t) • w ≤ D₁

variable {F π μ H Z tips} {ν : P → ℝ} {C₀ c₁ c₂ c₃ S : ℕ} {δ : ℝ} {h : (convex Q).Convex} {N : Native X}

variable (τ) in
def Stocks (u : Input μ H Z tips T t C₀ c₁ c₂ c₃ S δ h N) (ν : P → ℝ) (M : N.Limit) {A R g k} (rung : MonomialFiltrationStep π A R g k) (c m C : ℕ) (G : Deg h) : Prop :=
  ∃ γ ≤ C • h.1 + G.1, letI e := G + δ • (convex Q).polar h; letI 𝓕 := M.hull (u.Γ ↑(u.x + u.o)) u.b; letI 𝓝 := M.hull (extendedRelations u.Γ u.rel γ u.o (u.x₁ + e)) u.b
  𝔤 (M.hull (u.Γ ↑(u.x₁ + e + u.o)) u.b ⊓ 𝓝) (M.lim (u.rel (u.b + (u.x₁ + e) + δ • (convex Q).polar h + e))) = 0 ∧
  ∀ ⦃J : Type⦄ ⦃lv : J → ℝ≥0⦄ ⦃ℓ 𝓔 U b⦄ (L : (native f M.host).Limit) (B : J → Boxes.Rows (surface Y ⊤) r 𝓔 (Boxes.space ⟨L.R⟩ (L.w.comp π.j))) (gen : J → ℕ → (native f M.host).Sub),
    letI old := cover f M.host u.D₁ (M.hull (u.rel u.x₁) u.b)
    (∀ j, lv j ≤ ℓ) → H ≤ U → IsConvex U → IsConvex b → IsLarge b →
    (∀ j D, (B j).row D = L.hull (cover f M.host u.D₁ (M.hull (u.Γ (u.a + ((c₁ + 2) * (S * C₀)) • π.pull ν)) u.b₁)) (b + (lv j : ℝ) • U + π.pull D)) →
    (∀ j, IsLadder (acting _) rung.scalars (c ^ 2 * (m + m)) (gen j) (fun _ => old) ∧ gen j (c ^ 2 * (m + m)) ≤ cover f M.host u.D₀ 𝓕) →
    ∃ x : Long.Stock π 𝓔 H Z lv L A R (-τ.ord T.ξ), Holds x B gen (cover f M.host u.D₀ 𝓕) ((𝔤).closure old)
      ((𝔤).closure (cover f M.host (u.D₁ + t • (b + (ℓ : ℝ) • U) + u.w) 𝓝)) (π.pull majorant + u.w) c m g k k

variable {f} (k : Ground F π μ H Z tips 𝓑 ν C₀)

include k

theorem Ground.exists_le {D} (cv : IsConvex D) : ∃ n : ℕ, π.pull D ≤ n • Z := by
  obtain ⟨n, le⟩ := (tendsto_natCast_atTop_atTop.eventually (IsLarge.eventually_le (H := majorant) ⟨1, one_pos, (one_smul ..).ge⟩ cv)).exists
  exact ⟨n * C₀, (π.mono le).trans (by rw [map_smul, Nat.cast_smul_eq_nsmul, mul_smul]; exact nsmul_le_nsmul_right k.size.2 n)⟩

set_option maxHeartbeats 1600000 in
theorem Ground.stocks (exchange_hypotheses : KernelExchangeHypotheses f) (u : Input μ H Z tips T t C₀ c₁ c₂ c₃ S δ h N) (M : N.Limit) [Boxes.Faithful M] (agrees : ∀ φ ∈ Ω, Double.Agrees M f (Double.monomial μ φ))
    {A R g} {c m n C C' c₄ : ℕ} {G : Deg h} (bounds : Long.Bounds (surface Y ⊤) A R (-τ.ord T.ξ)) (poles : F.A ≤ A) (near : 0 ≤ R + τ.ord T.y)
    (rung : MonomialFiltrationStep π A R g (C * S)) (room : ∃ a ∈ Set.Icc 0 majorant, IsConvex a ∧ π.pull a = rung.room) (pos : 0 < c) (narrow : δ ∈ Set.Ioc 0 1) (top : π.pull ν ≤ n • Z)
    (sum : c₄ = c₂ + (c₁ + 2) * C₀ * n + 1) (big : (c₁ + 2) * C₀ ≤ C ∧ c₄ ≤ C ∧ c₃ ≤ δ / c₄ * C) (late : r • π.pull (-τ.ord T.ξ)⁺ + π.pull majorant + c • Z ≤ S • Z) (few : c ≤ δ * S)
    (cG : IsConvex G.1) (long : rung.z + rung.R₀⁺ ∈ 𝓑.cone ∧ (c ^ 2 * (m + m)) • (rung.z + rung.R₀⁺) ≤ G.1)
    (sunk : ∃ D ≥ ((c ^ 2 * (m + m) * rung.long) • A + (C * S) • R) ⊓ 0, IsConvex D ∧ π.pull (D + (C * S) • (τ.ord T.y)⁺) ≤ G.1)
    (round : ∃ i, c₄ + i ≤ C' ∧ π.pull ((c ^ 2 * (m + m) * rung.long + C * S) • A) ≤ i • S • Z) : Stocks τ f u ν M rung c m C' G := by
  obtain ⟨⟨cw, cD, cx, cx₁, cD₁, ca, cb₁⟩, ⟨ρ, free⟩, ⟨g, small, kills⟩, ⟨θ, θ0, roomy⟩, a, mem, cr, eq⟩ := And.intro u.convex (And.intro u.free (And.intro u.kills (And.intro u.room room)))
  have up {D} (z : 0 ≤ D) : 0 ≤ π.pull D := (map_zero π.pull).ge.trans (π.mono z)
  have A0 := (posPart_nonneg R).trans bounds.flat; have RA := (le_posPart R).trans bounds.flat
  have Z0 := k.nonneg k.mem.1; have H0 := k.slow.2.nonneg; have δ0 := narrow.1
  have slow : H ≤ h.1 := u.polar ▸ le_add_of_nonneg_right (nsmul_nonneg Z0 S)
  have fast : S • Z ≤ h.1 := u.polar ▸ le_add_of_nonneg_left H0
  have h0 := H0.trans slow
  have large {D} (l : H ≤ D) : IsLarge D := k.slow.2.imp fun _ x => ⟨x.1, x.2.trans (smul_le_smul_of_nonneg_left l x.1.le)⟩
  have cb : IsConvex u.b.1 := isConvex_congr (isConvex_add₂ roomy (isConvex_smul h.2 θ))
  have cΘ := π.convex (nsmul_mem bounds.mem.2.1 (C * S)); have cγ := isConvex_add₂ (isConvex_nsmul h.2 c₄) (π.convex (add_mem (nsmul_mem bounds.mem.1 (c ^ 2 * (m + m) * rung.long)) (nsmul_mem bounds.mem.2.1 (C * S))))
  have ce : IsConvex (G + δ • (convex Q).polar h).1 := isConvex_add₂ cG (isConvex_smul h.2 δ)
  have val : (u.x₁ + (G + δ • (convex Q).polar h) + u.o).1 = (u.x₁ + u.o).1 + (G.1 + δ • h.1) := add_right_comm u.x₁.1 ..
  have cy := isConvex_congr (isConvex_add₂ cx₁ ce) val.symm
  have G0 : 0 ≤ G.1 := (nsmul_nonneg rung.narrow.2.1 _).trans long.2
  obtain ⟨⟨D, above, cD', sunk⟩, i, most, round⟩ := And.intro sunk round
  have e0 := add_nonneg G0 (smul_nonneg δ0.le h0)
  have tiny : u.w ≤ δ • h.1 := u.margin.2.1.trans (smul_le_smul_of_nonneg_left slow δ0.le)
  have one : (1 : ℝ) ≤ c₄ := mod_cast (by omega : 1 ≤ c₄)
  have high : H ≤ u.a := (le_add_of_nonneg_right (nsmul_nonneg k.mem.2 _)).trans ((le_self_nsmul (add_nonneg H0 (nsmul_nonneg k.mem.2 _)) (by omega)).trans u.bundle.1)
  have flat : IsConvex (((c₁ + 2) * (S * C₀)) • π.pull ν) ∧ IsConvex (-(((c₁ + 2) * (S * C₀)) • π.pull ν)) :=
    ⟨isConvex_nsmul (π.convex k.flat.1.1) _, by simpa only [map_neg, smul_neg] using isConvex_nsmul (π.convex k.flat.1.2) ((c₁ + 2) * (S * C₀))⟩
  have twisted : π.pull ((C * S) • R) + μ.ord ((C * S) • T.y.1) ∈ 𝓑.cone := by
    simpa only [map_nsmul, map_add, k.same, smul_add] using nsmul_mem (k.base (isConvex_add₂ bounds.mem.2.1 (Divisors.unit_mem (τ.unit T.y))) near) (C * S)
  obtain ⟨ε, ε0, ε1, rate, deep⟩ : ∃ ε ≥ 0, ε ≤ 1 ∧ ε * c₄ = δ ∧ c₃ ≤ ε * C :=
    ⟨δ / c₄, by positivity, div_le_one_of_le₀ (narrow.2.trans one) (by positivity), div_mul_cancel₀ _ (by positivity), big.2.2⟩
  refine ⟨c₄ • h.1 + π.pull ((c ^ 2 * (m + m) * rung.long) • A + (C * S) • R), le_add_of_le_of_nonneg ((add_le_add le_rfl ((π.mono ((add_le_add le_rfl (nsmul_le_nsmul_right RA _)).trans
    (add_smul ..).ge)).trans (round.trans (nsmul_le_nsmul_right fast i)))).trans ((add_smul ..).ge.trans (nsmul_le_nsmul_left h0 most))) G0,
    (null_mono · le_rfl (M.mono inf_le_right)) <| torsion_null free u.lattice.1 M u.lattice.2 kills cγ ⟨δ • h.1 + ε • π.pull D, fun p => ?_, isConvex_add₂ (isConvex_smul h.2 δ) (isConvex_smul (π.convex cD') ε), ?_⟩
      e0 (k.slow.2.isBig h.2 slow) δ0 ⟨cy, cy, cb⟩ le_rfl, fun J lv ℓ 𝓔 U b L B gen levels more cU cb' wide rows ladder => ?_⟩
  · generalize (c ^ 2 * (m + m) * rung.long) • A + (C * S) • R = γ at above
    have low := π.mono (neg_le_neg above) p
    rw [neg_inf, π.sup] at low
    simp only [map_neg, map_zero, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply, le_sup_iff, neg_le_neg_iff] at low
    simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul (α := ℝ)]
    obtain low | low := low; swap
    · exact min_le_of_right_le (add_nonneg (mul_nonneg δ0.le (h0 p)) (mul_nonneg ε0 low))
    obtain ⟨x, y⟩ := le_min_iff.1 (le_refl (min (c₄ * h.1 p + π.pull γ p) 0))
    rw [← rate]; linarith only [mul_le_mul_of_nonneg_left x ε0, mul_le_mul_of_nonneg_left y (sub_nonneg.2 ε1), mul_le_mul_of_nonneg_left low ε0]
  · rw [map_add, map_nsmul, posPart_def, π.sup, k.same, map_zero, ← posPart_def] at sunk
    replace small : g.1 ≤ (ε * C * S) • (μ.ord T.y)⁺ := small.trans (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul]; exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right deep S.cast_nonneg) (posPart_nonneg _))
    exact (add_le_add le_rfl small).trans (le_of_eq_of_le (by module) (add_le_add ((smul_le_smul_of_nonneg_left sunk ε0).trans (smul_le_of_le_one_left G0 ε1)) (le_refl (δ • h.1))))
  have pays : CompatibleDegreeBounds t (u.x + u.o).1 (u.a + ((c₁ + 2) * (S * C₀)) • π.pull ν) u.b.1 u.b₁ u.w (r • π.pull (-τ.ord T.ξ)⁺ + rung.room + c • Z) u.D₀ u.D₁ (π.pull ((C * S) • A)) 𝓑 := by
    refine ⟨⟨cw, cD, cx, cb, cD₁, isConvex_add₂ ca flat.1, cb₁⟩, ⟨u.margin.1, _, flat, large (high.trans (add_sub_cancel_right ..).ge)⟩,
      ⟨add_mem (add_mem (nsmul_mem (k.base (Divisors.sup_mem bounds.mem.2.2 Wild.Base.convex_zero) (posPart_nonneg _)) r) (eq ▸ k.base cr mem.1)) (nsmul_mem k.mem.1 c),
        k.base (nsmul_mem bounds.mem.1 _) (nsmul_nonneg A0 _)⟩, u.margin.2.2, ?_⟩
    calc _ = (u.x + u.o).1 + u.b.1 + u.w + (r • π.pull (-τ.ord T.ξ)⁺ + π.pull a + c • Z) := by rw [eq]; module
      _ ≤ c₁ • h.1 + h.1 + h.1 := by grw [u.early, π.mono mem.2, late, fast, tiny, smul_le_of_le_one_left h0 narrow.2]
      _ = (c₁ + 2) • (H + S • Z) := by rw [u.polar]; module
      _ ≤ (c₁ + 2) • (H + S • C₀ • (π.pull (ν + A) + tips)) := by grw [k.size.1, π.mono (k.flat.2.trans (add_le_add le_rfl poles))]
      _ = (c₁ + 2) • (H + (S * C₀) • tips) + ((c₁ + 2) * (S * C₀)) • π.pull ν + π.pull (((c₁ + 2) * C₀ * S) • A) := by rw [map_add, map_nsmul]; module
      _ ≤ _ := add_le_add (add_le_add u.bundle.1 le_rfl) (π.mono (bounds.le (Nat.mul_le_mul_right S big.1)))
  have margin : u.w + c • Z ≤ δ • h.1 := by
    rw [u.polar, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; exact add_le_add u.margin.2.1 (smul_le_smul_of_nonneg_right few Z0)
  have later : (u.x + u.o).1 ≤ (u.x₁ + u.o).1 := add_le_add u.nonneg.2.2 le_rfl
  refine (exists_stock (G := G.1 + c • Z) exchange_hypotheses free bounds rung ⟨k.base bounds.mem.1 A0, k.mem.1, long.1⟩ (agrees _ (nsmul_mem T.y.2 _)) twisted pays rows levels ⟨pos, H0, Z0⟩ more
    ⟨k.slow.1, 𝓑.convex k.mem.1, cU, cb'⟩ wide ⟨cx₁, later, u.lattice.2 _⟩ ladder (add_le_add long.2 le_rfl)
    (gauge_hull_extendedRelations_eq_zero u.lattice.1 M θ0 roomy ce (show _ ≤ u.b.1 + (G.1 + δ • h.1) from sub_nonneg.1 ((sub_nonneg.2 margin).trans_eq (by module))))
    (new_null free M ⟨Divisors.sup_mem cx₁ (isConvex_add₂ ca flat.1), isConvex_add₂ (isConvex_add₂ (Divisors.sup_mem cb cb₁) cw) (isConvex_add₂ (isConvex_add₂ (isConvex_nsmul (π.convex bounds.mem.1) _) (isConvex_nsmul (𝓑.convex k.mem.1) c)) cΘ), isConvex_add₂ cy cγ, cb⟩
      ⟨-μ.ord ((C * S) • T.y.1), ⟨Divisors.unit_mem (neg_mem (μ.unit _)), Divisors.unit_mem (neg_mem (neg_mem (μ.unit _)))⟩, large ?_⟩ ?_)).imp fun x h =>
        { h with degree := ⟨h.degree.1, h.degree.2.trans (add_le_add le_rfl (add_le_add (eq ▸ π.mono mem.2) le_rfl))⟩ }
  · rw [val, sub_neg_eq_add, add_assoc, add_assoc (c₄ • h.1)]
    exact le_add_of_nonneg_of_le (add_nonneg (u.nonneg.1.trans later) e0) (le_add_of_le_of_nonneg (slow.trans (le_self_nsmul h0 (by omega))) 
      (by rw [map_add, add_assoc]; exact add_nonneg (up (nsmul_nonneg A0 _)) (k.nonneg twisted)))
  have most : ((c₁ + 2) * (S * C₀)) • π.pull ν ≤ ((c₁ + 2) * C₀ * n) • h.1 := by grw [top, ← fast]; exact le_of_eq (by module)
  have first : (u.x₁ + u.o).1 ⊔ (u.a + ((c₁ + 2) * (S * C₀)) • π.pull ν) ≤ (u.x₁ + u.o).1 + (u.a + ((c₁ + 2) * C₀ * n) • h.1) :=
    sup_le (le_add_of_nonneg_right (add_nonneg (H0.trans high) (nsmul_nonneg h0 _))) (le_add_of_nonneg_of_le (u.nonneg.1.trans later) (add_le_add le_rfl most))
  have second : u.b.1 ⊔ u.b₁ ≤ u.b.1 + u.b₁ := sup_le (le_add_of_nonneg_right (u.margin.1.nonneg.trans u.margin.2.2.1)) (le_add_of_nonneg_left u.nonneg.2.1)
  grw [first, second, val, sum, map_add π.pull, map_nsmul π.pull _ A]
  exact sub_nonneg.1 ((add_nonneg (add_nonneg (add_nonneg h0 G0) (sub_nonneg.2 margin)) (sub_nonneg.2 u.bundle.2)).trans_eq (by module))

theorem Ground.exists_stocks (c₁ c₂ c₃ : ℕ) (narrow : δ ∈ Set.Ioc 0 1) : ∃ C : ℕ, ∀ ⦃j Λ c⦄, F.K ≤ j → 2 * j < Λ → 0 < c → ∀ m, ∃ T₀ : ℕ, ∀ᶠ S : ℕ in atTop,
    letI long := (T₀ * S) • π.pull ((-τ.ord T.ξ)⁺ + (T.core τ.ord 0)⁻)
    ∃ rung : MonomialFiltrationStep π ((F.crosses Y).cross Λ).A (F.R j) (stride r C S) (C * S), rung.scalars ⊆ Double.monomial μ '' Ω ∩ centralSections X long ∧
      ∀ ⦃wide β F₀ t⦄ ⦃κ : Diagonal.Kernel 𝓑 wide β F₀⦄ (f : Subquotient₃.ScaledKernel κ t), KernelExchangeHypotheses f →
      ∀ ⦃h N⦄ (u : Input μ H Z tips T t C₀ c₁ c₂ c₃ S δ h N) (M : N.Limit) [Boxes.Faithful M], (∀ φ ∈ Ω, Double.Agrees M f (Double.monomial μ φ)) →
        ∀ G : Deg h, IsConvex G.1 → long ≤ G.1 → Stocks τ f u ν M rung c m T₀ G := by
  obtain ⟨⟨n, top⟩, l, fast⟩ := And.intro (k.exists_le k.flat.1.1) (k.exists_le (Divisors.sup_mem (Divisors.unit_mem (neg_mem (τ.unit T.ξ))) Wild.Base.convex_zero))
  obtain ⟨c₄, sum⟩ : ∃ c₄, c₄ = c₂ + (c₁ + 2) * C₀ * n + 1 := ⟨_, rfl⟩
  obtain ⟨C, big⟩ := ((eventually_ge_atTop ((c₁ + 2) * C₀)).and ((eventually_ge_atTop c₄).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos narrow.1 (Nat.cast_pos.2 (by omega : 0 < c₄)))).eventually_ge_atTop (c₃ : ℝ)))).exists
  refine ⟨C, fun j Λ c deep long pos m => ?_⟩
  obtain ⟨⟨i, sunk⟩, a, round⟩ := And.intro (exists_poles_intersection_vanish F Y deep long) (k.exists_le (bounds F Y long).mem.1)
  obtain ⟨T₁, total⟩ : ∃ T₁, (c ^ 2 * (m + m) + 1) * ((C + 3) * (4 * F.K + Λ) + C) + C = T₁ := ⟨_, rfl⟩
  obtain ⟨T₀, x, y, z⟩ := ((eventually_ge_atTop (T₁ * (2 * j + 1))).and ((eventually_ge_atTop (i * T₁)).and (eventually_ge_atTop (c₄ + T₁ * a)))).exists
  refine ⟨T₀, ?_⟩
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop (r * l + C₀ + c), (tendsto_natCast_atTop_atTop.const_mul_atTop narrow.1).eventually_ge_atTop (c : ℝ)] with S first second few
  obtain ⟨rung, sub, eq, room, p, mem, cp, pulled⟩ := exists_isConvex_pull_eq F π k.same long (stride r C S) (C * S)
  have all : c ^ 2 * (m + m) * rung.long + C * S + rung.long ≤ T₁ * S := by
    grw [eq, show stride r C S ≤ (C + 3) * S by rw [stride]; linarith only [first], ← total]; exact le_of_eq (by ring)
  have le {D} {n : ℕ} (h : D ≤ n • borne T τ) (l : n ≤ T₀ * S) : π.pull D ≤ (T₀ * S) • π.pull (borne T τ) :=
    (π.mono (h.trans (nsmul_le_nsmul_left borne_nonneg l))).trans_eq (map_nsmul ..)
  have steps {n : ℕ} (l : n * rung.long ≤ T₁ * S) : n • (rung.z + rung.R₀⁺) ≤ (T₀ * S) • π.pull (borne T τ) := by
    rw [← pulled, ← map_nsmul]; exact le ((nsmul_le_nsmul_right mem.2 n).trans (mul_smul ..).ge) (by grw [← mul_assoc, l, ← x, mul_right_comm])
  refine ⟨rung, Set.subset_inter sub (rung.narrow.1.trans (centralSections_mono ((one_smul ℕ _).ge.trans (steps (by omega))))), fun _ _ _ _ _ f exchange_hypotheses h N u M _ agrees G cv more =>
    k.stocks exchange_hypotheses u M agrees (bounds F Y long) (F.le_poles Y (by omega)) (near_y F Y deep long).1 rung room pos narrow top sum big ?_ few cv
      ⟨pulled ▸ k.base cp mem.1, (steps (by omega)).trans more⟩
      ((sunk _ _).imp fun _ => .imp_right <| .imp_right fun h => (le h (by grw [le_of_add_le_left all, ← y, mul_assoc])).trans more)
      ⟨_, z, (π.mono ((bounds F Y long).le (le_of_add_le_left all))).trans ((map_nsmul ..).trans_le ((nsmul_le_nsmul_right round _).trans_eq (by module)))⟩⟩
  exact (add_le_add (add_le_add (nsmul_le_nsmul_right fast r) k.size.2) le_rfl).trans (le_of_eq_of_le (by module) (nsmul_le_nsmul_left (k.nonneg k.mem.1) second))

end FormsAsCovers.Summit.Far.Supply
