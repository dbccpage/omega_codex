import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.GeneralConstruction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Supply

open Finset Filter Diagonal
open Grand.Limit (Divisors IsConvex)
open Wild.Base (surface)
open Boxes (isConvex_smul)

variable {P Q E ι : Type} [Divisors Q] [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {r : ℕ} {X : Summit.Model Q r} {μ : Torus E X}

section

variable {A B : Q → ℝ}

theorem polytope_unit (φ : Ω) : μ.IsPolytope (-μ.ord φ) Ω := ⟨Unit, inferInstance, inferInstance, fun _ => φ, rfl⟩

theorem polytope_sup : μ.IsPolytope A Ω → μ.IsPolytope B Ω → μ.IsPolytope (A ⊔ B) Ω
  | ⟨ι, _, _, φ, a⟩, ⟨κ, _, _, ψ, b⟩ => ⟨ι ⊕ κ, inferInstance, inferInstance, Sum.elim φ ψ, a ▸ b ▸ eq_of_forall_ge_iff (by simp)⟩

theorem polytope_pos (h : μ.IsPolytope A Ω) : μ.IsPolytope A⁺ Ω := polytope_sup h (by simpa using polytope_unit (μ := μ) (0 : Ω))

theorem polytope_add : μ.IsPolytope A Ω → μ.IsPolytope B Ω → μ.IsPolytope (A + B) Ω
  | ⟨ι, _, _, φ, a⟩, ⟨κ, _, _, ψ, b⟩ => ⟨ι × κ, inferInstance, inferInstance, fun i => φ i.1 + ψ i.2, funext fun p => eq_of_forall_ge_iff fun _ => by
    rw [← a, ← b, Pi.add_apply, Finset.sup'_apply, Finset.sup'_apply, Finset.sup'_apply, sup'_add]
    simp only [add_sup', sup'_le_iff, mem_univ, forall_const, Prod.forall, Submodule.coe_add, map_add, Pi.add_def, neg_add]⟩

end

variable [Graph.Meets 1 P] {X₀ : Summit.Model P 2} {T : Steady.Strip Ω} {τ : Torus E X₀} (B : Steady.Foot T τ) {Y : X₀.Over} (π : Boxes.Link (surface Y ⊤) X) {j Λ : ℕ}

theorem polytope_pull (same : ∀ φ : Ω, π.pull (τ.ord φ) = μ.ord φ) {A} : τ.IsPolytope A Ω → μ.IsPolytope (π.pull A) Ω
  | ⟨ι, _, _, φ, a⟩ => ⟨ι, ‹_›, ‹_›, φ, by
    rw [← a, apply_sup'_eq_sup'_comp _ π.pull π.sup]; exact sup'_congr _ rfl fun i _ => ((map_neg π.pull (τ.ord (φ i))).trans (congrArg _ (same _))).symm⟩

variable (Y Λ) in
theorem poles_le {p} (pos : 0 < T.core τ.ord j p) : ((B.crosses Y).cross Λ).A p ≤ (4 * B.K + Λ) * (-τ.ord T.ξ)⁺ p := by
  obtain ⟨y, u⟩ := Steady.Strip.le_core.1 (le_refl (T.core τ.ord j p))
  have z : 0 ≤ (-τ.ord T.ξ)⁺ p := le_max_right ..
  have z₁ := mul_nonneg j.cast_nonneg z; have z₂ := mul_nonneg B.K.cast_nonneg z
  replace y : 0 < τ.ord T.y p := by linarith! only [y, pos, z₁]
  have q : B.q⁺ p ≤ 2 * (B.K * (-τ.ord T.ξ)⁺ p) := (B.cases p).elim (fun h => max_le (by linarith only [h.2.2, y]) (by positivity)) fun _ =>
    max_le (max_le ((Finset.sup'_apply ..).trans_le (sup'_le _ _ fun i _ => (neg_nonpos.2 (pos.le.trans
      ((inf'_le (fun i => τ.ord (T.cut j i)) (mem_univ (.inr i)) : T.core τ.ord j ≤ _) p))).trans (by positivity)))
      (by simp only [two_smul, Pi.sub_apply, Pi.add_apply]; linarith only [(B.on p fun i => by linarith only [u i, pos, y]).1, y])) (by positivity)
  change B.q⁺ p + max (B.q⁺ p + -τ.ord T.y p) 0 + Λ • (-τ.ord T.ξ)⁺ p ≤ _
  rw [nsmul_eq_mul]; linarith only [q, max_le (show B.q⁺ p + -τ.ord T.y p ≤ 2 * (B.K * (-τ.ord T.ξ)⁺ p) by linarith only [q, y]) (mul_nonneg zero_le_two z₂)]

variable (Y) in
theorem bounds (long : 2 * j < Λ) : Long.Bounds (surface Y ⊤) ((B.crosses Y).cross Λ).A (B.R j) (-τ.ord T.ξ) :=
  have h := B.crosses Y; have le := (h.bounds long).1
  ⟨⟨(h.cross Λ).mem, (surface Y ⊤).sup_mem (add_mem h.slow.2.1 (nsmul_mem ((surface Y ⊤).sup_mem h.fast.2.1 (zero_mem _)) _)) h.mem, h.fast.2.1⟩,
    le_of_add_le_of_nonneg_left le (posPart_nonneg _), le_of_add_le_of_nonneg_right le (posPart_nonneg _)⟩

variable (Y) in
theorem near_y (deep : B.K ≤ j) (long : 2 * j < Λ) : B.R j + τ.ord T.y ∈ Set.Icc 0 ((2 * j + 2) • ((B.crosses Y).cross Λ).A) := by
  refine ⟨neg_le_iff_add_nonneg.1 (le_sup_of_le_left (le_add_of_nonneg_right (nsmul_nonneg (posPart_nonneg _) _))), (add_le_add (B.R_le deep) le_rfl).trans ?_⟩
  grw [(bounds B Y long).flat, (bounds B Y long).fast]; exact le_of_eq (by module)

variable (T τ) in
abbrev borne : P → ℝ := (-τ.ord T.ξ)⁺ + (T.core τ.ord 0)⁻

theorem borne_nonneg : 0 ≤ borne T τ := add_nonneg (posPart_nonneg _) (negPart_nonneg _)

theorem core_le : -T.core τ.ord j ≤ (2 * j + 1) • borne T τ := fun p => by
  obtain ⟨y, u⟩ := Steady.Strip.le_core.1 (le_refl (T.core τ.ord 0 p))
  obtain ⟨a, b⟩ : -T.core τ.ord 0 p ≤ (T.core τ.ord 0)⁻ p ∧ 0 ≤ (T.core τ.ord 0)⁻ p := max_le_iff.1 le_rfl
  have z : 0 ≤ (-τ.ord T.ξ)⁺ p := le_max_right ..
  have c := mul_nonneg j.cast_nonneg b
  rw [Pi.neg_apply, neg_le, Steady.Strip.le_core, Pi.smul_apply, nsmul_eq_mul, borne, Pi.add_apply]; push_cast at y ⊢
  exact ⟨by linarith! only [y, a, c, z], fun i => by linarith only [u i, a, c, z, mul_nonneg j.cast_nonneg z]⟩

variable (Y) in
theorem exists_poles_intersection_vanish (deep : B.K ≤ j) (long : 2 * j < Λ) : ∃ i : ℕ, ∀ n k : ℕ, ∃ c ≥ (n • ((B.crosses Y).cross Λ).A + k • B.R j) ⊓ 0, IsConvex c ∧
    c + k • (τ.ord T.y)⁺ ≤ (i * (n + k)) • borne T τ := by
  have key : -T.core τ.ord 0 + (τ.ord T.y)⁺ ≤ (2 * B.K + 2) • borne T τ := fun p => by
    obtain ⟨y, u⟩ := Steady.Strip.le_core.1 (le_refl (T.core τ.ord 0 p))
    obtain ⟨a, b⟩ : -T.core τ.ord 0 p ≤ (T.core τ.ord 0)⁻ p ∧ 0 ≤ (T.core τ.ord 0)⁻ p := max_le_iff.1 le_rfl
    have z : 0 ≤ (-τ.ord T.ξ)⁺ p := le_max_right ..
    have c := mul_nonneg B.K.cast_nonneg b; have e := mul_nonneg B.K.cast_nonneg z
    rw [Pi.smul_apply, nsmul_eq_mul, borne, Pi.add_apply, Pi.add_apply, Pi.neg_apply, neg_add_le_iff_le_add]; push_cast
    refine max_le ?_ (show (0 : ℝ) ≤ _ by linarith only [a, b, c, e, z])
    by_cases! on : ∀ i, 0 < τ.ord (T.u i) p
    · have : τ.ord T.y p - 2 * (B.K * (-τ.ord T.ξ)⁺ p) ≤ T.core τ.ord 0 p :=
        Steady.Strip.le_core.2 ⟨by push_cast; linarith only [e], fun i => by linarith only [(B.on p on).2 i]⟩
      linarith only [this, b, c, z]
    obtain ⟨i, l⟩ := on
    linarith only [u i, l, a, c, e, z]
  refine ⟨(2 * j + 2) * (4 * B.K + Λ) + (2 * B.K + 2), fun n k => ⟨((n + k * (2 * j + 2)) * (4 * B.K + Λ)) • (-τ.ord T.ξ)⁺ + k • -T.core τ.ord 0, fun p => ?_,
    Boxes.isConvex_add₂ (Boxes.isConvex_nsmul (polytope_pos (polytope_unit (μ := τ) T.ξ)).convex _) (Boxes.isConvex_nsmul (T.concave τ.unit 0) k), ?_⟩⟩
  · obtain on | off := lt_or_ge 0 (T.core τ.ord 0 p); swap
    · exact min_le_of_right_le (add_nonneg (nsmul_nonneg (le_max_right ..) _) (nsmul_nonneg (neg_nonneg.2 off) k))
    have y := (Steady.Strip.le_core.1 (le_refl (T.core τ.ord 0 p))).1; have near := (near_y B Y deep long).2 p; have poles := poles_le B Y Λ on
    refine min_le_of_left_le ?_
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, nsmul_eq_mul (α := ℝ)] at near ⊢; push_cast at y near ⊢
    linarith only [mul_le_mul_of_nonneg_left y k.cast_nonneg, mul_le_mul_of_nonneg_left near k.cast_nonneg,
      mul_le_mul_of_nonneg_left poles (show (0 : ℝ) ≤ n + k * (2 * j + 2) by positivity)]
  rw [add_assoc, ← smul_add]
  refine (add_le_add (nsmul_le_nsmul_right (le_add_of_nonneg_right (negPart_nonneg (T.core τ.ord 0))) _) (nsmul_le_nsmul_right key k)).trans ?_
  rw [smul_smul, ← add_smul]; exact nsmul_le_nsmul_left borne_nonneg (Nat.le.intro (k := n * ((2 * j + 1) * (4 * B.K + Λ) + (2 * B.K + 2))) (by ring))

theorem exists_isConvex_pull_eq [NeZero r] (same : ∀ φ : Ω, π.pull (τ.ord φ) = μ.ord φ) (long : 2 * j < Λ) (g k₁ : ℕ) : ∃ x : MonomialFiltrationStep π ((B.crosses Y).cross Λ).A (B.R j) g k₁,
    x.scalars ⊆ Double.monomial μ '' Ω ∧ x.long = g * (4 * B.K + Λ) + k₁ ∧ (∃ a ∈ Set.Icc 0 Grand.Limit.majorant, IsConvex a ∧ π.pull a = x.room) ∧
      ∃ a ∈ Set.Icc 0 ((x.long * (2 * j + 1)) • borne T τ), IsConvex a ∧ π.pull a = x.z + x.R₀⁺ := by
  have h := bounds B Y long
  have core : τ.IsPolytope (-T.core τ.ord j) Ω := inf'_induction (p := fun u : P → ℝ => τ.IsPolytope (-u) Ω) _ _ (fun _ a _ b => by rw [neg_inf]; exact polytope_sup a b) fun _ _ => polytope_unit _
  have under : -T.core τ.ord j ≤ B.R j := neg_le.1 (le_inf' _ _ fun i _ => neg_le.1 (B.le_R i))
  have on {p} := poles_le (j := j) (p := p) B Y Λ
  generalize ((B.crosses Y).cross Λ).A = A at *
  obtain ⟨z, hz⟩ : ∃ z, (g * (4 * B.K + Λ)) • (-τ.ord T.ξ)⁺ = z := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, k₁ • -T.core τ.ord j = R := ⟨_, rfl⟩
  have A0 := (posPart_nonneg _).trans h.flat
  have first : τ.IsPolytope z Ω := hz ▸ (polytope_pos (polytope_unit T.ξ)).nsmul _
  have second : τ.IsPolytope R Ω := hR ▸ core.nsmul k₁
  have up : 0 ≤ z + R⁺ := add_nonneg (hz ▸ nsmul_nonneg (posPart_nonneg _) _) (posPart_nonneg R)
  have wide : g • A ⊔ z ≤ (g * (4 * B.K + Λ)) • A := sup_le (h.le (Nat.le_mul_of_pos_right _ (by omega))) (hz ▸ nsmul_le_nsmul_right h.fast _)
  replace under : R ≤ k₁ • B.R j := hR ▸ nsmul_le_nsmul_right under _
  have short : g • A ⊔ z + R⁺ ≤ (g * (4 * B.K + Λ) + k₁) • A :=
    (add_le_add wide (sup_le (under.trans (nsmul_le_nsmul_right ((le_posPart _).trans h.flat) _)) (nsmul_nonneg A0 _))).trans (add_smul ..).ge
  replace on : g • A + R⁺ ≤ (z + R⁺) ⊔ (g • A + R) := fun p => (lt_or_ge 0 (T.core τ.ord j p)).elim
    (fun l => le_max_of_le_left (add_le_add (by simpa [← hz, mul_assoc] using mul_le_mul_of_nonneg_left (on l) g.cast_nonneg) le_rfl))
    fun l => le_max_of_le_right (add_le_add le_rfl (max_le le_rfl (hR ▸ nsmul_nonneg (neg_nonneg.2 l) k₁)))
  have poly := polytope_add first (polytope_pos second)
  obtain ⟨c, le, pos⟩ := ((IsLarge.eventually_le (H := Grand.Limit.majorant) ⟨1, one_pos, (one_smul ..).ge⟩ poly.convex).and (eventually_gt_atTop 0)).exists
  have nonneg {D} (z : 0 ≤ D) : 0 ≤ π.pull D := (map_zero π.pull).ge.trans (π.mono z)
  obtain ⟨S, sub, few, one, central, split⟩ := exists_monomials (polytope_pull π same poly) (nonneg up) (inv_pos.2 pos)
  have plus : π.pull R⁺ = (π.pull R)⁺ := (π.sup ..).trans (congrArg _ (map_zero _))
  have bears : z + R⁺ ≤ ((g * (4 * B.K + Λ) + k₁) * (2 * j + 1)) • borne T τ := by
    rw [mul_smul, add_smul, ← hz, ← hR]
    exact add_le_add (nsmul_le_nsmul_right ((le_add_of_nonneg_right (negPart_nonneg _)).trans (le_self_nsmul (borne_nonneg (T := T) (τ := τ)) (by omega))) _)
      (sup_le (nsmul_le_nsmul_right core_le _) (nsmul_nonneg (nsmul_nonneg borne_nonneg _) _))
  exact ⟨⟨S, c⁻¹ • π.pull (z + R⁺), π.pull z, π.pull R, g * (4 * B.K + Λ) + k₁, few, one, central.trans (centralSections_mono (π.mono ((add_le_add le_sup_right le_rfl).trans short))),
    by rw [← plus, ← map_add]; exact ⟨central, nonneg up, π.mono ((add_le_add le_sup_right le_rfl).trans short)⟩,
    by rwa [← plus, ← map_add], ⟨isConvex_smul (π.convex poly.convex) _, π.convex first.convex, π.convex second.convex⟩, smul_nonneg (by positivity) (nonneg up),
    by simpa only [map_add, π.sup, plus] using π.mono on, by simpa only [map_add, π.sup] using π.mono ((add_le_add le_rfl (le_posPart R)).trans short),
    by simpa only [map_add, π.sup] using π.mono (add_le_add (wide.trans (h.le (Nat.le_add_right _ k₁))) under)⟩,
    sub, rfl, ⟨c⁻¹ • (z + R⁺), ⟨smul_nonneg (by positivity) up, (inv_smul_le_iff_of_pos pos).2 le⟩, isConvex_smul poly.convex _, map_smul ..⟩,
    _, ⟨up, bears⟩, poly.convex, (map_add ..).trans (congrArg _ plus)⟩

abbrev stride (r C S : ℕ) : ℕ := 2 * S + (C * S + r)

abbrev depth (r C S : ℕ) : ℕ := stride r C S + C * S + r + C * S + r

def rungs (r C G Λ : ℕ) : ℕ := (3 * C + 5) * (G * Λ + (4 * G + 3 * (Long.polesPerDepth r + 8) + 1))

def window (r C S G s : ℕ) : ℕ := G * depth r C S / (4 * s) - 1

variable {C S G s : ℕ}

theorem depth_mem (l : r ≤ S) : depth r C S ∈ Set.Icc S ((3 * C + 5) * S) := by constructor <;> simp only [depth, stride] <;> nlinarith [(C * S).zero_le]

theorem reaches [NeZero r] {J : Type} {𝓔 H Z} {lv : J → _} {N : Native X} {L : N.Limit} {A R v} (x : Long.Stock π 𝓔 H Z lv L A R v) (l : r ≤ S)
    (h : x.m = rungs r C G Λ ∧ x.g = stride r C S ∧ x.k = C * S ∧ x.k₁ = C * S ∧ x.k₂ = 0) :
    letI k := x.g + x.k + r + x.k₁ + r; k = depth r C S ∧ x.Reaches (G * k * Λ) (4 * (G * k) + 3 * (Long.polesPerDepth r + 8) * k) := by
  obtain ⟨m, g, k, k₁, k₂⟩ := h
  have eq : x.g + x.k + r + x.k₁ + r = depth r C S := by rw [g, k, k₁]
  have key : G * depth r C S * Λ + (depth r C S + (4 * (G * depth r C S) + 3 * (Long.polesPerDepth r + 8) * depth r C S)) ≤ x.m * S := by
    grw [(depth_mem l).2, m, rungs]; exact le_of_eq (by ring)
  have more := Nat.mul_le_mul_left x.m (show S ≤ x.g by rw [g, stride]; omega)
  rw [eq]; exact ⟨rfl, ⟨by rw [m, rungs]; positivity, S, l, by rw [g, k₁], le_of_add_le_left key⟩, by omega⟩

theorem side (l : r ≤ S) (pos : 0 < G ∧ 0 < s) (big : 16 * s ≤ S) : G * depth r C S ∈ Set.Icc (4 * (s * (window r C S G s + 1))) (5 * (s * (window r C S G s + 1))) := by
  have low := big.trans ((depth_mem (C := C) l).1.trans (Nat.le_mul_of_pos_left _ pos.1))
  rw [window]; generalize G * depth r C S = k at *
  have four : 4 ≤ k / (4 * s) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  rw [Nat.sub_add_cancel (by omega)]
  constructor <;> nlinarith only [k.div_add_mod (4 * s), k.mod_lt (show 0 < 4 * s by omega), Nat.mul_le_mul_left s four, (k % (4 * s)).zero_le]

theorem size_le (l : r ≤ S) (pos : 0 < G ∧ 0 < s) (big : 16 * s ≤ S) {u u₀ : ℝ} (z : 0 ≤ u) (small : S ^ 2 * u ≤ u₀) :
    (s * (window r C S G s + 1)) ^ 2 * u ≤ (G * (3 * C + 5)) ^ 2 * u₀ := by
  have : (s * (window r C S G s + 1) : ℝ) ≤ G * ((3 * C + 5) * S) :=
    mod_cast (Nat.le_mul_of_pos_left _ four_pos).trans ((side l pos big).1.trans (Nat.mul_le_mul_left G (depth_mem l).2))
  grw [this, ← small]; exact le_of_eq (by ring)

theorem tendsto_window (pos : 0 < G ∧ 0 < s) : Tendsto (window r C · G s) atTop atTop := (tendsto_sub_atTop_nat 1).comp ((Nat.tendsto_div_const_atTop (by omega)).comp
  (tendsto_atTop_mono' _ ((eventually_ge_atTop r).mono fun _ l => (depth_mem l).1.trans (Nat.le_mul_of_pos_left _ pos.1)) tendsto_id))

theorem late {G s S : ℕ → ℕ} (pos : ∀ᶠ n in atTop, 0 < G n ∧ 0 < s n) (lim : Tendsto S atTop atTop) :
    Tendsto (fun i : ℕ × ℕ => (i.1, window r C (S i.2) (G i.1) (s i.1))) (atTop.curry atTop) (atTop.curry atTop) :=
  fun _ m => (pos.and (mem_curry_iff.1 m)).mono fun _ h => ((tendsto_window h.1).comp lim).eventually h.2

end FormsAsCovers.Summit.Far.Supply
