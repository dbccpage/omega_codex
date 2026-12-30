import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRelations.ApproximateSectionRelations

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Polytopes Join
open scoped Grand.Volume
variable {P M : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n}
  (D : Data X c)

theorem excessTendstoZero_comp_projection {l : Filter M} {A B} (h : D.total.ExcessTendstoZero (legs D.χ) l A B) : D.slow.ExcessTendstoZero D.footed.size l (A · ∘ D.pr) (B · ∘ D.pr) :=
  (h.pull D.toSlow).base (D.slight D.comes_legs) (fun p => legs_nonneg D.χ (D.pr p)) D.footed.size_nonneg

theorem exists_margin (rich : D.IsInscribed) : ∃ C > (0 : ℝ), ∀ᶠ j in atTop, ∀ κ > (0 : ℚ), ∀ ⦃u U E F⦄, Graph.IsDivisor u → Low D.χ (κ / C) u → D.footed.Comes E → IsConvex F → Diagonal.IsLarge F →
    U ≤ D.π ((1 - κ : ℝ) • c.Θ.Q D.χ j + u) + D.others F + E → D.HasMargin U (D.others F) κ := by
  obtain ⟨⟨A, A0, low⟩, ⟨B, B0, big⟩, C, C0, le⟩ := And.intro (D.shtukas.low_le c.Θ) (And.intro (D.shtukas.majorant_le c.Θ) (D.shtukas.le_majorant c.Θ))
  refine ⟨2 * A, by positivity, (low.and big).mono fun j ⟨low, big⟩ κ pos u U E F div small comes cv large l => ⟨rich, ⟨F, cv, large, rfl⟩, ?_⟩⟩
  generalize D.others F = R at l
  obtain ⟨x, x0, eq⟩ : ∃ x > (0 : ℝ), (κ : ℝ) = 2 * (x * (C * B)) := ⟨κ / (2 * (C * B)), by positivity, by field_simp⟩
  have base : D.slow.AtMost D.footed.size E 0 := (D.slight (comes.sup D.footed.comes_size)).mono (sup_le_sup (sub_zero E).le D.footed.size_nonneg)
  refine ⟨max (1 - x) (1 / 2), ⟨by positivity, max_lt (by simpa) one_half_lt_one⟩, j, ((D.excessTendstoZero_comp_projection ((low _ (by positivity) u div small).add
    ((((le j).late _).trans (big.smul C0.le)).smul x0.le))).add (base.late _)).mono (.of_forall fun k p => le_max_of_le_left ?_)⟩
  have more := mul_le_mul_of_nonneg_right (le_max_left (1 - x) (1 / 2)) (c.Θ.Q_nonneg D.χ j (D.pr p))
  have : D.pole (c.γ k) p = c.Θ.Q D.χ j (D.pr p) - c.Θ.div D.χ j k (D.pr p) := by simp [pole, Polytopes.hull, c.terms]
  replace l := l p
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Function.comp, LinearMap.funLeft_apply, smul_eq_mul, this, show (κ : ℝ) / (2 * A) * A = κ / 2 by field_simp] at l ⊢
  rw [eq] at l ⊢; linarith

variable {D} in
theorem Keeps.mono {I : Type} {l : Filter I} {R R' u γ g 𝓐 e₀ A φ term δ B 𝓢 Φ} (h : D.Keeps (A := A) R γ g 𝓐 e₀ l φ term δ B 𝓢 Φ) (pos : 0 ≤ γ) (comes : D.footed.Comes u) (le : R' ≤ R + u) :
    D.Keeps R' γ g 𝓐 e₀ l φ term δ B 𝓢 Φ := { h with
  steps t a ρ b ρ' e l v k s m :=
    have z : 0 ≤ (ρ' - ρ + γ : ℝ) := add_nonneg (sub_nonneg.2 (mod_cast l)) pos
    h.steps t a ρ b ρ' e l _ ((comes.smul z).add k) s ⟨Compare.mem_sections_of_le₂ (by grw [le, smul_add, add_assoc]) m.1, m.2⟩ }

variable {D} {𝒱 : Filter M} {g : M → c.𝔾} {g₁ : Blur.Diagonal.Label n}

theorem cauchy_origins (lim : Tendsto (g · |>.1) 𝒱 (𝓝 g₁.1)) :
    D.total.ExcessTendstoZero (legs D.χ) (𝒱 ×ˢ 𝒱) (fun m p => (D.χ p).G ((g m.1).1 • (c.γ 0).1 - (g m.2).1 • (c.γ 0).1)) 0 := fun V big => by
  obtain ⟨⟨θ, sways⟩, j, le⟩ := And.intro D.sways (c.Θ.le_div D.χ).exists
  have unit (φ) : IsConvex fun p => (D.χ p).G φ := Divisors.unit_mem (D.shtukas.units.unit φ)
  have cv := Divisors.sup_mem (Divisors.add_mem (Divisors.smul_mem zero_le_two (c.Θ.isHull D.shtukas.units j (γ := c.Θ.γ 0)).convex) (unit (g₁.1 • θ.1 - c.Θ.γ 0))) IsConvex.zero
  obtain ⟨t, t0, small⟩ := (((big.smul one_half_pos).eventually_smul cv).and self_mem_nhdsWithin).exists.imp fun _ => And.symm
  have each (k : ℝ) : ∀ᶠ m in 𝒱, ∀ p, Blur.Hodge.IsGeneric (D.χ p) →
      0 ≤ 2 * c.Θ.Q D.χ j p + (D.χ p).G (g₁.1 • θ.1 - c.Θ.γ 0) + k * ((D.χ p).G ((g m).1 • (c.γ 0).1) - (D.χ p).G (g₁.1 • (c.γ 0).1)) := by
    filter_upwards [(inv_mul_cancel g₁.1 ▸ lim.const_mul g₁.1⁻¹).eventually (sways k)] with m mem p gen
    replace mem := smul_mem_thetas g₁.2.2 (mem (by simp [g₁.2.2, Blur.True.absDet_special _ (c.le (g m).2)]))
    have eq := G_sub gen mem (c.Θ.mem 0)
    conv_lhs at eq => rw [smul_add, smul_comm, smul_sub, smul_smul, mul_inv_cancel_left, map_add, map_smul _ k, map_sub, smul_eq_mul]
    rw [map_sub]; linarith [mem.1.divisor_nonneg (D.χ p), le 0 p gen]
  filter_upwards [(each (-(2 / t))).prod_mk (each (2 / t))] with m ⟨first, second⟩
  refine (D.shtukas.atMost (unit ((g m.1).1 • (c.γ 0).1 - (g m.2).1 • (c.γ 0).1)).isDivisor (IsConvex.isDivisor (Divisors.smul_mem (le_of_lt t0) cv)) (fun p gen => ?_)
    (big.smul one_half_pos)).mp (.of_forall fun N k => ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left ..) (le_of_lt t0))
    have := mul_nonneg (le_of_lt t0) (add_nonneg (first p gen) (second p gen))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub, mul_add t, neg_mul, mul_neg, ← mul_assoc t (2 / t), mul_div_cancel₀ _ (ne_of_gt t0)] at this ⊢
    linarith
  have key (v x a : ℝ) {b : ℝ} (z : 0 ≤ b) : 1 / 2 * v + x - max (a - b) 0 + (1 / 2 * v - b) ≤ v + x - max (a - 0) 0 := by clear * - z; grind
  exact (k.add small).mono fun p => key _ _ _ (mul_nonneg (le_of_lt t0) (le_max_right ..))

theorem cauchy (lim : Tendsto (g · |>.1) 𝒱 (𝓝 g₁.1)) {V} (big : D.slow.IsBig V) (κ : ℚ) (t : ℝ) : ∀ᶠ m₀ in 𝒱, ∀ᶠ k in atTop, ∀ᶠ m in 𝒱, ∀ j ≥ k,
    ∃ N : ℝ, D.slow.Effective (V + N • D.footed.size - |t • D.tilt κ j (g m) - t • D.tilt κ k (g m₀)|) := by
  have origins := (D.cauchy_origins lim).sup ((D.cauchy_origins lim).comp (f := Prod.swap) tendsto_prod_swap :)
  filter_upwards [(tendsto_prodAssoc_symm.eventually (D.excessTendstoZero_comp_projection (((origins.comp tendsto_fst).add
    (((D.shtukas.cauchy c.Θ (one_mem _)).comp tendsto_snd).smul (abs_nonneg (κ : ℝ)))).smul (abs_nonneg t)) big)).curry] with m₀ all
  obtain ⟨a, first, b, second, all⟩ := eventually_prod_iff.1 all
  refine (eventually_comap.1 second).mono fun k y => first.mono fun m x j l => (all x (y (k, j) rfl)).exists.imp fun N e => e.mono fun p => sub_le_sub_left (le_max_of_le_left ?_) _
  have key (o a b x y : ℝ) : |t * (κ * (o - a) - (o - x)) - t * (κ * (o - b) - (o - y))| ≤ |t| * (max (y - x) (x - y) + |(κ : ℝ)| * |a - b|) := by
    rw [← neg_sub y x, ← abs_eq_max_neg, ← abs_mul, ← abs_neg]; grw [← abs_add_le, ← abs_mul]; exact le_of_eq (congrArg _ (by ring))
  simpa [pole, max_eq_right l, c.terms, Equiv.prodAssoc, mul_add] using key ..

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
