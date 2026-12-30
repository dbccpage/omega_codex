import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter Orders
open scoped NNReal Pointwise

variable {K Φ P Arr B J I E : Type} [OpField K] [OpField Φ] [Consts K Φ] {S : Surface K Φ P} {r : ℕ} {D₀ : S.Excess} {f : P → ℝ} {c C : ℝ≥0} {Q : Set Site} {ε : ℝ}

abbrev Sheet.unit (B : Sheet S r D₀) (t : ℝ≥0) (p : 0 < t) : Sheet S r D₀ := ⟨Words.unit B.V t, B.N, B.φ, { B.rows with
  u := t * B.rows.u
  pos := mul_pos p B.rows.pos
  large m := le_trans (by rw [mul_assoc, mul_div_assoc, ENNReal.ofReal_mul t.coe_nonneg, ENNReal.ofReal_coe_nnreal]) (mul_le_mul_right (B.rows.large m) t)
  small m := (mul_le_mul_right (B.rows.small m) t).trans (by rw [mul_assoc, mul_div_assoc (t : ℝ), ENNReal.ofReal_mul t.coe_nonneg, ENNReal.ofReal_coe_nnreal]) }⟩

namespace Reference

variable (ρ : Reference S r D₀)

abbrev scaled (a : ℕ) := ρ.sheet.unit ((a + 1) ^ 2)⁻¹ (by positivity)

abbrev lat (a : ℕ) : Lat ρ.cross.degrees := (ρ.cross.thin (ρ.scaled a).rows.bundle (zero_mem _)).lat (a + 1) (a + 1)

theorem area_eq (a : ℕ) : (a + 1 : ℕ) * ((a + 1 : ℕ) * (ρ.scaled a).rows.u) = ρ.rows.u := by
  change _ * (_ * (_ * ρ.rows.u)) = _
  push_cast; field_simp

theorem eventually_len (p : 0 < ε) : ∀ᶠ a in atTop, (ρ.lat a).base.space.len ∈ Set.Icc (ρ.cross.width * ρ.rows.u) ((ρ.cross.width + ε) * ρ.rows.u) := by
  refine ((tendsto_add_atTop_nat 1).eventually (ρ.cross.eventually_box (r := r) (D₀ := D₀) p)).mono fun a box => ⟨(ENNReal.ofReal_le_iff_le_toReal (ρ.lat a).base.finite).1 ?_,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (add_nonneg ρ.wide p.le) ρ.rows.pos.le) ?_⟩
  · change _ ≤ length _ (ρ.lat a).hi (ρ.lat a).lo
    have := ρ.cross.area_le (b := a + 1) (m := a + 1) (ρ.scaled a).rows.bundle isRing_bot.tame (Subring.one_mem _) (zero_mem _)
    have bot (Z) : (ρ.scaled a).rows.bundle.mul (⊥ : Subring Φ) Z = Z := (times_le.2 fun _ m => bot_le (a := subspaceStabilizer₂ _ Z) m).antisymm (le_times (Subring.one_mem _))
    rwa [bot, bot, mul_comm _ ρ.cross.width, mul_assoc, ρ.area_eq, ← Cross.Thin.hi_lat] at this
  · change length _ (ρ.lat a).hi (ρ.lat a).lo ≤ _
    rw [Cross.Thin.hi_lat, ← ρ.area_eq a]; exact box _ le_rfl (ρ.scaled a).rows.bundle 0 (zero_mem _)

theorem exists_tendsto [Serves K Φ] {𝒩} (kills : ρ.cross.Kills r D₀ 𝒩) : ∃ m, Tendsto ρ.lat atTop (Lat.deep _ {A | ρ.cross.degrees.IsTame A} 𝒩 m ⊓ ρ.cross.boxed r D₀ ρ.rows.u) := by
  have deep : Lat.IsDeep atTop ρ.lat _ := isDeep (fun _ => zero_mem _) _ (tendsto_add_atTop_nat 1) (.of_forall fun a => ⟨le_rfl, (ρ.area_eq a).le⟩)
  refine deep.bounded.imp fun m size => tendsto_inf.2 ⟨(Lat.tendsto_deep fun _ => id).2 ⟨deep, size.mono fun a h => ⟨h, fun x i => (kills x i (a + 1) (a + 1)).imp fun _ l =>
    (Cross.Thin.hi_lat _).trans_le (l (ρ.scaled a) 0 (zero_mem _))⟩⟩, fun _ e => ?_⟩
  obtain ⟨n, h⟩ := Cross.eventually_boxed.1 e
  exact (eventually_ge_atTop n).mono fun a l => @h (ρ.lat a) (ρ.scaled a).rows 0 (a + 1) (a + 1) (by omega) (ρ.area_eq a).le
    ⟨zero_mem _, le_rfl, Gauge.eq_zero _ (Cross.Thin.hi_lat _).le, Gauge.eq_zero _ le_rfl⟩

end Reference

theorem Cross.eventually_len (X : Cross S f) (wide : 0 ≤ X.width) (p : 0 < ε) (a) : ∀ᶠ W in X.boxed r D₀ a, W.base.space.len ≤ (X.width + ε) * a :=
  eventually_boxed.2 <| (eventually_atTop.1 (X.eventually_box (r := r) (D₀ := D₀) p)).imp fun _ box W B G b m l area h => by
    have := B.pos
    grw [← area]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (?_ : length _ W.hi W.lo ≤ _) (box b l m h.le B.bundle G h.flat))
    exact (Tiles.le_of_null h.hi).trans ((Gauge.triangle _ _ (X.bot (sheet B) b m G) _).trans_eq ((congrArg _ h.lo).trans (add_zero _)))

abbrev _root_.FormsAsCovers.Summit.Far.Words.Letters.chart {Λ Λ' : Degrees K Φ} (F : Letters Arr I E Λ Q) (t : Λ'.IsTame F.ring) {arrow : Arr → Φ}
    (h : ∀ a, arrow a = F.arrow a ∧ arrow a ∈ F.ring ∨ (∃ c, arrow a ∈ Λ'.sec c) ∧ Lies ∅ (arrow a)) : Letters Arr I E Λ' Q := { F with
  isRing := { F.isRing with tame := t }
  arrow
  central a := (h a).imp_left And.right
  comm i a := (h a).elim (·.1 ▸ F.comm i a) fun k => ((lies_move _ k.2).apart (Nominal.lies _) (by simp)).commute.symm }

variable [Serves K Φ] (Λ : ℕ → Degrees K Φ) (ρ : ℕ → Reference S r D₀) {g : ℕ → P → ℝ} (X : ∀ j, Cross S (g j)) (𝒩 : Set Φ) (ring : Subring Φ) (arrow₀ arrow : ℕ → ℕ → Arr → Φ) (R₀ R : ℕ → Rule Arr B)

variable (c C) in
structure AreSimple : Prop where
  bounded (n : ℕ) : (R n).Bounded C
  nil (j : ℕ) : ∀ x ∈ 𝒩, Lies ∅ x ∧ ∃ c, x ∈ (Λ j).sec c
  simple (k : ℕ) (a : ℝ) : ∀ η > 0, ∀ᶠ n in atTop, ∀ ⦃j G 𝓐⦄ ⦃L : Layout G Arr B⦄ (σ : Setup (Λ j) L), σ.frame = ring → σ.arrow = arrow n j → (∀ A ∈ 𝓐, (Λ j).IsTame (A : Subring Φ)) →
    (ring ∈ 𝓐 ∧ ∀ s : Finset ℕ, s.sup σ.ring ∈ 𝓐) → ∀ m, ∀ᶠ W in Lat.deep _ 𝓐 𝒩 m, W.base.space.len ≤ a → σ.Simple (R n) η c C k W

variable (C) in
def AreTied : Prop := ∀ η > 0, ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ (t₀ : (ρ j).cross.degrees.IsTame ring) (t : (X j).degrees.IsTame ring), ∀ᶠ k in atTop, ∃ 𝓐,
  Bounded ring (FreeRing.lift (arrow₀ n j) '' 𝓐) (ρ j).cross.degrees ∧ 𝓐.EqOn (FreeRing.lift (arrow₀ n j)) (FreeRing.lift (arrow n j)) ∧
    ∀ᶠ l in atTop, ∀ᶠ m in atTop, ∀ (W₀ : (ρ j).cross.Mean r k l D₀ 4) (W : (X j).Mean r k m D₀ 4),
      letI Z₀ := W₀.lat.ops t₀ (arrow₀ n j); letI Z := W.lat.ops t (arrow n j); (R₀ n).PreserveApproximateGraphs (R n) 𝓐 C η ((R₀ n).len Z₀) ((R n).len Z) Z₀.type Z.type

variable (c) in
def Dominated (π : Fin 3 ↪ B) : Prop := ∀ ⦃J I E : Type⦄ ⦃Q⦄ (count b) (F : ℕ → ∀ j, Letters Arr I E (ρ j).cross.degrees Q) (o : I),
  (∀ n j, (F n j).ring = ring ∧ (F n j).arrow = arrow₀ n j ∧ (F n j).letter (.inl o) = 1) → ∀ 𝒰 : Ultrafilter ((ℕ × ℕ) × ℕ), 𝒰.toFilter ≤ (atTop.curry atTop).curry atTop →
  ∀ μ > 0, (∀ᶠ x : (ℕ × ℕ) × ℕ in 𝒰, μ ≤ (ρ x.1.2).cross.width) → ∀ ⦃𝒲⦄, Case.IsLimit (J := J) c count b (some ∘ π)
    (.map (fun x : (ℕ × ℕ) × ℕ => ⟨_, F x.1.1 x.1.2, R₀ x.1.1, (ρ x.1.2).lat x.2, 0, fun _ => zero_mem _, fun _ _ _ => .zero_left _⟩) 𝒰) 𝒲 → ∀ l : Site,
      Dominates (meanRank (𝒲.map (.comap (.op <| .own ·)))) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ {z | z.1 ∈ ({0, 1} : Set _)})) l (1, ·) (0, ·)

structure AreReached : Prop where
  one (j : ℕ) : (ρ j).rows.u = 1
  reaches (j : ℕ) : ∃ e Γ γ, (ρ j).Reaches (X j) Γ (S.dot e (g j)) 1 ∧ (X j).Carries Γ e ∧ (X j).Equation γ
  narrow : ∃ w, ∀ j, (X j).width ≤ w

end FormsAsCovers.Summit.Far.Boxes
