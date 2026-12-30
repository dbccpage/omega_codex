import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.TwoWidths

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Values Filter Topology MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] {Z : Flow} {w M : ℕ} {b γ η θ δ H : ℝ} {k r : ℝ → ℝ}

def ends (M : ℕ) (X : ℕ → L.Sub Unit) (i : ℕ) : L.Sub Unit := if i = 0 then ⊤ else if i < M then X i else ⊥

theorem Board.IsSlope.exists_flag (s : Board.IsSlope b k r) (p : 0 < γ) (l : 3 ≤ M) (e : M * γ = 2 * b) {X : ℕ → L.Sub Unit} (anti : AntitoneOn X (Iio M))
    (big : ∀ i < M, r (-b + (i + 1) * γ) - 2 * b ≤ rk (X i)) :
    ∃ V : L.SubspaceFlag, V.LawSupportedIn (Icc (-b) b) ∧ -(3 * γ + 4 * b ^ 2) ≤ V.mean ∧ ∀ t, V t = ends M X ⌈(t + b) / γ⌉₊ := by
  have a : Antitone (ends M X) := fun i j l => by unfold ends; split_ifs <;> first | lia | exact anti ‹_› ‹_› l | simp
  have top : ends M X ⌈(-b + b) / γ⌉₊ = ⊤ := by simp [ends]
  have bot : ends M X ⌈(b + b) / γ⌉₊ = ⊥ := by rw [← two_mul, ← e]; simp [ends, p.ne', show M ≠ 0 by lia]
  obtain ⟨V, eq⟩ : ∃ V : L.SubspaceFlag, ∀ t, V t = ends M X ⌈(t + b) / γ⌉₊ := by
    refine ⟨ofSteps (fun t => ends M X ⌈(t + b) / γ⌉₊) (.of_bounded (fun _ _ l => a (by gcongr)) top bot) fun t => tendsto_const_nhds.congr' ?_, fun _ => rfl⟩
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_iff_lt_add.2 ((lt_div_iff₀ p).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one ((t + b) / γ)))))] with u m
    rw [← Int.ceil_toNat, ← Int.ceil_toNat, (Int.ceil_eq_iff (a := (u + b) / γ)).2 ⟨(lt_div_iff₀ p).2 (sub_lt_iff_lt_add.1 m.1),
      le_trans (by grw [m.2]) (Int.le_ceil _)⟩]
  have sc : V.LawSupportedIn (Icc (-b) b) := lawSupportedIn_Icc_iff.2 ⟨(eq _).trans top, fun _ l => bot_unique ((V.step_le l.le).trans_eq ((eq _).trans bot))⟩
  refine ⟨V, sc, ?_, eq⟩
  have mem {i} (l : i < M) : -b + i * γ ∈ Ico (-b) b := ⟨le_add_of_nonneg_right (by positivity), by nlinarith [show (i : ℝ) < M from mod_cast l]⟩
  have key i (l : i + 2 < M) : k (-b + (2 : ℕ) * γ) - k (-b + (i + 2 : ℕ) * γ) - i * γ * (2 * b) ≤ surplus V (-b) - surplus V (-b + i * γ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have u := le_surplus_sub V (by push_cast; linarith : -b + i * γ ≤ -b + (i + 1 : ℕ) * γ)
      rw [eq, neg_add_cancel_comm, mul_div_cancel_right₀ _ p.ne', Nat.ceil_natCast, ends, ite_eq_right (by lia), ite_eq_left (by lia)] at u
      have v := s.le _ (mem (i := i + 2) (by lia)) _ (mem l)
      have x := mul_le_mul_of_nonneg_left (big (i + 1) (by lia)) p.le
      rw [← Nat.cast_add_one] at x
      have := ih (by lia); push_cast [add_assoc] at *; linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
  have x := key n (by lia)
  grw [surplus_of_le (sc.mono Icc_subset_Ici_self), ← surplus_nonneg, ← (s.bounds _ (mem (i := 2) (by lia))).1, (s.bounds _ (mem (by lia))).2] at x
  have b0 : 0 < 2 * b := e ▸ by positivity
  push_cast at e x; linarith [mul_pos p b0, congrArg (· * (2 * b)) e]

theorem Board.IsSlope.exists_good (s : Board.IsSlope b k r) (p : 0 < η) (n : 0 < M) (c : ℝ) :
    ∃ τ, c ≤ τ - 3 * η ∧ τ + η < c + 5 * M * η ∧ r (τ - 3 * η) - r (τ + η) ≤ (M : ℝ)⁻¹ := by
  obtain ⟨i, m, l⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 n.ne') (g := fun _ => (M : ℝ)⁻¹) <|
    (Finset.sum_range_sub' (fun i => r (c + 5 * i * η)) M).trans_le (by simp [n.ne']; linarith [(s.mem c).2, (s.mem (c + 5 * M * η)).1])
  refine ⟨c + 5 * i * η + 3 * η, by simp; positivity, by nlinarith [show (i : ℝ) + 1 ≤ M from mod_cast Finset.mem_range.1 m], le_trans ?_ l⟩
  rw [add_sub_cancel_right]; exact sub_le_sub_left (s.anti (by push_cast; linarith)) _

namespace Board.Fits
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {C : Motives.Curve D Z} {B : Board L Z} (h : B.Fits C) (E : Widening L w)

def Near (w : ℕ) (δ θ τ : ℝ) (X : L.Sub Unit) : Prop := ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (z : ι → Z) (ξ ε : ℝ),
  (h.back one_pos).Sees ξ δ α (B.μ • B.load ξ ε) (fun g ω => B.markAt (z g * (C.frob ω)⁻¹)) → C.IsLocalizedTestProfile ξ (δ ^ 2 / 4) α →
    (h.back one_pos).cost ≤ δ ^ 4 * (∑ g, mass (α g)) * exp ξ → ∑ g, w * exc X (C.K w (α g) ⊔ B.avg C ξ ε (z g) τ) ≤ θ * ∑ g, mass (α g)

structure IsStep (δ θ H τ : ℝ) (X₁ X : L.Sub Unit) : Prop where
  small : Bdl X₁ ∧ ht X₁ ≤ H ∧ E.IsThinOnCovers C 1 (rk X₁ + θ) X₁
  large : Bdl X ∧ ht X ≤ H ∧ E.IsThinOnCovers C w (rk X + θ) X
  rk_le : rk X ≤ rk X₁ + θ
  dom : E.Dom X₁
  le : E.e X₁ ≤ X
  made {P : L.Sub Unit → Prop} : IsLat P → (∀ X, On E.S X → P X) → (∀ i, (B.mark i).In P) → P X
  near : h.Near w δ θ τ X

include h in
theorem avg_levels_mem_Icc (ξ ε z) : (B.avg C ξ ε z).LawSupportedIn (Icc ((B.μ • B.load ξ ε).degree * -B.β) ((B.μ • B.load ξ ε).degree * B.β)) :=
  (h.isAvg ..).average_lawSupportedIn (.of_forall fun _ => (B.markAt_lawSupportedIn_and_mean_zero _).1)

variable {E}

theorem exists_flags (s : E.Suits C) (on : ∀ i, (B.mark i).In (On E.W ·)) (sub : Subadditive C) (big : 2 * B.N * B.price C < η * H / 2) (H0 : 0 ≤ H)
    (l : 3 ≤ M) (e : M * (5 * M * η) = 2 * B.top) (hδ : 3000 * δ ≤ η * (2 * B.top)) (hθ : (M : ℝ)⁻¹ + 2 * B.top ≤ θ) :
    ∃ V₁ V : L.SubspaceFlag, (∀ y ∈ [V₁, V], y.LawSupportedIn (Icc (-B.top) B.top) ∧ -(3 * (5 * M * η) + 4 * B.top ^ 2) ≤ y.mean) ∧
      ∀ τ, h.IsStep E δ θ H (τ - η) (V₁ τ) (V τ) := by
  have ⟨t0, t1⟩ := And.intro B.top_pos B.top_lt
  have M3 : (3 : ℝ) ≤ M := mod_cast l
  have γ0 : 0 < 5 * M * η := pos_of_mul_pos_right (e ▸ by positivity) M.cast_nonneg
  have η0 : 0 < η := pos_of_mul_pos_right γ0 (by positivity)
  have θ0 : 0 ≤ θ := le_trans (by positivity) hθ
  have η1 : η ≤ B.top := by nlinarith
  obtain ⟨r, slope⟩ := h.exists_slope
  obtain ⟨X₁, a₁, k₁⟩ := h.exists_span sub one_pos big ⟨η0, η1⟩
  obtain ⟨X, a, k⟩ := h.exists_span sub E.pos big ⟨η0, η1⟩
  choose τ lo hi good using fun i : ℕ => slope.exists_good (M := M) η0 (by lia) (-B.top + i * (5 * M * η))
  generalize 5 * M * η = γ at *
  have left i : -B.top ≤ τ i - 3 * η := (le_add_of_nonneg_right (by positivity)).trans (lo i)
  have right {i} (l : i < M) : τ i + η < B.top := by nlinarith [hi i, show (i : ℝ) + 1 ≤ M from mod_cast l]
  have mem {i} (l : i < M) : τ i ∈ Ico (-B.top) B.top := ⟨by linarith [left i], by linarith [right l]⟩
  have mono : Monotone τ := monotone_nat_of_le_succ fun i => by have := lo (i + 1); push_cast at this; linarith [hi i]
  replace k₁ {i} (l : i < M) := k₁ _ (mem l).1 (right l)
  replace k {i} (l : i < M) := k _ (mem l).1 (right l)
  have rank {i} {x : ℝ} (l : i < M) (u : (1 - 2 * B.top) * (B.count (C.K 1) 1 (τ i) - B.count (C.K 1) 1 (τ i + η)) ≤ η * x) :
      r (τ i + η) - 2 * B.top ≤ x := by
    grw [← show η * r (τ i + η) ≤ B.count (C.K 1) 1 (τ i) - B.count (C.K 1) 1 (τ i + η) by
      linarith [slope.le _ ⟨by linarith [left i], right l⟩ _ (mem l)], mul_left_comm] at u
    exacts [by nlinarith [le_of_mul_le_mul_left u η0, (slope.mem (τ i + η)).2], by linarith]
  have r₁ {i} (l : i < M) := rank l (k₁ l).2.2
  have r₂ {i} (l : i < M) := (rank l (k l).2.2).trans (rk_mono (le_sup_left (b := E.e (X₁ (τ i)))))
  have dom {i} (l : i < M) := s.dom on (k₁ l).1
  have next (i : ℕ) := sub_le_sub_right (slope.anti (by linarith [hi i] : τ i + η ≤ -B.top + (i + 1) * γ)) (2 * B.top)
  obtain ⟨V₁, s₁, m₁, e₁⟩ := slope.exists_flag γ0 l e (X := fun i => X₁ (τ i)) (fun i x j y l => a₁ (mem x) (mem y) (mono l)) fun i l => (next i).trans (r₁ l)
  obtain ⟨V, s₂, m₂, e₂⟩ := slope.exists_flag γ0 l e (X := fun i => X (τ i) ⊔ E.e (X₁ (τ i))) (fun i x j y l => sup_le_sup (a (mem x) (mem y) (mono l))
    (inf_eq_left.1 (by rw [← E.map_inf (dom y) (dom x), inf_eq_left.2 (a₁ (mem x) (mem y) (mono l))]))) fun i l => (next i).trans (r₂ l)
  refine ⟨V₁, V, by simpa only [List.forall_mem_cons] using ⟨⟨s₁, m₁⟩, ⟨s₂, m₂⟩, by simp⟩, fun t => ?_⟩
  have le := (div_le_iff₀ γ0).1 (Nat.le_ceil ((t + B.top) / γ))
  have const {n} {N : L.Sub Unit} (o : On E.W N) (c : Neutral N) : Bdl N ∧ ht N ≤ H ∧ E.IsThinOnCovers C n (rk N + θ) N :=
    ⟨c.1, c.2.trans_le H0, (Widening.gaunt_const o).mono (by linarith)⟩
  rw [e₁, e₂]; generalize ⌈(t + B.top) / γ⌉₊ = i at le; unfold ends; split_ifs with z l
  · refine ⟨const (Class.top _) (Class.top _), const (Class.top _) (Class.top _), by linarith, E.lat.top, le_top, fun l _ _ => l.top,
      fun ι _ α x ξ ε sees P _ => (Finset.sum_eq_zero fun g _ => ?_).trans_le (mul_nonneg θ0 P.mass_pos.le)⟩
    have u := (abs_le.1 sees.load).2
    rw [h.top_eq] at u; simp only [z, Nat.cast_zero, Nat.cast_one] at le u
    rw [lawSupportedIn_Ici_iff.1 ((h.avg_levels_mem_Icc ..).mono fun _ m => le_trans (by nlinarith [sees.pos, show δ ≤ η by nlinarith]) m.1)]; simp [exc]
  swap
  · exact ⟨const (Class.bot _) (Class.bot _), const (Class.bot _) (Class.bot _), by linarith, E.lat.bot, by simp, fun l _ _ => l.bot,
      fun ι _ α x ξ ε _ P _ => by simpa [exc] using mul_nonneg θ0 P.mass_pos.le⟩
  have ⟨x₁, h₁, _⟩ := k₁ l; have ⟨x, h₂, _⟩ := k l
  replace h₁ : ht (X₁ (τ i)) ≤ H / 2 := le_of_mul_le_mul_left (by linarith) η0
  replace h₂ : ht (X (τ i)) ≤ H / 2 := le_of_mul_le_mul_left (by linarith) η0
  have ⟨g₁, g⟩ := x.gaunt h s on slope η0 x₁ (by linarith [left i]) (mem l).2
  have ⟨b₁, c₁⟩ := E.isBundleMapAndHeightLe (dom l) (x₁.bundle_of_span h one_pos)
  have b := Bdl.sup (x.bundle_of_span h E.pos) b₁
  have gap : r (τ i - 2 * η) ≤ r (τ i + η) - 2 * B.top + θ := by linarith [good i, slope.anti (by linarith : τ i - 3 * η ≤ τ i - 2 * η)]
  refine ⟨⟨x₁.bundle_of_span h one_pos, by linarith, g₁.mono (by linarith [r₁ l])⟩, ⟨b, by linarith [ht_sup_le (x.bundle_of_span h E.pos) b₁], g.mono (by linarith [r₂ l])⟩,
    le_of_forall_pos_le_add fun ε p => ?_, dom l, le_sup_right,
    fun l k m => l.sup (x.mem l m fun _ => k _ (s.sites ▸ C.on_K ..)) (s.made on x₁ l k m), fun ι _ α y ξ ε sees P cost => ?_⟩
  · obtain ⟨q, u, v⟩ := ((rk_le_far C E.pos b p).and (far_le E.pos (g Z ⟨.id Z, Function.surjective_id, fun _ => rfl⟩ C s fun _ _ => rfl))).exists
    linarith [r₁ l]
  refine le_trans ?_ <| (((x.under h E.pos (mem l)).sup (x₁.widen h s on (mem l)).2).near h s on slope η0 b (left i) (mem l).2 sees P cost).trans <|
    mul_le_mul_of_nonneg_right ?_ P.mass_pos.le
  · gcongr; linarith [lo i]
  linarith [good i, slope.anti (by linarith : τ i ≤ τ i + η), (div_le_iff₀' η0).2 hδ]

end Board.Fits
end FiniteCoverTheory.Converse.Global
