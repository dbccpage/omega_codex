import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LiftedSolutions

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Boxes (Faithful isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped ENNReal NNReal

variable {P P₀ I J ι α K Ψ : Type} [Divisors P] [Divisors P₀] [Fintype ι] {d d₀ n e : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {B : Diagonal.Base X}
  {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H L a b D : P → ℝ} {l : Filter I} {t : ℝ}
  {H₀ : (Summit.convex P₀).Convex} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ} {π : Lined ι X₀ X} {δ : π.link.Lowering κ.S Λ} {g : Deg H₀}
local notation "𝔤" => ParametrisedFamilies.gauge _

theorem rule_comm {S : Pairing X} (p q : S.Rule) {T : Set Site} (a : p.RuleLiesOnSites T) (b : q.RuleLiesOnSites Tᶜ) : p * q = q * p := by
  change Rule.mk .. = Rule.mk ..
  congr 1
  exacts [Units.ext (a.σ.1.apart b.σ.1 disjoint_compl_right).commute, Units.ext (a.σ.2.apart b.σ.2 disjoint_compl_right).commute, Set.union_comm ..]

theorem HasScripts.exists_finds [Fintype J] [Nonempty J] {const A} (h : HasScripts π δ κ.C B const n g A H) (cv : IsConvex H) (large : IsLarge H) {𝓓 : Deep B H l}
    {Z : ∀ i, (P → ℝ) → (𝓓.A i).Sub} {F : J → I → P → ℝ} (keeps : ∀ i ⦃D D'⦄, ∀ s ∈ secs X (D' - D), Z i D ≤ (Z i D').comap ((𝓓.A i).y (Seeds.raise s)))
    (rows : ∀ τ, ∃ m ω, Tendsto ω (𝓝 0) (𝓝 0) ∧ ∀ j, 𝓓.Rows wide τ m ω (Subquotient₃.family 𝓓 Z (F j))) {ε : ℝ≥0} (pos : 0 < ε) :
    ∃ ζ > 0, ∀ ν > 0, ∀ᶠ t in atTop, ∀ f : ScaledKernel κ t, (∀ i, Contracts (f.scene (𝓓.A i))) → ∀ ⦃O : Set Site⦄, O.Countable → ∃ T ⊆ .range TestsBoundedBy.odd \ O, T.Countable ∧
      ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (list : Option α → Terms X₀ X) (a : ℝ), ∃ μ > (0 : ℝ), ∀ θ > 0, ∃ s : Script list δ n (t • g) H,
        (s.a = a ∧ μ ≤ s.b.n * ‖s.b.e‖ ∧ ∀ v, μ ≤ ‖s.b.act v v 1‖) ∧ s.Fits (t • A) ∧ s.IsTied const θ ∧ s.q.RuleLiesOnSites T ∧ κ.C.Slight ν s.q.B ∧
          ∀ᶠ i in l, ∀ j, ∀ r : κ.S.Rule, r.RuleLiesOnSites Tᶜ → κ.C.Slight ζ r.B → s.Finds (f.scene (𝓓.A i)) (s.q * r) (Z i (F j i)) (Z i (F j i + (s.a / t) • H)) ε := by
  obtain ⟨k, k0, h⟩ := h
  obtain ⟨m, ω, lim, each⟩ := rows (k + 1)
  have third : 0 < (ε / 3 : ℝ≥0∞) := ENNReal.div_pos (ENNReal.coe_ne_zero.2 pos.ne') (by simp)
  obtain ⟨θ, θ0, first⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.ofReal_ne_top (r := m)) third.ne'
  refine (h θ (ENNReal.coe_pos.2 θ0)).imp fun ζ => .imp_right fun h ν p => ?_
  obtain ⟨e, e0, M, fin, h⟩ := h ν p
  have small : Tendsto (e / ·) atTop (𝓝 0) := tendsto_id.const_div_atTop e
  filter_upwards [h, eventually_gt_atTop 0, small.eventually_le_const one_pos,
    (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (lim.comp small)) (.inr fin)).eventually_le_const (lt_of_eq_of_lt (by simp) third)] with t h t0 one second f contracts O count
  obtain ⟨T, sub, few, α, i, j, list, a, μ, μ0, h⟩ := h (isRows_prod fun j => f.isRows (F := F j) t0 cv large keeps fun τ => (rows τ).imp fun _ => .imp fun _ => .imp_right (· j))
    (contracts ·.1) _ third count
  refine ⟨T, sub, few, α, i, j, list, a, μ, μ0, fun _ p => (h _ p).imp fun s ⟨a, b, c, on, slight, finds⟩ => ⟨a, b, c, on, slight, eventually_all.2 fun j => ?_⟩⟩
  have p := div_pos e0 t0
  filter_upwards [finds.curry, (each j).bounded (a := (k, 0)) ⟨⟨k0.le, le_rfl⟩, by simp, by positivity⟩,
    (each j).gap (a := (k, 0)) (b := (k + e / t, 0)) ⟨k0.le, le_rfl⟩ ⟨by simp [p.le], le_rfl⟩ ⟨by simpa, by positivity⟩ ⟨le_rfl, by simp [p.le]⟩ p] with i finds x y r off slight
  replace finds := eventually_top.1 finds j r off slight
  simp only [Subquotient₃.family, zero_smul, add_zero] at x y
  simp only [zero_div, zero_smul, add_zero, add_div, mul_div_cancel_right₀ _ t0.ne', ← rule_comm s.q r on off] at finds
  exact fun v τ undo => (finds v τ undo).imp_right (·.trans (mul_le_mul' le_rfl
    ((add_le_add_three ((mul_le_mul' le_rfl x).trans first.le) ((mul_le_mul' le_rfl y).trans second) le_rfl).trans (ENNReal.add_thirds _).le)))

theorem large_add (h : IsLarge a) (p : 0 ≤ b) : IsLarge (a + b) := h.imp fun _ k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right p) k.1.le)⟩

theorem IsAxial.of_large (h : IsAxial e X L a) (cv : IsConvex b) (large : IsLarge b) : IsAxial e X L (b + (d + e) • L) := by
  refine ⟨⟨h.convex.1, isConvex_add₂ cv (isConvex_nsmul h.convex.1 _)⟩, h.nonneg, large_add large (nsmul_nonneg h.nonneg _), isConvex_congr cv, h.axes, ?_⟩
  obtain ⟨⟨c, c0, grows⟩, t, one, le⟩ := And.intro h.volume ((eventually_ge_atTop 1).and (large.eventually_le h.convex.2)).exists
  refine ⟨c / t ^ d, by positivity, fun n => ?_⟩
  have top := isConvex_add₂ (isConvex_add₂ cv (isConvex_nsmul h.convex.1 (d + e))) (isConvex_nsmul h.convex.1 n)
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity), ← X.vol_smul top (by positivity)]
  refine (grows n).trans (Free.vol_mono X (isConvex_add₂ h.convex.2 (isConvex_nsmul h.convex.1 n)) (isConvex_smul top t) ?_)
  rw [smul_add, smul_add]
  exact add_le_add (le_add_of_le_of_nonneg le (smul_nonneg (by positivity) (nsmul_nonneg h.nonneg _))) (le_smul_of_one_le_left (nsmul_nonneg h.nonneg _) one)

section
variable {A : Native X} {Γ : (P → ℝ) → A.Sub} {ρ : ℝ} (free : Boxes.IsFree A Γ ρ) (M : A.Limit) [Faithful M] (φ : Ψ →+* Module.End M.R M.N) (R : Subring Ψ) {Z : A.Sub}
include free

theorem word_killed (x : IsConvex a ∧ IsLarge a) (y : IsConvex b ∧ IsLarge b) (kills : Γ b ≤ Z) {D'} (p : IsConvex D) (q : IsConvex D') (eq : a + D - b = D') :
    word 𝔤 φ R (M.hull (Γ a) D) ≤ word 𝔤 φ R (M.hull Z D') :=
  (word_hull free M φ R x y p (eq ▸ q)).trans_le (word_mono le_rfl (eq ▸ iSup₂_mono fun _ _ => Submodule.map_mono (M.mono kills)))

theorem word_lattice {z : J → P → ℝ} {O} (x : IsConvex a ∧ IsLarge a) (cv : IsConvex (D + O))
    (kills : ∀ j, (IsConvex (a - z j) ∧ IsLarge (a - z j)) ∧ Γ (a - z j) ≤ Z ∧ IsConvex (D - z j + O)) : word 𝔤 φ R (M.lattice z O (Γ a) Z D) = word 𝔤 φ R (M.hull Z (D + O)) := by
  refine le_antisymm (word_le (Gauge.closed_closure ..) (iSup_le ?_) fun _ m _ => mem_word m) (word_mono le_rfl (le_iSup_of_le .none (by simp)))
  rintro (_ | j)
  exacts [by simpa using le_word, le_word.trans (word_killed free M φ R x (kills j).1 (kills j).2.1 (kills j).2.2 cv (by rw [Option.elim_some]; abel))]

end

variable [Nonempty P₀] [DecidableEq ι] [Fintype α] [DecidableEq α] {list : Option α → Terms X₀ X} (s : Script list δ n g H) (f : ScaledKernel κ t)

theorem Script.tendsto_scaled {a₀} (axial : IsAxial e X L a₀) (big : ∀ E : B.cone, ∃ k : ℕ, E.1 ≤ k • L) (based : IsWide δ f) (t0 : 0 < t)
    (a0 : 0 ≤ s.a) (cv : IsConvex H) (H0 : 0 ≤ H) {A : I → Native X} {Γ : ∀ i, (P → ℝ) → (A i).Sub} {ρ : I → ℝ} {M : ∀ i, (A i).Limit} [∀ i, Faithful (M i)]
    (free : ∀ i, Boxes.IsFree (A i) (Γ i) (ρ i)) (first : IsConvex a ∧ IsLarge a) (killer : 0 ≤ b ∧ IsConvex (L + (2 : ℕ) • b) ∧ ∃ k : ℕ, b ≤ k • L) {N : I → ℕ} (deep : Tendsto N l atTop)
    {m} {Y : ∀ i, Block α → (M i).host.Sub} {Z : ∀ i, (M i).host.Sub} (r) :
    letI W i := s.span (f.scene (M i).host); letI row i (k : Block α) (D : P → ℝ) := (M i).hull (Γ i a) ((k.level * s.a / t) • H + N i • D)
    (∀ᶠ i in l, ρ i * X.vol (a + ((2 * s.a / t) • H + N i • L)) ≤ m ∧ (∀ k ≠ .sub, W i (Y i k) = W i (row i k (L + b))) ∧ W i (row i .main L) ≤ W i (Z i)) →
      Tendsto (fun i => s.unlifted (f.scene (M i).host) (Y i) (row i .top L) (Z i) r) l (𝓝 0) := fun h => by
  replace axial := axial.of_large first.1 first.2
  obtain ⟨b0, room, k, le⟩ := killer
  refine s.tendsto_unlifted f axial big based t0 a0 cv H0 free (b := 0) convex_zero (N := (N · - (d + e))) (E := fun i => (N i - (d + e)) • L)
    (F := fun i => (N i - (d + e)) • L + N i • b) ((tendsto_sub_atTop_nat _).comp deep) (fun i => ⟨⟨le_rfl, nsmul_le_nsmul_left axial.nonneg (Nat.le_succ _)⟩,
      le_add_of_nonneg_right (nsmul_nonneg b0 _), N i - (d + e) + N i * k, by grw [le]; exact le_of_eq (by module)⟩) (m := m) r ?_
  filter_upwards [h, deep.eventually_ge_atTop (2 * (d + e))] with i ⟨size, same, sub⟩ late
  obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_le late
  have less : N i - (d + e) = d + e + j := by omega
  have slow (k : Block α) := isConvex_smul cv (k.level * s.a / t)
  have low := isConvex_nsmul axial.convex.1
  have key (k : Block α) {D E} (c : IsConvex E) (sum : N i • D = (d + e) • L + E) : s.span (f.scene (M i).host) ((M i).hull (Γ i a) ((k.level * s.a / t) • H + N i • D)) =
      s.span (f.scene (M i).host) ((M i).hull (Γ i (a + (d + e) • L)) (0 + (k.level * s.a / t) • H + E)) := by
    rw [sum]
    exact (word_hull (free i) (M i) _ _ first ⟨axial.convex.2, axial.large⟩ (isConvex_add₂ (slow k) (isConvex_add₂ (low _) c)) (isConvex_congr (isConvex_add₂ (slow k) c))).trans
      (congrArg (fun D => s.span (f.scene (M i).host) ((M i).hull (Γ i (a + (d + e) • L)) D)) (by module))
  have sum : N i • L = (d + e) • L + (N i - (d + e)) • L := by rw [less, eq]; module
  refine ⟨((free i).size_hull (M i) axial.convex.2 axial.large (isConvex_add₂ (isConvex_add₂ convex_zero (slow .top)) (low _))).trans_le (ENNReal.ofReal_le_ofReal (le_of_eq_of_le
    (congrArg (ρ i * X.vol ·) (by rw [sum, Block.level]; module)) size)), fun k ne => (same k ne).trans (key k ?_ (by rw [smul_add, sum, add_assoc])),
    (key .top (low _) sum).le, (key .main (low _) sum).ge.trans sub⟩
  rw [less, eq]; exact isConvex_congr (isConvex_add₂ (isConvex_smul room (d + e + j / 2)) (isConvex_smul axial.convex.1 (j / 2)))

end FormsAsCovers.Summit.Far.Subquotient₃
