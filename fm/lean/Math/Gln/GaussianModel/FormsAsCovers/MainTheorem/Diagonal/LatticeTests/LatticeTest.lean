import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeRoundingExists

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Transport FormsAsCovers.Language Finset Filter Topology
open Infinity.Thickness (Thick)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module ℝ G] [BigLength R]
  {ρ : B →+* Module.End R V} {ρ' : B →+* Module.End R W} {b b' m : ℕ} {N N' : G → Submodule R V} {η δ : ℝ≥0} {E : 𝔸.Mod R} {x y : ℝ} {φ : V →ₗ[R] W}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

def value (t : G →₀ ℝ) (E : 𝔸.Mod R) : ℝ := ∑ a ∈ t.support, t a * E.obj.chi a

variable (𝔸) in
structure Test where
  rich : Rich 𝔸
  t : G →₀ ℝ
  γ : G
  ξ : ℝ → Form 𝒜
  powers : Language.Thick.IsPowers ξ γ
  bound {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (E : 𝔸.Mod R) : Thick ξ E → |value t E| ≤ ‖E‖
  z : Form 𝒜
  irrelevant : ∃ n : ℕ, z.x ^ n ∈ Ideal.span (.range 𝔸.x)

namespace Test

variable (T : Test 𝔸)

variable (ρ) in
structure Acts : Prop where
  unit : Function.Bijective (ρ T.z.x)
  null ⦃δ : ℝ⦄ : 0 < δ → 𝔤 (ρ (T.ξ δ).x).ker ⊥ = 0

variable (ρ) in
def Has (b : ℕ) (N : G → Submodule R V) (η : ℝ≥0) (x : ℝ) : Prop := ∃ (E : 𝔸.Mod R) (f : _), Rounds (ρ := ρ) b N η E f ∧ Thick T.ξ E ∧ |value T.t E - x| ≤ η

variable {T}

theorem Acts.ambient (h : T.Acts ρ) : IsAmbient 𝔸 ρ := .of_form T.z T.irrelevant h.unit

theorem Has.mono (h : T.Has ρ b N η x) (l : b' ≤ b) (k : η ≤ δ) : T.Has ρ b' N δ x := let ⟨E, f, h, t, e⟩ := h; ⟨E, f, h.mono l k, t, e.trans k⟩

theorem Has.congr (h : T.Has ρ b N η x) (l : |x - y| ≤ δ) : T.Has ρ b N (η + δ) y :=
  let ⟨E, f, h, t, e⟩ := h; ⟨E, f, h.mono le_rfl le_self_add, t, (abs_sub_le ..).trans (add_le_add e l)⟩

theorem Has.near (h : T.Has ρ b N η x) (k : ∀ n ≤ b, 𝔤 (N (n • 𝔸.h)) (N' (n • 𝔸.h)) ≤ δ ∧ 𝔤 (N' (n • 𝔸.h)) (N (n • 𝔸.h)) ≤ δ) : T.Has ρ b N' (η + δ) x :=
  let ⟨E, f, h, t, e⟩ := h; ⟨E, f, h.near k, t, e.trans (by simp)⟩

theorem Has.map (h : T.Has ρ b N η x) (c : Commutes ρ ρ' φ) (i : T.Acts ρ') (z : 𝔤 φ.ker ⊥ = 0) : T.Has ρ' b (fun a => (N a).map φ) η x :=
  let ⟨E, _, h, t⟩ := h; ⟨E, _, h.map c i.ambient z, t⟩

theorem Has.isNearlyRegularLattice_of_has (h : T.Has ρ b N η x) (k : Keeps 𝒜 ρ N) : IsNearlyRegularLattice 𝔸 ρ b N (2 ^ (r + 1) * (3 * r + 5) * η) := let ⟨_, _, h, _⟩ := h; h.isNearlyRegularLattice_of_rounds k

variable (T) in
def IsLinear (K : ℝ) (E : 𝔸.Mod R) : Prop := ∀ δ > 0, K * δ < 1 → ‖Tests.Mods.res (T.ξ δ) E‖ ≤ K * δ * ‖E‖

theorem IsLinear.thick {K} (h : T.IsLinear K E) : Thick T.ξ E :=
  have t : Tendsto (K * ·) (𝓝[>] 0) (𝓝 0) := ((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).mono_left nhdsWithin_le_nhds
  squeeze_zero' (.of_forall fun _ => FinPart.norm_nonneg _) ((eventually_mem_nhdsWithin.and (t.eventually_lt_const one_pos)).mono fun δ p => h δ p.1 p.2)
    (by simpa using t.mul_const ‖E‖)

variable [NeZero r] [Algebra ℚ R]

theorem lt_more : b < more r b := by rw [more_def]; exact (exists_rounds r b).choose_spec.1

variable (T b) in
theorem exists_linear : ∃ K ≥ 0, ∀ {R V : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {ρ : B →+* Module.End R V} {N η},
    T.Acts ρ → Keeps 𝒜 ρ N → IsNearlyRegularLattice 𝔸 ρ (more r b) N η → ∃ (E : 𝔸.Mod R) (f : _), Rounds (ρ := ρ) b N (more r b * η) E f ∧ T.IsLinear K E := by
  obtain ⟨c, p, d⟩ := ((eventually_gt_atTop 0).and ((IsAmple.polar (A := T.rich)).eventually T.γ)).exists
  refine ⟨(more r b + 2) * c, by positivity, fun i k h => ?_⟩
  rw [more_def] at h ⊢
  obtain ⟨E, f, o, t⟩ := (exists_rounds r b).choose_spec.2 T.rich i.ambient k h
  generalize (exists_rounds r b).choose = m at *
  refine ⟨E, f, o, fun δ q l => (t (i.null q) (mul_pos q p).le (by nlinarith [mul_nonneg m.cast_nonneg (mul_pos q p).le])
    (by rw [T.powers.deg, mul_smul]; exact d.smul q.le)).trans (by nlinarith [mul_nonneg (mul_pos q p).le E.norm_nonneg])⟩

theorem Acts.exists_has (i : T.Acts ρ) (k : Keeps 𝒜 ρ N) (h : IsNearlyRegularLattice 𝔸 ρ (more r b) N η) : ∃ x, T.Has ρ b N (more r b * η) x :=
  let ⟨E, f, o, t⟩ := (T.exists_linear b).choose_spec.2 i k h; ⟨value T.t E, E, f, o, t.thick, by simp; positivity⟩

variable {U : ℕ → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)] {π : ∀ i, B →+* Module.End R (U i)} {ψ : ∀ i, V →ₗ[R] U i} {K : ℕ → Submodule R V}
  {ε : ℕ → ℝ≥0} {u : ℕ → ℝ}

variable (ρ π ψ K) in
structure IsFlag : Prop where
  top : K 0 = ⊤
  next (i : ℕ) : K (i + 1) = K i ⊓ (ψ i).ker
  commutes (i : ℕ) : Commutes ρ (π i) (ψ i)

theorem Has.sum_eq (h : T.Has ρ (width r) N η x) (F : IsFlag ρ π ψ K) (last : ∀ n ≤ width r, 𝔤 (N (n • 𝔸.h) ⊓ K m) ⊥ ≤ η)
    (s : ∀ i < m, T.Has (π i) ((r + 2) * width r) (fun a => (N a ⊓ K i).map (ψ i)) (ε i) (u i)) :
    |x - ∑ i ∈ range m, u i| ≤ (sumCost r + 1) * (η + ∑ i ∈ range m, (ε i : ℝ)) := by
  obtain ⟨E, f, h, t, e⟩ := h
  have : Nonempty (𝔸.Mod R) := ⟨E⟩
  simp only [Has, exists_and_right] at s
  choose! P o k l using s
  have := h.filter (t := value T.t) (L := (N (width r • 𝔸.h) ⊓ K ·)) (m := m) T.rich T.powers (fun _ _ _ t => by
    simp only [value, ← sum_add_distrib, ← mul_add, chi_additive (𝔸 := 𝔸) (R := R) _ t]) T.bound t (fun i l => ⟨⟨F.commutes i, o i l, by rw [F.next, inf_assoc], by simp⟩, k i l⟩)
    (by simp [F.top]) (last _ le_rfl) fun n l => by
      have e : 𝔤 (N (n • 𝔸.h)) ⊥ = ∑ i ∈ range m, 𝔤 ((N (n • 𝔸.h) ⊓ K i).map (ψ i)) ⊥ + 𝔤 (N (n • 𝔸.h) ⊓ K m) ⊥ := m.rec (by simp [F.top]) fun m e => by
        rw [sum_range_succ, add_assoc, F.next, ← inf_assoc, (𝔤).map_add_ker, e]
      obtain ⟨p, q⟩ := ENNReal.add_ne_top.1 (e ▸ h.finite (l.trans le_width.1))
      rw [dimOf, e, ENNReal.toReal_add p q, ENNReal.toReal_sum (ENNReal.sum_ne_top.1 p)]
      simpa [dimOf] using ENNReal.toReal_le_coe_of_le_coe (last n (l.trans le_width.1))
  have k := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i m => l i (mem_range.1 m))
  rw [sum_sub_distrib] at k
  rw [abs_le] at *
  constructor <;> linarith

theorem isFlag_ker (c : Commutes ρ ρ' φ) : IsFlag ρ (fun _ => ρ') (fun _ => φ) (Nat.rec ⊤ fun _ _ => φ.ker) := ⟨rfl, by rintro (_ | _) <;> simp, fun _ => c⟩

theorem Has.map_eq (h : T.Has ρ (width r) N η x) (c : Commutes ρ ρ' φ) (k : T.Has ρ' ((r + 2) * width r) (fun a => (N a).map φ) δ y)
    (l : ∀ n ≤ width r, 𝔤 (N (n • 𝔸.h) ⊓ φ.ker) ⊥ ≤ η) : |x - y| ≤ (sumCost r + 1) * (η + δ) := by
  simpa using h.sum_eq (m := 1) (u := fun _ => y) (ε := fun _ => δ) (isFlag_ker c) l (by simpa)

theorem Has.unique (h : T.Has ρ (width r) N η x) (k : T.Has ρ ((r + 2) * width r) N δ y) : |x - y| ≤ (sumCost r + 1) * (η + δ) :=
  h.map_eq (φ := .id) (fun _ _ => rfl) (by simpa) (by simp)

variable (r) in
abbrev wider (b : ℕ) : ℕ := b + (r + 2) * width r

variable (r) in
irreducible_def next (b : ℕ) : ℕ := ⌈2 * sumCost r + 3⌉₊ * (more r (wider r b) * (2 ^ (r + 1) * (3 * r + 6)))

theorem le_next : width r ≤ (r + 2) * width r ∧ wider r b < more r (wider r b) ∧ more r (wider r b) ≤ next r b := by
  have := cost_filtration_const_pos (r := r)
  exact ⟨by nlinarith, lt_more, next_def r b ▸ (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))⟩

theorem Acts.has_of (i : T.Acts ρ) (k : Keeps 𝒜 ρ N) (h : IsNearlyRegularLattice 𝔸 ρ (next r b) N (2 ^ (r + 1) * (3 * r + 6) * η))
    (e : ∀ δ ≥ η, ∀ y, T.Has ρ ((r + 2) * width r) N δ y → |y - x| ≤ (sumCost r + 1) * (δ + δ)) : T.Has ρ b N (next r b * η) x := by
  obtain ⟨-, l, m⟩ := le_next (r := r) (b := b)
  obtain ⟨y, o⟩ := i.exists_has k (h.mono m le_rfl)
  have := cost_filtration_const_pos (r := r)
  have k := e _ (by
    rw [← mul_assoc]; exact le_mul_of_one_le_left' (mod_cast Nat.mul_pos (by omega) (by positivity))) y (o.mono le_add_self le_rfl)
  refine (o.congr (δ := ‖y - x‖₊) le_rfl).mono le_self_add (NNReal.coe_le_coe.1 ?_)
  rw [next_def]; push_cast at k ⊢
  grw [Real.norm_eq_abs, k, ← Nat.le_ceil]; exact le_of_eq (by ring)

theorem Acts.has_sum (i : T.Acts ρ) (k : Keeps 𝒜 ρ N) (F : IsFlag ρ π ψ K) (last : ∀ n ≤ next r b, 𝔤 (N (n • 𝔸.h) ⊓ K m) ⊥ ≤ η)
    (s : ∀ i < m, T.Has (π i) (next r b) (fun a => (N a ⊓ K i).map (ψ i)) (ε i) (u i)) (l : ∑ i ∈ range m, ε i ≤ η) :
    T.Has ρ b N (next r b * η) (∑ i ∈ range m, u i) := by
  obtain ⟨w, _, _⟩ := le_next (r := r) (b := b)
  have keeps j : Keeps 𝒜 ρ (N · ⊓ K j) := j.rec (by simpa [F.top]) fun j h => by simpa only [F.next, inf_assoc] using h.ker (F.commutes j)
  have fair j l := (s j l).isNearlyRegularLattice_of_has ((keeps j).map (F.commutes j))
  have chain {f g : ℕ → ℝ≥0∞} (h : ∀ j, f j ≤ f (j + 1) + g j) : f 0 ≤ f m + ∑ j ∈ range m, g j :=
    m.rec (by simp) fun j k => by grw [k, h j, sum_range_succ_comm, add_assoc]
  refine i.has_of k ⟨fun n o => ?_, fun a p q => ?_⟩ fun δ o y h => ((h.mono w le_rfl).sum_eq F (fun n _ => (last n (by grind)).trans (mod_cast o))
    fun j l => (s j l).mono (by grind) le_rfl).trans (by have := cost_filtration_const_pos (r := r); gcongr; exact mod_cast l.trans o)
  · have := chain (f := fun j => 𝔤 (N (n • 𝔸.h) ⊓ K j) ⊥) (g := fun j => 𝔤 ((N (n • 𝔸.h) ⊓ K j).map (ψ j)) ⊥) fun j => by
      rw [F.next, ← inf_assoc, add_comm, (𝔤).map_add_ker]
    rw [F.top, inf_top_eq] at this
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top (last n o), ENNReal.sum_ne_top.2 fun j m => (fair j (mem_range.1 m)).finite o⟩) this
  have := chain (f := fun j => koszulIrregularity (ρ.comp 𝔸.toSpace.ring) ((N · ⊓ K j) ∘ 𝔸.toSpace.deg) a)
    (g := fun j => koszulIrregularity ((π j).comp 𝔸.toSpace.ring) ((fun a => (N a ⊓ K j).map (ψ j)) ∘ 𝔸.toSpace.deg) a) fun j => by
      simp only [F.next, ← inf_assoc]; exact (((keeps j).toSpace 𝔸).koszulIrregularity_map_ker (fun _ => F.commutes j _) a).1
  simp only [F.top, inf_top_eq] at this
  grw [this, ((keeps m).toSpace 𝔸).flaw_le_two_pow_mul (on_rows (P := fun a => 𝔤 (N a ⊓ K m) ⊥ ≤ η) last p q), sum_le_sum fun j m => (fair j (mem_range.1 m)).flaw a p q,
    ← ENNReal.ofNNReal_finsetSum, ← mul_sum, l]
  exact le_of_eq (by push_cast; ring)

theorem Has.push (h : T.Has ρ (next r b) N η x) (k : Keeps 𝒜 ρ N) (c : Commutes ρ ρ' φ) (i : T.Acts ρ') (l : ∀ n ≤ next r b, 𝔤 (N (n • 𝔸.h) ⊓ φ.ker) ⊥ ≤ η) :
    T.Has ρ' b (fun a => (N a).map φ) (next r b * η) x := by
  obtain ⟨w, _, _⟩ := le_next (r := r) (b := b)
  refine i.has_of (k.map c) ⟨fun n o => ne_top_of_le_ne_top ((h.isNearlyRegularLattice_of_has k).finite o) (by simpa using (𝔤).map_le φ _ ⊥), fun a p q => ?_⟩ fun δ o y e =>
    (abs_sub_comm ..).trans_le ((h.mono (by grind) o).map_eq c e fun n _ => (l n (by grind)).trans (mod_cast o))
  exact ((k.toSpace 𝔸).koszulIrregularity_map_ker (fun _ => c _) a).2.trans ((add_le_add ((h.isNearlyRegularLattice_of_has k).flaw a p q)
    (((k.ker c).toSpace 𝔸).flaw_le_two_pow_mul (on_rows (P := fun a => 𝔤 (N a ⊓ φ.ker) ⊥ ≤ η) l p q))).trans_eq (by push_cast; ring))

theorem Has.pull (h : T.Has ρ' (next r b) (fun a => (N a).map φ) η x) (k : Keeps 𝒜 ρ N) (c : Commutes ρ ρ' φ) (i : T.Acts ρ)
    (l : ∀ n ≤ next r b, 𝔤 (N (n • 𝔸.h) ⊓ φ.ker) ⊥ ≤ η) : T.Has ρ b N (next r b * η) x := by
  simpa using i.has_sum (m := 1) (u := fun _ => x) (ε := fun _ => η) k (isFlag_ker c) l (by simpa) (by simp)

end Test

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
