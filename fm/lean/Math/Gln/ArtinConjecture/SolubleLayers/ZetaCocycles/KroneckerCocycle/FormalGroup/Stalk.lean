import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
noncomputable section
open Matrix Filter Topology Set
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.ResidueDiscFormalGroup
set_option linter.unusedSectionVars false
variable {J J' : Type} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
  {L L' : Submodule ℤ (J → ℂ)} {L₁ : Submodule ℤ (J' → ℂ)} {H : Matrix J J ℂ} {θ F G : (J → ℂ) → ℂ} {x y : J → ℂ} {δ : ℂ}

variable (ι L) in
structure Facts : Prop where
  max : ∀ {H θ}, IsPol L H → θ ∈ theta L H → ∃ x ∈ tors L, ∀ y ∈ tors L, ‖ι (normalisedValue H θ y)‖ ≤ ‖ι (normalisedValue H θ x)‖
  unit : ∀ {H S}, IsPol L H → Set.Finite S → S ⊆ tors L → ∃ (m : ℕ) (c : Chart ι L), c.H = (m + 1) • H ∧ S ⊆ c.tube
  inter : ∀ c c' : Chart ι L, c.tube.Nonempty → c'.tube.Nonempty → (c.tube ∩ c'.tube).Nonempty
  fn : ∀ (c : Chart ι L) {G}, IsReg L c.gen G → (∀ x ∈ c.tube, ‖ι (G x)‖ ≤ 1) → c.IsFn G
  fg : ∀ c : Chart ι L, c.ring.FG
  nss : ∀ (c : Chart ι L) {I : Type} (c' : I → Chart ι L), c.gen ⊆ ⋃ i, (c' i).gen → c.tube ⊆ ⋃ i, (c' i).tube →
    ∃ (m : ℕ) (s : Finset I) (g : I → (J → ℂ) → ℂ), (∀ i, IsInt ι L (m • c.H - (c' i).H) (g i)) ∧ c.θ ^ m = ∑ i ∈ s, g i * (c' i).θ
  params : ∃ (c : Chart ι L) (t : J → (J → ℂ) → ℂ), 0 ∈ c.tube ∧ (∀ a, c.IsFn (t a) ∧ t a 0 = 0) ∧
    LinearIndependent ℂ (fun a => fderiv ℂ (t a) 0) ∧ ∀ c' : Chart ι L, c'.gen ⊆ c.gen → c'.tube ⊆ c.tube → 0 ∈ c'.tube →
      ∀ G, c'.IsFn G → ∃ g : J → _, (∀ a, c'.IsFn (g a)) ∧ ∀ z ∈ c'.gen, G z = G 0 + ∑ a, g a z * t a z

variable (ι L) in
class Gd : Prop where
  lat : IsLat L
  all : ∀ L', IsLat L' → tors L' = tors L → Facts ι L'

variable (ι L) in
theorem facts [h : Gd ι L] : Facts ι L := h.all L h.lat rfl

theorem zero_tors : 0 ∈ tors L := mem_tors L.zero_mem

variable (ι) in
theorem exists_tube [Gd ι L] (hx : x ∈ tors L) : ∃ c : Chart ι L, x ∈ c.tube := by
  obtain ⟨c, -⟩ := (facts ι L).params
  obtain ⟨_, c, -, h⟩ := (facts ι L).unit c.pol (finite_singleton x) (by simpa)
  exact ⟨c, h rfl⟩

theorem norm_p : ‖ι p‖ < 1 := by
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem p_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
theorem ne_of_norm (h : ‖ι δ‖ = 1) : δ ≠ 0 := by rintro rfl; simp at h
theorem add_le {a b : ℂ} {r : ℝ} (ha : ‖ι a‖ ≤ r) (hb : ‖ι b‖ ≤ r) : ‖ι (a + b)‖ ≤ r :=
  map_add ι a b ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
theorem sum_le {α : Type} {s : Finset α} {f : α → ℂ} {r : ℝ} (h0 : 0 ≤ r) (h : ∀ i ∈ s, ‖ι (f i)‖ ≤ r) : ‖ι (∑ i ∈ s, f i)‖ ≤ r :=
  Finset.sum_induction f (‖ι ·‖ ≤ r) (fun _ _ => add_le) (by simpa) h
theorem add_lt {a b : ℂ} (ha : ‖ι a‖ < 1) (hb : ‖ι b‖ < 1) : ‖ι (a + b)‖ < 1 := (add_le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt ha hb)
theorem sum_lt {α : Type} {s : Finset α} {f : α → ℂ} (h : ∀ i ∈ s, ‖ι (f i)‖ < 1) : ‖ι (∑ i ∈ s, f i)‖ < 1 :=
  Finset.sum_induction f (‖ι ·‖ < 1) (fun _ _ => add_lt) (by simp) h
theorem mul_le {a b : ℂ} (ha : ‖ι a‖ ≤ 1) : ‖ι (a * b)‖ ≤ ‖ι b‖ := by simpa using mul_le_of_le_one_left (norm_nonneg (ι b)) ha
theorem unit_of_sub {a b : ℂ} (h : ‖ι (a - b)‖ < 1) (hb : ‖ι b‖ = 1) : ‖ι a‖ = 1 := by
  rw [← sub_add_cancel a b, map_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hb ▸ h.ne), hb, max_eq_right h.le]

theorem normalizedValue_fun_mul : normalisedValue H (G * θ) x = G x * normalisedValue H θ x := mul_left_comm _ _ _
theorem shift_fn : shift H y (G * θ) = (fun z => G (z + y)) * shift H y θ := funext fun _ => mul_left_comm _ _ _
theorem normalizedValue_finset_sum {α : Type} (s : Finset α) (f : α → (J → ℂ) → ℂ) : normalisedValue H (∑ i ∈ s, f i) x = ∑ i ∈ s, normalisedValue H (f i) x := by
  simp [normalisedValue, Finset.mul_sum]
theorem int_sum {α : Type} {s : Finset α} {f : α → (J → ℂ) → ℂ} (h : ∀ i ∈ s, IsInt ι L H (f i)) : IsInt ι L H (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsInt.add) ⟨zero_mem _, by simp [normalisedValue]⟩ h

def cpow (c : Chart ι L) (m : ℕ) : Chart ι L := ⟨(m + 1) • c.H, c.θ ^ (m + 1), c.pol.nsmul m.succ_ne_zero, c.int.pow _⟩
@[simp] theorem gen_cpow (c : Chart ι L) (m) : (cpow c m).gen = c.gen := by simp [Chart.gen, cpow]
@[simp] theorem tube_cpow (c : Chart ι L) (m) : (cpow c m).tube = c.tube := by
  simp only [Chart.tube, cpow, normalisedValue_pow, map_pow, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg (ι _)) m.succ_ne_zero]

abbrev Den (c : Chart ι L) (G : (J → ℂ) → ℂ) : Prop := IsInt ι L c.H (G * c.θ)
variable {c : Chart ι L}
theorem Den.isFn (h : Den c G) : c.IsFn G := ⟨1, G * c.θ, by rwa [one_smul], fun z (hz : c.θ z ≠ 0) => by simp [hz]⟩
theorem exists_den : c.IsFn G → ∃ m, Den (cpow c m) G := fun ⟨m, a, h, e⟩ => ⟨m, by
  have : G * c.θ ^ (m + 1) = a * c.θ := funext fun z => by
    by_cases hz : c.θ z = 0
    · simp [hz]
    · simp [e z hz, pow_succ, ← mul_assoc, hz]
  simpa only [Den, cpow, this, succ_nsmul] using h.mul c.int⟩
theorem Den.left (h : Den c G) (c') : Den (c.mul c') G := by simpa only [Den, Chart.mul, mul_assoc] using IsInt.mul h c'.int
theorem Den.right (h : Den c G) (c' : Chart ι L) : Den (c'.mul c) G := by simpa only [Den, Chart.mul, mul_left_comm] using c'.int.mul h
theorem Den.power (h : Den c G) (m) : Den (cpow c m) G := by
  simpa only [Den, cpow, mul_assoc, pow_succ', succ_nsmul'] using IsInt.mul h (c.int.pow m)
def Den.chart (h : Den c G) : Chart ι L := ⟨c.H, G * c.θ, c.pol, h⟩
theorem Den.mem_gen (h : Den c G) : x ∈ h.chart.gen ↔ G x ≠ 0 ∧ x ∈ c.gen := mul_ne_zero_iff
theorem Den.mem_tube (h : Den c G) (hx : x ∈ c.tube) (u : ‖ι (G x)‖ = 1) : x ∈ h.chart.tube := ⟨hx.1, by simp [chart, normalizedValue_fun_mul, u, hx.2]⟩
theorem den_const (c : Chart ι L) (h : ‖ι δ‖ ≤ 1) : Den c fun _ => δ := c.int.smul h

theorem int_shift (h : IsPol L H) (hθ : IsInt ι L H θ) (hy : y ∈ tors L) (e : ∀ l ∈ L, phase H l y = phase H y l) : IsInt ι L H (shift H y θ) := by
  refine ⟨⟨fun z => ?_, fun l hl => ?_⟩, fun x hx => ?_⟩
  · have a : AnalyticAt ℂ (fun z => herm H z y) z :=
      (LinearMap.toContinuousLinearMap (⟨⟨fun z => herm H z y, by simp⟩, by simp⟩ : (J → ℂ) →ₗ[ℂ] ℂ)).analyticAt z
    exact ((analyticAt_const.mul a).add analyticAt_const).neg.cexp.mul ((hθ.1.1 _).comp (analyticAt_id.add analyticAt_const))
  · rw [shift_shift h.pos.1, e l hl, add_comm, ← shift_shift h.pos.1, hθ.1.2 l hl]
  · simpa [normalizedValue_shift h.pos.1, h.norm_phase hx hy] using hθ.le _ (add_mem_tors hx hy)

theorem exists_scale [Gd ι L] (h : IsPol L H) (hθ : θ ∈ theta L H) (hx : x ∈ tors L) (n : θ x ≠ 0) :
    ∃ (a : ℂ) (i : IsInt ι L H (a • θ)), a ≠ 0 ∧ (Chart.mk H _ h i).tube.Nonempty := by
  obtain ⟨y, hy, m⟩ := (facts ι L).max h hθ
  have : normalisedValue H θ y ≠ 0 := fun e => by have := m x hx; rw [e] at this; simp [-map_mul, normalisedValue, n] at this
  exact ⟨(normalisedValue H θ y)⁻¹, ⟨Submodule.smul_mem _ _ hθ, fun z hz => by simpa [normalisedValue_smul] using inv_mul_le_one_of_le₀ (m z hz) (norm_nonneg _)⟩,
    inv_ne_zero this, y, hy, by simp [normalisedValue_smul, this]⟩

variable (L G) in
def Per : Prop := ∀ z, ∀ l ∈ L, G (z + l) = G z
theorem Per.eq (h : Per L G) (e : x - y ∈ L) : G x = G y := by simpa using h y _ e
theorem per_div (h : θ ∈ theta L H) (h' : F ∈ theta L H) : Per L fun z => θ z / F z := fun z l hl => by
  simp only [theta_add_period h hl, theta_add_period h' hl, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

variable (ι L x) in
structure At (G : (J → ℂ) → ℂ) : Prop where
  per : Per L G
  ex : ∃ c : Chart ι L, x ∈ c.tube ∧ Den c G

theorem at_of_fn (h : c.IsFn G) (hx : x ∈ c.tube) (per : Per L G) : At ι L x G := (exists_den h).elim fun _ d => ⟨per, _, by simpa, d⟩

open Classical in
theorem at_ite (h : c.IsFn G) (hx : x ∈ c.tube) (per : Per L F) : At ι L x fun z => if z ∈ c.gen then G z else F z := by
  refine at_of_fn (h.imp fun _ h => h.imp fun _ h => ⟨h.1, fun z hz => (if_pos hz).trans (h.2 z hz)⟩) hx fun z l hl => ?_
  exact if_ctx_congr (c.isAff.add_mem_iff hl) (fun hz => h.isReg.periodic hl hz ((c.isAff.add_mem_iff hl).2 hz)) fun _ => per z l hl

theorem at_ind (h : c.IsFn G) (hx : x ∈ c.tube) : At ι L x (c.gen.indicator G) := at_ite (F := fun _ => 0) h hx fun _ _ _ => rfl

variable (ι L x) in
def specialFibreZariskiNhds : Filter (J → ℂ) := generate {s | ∃ G, At ι L x G ∧ {y | At ι L y G} = s}

theorem exists_chart_tube_subset_of_mem_zar [Gd ι L] (hx : x ∈ tors L) {s} (h : s ∈ specialFibreZariskiNhds ι L x) : ∃ c : Chart ι L, x ∈ c.tube ∧ c.tube ⊆ s := by
  induction h with
  | basic h => obtain ⟨G, ⟨a, c, b, d⟩, rfl⟩ := h; exact ⟨c, b, fun y hy => ⟨a, c, hy, d⟩⟩
  | univ => simpa using exists_tube ι hx
  | superset _ s h => exact h.imp fun _ h => ⟨h.1, h.2.trans s⟩
  | inter _ _ a b => obtain ⟨⟨c, a⟩, c', b⟩ := And.intro a b; exact ⟨c.mul c', by rw [Chart.tube_mul]; exact ⟨⟨a.1, b.1⟩, inter_subset_inter a.2 b.2⟩⟩

namespace At
theorem mem (h : At ι L x G) : x ∈ tors L := h.2.elim fun _ h => h.1.1
theorem le (h : At ι L x G) : ‖ι (G x)‖ ≤ 1 := h.2.elim fun _ h => h.2.isFn.norm_le h.1
theorem ev (h : At ι L x G) : ∀ᶠ y in specialFibreZariskiNhds ι L x, At ι L y G := mem_generate_of_mem ⟨G, h, rfl⟩
theorem diff (h : At ι L x G) : DifferentiableAt ℂ G x :=
  h.2.elim fun c h => (h.2.isFn.isReg.analyticAt (c.isAff.isOpen.mem_nhds (c.tube_subset_gen h.1))).differentiableAt
theorem of_eq (h : At ι L x G) (e : ∀ z, G z = F z) : At ι L x F := funext e ▸ h
theorem mul : At ι L x F → At ι L x G → At ι L x fun z => F z * G z := fun ⟨a, c, h, d⟩ ⟨a', c', h', d'⟩ =>
  at_of_fn ((d.left c').isFn.mul (d'.right c).isFn) (by simp [h, h']) fun z l hl => by simp [a z l hl, a' z l hl]
theorem add : At ι L x F → At ι L x G → At ι L x fun z => F z + G z := fun ⟨a, c, h, d⟩ ⟨a', c', h', d'⟩ =>
  at_of_fn ((d.left c').isFn.add (d'.right c).isFn) (by simp [h, h']) fun z l hl => by simp [a z l hl, a' z l hl]
theorem const (h : At ι L x G) (hδ : ‖ι δ‖ ≤ 1) : At ι L x fun _ => δ := ⟨fun _ _ _ => rfl, h.2.imp fun c h => ⟨h.1, den_const c hδ⟩⟩
theorem smul (h : At ι L x G) (hδ : ‖ι δ‖ ≤ 1) : At ι L x fun z => δ * G z := (h.const hδ).mul h
theorem sub (h : At ι L x F) (k : At ι L x G) : At ι L x fun z => F z - G z := (h.add (k.smul (δ := -1) (by simp))).of_eq fun _ => by ring
theorem sub_const_mem_stalk (h : At ι L x G) (hδ : ‖ι δ‖ ≤ 1) : At ι L x fun z => G z - δ := h.sub (h.const hδ)
theorem inv : At ι L x G → ‖ι (G x)‖ = 1 → At ι L x fun z => (G z)⁻¹ := fun ⟨a, c, h, d⟩ u =>
  at_of_fn (c := d.chart) ⟨1, c.θ, by rw [one_smul]; exact c.int, fun z hz => by simp [Den.chart, div_mul_cancel_right₀ (d.mem_gen.1 hz).2]⟩
    (d.mem_tube h u) fun z l hl => by simp [a z l hl]

theorem of_mul (h : At ι L x F) (u : ‖ι (F x)‖ = 1) (k : At ι L x fun z => F z * G z) (per : Per L G) : At ι L x G := by
  obtain ⟨c, hx, d⟩ := h.2
  obtain ⟨c', hx', d'⟩ := ((h.inv u).mul k).2
  refine ⟨per, c'.mul d.chart, by simp [hx', d.mem_tube hx u], (congrArg (IsInt ι L _) (funext fun z => ?_)).mp (d'.left d.chart)⟩
  by_cases e : F z = 0 <;> simp [Chart.mul, Den.chart, e]

theorem comp [Gd ι L₁] {x} (A : (J' → ℂ) →ₗ[ℂ] J → ℂ) (hA : ∀ l ∈ L₁, A l ∈ L) (h : At ι L (A x) G) (hx : x ∈ tors L₁) : At ι L₁ x fun z => G (A z) := by
  obtain ⟨A, rfl⟩ := toLin'.surjective A
  simp only [toLin'_apply] at *
  obtain ⟨a, c, t, d⟩ := h
  obtain ⟨c', t'⟩ := exists_tube ι hx
  refine ⟨fun z l hl => by simp [mulVec_add, a _ _ (hA l hl)], ⟨_, _, ⟨c'.pol.lat, ?_, fun a ha b hb => ?_⟩, c'.int.mul (c.int.comp A hA)⟩,
    ⟨hx, by simp [normalisedValue_mul, normalizedValue_comp_mulVec, t.2, t'.2]⟩, ?_⟩
  · exact c'.pol.pos.add_posSemidef (c.pol.pos.posSemidef.mul_mul_conjTranspose_same _)
  · obtain ⟨m, e⟩ := c'.pol.even a ha b hb
    obtain ⟨m', e'⟩ := c.pol.even _ (hA a ha) _ (hA b hb)
    exact ⟨m + m', by simp [e, e', mul_add]⟩
  · simp only [Den]; rw [mul_left_comm]; exact c'.int.mul (IsInt.comp d A hA)

theorem pull [Gd ι L₁] (h : At ι L 0 G) (A : (J' → ℂ) →ₗ[ℂ] J → ℂ) (hA : ∀ l ∈ L₁, A l ∈ L) : At ι L₁ 0 fun z => G (A z) :=
  comp A hA (by simpa) zero_tors

theorem move (h : At ι L (x + y) G) (hx : x ∈ tors L) : At ι L x fun z => G (z + y) := by
  have hy : y ∈ tors L := by simpa using add_mem_tors (neg_mem_tors hx) h.mem
  obtain ⟨a, c, t, d⟩ := h
  obtain ⟨_ | m, n, hm⟩ := id hy
  · simp at n
  have e l (hl : l ∈ L) : phase (cpow c m).H l y = phase (cpow c m).H y l := by
    simpa only [phase, cpow, herm_nsmul, herm_nsmul_left, herm_nsmul_right] using (c.pol.phase_eq_one hl hm).trans (c.pol.phase_eq_one hm hl).symm
  replace d := d.power m
  rw [← tube_cpow c m] at t
  generalize cpow c m = c at *
  exact ⟨fun z l hl => by simp [add_right_comm z l, a _ l hl], ⟨_, _, c.pol, int_shift c.pol c.int hy e⟩,
    ⟨hx, by simp [normalizedValue_shift c.pol.pos.1, c.pol.norm_phase hx hy, t.2]⟩, by simpa only [shift_fn] using int_shift c.pol d hy e⟩

theorem zero (h : At ι L y G) : At ι L 0 fun z => G (z + y) := move (by simpa) zero_tors

theorem div [Gd ι L] (h : At ι L x G) (b : ∀ᶠ y in specialFibreZariskiNhds ι L x, ‖ι (G y)‖ ≤ ‖ι δ‖) : At ι L x fun z => δ⁻¹ * G z := by
  obtain ⟨c', t', s⟩ := exists_chart_tube_subset_of_mem_zar h.mem b
  obtain ⟨a, c, t, d⟩ := h
  refine at_of_fn ((facts ι L).fn _ ((d.left c').isFn.isReg.smul δ⁻¹) fun y hy => ?_) (by simp [t, t']) fun z l hl => by simp [a z l hl]
  rw [Chart.tube_mul] at hy
  simpa using inv_mul_le_one_of_le₀ (show ‖ι (G y)‖ ≤ _ from s hy.2) (norm_nonneg _)
end At

theorem at_add (h : ∀ G, At ι L 0 G → At ι L y G) (k : At ι L x G) : At ι L (x + y) G :=
  (At.move (G := fun z => G (z + x)) (y := -x) (by simpa using h _ k.zero) (add_mem_tors k.mem (h _ k.zero).mem)).of_eq (by simp)

theorem at_period (hy : y ∈ L) (G) (h : At ι L 0 G) : At ι L y G :=
  (At.move (G := G) (y := -y) (by simpa) (mem_tors hy)).of_eq fun z => h.1 z _ (neg_mem hy)

variable [Gd ι L]

theorem at_const (hx : x ∈ tors L) (h : ‖ι δ‖ ≤ 1) : At ι L x fun _ => δ := ⟨fun _ _ _ => rfl, (exists_tube ι hx).imp fun c t => ⟨t, den_const c h⟩⟩

variable (ι) in
def stalkAt (hx : x ∈ tors L) : Subalgebra (complexPadicIntegers ι) ((J → ℂ) → ℂ) where
  carrier := {G | At ι L x G}
  mul_mem' := At.mul
  add_mem' := At.add
  algebraMap_mem' a := at_const hx a.2

theorem at_sum {α : Type} {s : Finset α} {f : α → (J → ℂ) → ℂ} (hx : x ∈ tors L) (h : ∀ i ∈ s, At ι L x (f i)) : At ι L x fun z => ∑ i ∈ s, f i z :=
  At.of_eq ((stalkAt ι hx).sum_mem h) (by simp)
theorem at_prod {α : Type} {s : Finset α} {f : α → (J → ℂ) → ℂ} (hx : x ∈ tors L) (h : ∀ i ∈ s, At ι L x (f i)) : At ι L x fun z => ∏ i ∈ s, f i z :=
  At.of_eq ((stalkAt ι hx).prod_mem h) (by simp)
theorem at_det {g : (J → ℂ) → Matrix J J ℂ} (h : ∀ a b, At ι L 0 (g · a b)) : At ι L 0 fun z => (g z).det := by
  simp only [det_apply']
  exact at_sum zero_tors fun _ _ => (at_prod zero_tors fun _ _ => h _ _).smul (intCast_mem (complexPadicIntegers ι) _)

variable (ι L) in
def conn : Submodule ℤ (J → ℂ) :=
  let M : AddSubmonoid (J → ℂ) := ⟨⟨{y | ∀ G, At ι L 0 G → At ι L y G}, fun a b G h => at_add b (a G h)⟩, fun _ h => h⟩
  AddSubgroup.toIntSubmodule ⟨M, fun {y} h => by
    obtain ⟨_ | m, n, hm⟩ := (h _ (at_const (δ := 0) zero_tors (by simp))).mem
    · simp at n
    rw [show -y = m • y + -((m + 1) • y) by module]
    exact M.add_mem (M.nsmul_mem h m) (at_period (neg_mem hm))⟩

theorem le_conn : L ≤ conn ι L := fun _ => at_period
theorem conn_tors (h : y ∈ conn ι L) : y ∈ tors L := (h _ (at_const (δ := 0) zero_tors (by simp))).mem

theorem At.close (h : At ι L x G) (hy : y ∈ conn ι L) : ‖ι (G (x + y) - G x)‖ < 1 := by
  have k := (h.const (at_add hy h).le).sub h
  refine k.le.lt_of_ne fun e => (norm_p (ι := ι)).not_ge ?_
  have := (at_add hy ((k.add (h.const norm_p.le)).inv (unit_of_sub (by simpa only [add_sub_cancel_left] using norm_p) e))).le
  rwa [sub_self, zero_add, map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero ι).2 p_ne))] at this

theorem exists_ratio (c : Chart ι L) {S} (f : Set.Finite S) (t : S ⊆ tors L) : ∃ g, ∀ s ∈ S,
    At ι L s g ∧ (‖ι (g s)‖ = 1 ↔ s ∈ c.tube) ∧ ∀ G, Per L G → Den c G → At ι L s fun z => G z * g z := by
  obtain ⟨m, ⟨_, θ, pol, int⟩, rfl, h⟩ := (facts ι L).unit c.pol f t
  have per := per_div (cpow c m).int.1 int.1
  refine ⟨fun z => (cpow c m).θ z / θ z, fun s hs => ?_⟩
  have key G (a : Per L G) (d : Den c G) : At ι L s fun z => G z * ((cpow c m).θ z / θ z) :=
    at_of_fn ⟨1, G * (cpow c m).θ, by rw [one_smul]; exact d.power m, by simp [mul_div_assoc]⟩ (h hs) fun z l hl => congrArg₂ (· * ·) (a z l hl) (per z l hl)
  refine ⟨by simpa using key (fun _ => 1) (fun _ _ _ => rfl) (den_const c (by simp)), ?_, key⟩
  dsimp only
  rw [← normalizedValue_div (H := (m + 1) • c.H), map_div₀, norm_div, (h hs).2, div_one, ← tube_cpow c m]
  exact (and_iff_right (t hs)).symm

theorem add_tube (hx : x ∈ c.tube) (hy : y ∈ conn ι L) : x + y ∈ c.tube := by
  obtain ⟨g, h⟩ := exists_ratio c (toFinite {x, x + y}) (pair_subset hx.1 (add_mem_tors hx.1 (conn_tors hy)))
  exact (h _ (.inr rfl)).2.1.1 (unit_of_sub ((h x (.inl rfl)).1.close hy) ((h x (.inl rfl)).2.1.2 hx))

theorem exists_bump {S} (f : Set.Finite S) (t : S ⊆ tors L) : ∃ h : (J → ℂ) → ℂ, h 0 = 1 ∧ ∀ s ∈ S, At ι L s h ∧ (s ∉ conn ι L → h s = 0) := by
  have (y : S) : ∃ h : (J → ℂ) → ℂ, h 0 = 1 ∧ (∀ s ∈ S, At ι L s h) ∧ (y.1 ∉ conn ι L → h y = 0) := by
    by_cases n : y.1 ∈ conn ι L
    · exact ⟨fun _ => 1, rfl, fun s hs => at_const (t hs) (by simp), absurd n⟩
    obtain ⟨G, ⟨a, c, t0, d⟩, n⟩ := not_forall₂.1 n
    obtain ⟨g, h⟩ := exists_ratio c (f.insert 0) (insert_subset zero_tors t)
    have k := h y (.inr y.2)
    have u : ‖ι (g 0 - g y)‖ = 1 := unit_of_sub (by simpa using k.1.le.lt_of_ne fun e => n ⟨a, c, k.2.1.1 e, d⟩) ((h 0 (.inl rfl)).2.1.2 t0)
    exact ⟨fun z => (g 0 - g y)⁻¹ * (g z - g y), inv_mul_cancel₀ (ne_of_norm u),
      fun s hs => ((h s (.inr hs)).1.sub_const_mem_stalk k.1.le).smul (by simp [-map_sub, u]), by simp⟩
  choose h a b c using this
  have := f.fintype
  exact ⟨fun z => ∏ y, h y z, by simp [a], fun s hs => ⟨at_prod (t hs) fun y _ => b y s hs, fun n => Finset.prod_eq_zero (Finset.mem_univ ⟨s, hs⟩) (c _ n)⟩⟩

theorem conn_map [Gd ι L₁] (A : (J' → ℂ) →ₗ[ℂ] J → ℂ) (hA : ∀ l ∈ L₁, A l ∈ L) {y} (hy : y ∈ conn ι L₁) : A y ∈ conn ι L := of_not_not fun n => by
  obtain ⟨h, a, b⟩ := exists_bump (ι := ι) (L := L) (toFinite {0, A y})
    (pair_subset zero_tors ((conn_tors hy).imp fun m h => ⟨h.1, map_nsmul A m y ▸ hA _ h.2⟩))
  simpa [a, (b _ (.inr rfl)).2 n] using ((b 0 (.inl rfl)).1.pull A hA).close hy

theorem At.denom (h : At ι L x G) (hx : x ∈ c.tube) : ∃ u, Per L u ∧ c.IsFn u ∧ ‖ι (u x)‖ = 1 ∧ c.IsFn fun z => u z * G z := by
  obtain ⟨-, b, t, d⟩ := h
  choose k c' e s using fun y : c.tube => (facts ι L).unit b.pol (finite_singleton y.1) (singleton_subset_iff.2 y.2.1)
  obtain ⟨m, S, g, int, eq⟩ := (facts ι L).nss c (Option.elim · (den_const c norm_p.le).chart c')
    (fun z hz => mem_iUnion.2 ⟨none, mul_ne_zero p_ne hz⟩) fun y hy => mem_iUnion.2 ⟨some ⟨y, hy⟩, s _ rfl⟩
  have one : ‖ι (normalisedValue (m • c.H) (c.θ ^ m) x)‖ = 1 := by rw [normalisedValue_pow]; simp [hx.2]
  obtain ⟨y, u⟩ : ∃ y, ‖ι (normalisedValue (m • c.H - (c' y).H) (g (some y)) x)‖ = 1 := by
    by_contra! n
    rw [eq, normalizedValue_finset_sum] at one
    refine (sum_lt fun i _ => ?_).ne one
    rw [← sub_add_cancel (m • c.H) (i.elim (den_const c norm_p.le).chart c').H, normalisedValue_mul]
    cases i with
    | none => exact (mul_le ((int _).le x hx.1)).trans_lt (by simpa [Den.chart, normalizedValue_fun_mul, hx.2] using norm_p (ι := ι))
    | some y => rw [mul_comm]; exact (mul_le ((c' y).int.le x hx.1)).trans_lt (((int _).le x hx.1).lt_of_ne (n y))
  have E : m • c.H - (c' y).H + (cpow b (k y)).H = m • c.H := by rw [e]; exact sub_add_cancel _ _
  have i1 := (int (some y)).mul (cpow b (k y)).int
  have i2 := (int (some y)).mul (d.power (k y))
  simp only [Option.elim, E] at i1 i2
  refine ⟨_, per_div i1.1 (c.int.pow m).1, ⟨m, _, i1, fun _ _ => rfl⟩, ?_, m, _, i2, fun z _ => by simp; ring⟩
  rw [← normalizedValue_div (H := m • c.H), map_div₀, norm_div, one, ← E, normalisedValue_mul, map_mul, norm_mul, u, ((tube_cpow b _).ge t).2]; simp

theorem int_prod {α : Type} {s : Finset α} {f : α → (J → ℂ) → ℂ} (h : ∀ i ∈ s, IsInt ι L H (f i)) : IsInt ι L (s.card • H) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simpa using one_mem_theta, by simp [normalisedValue]⟩
  | cons a s n ih => rw [Finset.forall_mem_cons] at h; rw [Finset.card_cons, Finset.prod_cons, succ_nsmul']; exact h.1.mul (ih h.2)

theorem shift_prod' {α : Type} (s : Finset α) (f : α → (J → ℂ) → ℂ) : shift (s.card • H) y (∏ i ∈ s, f i) = ∏ i ∈ s, shift H y (f i) := by
  induction s using Finset.cons_induction with
  | empty => ext; simp [shift_apply]
  | cons a s n ih => simp only [Finset.card_cons, Finset.prod_cons, succ_nsmul', shift_mul, ih]

theorem At.descend (h : At ι L x G) (lat : IsLat L') (le : L ≤ L') (e : tors L' = tors L) {α : Type} [Fintype α] {r : α → J → ℂ}
    (surj : ∀ y ∈ L', ∃ i, r i ∈ L' ∧ y - r i ∈ L) (per : Per L' G) : At ι L' x G := by
  classical
  obtain ⟨c, t, d, pol⟩ : ∃ c : Chart ι L, x ∈ c.tube ∧ Den c G ∧ IsPol L' c.H := by
    obtain ⟨c, t, d⟩ := h.2
    obtain ⟨_ | m, n, pol⟩ := c.pol.exists_nsmul lat e
    · simp at n
    exact ⟨cpow c m, by simpa, d.power m, pol⟩
  have ss {a b} (ha : a ∈ L') (hb : b ∈ L') θ : shift c.H a (shift c.H b θ) = shift c.H (a + b) θ := by
    rw [shift_shift pol.pos.1, pol.phase_eq_one ha hb, one_smul]
  have s0 θ : shift c.H 0 θ = θ := by ext; simp [shift_apply]
  obtain ⟨O, hO⟩ : ∃ O : Finset _, ∀ θ, θ ∈ O ↔ θ ∈ (shift c.H · c.θ) '' L' :=
    ((finite_range fun i => shift c.H (r i) c.θ).subset <| image_subset_iff.2 fun y hy => (surj y hy).imp fun i h => by
      simpa [c.int.1.2 _ h.2] using ss h.1 (le h.2) c.θ).exists_finset
  have int θ (h : θ ∈ O) : IsInt ι L c.H θ ∧ IsInt ι L c.H (G * θ) := by
    obtain ⟨y, hy, rfl⟩ := (hO θ).1 h
    have {θ} (h : IsInt ι L c.H θ) := int_shift c.pol h (e ▸ mem_tors hy) fun l hl => (pol.phase_eq_one (le hl) hy).trans (pol.phase_eq_one hy (le hl)).symm
    exact ⟨this c.int, by simpa only [shift_fn, per _ y hy] using this d⟩
  let U := O.filter fun θ => ‖ι (normalisedValue c.H θ x)‖ = 1
  have pos : 0 < U.card := Finset.card_pos.2 ⟨c.θ, Finset.mem_filter.2 ⟨(hO _).2 ⟨0, zero_mem _, s0 _⟩, t.2⟩⟩
  have P {T} (h : T ∈ O.powersetCard U.card) := Finset.mem_powersetCard.1 h
  let Θ := ∑ T ∈ O.powersetCard U.card, ∏ θ ∈ T, θ
  have sh y : shift (U.card • c.H) y Θ = ∑ T ∈ O.powersetCard U.card, ∏ θ ∈ T, shift c.H y θ :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun T h => by rw [← (P h).2, shift_prod'])
  have inv y (hy : y ∈ L') : shift (U.card • c.H) y Θ = Θ := by
    let f : _ ↪ _ := ⟨shift c.H y, fun a b e => by simpa [ss (neg_mem hy) hy, s0] using congrArg (shift c.H (-y)) e⟩
    have : O.map f = O := Finset.map_eq_of_subset <| Finset.forall_mem_map.2 fun θ h => by
      obtain ⟨z, hz, rfl⟩ := (hO θ).1 h
      exact (hO _).2 ⟨_, add_mem hy hz, (ss hy hz _).symm⟩
    rw [sh]; simp only [Θ]; generalize U.card = k
    conv_rhs => rw [← this, Finset.powersetCard_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun T _ => (T.prod_map f id).symm
  have up F (per : Per L' F) (h : ∀ θ ∈ O, IsInt ι L c.H (F * θ)) : IsInt ι L' (U.card • c.H) (F * Θ) := by
    have : IsInt ι L (U.card • c.H) (F * Θ) := by
      rw [Finset.mul_sum]
      refine int_sum fun T hT => ?_
      obtain ⟨θ, m⟩ := Finset.card_pos.1 (pos.trans_eq (P hT).2.symm)
      rw [← (P hT).2, ← Finset.card_erase_add_one m, ← Finset.mul_prod_erase _ _ m, succ_nsmul', ← mul_assoc]
      exact (h θ ((P hT).1 m)).mul (int_prod fun _ m => (int _ ((P hT).1 (Finset.mem_of_mem_erase m))).1)
    exact ⟨⟨this.1.1, fun y hy => by simp only [shift_fn, inv y hy, per _ y hy]⟩, e ▸ this.2⟩
  refine ⟨per, ⟨_, Θ, pol.nsmul pos.ne', by simpa only [one_mul] using up 1 (fun _ _ _ => rfl) fun θ h => by simpa using (int θ h).1⟩,
    ⟨e ▸ t.1, ?_⟩, up G per fun θ h => (int θ h).2⟩
  simp only [normalizedValue_eq_shift_zero, sh, Finset.sum_apply, Finset.prod_apply]
  simp only [← normalizedValue_eq_shift_zero]
  refine unit_of_sub (b := ∏ θ ∈ U, normalisedValue c.H θ x) ?_ (by rw [map_prod, norm_prod]; exact Finset.prod_eq_one fun _ h => (Finset.mem_filter.1 h).2)
  rw [← Finset.sum_erase_eq_sub (f := fun T => ∏ θ ∈ T, normalisedValue c.H θ x) (a := U) (Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, rfl⟩)]
  refine sum_lt fun T hT => ?_
  obtain ⟨n, hT⟩ := Finset.mem_erase.1 hT
  obtain ⟨θ, m, n⟩ := Finset.not_subset.1 fun s => n (Finset.eq_of_subset_of_card_le s (P hT).2.ge)
  have b θ (m : θ ∈ T) := (int θ ((P hT).1 m)).1.le x t.1
  rw [← Finset.prod_erase_mul _ _ m]
  exact (mul_le ((complexPadicIntegers ι).prod_mem fun _ m => b _ (Finset.mem_of_mem_erase m))).trans_lt ((b θ m).lt_of_ne fun e => n (Finset.mem_filter.2 ⟨(P hT).1 m, e⟩))

end ArtinSoluble.Z.K.ResidueDiscFormalGroup
