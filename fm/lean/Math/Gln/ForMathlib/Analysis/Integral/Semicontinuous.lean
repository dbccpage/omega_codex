import Gln.ForMathlib.Analysis.Integral.ExtendedLog

open Filter Topology Set

theorem EReal.le_coe_of_forall_pos_le_add_mul {x : EReal} {a : ℝ} (C : ℝ)
    (h : ∀ ε > 0, x ≤ (a + ε * C : ℝ)) : x ≤ a := by
  have lim : Tendsto (fun ε ↦ a + ε * C) (𝓝[>] 0) (𝓝 a) :=
    (Continuous.tendsto' (by fun_prop) 0 a (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (EReal.tendsto_coe.2 lim) (eventually_nhdsWithin_of_forall h)

variable {X : Type*} [TopologicalSpace X] {u v : X → EReal} {φ q : X → ℝ} {K : Set X} {x : X}

theorem UpperSemicontinuousAt.add_of_ne_top (hu : UpperSemicontinuousAt u x)
    (hv : UpperSemicontinuousAt v x) (hu' : u x ≠ ⊤) (hv' : v x ≠ ⊤) :
    UpperSemicontinuousAt (fun y ↦ u y + v y) x :=
  hu.add' hv (EReal.continuousAt_add (.inl hu') (.inr hv'))

theorem UpperSemicontinuousAt.add_coe (hu : UpperSemicontinuousAt u x) (hφ : ContinuousAt φ x) :
    UpperSemicontinuousAt (fun y ↦ u y + φ y) x :=
  hu.add' (continuous_coe_real_ereal.continuousAt.comp hφ).upperSemicontinuousAt
    (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))

theorem UpperSemicontinuousAt.eventually_lt_coe (hu : UpperSemicontinuousAt u x)
    (hφ : ContinuousAt φ x)
    (lt : u x < φ x) : ∀ᶠ y in 𝓝 x, u y < φ y := by
  obtain ⟨b, lt_b, b_lt⟩ := exists_between lt
  filter_upwards
    [hu b lt_b, (EReal.tendsto_coe.2 hφ).eventually_const_lt b_lt] with y using lt_trans

theorem IsCompact.eventually_forall_mem {α : Type*} (hK : IsCompact K) {l : Filter α}
    {P : α → X → Prop}
    (locally : ∀ y ∈ K, ∀ᶠ p in l ×ˢ 𝓝 y, P p.1 p.2) : ∀ᶠ a in l, ∀ y ∈ K, P a y :=
  (hK.mem_prod_nhdsSet_of_forall locally |> Eventually.curry).mono fun _ ↦
    Eventually.self_of_nhdsSet

variable (hK : IsCompact K) (hu : ∀ x ∈ K, UpperSemicontinuousAt u x ∧ u x ≠ ⊤)
  (hφ : ∀ x ∈ K, ContinuousAt φ x)
include hK hu hφ

theorem IsCompact.exists_forall_le_add (hx : x ∈ K) (hle : φ x ≤ u x) :
    ∃ y ∈ K, φ y ≤ u y ∧ ∃ b, u y = (φ y + b : ℝ) ∧ ∀ z ∈ K, u z ≤ (φ z + b : ℝ) := by
  have usc : UpperSemicontinuousOn (fun y ↦ u y - φ y) K :=
    fun y hy ↦ ((hu y hy).1.add_coe (hφ y hy).neg).upperSemicontinuousWithinAt K
  obtain ⟨y, hy, max⟩ := usc.exists_isMaxOn ⟨x, hx⟩ hK
  have le_iff {z} : 0 ≤ u z - φ z ↔ φ z ≤ u z := EReal.sub_nonneg (by simp) (by simp)
  have le : φ y ≤ u y := le_iff.1 ((le_iff.2 hle).trans (max hx))
  obtain ⟨a, eq⟩ : ∃ a : ℝ, a = u y :=
    ⟨_, EReal.coe_toReal (hu y hy).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) le)⟩
  have above (z) (hz : z ∈ K) : u z ≤ (φ z + (a - φ y) : ℝ) := by
    simpa [EReal.sub_le_iff_le_add, eq, add_comm] using max hz
  exact ⟨y, hy, le, a - φ y, by simp [eq], above⟩

theorem IsCompact.eventually_lt_add_mul_of_lt_on_zeroSet (hq : Continuous q) (hq₀ : ∀ x, 0 ≤ q x)
    (hlt : ∀ x ∈ K, q x = 0 → u x < φ x) :
    ∀ᶠ A : ℝ in atTop, ∀ x ∈ K, u x < (φ x + A * q x : ℝ) := by
  refine hK.eventually_forall_mem fun x hx ↦ ?_
  obtain ⟨A₀, lt⟩ : ∃ A₀ : ℝ, u x < (φ x + A₀ * q x : ℝ) := by
    obtain zero | ne_zero := eq_or_ne (q x) 0
    · exact ⟨0, by simpa using hlt x hx zero⟩
    obtain ⟨c, hc, -⟩ := EReal.exists_between_coe_real (hu x hx).2.lt_top
    exact ⟨(c - φ x) / q x, by simpa [ne_zero, -EReal.coe_add] using hc⟩
  have near : ∀ᶠ y in 𝓝 x, u y < (φ y + A₀ * q y : ℝ) :=
    (hu x hx).1.eventually_lt_coe ((hφ x hx).add (by fun_prop)) lt
  filter_upwards [(eventually_ge_atTop A₀).prod_mk near] with (A, y) ⟨le, lt⟩
  grw [lt, le]
  exact hq₀ y
