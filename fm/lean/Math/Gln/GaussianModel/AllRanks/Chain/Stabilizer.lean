import Gln.GaussianModel.AllRanks.Chain.Green

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n : ℕ} (c : Chain n) {φ ψ : Test (Fin n) ℝ} {s s' a b : ℝ} {x u : Fin n → 𝔸} {k l : ℚ}

theorem stab_mono : Monotone c.fwd.stab := fun _ _ l _ h a b g => h a b (l.trans g)

theorem isClosed_stab (s) : IsClosed (c.fwd.stab s : Set (Fin n → 𝔸)) := by
  change IsClosed {u | ∀ a b, s ≤ a → (c.fwd.green a b).map (u + ·) = c.fwd.green a b}
  simp only [(c.isTransform _ _).map_add_iff_support, ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_psi.comp (continuous_const.dotProduct continuous_id)) continuous_const

theorem integral_translate_sub (u) (φ : Test (Fin n) ℝ) : ∫ x, (Test.translate u φ - φ) x = 0 := by
  simp only [Test.sub_apply]; rw [integral_sub (Test.integrable _) φ.integrable]; simp [integral_sub_right_eq_self]

theorem mem_stab_iff : u ∈ c.fwd.stab s ↔ ∀ φ, ∀ a ≥ s, c.upto a (Test.translate u φ - φ) = c.G (Test.translate u φ - φ) := by
  refine ⟨fun h φ a l => tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (c.tendsto_upto_atTop (integral_translate_sub u φ)) ?_,
    fun h => neg_mem_iff.1 fun a b l => ?_⟩
  · filter_upwards [eventually_ge_atTop a] with b g
    have := integral_translate_of_map (h a b l) φ
    rw [← c.upto_sub g, ← c.upto_sub g] at this
    rw [map_sub, map_sub]; linarith
  obtain g | g := le_total b a
  · simp [c.fwd.eq_zero g]
  refine ((c.fwd.integrates a b).map_add _).ext (c.fwd.integrates a b) fun φ => ?_
  have := (h φ a l).trans (h φ b (l.trans g)).symm
  rw [map_sub, map_sub] at this
  rw [integral_map_add, neg_neg, ← c.upto_sub g, ← c.upto_sub g]; linarith

theorem mem_stab_of_forall_gt (h : ∀ a > s, u ∈ c.fwd.stab a) : u ∈ c.fwd.stab s := c.mem_stab_iff.2 fun φ _ l =>
  (isClosed_eq (c.continuous_upto _) continuous_const).closure_subset_iff (s := Ioi s).2 (fun a g => c.mem_stab_iff.1 (h a g) φ a le_rfl) ((closure_Ioi s).ge l)

theorem eq_zero_of_mem_stab (h : ∀ s, u ∈ c.fwd.stab s) : u = 0 := by
  by_contra z
  obtain ⟨β, b⟩ := exists_bump_at (compl_singleton_mem_nhds (neg_ne_zero.2 z).symm)
  have := (c.tendsto_upto_atBot (φ := Test.translate u β) (b.4 (by simp))).sub_const (c.G (Test.translate u β - β))
  refine not_tendsto_atBot_of_tendsto_nhds (this.congr fun s => ?_) (c.tendsto_upto_atBot_atBot (φ := β) (by simp [b.3 rfl]))
  simp [← c.mem_stab_iff.1 (h s) β s le_rfl]

theorem eventually_disjoint_stab {K : Set (Fin n → 𝔸)} (k : IsCompact K) (z : 0 ∉ K) : ∀ᶠ s in atBot, ∀ x ∈ c.fwd.stab s, x ∉ K := by
  obtain ⟨s, h⟩ := k.elim_directed_cover (fun s => (c.fwd.stab s : Set (Fin n → 𝔸))ᶜ) (fun s => (c.isClosed_stab s).isOpen_compl)
    (fun x m => mem_iUnion.2 (not_forall.1 fun a => z (c.eq_zero_of_mem_stab a ▸ m))) (Antitone.directed_le fun _ _ l => compl_subset_compl.2 (c.stab_mono l))
  exact (eventually_le_atBot s).mono fun a l x m i => h i (c.stab_mono l m)

theorem mem_support_green (h : u ∈ c.fwd.stab a) (l : a < b) : u ∈ (c.fwd.green a b).support := (Measure.mem_support_iff_forall u).2 fun U o => by
  rw [← h a b le_rfl]
  exact (c.fwd.pos l ((continuous_const_add u).tendsto' 0 u (add_zero u) o)).bot_lt.trans_le (Measure.le_map_apply (by fun_prop) U)

def Atomic (s : ℝ) : Prop := ¬HasLine (c.fwd.stab s)

def core : AddSubgroup (Fin n → 𝔸) := ⨅ (s) (_ : ¬c.Atomic s), c.fwd.stab s

variable {c} in
theorem Atomic.mono (h : c.Atomic s') (l : s ≤ s') : c.Atomic s := fun a => h (a.mono (c.stab_mono l))

variable {c} in
theorem Atomic.exists_gt (h : c.Atomic s) : ∃ s' > s, c.Atomic s' := by
  by_contra! no
  exact h ((hasLine_iInf (H := fun a : Ioi s => c.fwd.stab a) (fun _ _ l => c.stab_mono l) (fun _ => c.isClosed_stab _) fun a => not_not.1 (no a a.2)).mono
    fun u m => c.mem_stab_of_forall_gt fun a g => AddSubgroup.mem_iInf.1 m ⟨a, g⟩)

variable {c} in
theorem Atomic.lt (h : c.Atomic s) (k : ¬c.Atomic s') : s < s' := lt_of_not_ge fun l => k (h.mono l)

theorem exists_atomic : ∃ s, c.Atomic s := by
  by_contra! no
  have z {u} (m : u ∈ ⨅ s, c.fwd.stab s) := c.eq_zero_of_mem_stab (AddSubgroup.mem_iInf.1 m)
  obtain ⟨u, a, m⟩ | h := hasLine_iInf c.stab_mono c.isClosed_stab fun s => not_not.1 (no s)
  · exact a (by simpa using congrArg real (z (m 1)))
  · obtain ⟨y, a, -, m⟩ := h 2 Nat.prime_two
    exact a (by simpa using congrArg finite (z (m 1)))

theorem mem_core : x ∈ c.core ↔ ∀ s, ¬c.Atomic s → x ∈ c.fwd.stab s := by simp only [core, AddSubgroup.mem_iInf]

theorem isClosed_core : IsClosed (c.core : Set (Fin n → 𝔸)) := by
  simp only [core, AddSubgroup.coe_iInf]; exact isClosed_iInter fun s => isClosed_iInter fun _ => c.isClosed_stab s

variable {c} in
theorem Atomic.stab_le_core (h : c.Atomic s) : c.fwd.stab s ≤ c.core := le_iInf₂ fun _ k => c.stab_mono (h.lt k).le

open Classical in
def late : Test (Fin n) ℝ →ₗ[ℝ] ℝ := if ∃ s, ¬c.Atomic s then c.bwd.below (-sInf {s | ¬c.Atomic s}) ∘ₗ Test.mirror else 0

@[simp] theorem tailPart_mirror_origin : c.late (Test.mirror (origin n)) = 0 := by unfold late; split_ifs <;> simp

theorem atomic_cases : (∀ s, c.Atomic s) ∧ c.core = ⊤ ∧ c.late = 0 ∨
    ∃ e, (∀ s, c.Atomic s ↔ s < e) ∧ c.core = c.fwd.stab e ∧ ∀ φ : Test (Fin n) ℝ, ∫ x, φ x = 0 → c.late φ = c.G φ - c.upto e φ := by
  by_cases h : ∃ s, ¬c.Atomic s; swap
  · exact .inl ⟨by simpa using h, eq_top_iff.2 (le_iInf₂ fun s a => (h ⟨s, a⟩).elim), ite_eq_right h⟩
  have lt {s} (a : c.Atomic s) : s < sInf {s | ¬c.Atomic s} := have ⟨_, g, a⟩ := a.exists_gt; g.trans_le (le_csInf h fun _ k => (a.lt k).le)
  have le {s} (a : ¬c.Atomic s) : sInf {s | ¬c.Atomic s} ≤ s := csInf_le (c.exists_atomic.imp fun _ a _ k => (a.lt k).le) a
  refine .inr ⟨_, fun s => ⟨lt, fun l => by_contra fun a => (le a).not_gt l⟩,
    le_antisymm (iInf₂_le _ fun a => (lt a).false) (le_iInf₂ fun _ a => c.stab_mono (le a)), fun φ z => ?_⟩
  rw [← eq_sub_of_add_eq' (c.upto_add_mirror _ φ), late, ite_eq_left h]; simp [upto_apply, z, mirror]

theorem hasLine_core : HasLine c.core := by
  obtain ⟨-, h, -⟩ | ⟨e, a, h, -⟩ := c.atomic_cases <;> rw [h]
  exacts [.inl (hasRealLine_top c.dim_ne_zero), not_not.1 fun k => ((a e).1 k).false]

theorem green_nonneg (p : ∀ ξ, (∀ u ∈ c.fwd.stab a, psi (ξ ⬝ᵥ u) = 1) → 0 ≤ Test.mirror φ ξ) (l : a ≤ b) : c.upto a φ ≤ c.upto b φ := by
  rw [← sub_nonneg, c.upto_sub l]; exact (c.isTransform a b).nonneg fun ξ h => p ξ fun u m => h u (m a b le_rfl)

theorem tailPart_nonneg (h : ∫ x, φ x = 0) (p : ∀ ξ, (∀ u ∈ c.core, psi (ξ ⬝ᵥ u) = 1) → 0 ≤ Test.mirror φ ξ) : 0 ≤ c.late φ := by
  obtain ⟨-, -, z⟩ | ⟨e, -, k, z⟩ := c.atomic_cases
  · simp [z]
  rw [z φ h, sub_nonneg]
  exact ge_of_tendsto (c.tendsto_upto_atTop h) ((eventually_ge_atTop e).mono fun _ => c.green_nonneg (k ▸ p))

theorem tailPart_translate_of_mem_core (h : x ∈ c.core) (φ) : c.late (Test.translate x φ) = c.late φ := by
  obtain ⟨-, -, z⟩ | ⟨e, -, k, z⟩ := c.atomic_cases
  · simp [z]
  rw [← sub_eq_zero, ← map_sub, z _ (integral_translate_sub x φ), c.mem_stab_iff.1 (k ▸ h) φ e le_rfl, sub_self]

theorem integral_act_eq_zero (g : GL (Fin n) 𝔸) (z : ∫ x, φ x = 0) : ∫ x, (g • φ) x = 0 := by simp only [Test.act_apply, integral_mulVec, z, smul_zero]

theorem inv_mulVec_mulVec (g : GL (Fin n) 𝔸) (x) : g⁻¹.1 *ᵥ g.1 *ᵥ x = x := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]

def Carries (c' : Chain n) (g : GL (Fin n) 𝔸) (σ : ℝ ≃o ℝ) : Prop := ∀ a b, (c.fwd.green a b).map (g.1 *ᵥ ·) = c'.fwd.green (σ a) (σ b)

namespace Carries

variable {c} {c' : Chain n} {g : GL (Fin n) 𝔸} {σ : ℝ ≃o ℝ}

theorem symm (h : c.Carries c' g σ) : c'.Carries c g⁻¹ σ.symm := σ.surjective.forall₂.2 fun a b => by
  rw [← h, Measure.map_map (continuous_mulVec _).measurable (continuous_mulVec _).measurable]
  simp only [Function.comp_def, inv_mulVec_mulVec, Measure.map_id', σ.symm_apply_apply]

theorem mem_stab (h : c.Carries c' g σ) (m : u ∈ c.fwd.stab s) : g.1 *ᵥ u ∈ c'.fwd.stab (σ s) := σ.surjective.forall₂.2 fun a b l => by
  rw [← h]
  conv_rhs => rw [← m a b (σ.le_iff_le.1 l)]
  rw [Measure.map_map (by fun_prop) (continuous_mulVec _).measurable, Measure.map_map (continuous_mulVec _).measurable (by fun_prop)]
  simp only [Function.comp_def, mulVec_add]

theorem mem_stab_iff (h : c.Carries c' g σ) : g.1 *ᵥ u ∈ c'.fwd.stab (σ s) ↔ u ∈ c.fwd.stab s :=
  ⟨fun m => by simpa only [inv_mulVec_mulVec, σ.symm_apply_apply] using h.symm.mem_stab m, h.mem_stab⟩

theorem atomic (h : c.Carries c' g σ) : c'.Atomic (σ s) ↔ c.Atomic s :=
  not_congr ⟨(·.map g⁻¹ fun _ m => σ.symm_apply_apply s ▸ h.symm.mem_stab m), (·.map g fun _ => h.mem_stab)⟩

theorem mem_core (h : c.Carries c' g σ) : g.1 *ᵥ u ∈ c'.core ↔ u ∈ c.core := by
  rw [Chain.mem_core, Chain.mem_core, σ.surjective.forall]; simp only [h.atomic, h.mem_stab_iff]

theorem upto_eq (h : c.Carries c' g σ) (s φ) : c'.upto (σ s) φ = c.upto s (g⁻¹ • φ) - φ 0 * c.G (g⁻¹ • origin n) := by
  have key {a b} (l : a ≤ b) (φ) : c.upto a (g⁻¹ • φ) - c'.upto (σ a) φ = c.upto b (g⁻¹ • φ) - c'.upto (σ b) φ := by
    have := c'.upto_sub (σ.monotone l) φ
    rw [← h, integral_map_mulVec, ← c.upto_sub l] at this; linarith
  have A := tendsto_nhds_unique_of_eventuallyEq ((c.tendsto_upto_atBot (φ := g⁻¹ • (φ - φ 0 • origin n)) (by simp)).sub
    ((c'.tendsto_upto_atBot (φ := φ - φ 0 • origin n) (by simp)).comp σ.tendsto_atBot)) tendsto_const_nhds ((eventually_le_atBot s).mono fun _ l => key l _)
  have z := integral_origin c.dim_ne_zero
  have B := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ((c.tendsto_upto_atTop (integral_act_eq_zero g⁻¹ z)).sub
    ((c'.tendsto_upto_atTop z).comp σ.tendsto_atTop)) ((eventually_ge_atTop s).mono fun _ l => key l _)
  simp only [smul_sub, smul_comm g⁻¹, map_sub, map_smul, smul_eq_mul] at A
  linear_combination A - φ 0 * B + φ 0 * c'.G_origin

theorem G_eq (h : c.Carries c' g σ) (z : ∫ x, φ x = 0) : c'.G φ = c.G (g⁻¹ • φ) - φ 0 * c.G (g⁻¹ • origin n) :=
  tendsto_nhds_unique (((c'.tendsto_upto_atTop z).comp σ.tendsto_atTop).congr (h.upto_eq · φ)) ((c.tendsto_upto_atTop (integral_act_eq_zero _ z)).sub_const _)

end Carries

def scalarGL (h : k ≠ 0) : GL (Fin n) 𝔸 := ratGL (Units.map (algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom (Units.mk0 k h))

theorem coe_scalarGL (h : k ≠ 0) : (scalarGL h : GL (Fin n) 𝔸).1 = k • 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases e : i = j <;> simp [scalarGL, ratGL, algebraMap_matrix_apply, e, Algebra.smul_def]

theorem scalarGL_mulVec (h : k ≠ 0) (x : Fin n → 𝔸) : (scalarGL h).1 *ᵥ x = k • x := by rw [coe_scalarGL, smul_mulVec, one_mulVec]

theorem scalarGL_smul (h : k ≠ 0) (φ : Test (Fin n) ℝ) : (scalarGL h : GL (Fin n) 𝔸)⁻¹ • φ = shrink k φ := by
  ext x; rw [Test.act_apply, inv_inv, scalarGL_mulVec, shrink_apply h]

theorem carries_scale (h : k ≠ 0) : c.Carries c (scalarGL h) (c.fwd.scale k) := by simpa only [Carries, scalarGL_mulVec] using c.fwd.map_smul h

theorem mirror_act_apply (g : GL (Fin n) 𝔸) (φ : Test (Fin n) ℝ) (ξ) : Test.mirror (g • φ) ξ = absDet g * Test.mirror φ (g.1ᵀ *ᵥ ξ) :=
  (congrArg Complex.re (Test.transform_act g (Test.toComplex φ) ξ)).trans (Complex.smul_re _ _)

theorem mirror_shrink (h : k ≠ 0) (φ : Test (Fin n) ℝ) : Test.mirror (shrink k φ) = shrink k⁻¹ (Test.mirror φ) := by
  ext ξ
  conv_rhs => rw [shrink_apply (inv_ne_zero h), ← smul_inv_smul (scalarGL h : GL (Fin n) 𝔸) φ, mirror_act_apply, scalarGL_smul, coe_scalarGL]
  simp [scalarGL, smul_mulVec, h]

def anomaly (k : ℚ) : ℝ := c.G (shrink k (origin n))

def z : ℝ := max (-c.anomaly 2) 0 / Real.log 2

def zp (p : ℕ) : ℝ := max (c.anomaly p) 0

theorem z_nonneg : 0 ≤ c.z := by unfold z; positivity
theorem fibreWeight_nonneg (p) : 0 ≤ c.zp p := le_max_right _ _

theorem upto_shrink (h : k ≠ 0) (s φ) : c.upto s (shrink k φ) = c.upto (c.fwd.scale k s) φ + φ 0 * c.anomaly k := by
  simp only [(c.carries_scale h).upto_eq, scalarGL_smul, anomaly, sub_add_cancel]

theorem G_shrink_of_integral (h : k ≠ 0) (z : ∫ x, φ x = 0) : c.G (shrink k φ) = c.G φ + φ 0 * c.anomaly k := by
  simp only [(c.carries_scale h).G_eq z, scalarGL_smul, anomaly, sub_add_cancel]

theorem integral_shrink (h : k ≠ 0) (φ : Test (Fin n) ℝ) : ∫ x, shrink k φ x = ∫ x, φ x := by
  rw [← Test.mirror_apply_zero, mirror_shrink h, shrink_apply (inv_ne_zero h), smul_zero, Test.mirror_apply_zero]

theorem anomaly_mul (h : k ≠ 0) (h' : l ≠ 0) : c.anomaly (k * l) = c.anomaly k + c.anomaly l := by
  have : shrink (k * l) (origin n) = shrink l (shrink k (origin n)) := by ext; simp [shrink_apply, h, h', mul_smul]
  rw [anomaly, this, c.G_shrink_of_integral h' ((integral_shrink h _).trans (integral_origin c.dim_ne_zero))]; simp [shrink_apply h, anomaly]

@[simp] theorem anomaly_one : c.anomaly 1 = 0 := by simpa using c.anomaly_mul one_ne_zero one_ne_zero

theorem anomaly_inv (k) : c.anomaly k⁻¹ = -c.anomaly k := by
  obtain rfl | h := eq_or_ne k 0
  · simp [anomaly, shrink]
  rw [eq_neg_iff_add_eq_zero, ← c.anomaly_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, anomaly_one]

theorem G_shrink (h : k ≠ 0) (φ) : c.G (shrink k φ) = c.G φ + φ 0 * c.anomaly k - (∫ x, φ x) * c.mirror.anomaly k := by
  have A := c.G_shrink_of_integral h (φ := φ - (∫ x, φ x) • Test.mirror (origin n)) (by rw [← Test.mirror_apply_zero, map_sub, map_smul]; simp)
  have B : c.G (shrink k (Test.mirror (origin n))) = -c.mirror.anomaly k := by rw [← anomaly_inv, anomaly, mirror_G, mirror_shrink (inv_ne_zero h), inv_inv]
  simp [B, integral_origin c.dim_ne_zero] at A; linarith

theorem smul_mem_core (k : ℚ) (h : x ∈ c.core) : k • x ∈ c.core := by
  obtain rfl | z := eq_or_ne k 0
  · simp
  exact scalarGL_mulVec z x ▸ (c.carries_scale z).mem_core.2 h

theorem tailPart_shrink_of_integral_zero (k) (h : ∫ x, φ x = 0) : c.late (shrink k φ) = c.late φ := by
  obtain rfl | o := eq_or_ne k 0
  · simp [shrink]
  obtain ⟨-, -, z⟩ | ⟨e, a, -, z⟩ := c.atomic_cases
  · simp [z]
  have f : c.fwd.scale k e = e := eq_of_forall_lt_iff <| (c.fwd.scale k).surjective.forall.2 fun s => by
    rw [OrderIso.lt_iff_lt, ← a, ← a, (c.carries_scale o).atomic]
  rw [z _ h, z _ ((integral_shrink o _).trans h), c.upto_shrink o, c.G_shrink_of_integral o h, f]; ring

end Grand.Chain
