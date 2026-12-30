import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.EntryHarmonics
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Hessian
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.QuadraticForms

noncomputable section

set_option maxSynthPendingDepth 3

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology Complex Matrix

variable {n : ℕ} {x : Point n} {J : Jets (Point n)} {ξ t : Vec n}

theorem dense_atoms {α : Vec n} {C : Set (Vec n)} (c : IsClosed C) (h : ∀ s, α ⬝ᵥ atomVec s ≠ 0 → (α ⬝ᵥ atomVec s)⁻¹ • atomVec s ∈ C) (e : α ⬝ᵥ t = 1) : t ∈ C := by
  have fl (a : ℝ) : Tendsto (fun r : ℝ => r⁻¹ * ⌊r * a⌋) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_inv_atTop_zero.const_sub a) tendsto_const_nhds ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with r z
    · rw [le_inv_mul_iff₀ z, mul_sub, mul_inv_cancel₀ z.ne']; exact (Int.sub_one_lt_floor _).le
    · exact (inv_mul_le_iff₀ z).2 (Int.floor_le _)
  have lim : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) • atomVec fun i => ⟨⌊r * (t i).re⌋, ⌊r * (t i).im⌋⟩) atTop (𝓝 t) := tendsto_pi_nhds.2 fun i => by
    simpa [atomVec, GaussianInt.toComplex_def, mul_add, mul_assoc] using (fl (t i).re).ofReal.add ((fl (t i).im).ofReal.mul_const I)
  have one := ((continuous_const.dotProduct continuous_id).tendsto' t 1 e).comp lim
  refine c.mem_of_tendsto (by simpa only [inv_one, one_smul] using (one.inv₀ one_ne_zero).smul lim) ((one.eventually_ne one_ne_zero).mono fun r ne => ?_)
  simp only [Function.comp, id, dotProduct_smul, smul_eq_mul, smul_smul] at ne ⊢
  rw [_root_.mul_inv_rev, inv_mul_cancel_right₀ (left_ne_zero_of_mul ne)]; exact h _ (right_ne_zero_of_mul ne)

theorem exists_dual {p : Vec n} (ne : p ≠ 0) : ∃ ξ, ξ ⬝ᵥ p = 1 :=
  have ⟨i, h⟩ := Function.ne_iff.1 ne
  ⟨Pi.single i (p i)⁻¹, by rw [single_dotProduct, inv_mul_cancel₀ h]⟩

theorem eq_phase {p b : Vec n} (ne : p ≠ 0) (h : ∀ ξ, ξ ⬝ᵥ p = 1 → (ξ ⬝ᵥ b).re = 0) : ∃ c : ℂ, c.re = 0 ∧ b = c • p := by
  obtain ⟨ξ, e⟩ := exists_dual ne
  refine ⟨_, h ξ e, funext fun i => ?_⟩
  by_contra no
  replace no : b i - p i * ξ ⬝ᵥ b ≠ 0 := sub_ne_zero.2 (by simpa [mul_comm] using no)
  have := h (ξ + (b i - p i * ξ ⬝ᵥ b)⁻¹ • (Pi.single i 1 - p i • ξ)) (by simp [e])
  simp only [add_dotProduct, smul_dotProduct, sub_dotProduct, single_dotProduct, one_mul, smul_eq_mul, inv_mul_cancel₀ no, add_re, h ξ e] at this
  simp at this

theorem flat_log (L : Point n →L[ℝ] ℂ) (ne : L x ≠ 0) (lin : ∀ v, L (I • v) = I * L v) (z : ∀ w, L (slideMap x w) = 0) (e : ∀ c d, ∃ k, (k = c ∨ k = d) ∧ ∀ v, L (spin c d v) = k * L v) :
    FlatJet x (jet (fun y => Real.log ‖L y‖) x) := by
  obtain ⟨-, a, b⟩ := jet_log L ne
  refine ⟨fun u v => by rw [b, b, mul_comm], fun w => by simp [b, lin, z, mul_div_assoc], fun w v => by simp [b, lin, z], fun c d p q => ?_, fun c d _ u => ?_⟩ <;> obtain ⟨k, o, e⟩ := e c d
  · rw [a, e, mul_div_cancel_right₀ _ ne]; obtain rfl | rfl := o <;> assumption
  · rw [a, b, e, e, mul_div_cancel_right₀ _ ne, mul_div_assoc, mul_comm, neg_add_cancel]

theorem exists_linear (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (f : FlatJet x J) : ∃ J' ∈ flatJets x ⊓ harmonic x, J'.1 = J.1 := by
  let T : Submodule ℝ (Module.Dual ℝ (Point n)) := (flatJets x ⊓ harmonic x).map (ContinuousLinearMap.coeLM ℝ ∘ₗ .fst ℝ _ _)
  suffices J.1.toLinearMap ∈ T from (Submodule.mem_map.1 this).imp fun _ h => ⟨h.1, ContinuousLinearMap.coe_injective h.2⟩
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T), Submodule.mem_dualAnnihilator]
  intro v m
  replace m {J} (a : FlatJet x J) (b : J ∈ harmonic x) : J.1 v = 0 := (Submodule.mem_dualCoannihilator v).1 m _ ⟨J, ⟨a, b⟩, rfl⟩
  obtain ⟨ξ, e⟩ := exists_dual hp
  obtain ⟨c, c0, hc⟩ := eq_phase (b := v.2.1) hp fun ξ e => by
    have ne : entryP ξ x ≠ 0 := by simp [e]
    have := m (flat_log _ ne (by simp) (by simp [slideMap_apply]) fun c d => ⟨c, by simp [spin_apply]⟩) (period_mem e)
    rw [(jet_log _ ne).2.1] at this; simpa [e] using this
  obtain ⟨d, d0, hd⟩ := eq_phase (b := v.2.2) hα fun t k => dense_atoms (C := {t | (t ⬝ᵥ v.2.2).re = 0}) (isClosed_eq (by fun_prop) continuous_const) (fun s ne => by
    have := m (flat_log (entryA (atomVec s)) ne (by simp) (by simp [slideMap_apply]) fun c d => ⟨d, by simp [spin_apply]⟩) (entry_mem e ne 0).1
    rw [(jet_log (x := x) (entryA (atomVec s)) ne).2.1] at this
    rwa [mem_setOf, smul_dotProduct, dotProduct_comm _ v.2.2, smul_eq_mul, inv_mul_eq_div]) ((dotProduct_comm _ _).trans k)
  have zero {p b : Vec n} (ne : p ≠ 0) (h : ∀ ξ, ξ ⬝ᵥ p = 1 → ξ ⬝ᵥ b = 0) : b = 0 := by
    obtain ⟨c, -, rfl⟩ := eq_phase (b := b) ne fun ξ e => by simp [h ξ e]
    obtain ⟨ξ, e⟩ := exists_dual ne
    simp [show c = 0 by simpa [e] using h ξ e]
  have rows (ξ : Vec n) (e : ξ ⬝ᵥ x.2.1 = 1) : ξ ᵥ* of v.1 = 0 := zero hα fun t k => dense_atoms (C := {t | t ⬝ᵥ ξ ᵥ* of v.1 = 0}) (isClosed_eq (by fun_prop) continuous_const) (fun s ne => by
    have k (c : ℂ) := m (J := (rePart c (entryG ξ (atomVec s)), 0)) (by constructor <;> simp [spin_apply]) (entry_mem e ne c).2.1
    rw [mem_setOf, smul_dotProduct, dotProduct_comm (atomVec s), ← dotProduct_mulVec]
    exact smul_eq_zero_of_right _ (Complex.ext (by simpa using k 1) (by simpa using k I))) ((dotProduct_comm _ _).trans k)
  have g : v.1 = 0 := funext₂ fun i k => congrFun (zero (b := fun i => v.1 i k) hp fun ξ e => congrFun (rows ξ e) k) i
  rw [show v = spin c d x from Prod.ext g (Prod.ext hc hd)]; exact f.first c d c0 d0

def harmonicForms (x : Point n) : Submodule ℝ (Point n → ℝ) :=
  (harmonic x ⊓ LinearMap.ker (.fst ℝ _ _)).map (⟨⟨fun J v => J.2 v v, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Jets (Point n) →ₗ[ℝ] Point n → ℝ)

def entryForm (x : Point n) (ξ t : Vec n) (c : ℂ) (v : Point n) : ℝ :=
  ((c * ξ ⬝ᵥ of v.1 *ᵥ t).re + (x.2.2 ⬝ᵥ t * ξ ⬝ᵥ v.2.1 + ξ ⬝ᵥ x.2.1 * v.2.2 ⬝ᵥ t).re) ^ 2 - (normSq c + 1) * (x.2.2 ⬝ᵥ t * ξ ⬝ᵥ v.2.1 + ξ ⬝ᵥ x.2.1 * v.2.2 ⬝ᵥ t).re ^ 2

theorem isClosed_entry {X : Type} [TopologicalSpace X] {ξ t : X → Vec n} (a : Continuous ξ) (b : Continuous t) (c) : IsClosed {s | entryForm x (ξ s) (t s) c ∈ harmonicForms x} :=
  have : FiniteDimensional ℝ (harmonicForms x) := by unfold harmonicForms; infer_instance
  (harmonicForms x).closed_of_finiteDimensional.preimage (continuous_pi fun v => by unfold entryForm; fun_prop)

theorem entryForm_mem (e : ξ ⬝ᵥ x.2.1 = 1) (k : x.2.2 ⬝ᵥ t = 1) (c) : entryForm x ξ t c ∈ harmonicForms x :=
  dense_atoms (isClosed_entry (x := x) (continuous_const (y := ξ)) continuous_id c) (fun s ne =>
    ⟨_, ⟨(entry_mem e ne (c * (x.2.2 ⬝ᵥ atomVec s)⁻¹)).2.2, by simp [square]⟩, funext fun v => by
      simp [entryForm, square, alphaAt, e, ne, mulVec_smul, mul_assoc, -mul_re]; ring⟩) k

theorem entryForm_zero (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (e : ξ ⬝ᵥ x.2.1 = 0) (k : x.2.2 ⬝ᵥ t = 0) : (fun v : Point n => ‖ξ ⬝ᵥ of v.1 *ᵥ t‖ ^ 2) ∈ harmonicForms x := by
  obtain ⟨η, a⟩ := exists_dual hp; obtain ⟨u, b⟩ := exists_dual hα
  rw [dotProduct_comm] at b
  have m (c : ℂ) := (isClosed_entry (x := x) (ξ := fun s : ℝ => ξ + (s : ℂ) • η) (t := fun s => t + (s : ℂ) • u) (by fun_prop) (by fun_prop) c).closure_subset_iff.2
    (fun s (ne : s ∈ ({0}ᶜ : Set ℝ)) => by
      have ne : (s : ℂ) ≠ 0 := by simpa using ne
      have sc (ξ t : Vec n) : entryForm x ((s : ℂ) • ξ) ((s : ℂ) • t) c = s ^ 4 • entryForm x ξ t c := by ext; simp [entryForm, mulVec_smul, -Complex.coe_smul]; ring
      have := (harmonicForms x).smul_mem (s ^ 4) (entryForm_mem (ξ := (s : ℂ)⁻¹ • ξ + η) (t := (s : ℂ)⁻¹ • t + u) (by simp [e, a]) (by simp [k, b]) c)
      rwa [← sc, smul_add, smul_add, smul_inv_smul₀ ne, smul_inv_smul₀ ne] at this) (dense_compl_singleton (0 : ℝ) 0)
  convert (harmonicForms x).add_mem (m 1).out (m I).out using 1
  ext; simp [entryForm, e, k, Complex.sq_norm, normSq_apply]; ring

theorem near_of_dual {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (H : Submodule ℝ (W → ℝ)) (P : W →L[ℝ] W) {Γ} (m : Γ ∈ H) (le : ∀ v, ‖v - P v‖ ^ 2 ≤ Γ v) {f : W → ℝ}
    (h : ∀ Λ : (W → ℝ) →ₗ[ℝ] ℝ, (∀ Q ∈ H, Λ Q = 0) → (∀ B : W →L[ℝ] W →L[ℝ] ℝ, Λ (fun v => B v v) = Λ fun v => B (P v) (P v)) → Λ f = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ Q ∈ H, ∀ v, Q v ≤ f v + ε * ‖v‖ ^ 2 := by
  let N : Submodule ℝ (W → ℝ) := ⟨⟨⟨{f | ∀ k : ℝ, ∀ ε > 0, ∃ Q ∈ H, ∀ v, Q v ≤ k * f v + ε * ‖v‖ ^ 2}, fun a b k ε e => by
    obtain ⟨_, a, p⟩ := a k _ (half_pos e); obtain ⟨_, b, q⟩ := b k _ (half_pos e)
    exact ⟨_, add_mem a b, fun v => by simp only [Pi.add_apply]; linarith [p v, q v]⟩⟩, fun k ε e => ⟨0, zero_mem _, fun v => by simp; positivity⟩⟩, fun c f a k => by simpa [mul_assoc] using a (k * c)⟩
  suffices f ∈ N by simpa using this 1 ε e
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N f).1 fun Λ z => ?_
  rw [Submodule.mem_dualAnnihilator] at z
  refine h Λ (fun Q m => z _ fun k ε e => ⟨_, H.smul_mem k m, fun v => by simp; positivity⟩) fun B => ?_
  rw [← sub_eq_zero, ← map_sub]
  refine z _ fun k ε e => ?_
  obtain ⟨C, b⟩ : ∃ C, ∀ v, |k * (B v v - B (P v) (P v))| ≤ C * ‖v - P v‖ * ‖v‖ :=
    ⟨_, fun v => le_of_eq_of_le (by rw [Real.norm_eq_abs]; congr 1; simp; ring) ((k • (B + (B.comp P).flip)).le_opNorm₂ (v - P v) v)⟩
  refine ⟨_, H.smul_mem (-(C ^ 2 / (4 * ε))) m, fun v => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, neg_mul]
  grw [← le v, ← (abs_le.1 (b v)).1]
  rw [← sub_nonneg]; exact le_of_le_of_eq (b := (C * ‖v - P v‖ - 2 * ε * ‖v‖) ^ 2 / (4 * ε)) (by positivity) (by field_simp; ring)

theorem exists_split (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (k : x.2.2 ⬝ᵥ t = 1) : ∃ w : Point n →ₗ[ℂ] Vec n × Vec n, (∀ v, (w v).2 ⬝ᵥ t = 0) ∧
    ∃ Γ ∈ harmonicForms x, ∀ v, ‖v - (slideMap x (w v) + periodMap n v.2)‖ ^ 2 ≤ Γ v := by
  obtain ⟨ξ, e⟩ := exists_dual hp
  refine ⟨⟨⟨fun v => (of v.1 *ᵥ t, ξ ᵥ* of v.1 - (ξ ⬝ᵥ of v.1 *ᵥ t) • x.2.2), fun u v => ?_⟩, fun c v => ?_⟩, fun v => by simp [k, dotProduct_mulVec], _,
    sum_mem (t := .univ) fun (j : Fin n × Fin n) _ => entryForm_zero (ξ := Pi.single j.1 1 - x.2.1 j.1 • ξ) (t := Pi.single j.2 1 - x.2.2 j.2 • t) hp hα (by simp [e]) (by simp [k]), fun v => ?_⟩
  · simp only [Prod.fst_add, ← of_add_of, add_mulVec, vecMul_add, dotProduct_add, Prod.mk_add_mk]; congr 1; module
  · simp only [Prod.smul_fst, ← smul_of, smul_mulVec, vecMul_smul, dotProduct_smul, Prod.smul_mk, RingHom.id_apply, smul_eq_mul]; congr 1; module
  rw [Finset.sum_apply]
  refine (Real.le_sqrt (norm_nonneg _) (by positivity)).1 (norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (i, j)))), by simp [slideMap_apply, periodMap_apply]⟩)
  congr 2
  simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, dotProduct_mulVec ξ _ (Pi.single j 1)]
  simp [slideMap_apply, periodMap_apply]; ring

theorem exists_quadratic (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (f : FlatJet x J) (z : J.1 = 0) {ε : ℝ} (hε : 0 < ε) : ∃ Q ∈ harmonicForms x, ∀ v, Q v ≤ J.2 v v + ε * ‖v‖ ^ 2 := by
  obtain ⟨ξ, e⟩ := exists_dual hp; obtain ⟨t, k⟩ := exists_dual hα
  rw [dotProduct_comm] at k
  obtain ⟨w, hw, Γ, m, le⟩ := exists_split hp hα k
  obtain ⟨P, hP⟩ : ∃ P : Point n →L[ℝ] Point n, ∀ v, P v = slideMap x (w v) + periodMap n v.2 := ⟨((slideMap x ∘ₗ w + periodMap n ∘ₗ .snd ℂ _ _).restrictScalars ℝ).toContinuousLinearMap, fun _ => rfl⟩
  refine near_of_dual _ P m (by simpa only [hP] using le) (fun Λ kills same => ?_) hε
  let W : Submodule ℂ (Vec n × Vec n) := LinearMap.ker (⟨⟨fun w => w.2 ⬝ᵥ t, by simp⟩, by simp⟩ : Vec n × Vec n →ₗ[ℂ] ℂ)
  let θ (v : Point n) : W × W := (⟨w v, hw v⟩, ⟨v.2 + (v.2.2 ⬝ᵥ t) • (x.2.1, -x.2.2), by simp [W, k]⟩)
  obtain ⟨B, hB⟩ : ∃ B : (Vec n × Vec n →ₗ[ℂ] Point n) → (Vec n × Vec n →ₗ[ℂ] Point n) → W →ₗ[ℝ] W →ₗ[ℝ] ℝ, ∀ f g u v, B f g u v = J.2 (f u) (g v) :=
    ⟨fun f g => J.2.toLinearMap₁₂.compl₁₂ ((f ∘ₗ W.subtype).restrictScalars ℝ) ((g ∘ₗ W.subtype).restrictScalars ℝ), fun _ _ _ _ => rfl⟩
  have null (c d : ℂ) (o : (c + d).re = 0) (u) : J.2 u (spin c d x) = 0 := by simpa [z] using f.second c d o u
  have : FiniteDimensional ℝ W := .trans ℝ ℂ W
  have key := harmonic_dual (W := W) (Λ ∘ₗ .funLeft ℝ ℝ θ) (r := ⟨(x.2.1, 0), by simp [W]⟩) ⟨⟨fun w => ξ ⬝ᵥ w.1.1, by simp⟩, by simp⟩ e (fun ζ one c => ?_)
    (B (slideMap x) (slideMap x)) (B (periodMap n) (slideMap x)).flip (B (periodMap n) (periodMap n)) (fun w => ?_)
    (fun w => by simpa only [hB, Submodule.coe_smul, (slideMap x).map_smul, (periodMap n).map_smul] using f.laplace w)
    fun w v => by simpa only [LinearMap.flip_apply, hB, Submodule.coe_smul, (slideMap x).map_smul, (periodMap n).map_smul] using f.mixed w v
  · refine (same _).trans ((congrArg Λ (funext fun v => ?_)).trans key)
    have e : periodMap n ((v.2.2 ⬝ᵥ t) • (x.2.1, -x.2.2)) = spin (v.2.2 ⬝ᵥ t) (-(v.2.2 ⬝ᵥ t)) x := by simp [periodMap_apply, spin_apply]
    have n1 := null (v.2.2 ⬝ᵥ t) (-(v.2.2 ⬝ᵥ t)) (by simp)
    simp only [LinearMap.funLeft_apply, LinearMap.flip_apply, hB, θ, hP, map_add, e, ContinuousLinearMap.add_apply, n1, fun u => (f.symm _ _).trans (n1 u)]
    linarith only [f.symm (slideMap x (w v)) (periodMap n v.2)]
  · obtain ⟨ζ', rfl⟩ := ζ.exists_extend
    obtain ⟨η, u, hu, hζ⟩ : ∃ η u : Vec n, x.2.2 ⬝ᵥ u = 1 ∧ ∀ w : W, (ζ' ∘ₗ W.subtype) w = η ⬝ᵥ w.1.1 + w.1.2 ⬝ᵥ u := by
      obtain ⟨η, a⟩ := (dotProductEquiv ℂ (Fin n)).surjective (ζ' ∘ₗ .inl ℂ _ _); obtain ⟨u, b⟩ := (dotProductEquiv ℂ (Fin n)).surjective (ζ' ∘ₗ .inr ℂ _ _)
      refine ⟨η, u + (1 - x.2.2 ⬝ᵥ u) • t, by simp [k], fun w => ?_⟩
      rw [← ζ'.coprod_comp_inl_inr, ← a, ← b]; simp [show w.1.2 ⬝ᵥ t = 0 from w.2, dotProduct_comm u]
    replace one : η ⬝ᵥ x.2.1 = 1 := by rw [hζ] at one; simpa using one
    let ℓ := rePart 1 (entryP η) + rePart 1 (entryA u)
    refine Eq.trans (congrArg Λ (funext fun v => ?_)) ((same (square (rePart c (entryG η u) + ℓ) - (normSq c + 1) • square ℓ).2).symm.trans
      ((congrArg Λ (funext fun v => by simp [square, ℓ, entryForm, one, hu, -mul_re]; ring)).trans (kills _ (entryForm_mem one hu c))))
    have e1 : entryG η u (P v) = η ⬝ᵥ (w v).1 + (w v).2 ⬝ᵥ u := by
      rw [entryG_apply, show of (P v).1 = vecMulVec (w v).1 x.2.2 + vecMulVec x.2.1 (w v).2 by ext; simp [hP, slideMap_apply, periodMap_apply, vecMulVec]]
      simp [add_mulVec, vecMulVec_mulVec, one, hu]
    have e2 : ℓ (P v) = (η ⬝ᵥ (θ v).2.1.1 + (θ v).2.1.2 ⬝ᵥ u).re := by simp [ℓ, θ, hP, slideMap_apply, periodMap_apply, one, hu]; ring
    simp only [LinearMap.funLeft_apply, hζ, square, Prod.snd_sub, Prod.smul_snd, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.add_apply, rePart_apply, e1, e2, smul_eq_mul, θ]
    ring
  · have e : periodMap n (I • (x.2.1, 0)) = spin I 0 x := by simp [periodMap_apply, spin_apply]
    have n1 := null I 0 (by simp)
    simp only [LinearMap.flip_apply, hB, Submodule.coe_smul, e]
    exact ⟨(f.symm _ _).trans (n1 _), n1 _, (f.symm _ _).trans (n1 _)⟩

theorem exists_harmonic (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (f : FlatJet x J) {ε : ℝ} (hε : 0 < ε) : ∃ J' ∈ harmonic x, J'.1 = J.1 ∧ ∀ v, J'.2 v v ≤ J.2 v v + ε * ‖v‖ ^ 2 := by
  obtain ⟨A, ⟨a, b⟩, e⟩ := exists_linear hp hα f
  obtain ⟨_, ⟨B, ⟨c, d : B.1 = 0⟩, rfl⟩, le⟩ := exists_quadratic (J := J - A) hp hα ((flatJets x).sub_mem f a) (by simp [e]) hε
  exact ⟨A + B, add_mem b c, by simp [e, d], fun v => by have := le v; simp at this ⊢; linarith⟩

end FormsAsCovers.Infinity.Unit
