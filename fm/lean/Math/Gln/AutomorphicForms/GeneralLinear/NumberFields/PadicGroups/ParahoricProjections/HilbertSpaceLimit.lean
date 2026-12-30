import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.ProjectionLayers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalTranslates

open NumberField Filter RamanujanSelberg Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions Layer
open GeneralLinearForms.WhittakerRays (act)
namespace Op
variable {m : ℕ}

theorem layers_rel {V W : Type} [AddCommGroup V] [AddCommGroup W] {e : Fin m → V → V} {e' : Fin m → W → W} (ρ : V → W → Prop)
    (h : ∀ i x y, ρ x y → ρ (x - e i x) (y - e' i y)) {x y} (h0 : ρ x y) (t) : ρ (layers e t x) (layers e' t y) := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [layers, layers]
    induction (Finset.univ.filter fun i : Fin m => i.val % 2 = t % 2).toList with
    | nil => exact ih
    | cons i l ih => exact h _ _ _ ih

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ε : ℝ}
def Cyc (ε : ℝ) (e : Fin m → Module.End ℂ V) : Prop := (∀ i, (e i).IsSymmetric ∧ e i * e i = e i) ∧
  ∀ i j, if Next i j then ∀ x, e i x = 0 → e j (e i (e j x)) = (ε ^ 2 : ℂ) • e j x else Commute (e i) (e j)
omit [CompleteSpace V] in
theorem Cyc.cont {e : Fin m → Module.End ℂ V} (h : Cyc ε e) (i) : Continuous (e i) :=
  AddMonoidHomClass.continuous_of_bound (e i) 1 fun x => by rw [one_mul]; exact norm_projection_le₂ (h.1 i) x
variable (he : Even m) (hm : 4 ≤ m) (h0 : 0 ≤ ε) (h8 : ε ≤ 1 / 8)
include he hm h0 h8
theorem lim_one {e : Fin m → Module.End ℂ V} (h : Cyc ε e) (x) (hx : ∀ i : Fin m, Odd i.val → e i x = 0) :
    ∃ y, ‖y‖ ≤ ‖x‖ ∧ (∀ i, e i y = 0) ∧ (∀ t, ‖L e t x - y‖ ≤ 2 * m * (4 * ε) ^ t * ‖x‖) ∧
      ∀ A : Module.End ℂ V, Continuous A → (∀ i, Commute A (e i)) → A x = 0 → A y = 0 := by
  have M := main h.1 he hm h0 h.2 h8 x hx
  have s : ∑ i, ‖e i x‖ ≤ m * ‖x‖ := (Finset.sum_le_sum fun i _ => norm_projection_le₂ (h.1 i) x).trans_eq (by simp)
  have z : Tendsto (fun t : ℕ => (4 * ε) ^ t * ∑ i, ‖e i x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 4 * ε) (by positivity) (by linarith)).mul_const (∑ i, ‖e i x‖)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun t => L e t x) (fun t => 2 * ((4 * ε) ^ t * ∑ i, ‖e i x‖))
    (fun a b c => by rw [dist_comm, dist_eq_norm, ← mul_assoc]; exact (M a).2 b c) (by simpa using z.const_mul 2))
  refine ⟨y, le_of_tendsto' hy.norm fun t => L_le h.1 t x, fun i => ?_, fun t => ?_, fun A c a b => ?_⟩
  · exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (((h.cont i).tendsto y).comp hy).norm z fun t =>
      (Finset.single_le_sum (f := fun i => ‖e i (L e t x)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (M t).1)
  · rw [norm_sub_rev]
    refine le_of_tendsto (hy.sub_const _).norm ((eventually_ge_atTop t).mono fun u hu => ((M t).2 u hu).trans ?_)
    exact (mul_le_mul_of_nonneg_left s (by positivity)).trans_eq (by ring)
  · refine tendsto_nhds_unique ((c.tendsto y).comp hy) (tendsto_const_nhds.congr fun t => ?_)
    have : A (L e t x) = L e t (A x) := congr($((L_comm a t).eq) x)
    rw [b, map_zero] at this; exact this.symm

theorem lim_list {ι : Type} (e : ι → Fin m → Module.End ℂ V) (l : List ι) (hl : l.Nodup) (h : ∀ v ∈ l, Cyc ε (e v))
    (hc : ∀ v ∈ l, ∀ w ∈ l, v ≠ w → ∀ i j, Commute (e v i) (e w j)) (x) (hx : ∀ v ∈ l, ∀ i : Fin m, Odd i.val → e v i x = 0) :
    ∃ y, ‖y‖ ≤ ‖x‖ ∧ (∀ v ∈ l, ∀ i, e v i y = 0) ∧ (∀ t, ‖l.foldr (fun v => L (e v) t) x - y‖ ≤ l.length * (2 * m * (4 * ε) ^ t * ‖x‖)) ∧
      ∀ A : Module.End ℂ V, Continuous A → (∀ v ∈ l, ∀ i, Commute A (e v i)) → A x = 0 → A y = 0 := by
  induction l with
  | nil => exact ⟨x, le_rfl, by simp, by simp, fun _ _ _ => id⟩
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    have i1 : v ∈ v :: l := by simp
    have i2 {w} (c : w ∈ l) : w ∈ v :: l := by simp [c]
    have ne {w} (c : w ∈ l) : v ≠ w := fun d => hl.1 (d ▸ c)
    obtain ⟨y, a1, a2, a3, a4⟩ := ih hl.2 (fun w c => h w (i2 c)) (fun w c u d => hc w (i2 c) u (i2 d)) fun w c => hx w (i2 c)
    obtain ⟨z, b1, b2, b3, b4⟩ := lim_one he hm h0 h8 (h v i1) y fun i o =>
      a4 _ ((h v i1).cont i) (fun w c => hc v i1 w (i2 c) (ne c) i) (hx v i1 i o)
    refine ⟨z, b1.trans a1, fun w c i => ?_, fun t => ?_, fun A c a b => b4 A c (a v i1) (a4 A c (fun w d => a w (i2 d)) b)⟩
    · rcases List.mem_cons.1 c with rfl | d
      exacts [b2 i, b4 _ ((h w c).cont i) (hc w c v i1 (ne d).symm i) (a2 w d i)]
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (L (e v) t y) _).trans ?_
      rw [List.foldr_cons, ← map_sub, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ((L_le (h v i1).1 t _).trans (a3 t)) ((b3 t).trans (mul_le_mul_of_nonneg_left a1 (by positivity)))
end

theorem eps {l : ℝ} (h : 256 ≤ l) : ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 1 / 8 ∧ ε ^ 2 = l / (l + 1) ^ 2 ∧ ∀ t : ℕ, (4 * ε) ^ t ≤ l ^ (-t / 4 : ℝ) := by
  have l0 : 0 < l := by linarith
  obtain ⟨s, s0, hs, e⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 4 = l ∧ ∀ t : ℕ, l ^ (-t / 4 : ℝ) = (1 / s) ^ t := by
    refine ⟨l ^ (1 / 4 : ℝ), by positivity, ?_, fun t => ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul l0.le]; norm_num
    · rw [one_div, ← Real.rpow_neg l0.le, ← Real.rpow_natCast, ← Real.rpow_mul l0.le]; congr 1; ring
  have s4 : 4 ≤ s := le_of_not_gt fun c => by have := pow_lt_pow_left₀ c s0.le (n := 4) (by norm_num); linarith
  have b : 4 * (s ^ 2 / (l + 1)) ≤ 1 / s := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) s0]; nlinarith [pow_pos s0 3]
  have c : 1 / s ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) s4
  exact ⟨s ^ 2 / (l + 1), by positivity, by linarith, by rw [div_pow, ← pow_mul, hs], fun t => e t ▸ pow_le_pow_left₀ (by positivity) b t⟩

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {H : Type} [Group H] (j : AdicGeneralLinear v m →* H)
theorem eP_mul_eq_eP_id (i) (φ : H → ℂ) (g : H) : (fun x => eP v j i φ (g * j x)) = eP v (.id _) i fun x => φ (g * j x) := by
  funext x; simp only [eP, map_mul, mul_assoc, MonoidHom.id_apply]
theorem rel (B : IwahoriBraidRelations v m) {φ : H → ℂ} (h : Fix v j (iwahoriSet₅ v m) φ) (i) : letI e := eP (m := m) v j
    Fix v j (para v i) (e i φ) ∧ e i (e i φ) = e i φ ∧
    ∀ i', if Next i i' then e i φ = 0 → e i' (e i (e i' φ)) = (q v / (q v + 1) ^ 2 : ℝ) • e i' φ else e i (e i' φ) = e i' (e i φ) := by
  have f (g) : Fix v (.id _) (iwahoriSet₅ v m) fun x => φ (g * j x) := fun x hx y => by
    simp only [MonoidHom.id_apply, map_mul, ← mul_assoc]; exact h x hx _
  have ext {a b : H → ℂ} (c : ∀ g, (fun x => a (g * j x)) = fun x => b (g * j x)) : a = b := funext fun g => by simpa using congrFun (c g) 1
  have R g := B.rel _ (f g) i
  refine ⟨fun x hx g => ?_, ext fun g => ?_, fun i' => ?_⟩
  · have := (R g).1 x hx 1
    rw [← eP_mul_eq_eP_id] at this; simpa using this
  · simp only [eP_mul_eq_eP_id]
    exact (B.rel _ (fun x hx => (R g).1 x ((B.grp.2.2 i).1 hx)) i).2.1 (R g).1
  · split_ifs with c
    · refine fun z => ext fun g => ?_
      have := (R g).2.2 i'
      rw [if_pos c] at this
      simp only [eP_mul_eq_eP_id]
      rw [this (by rw [← eP_mul_eq_eP_id, z]; rfl), ← eP_mul_eq_eP_id]; rfl
    · refine ext fun g => ?_
      have := (R g).2.2 i'
      rw [if_neg c] at this
      simp only [eP_mul_eq_eP_id]; exact this
theorem eP_one_eq_one (B : IwahoriBraidRelations v m) (i) : eP v j i 1 = 1 := funext fun _ => congrFun ((B.rel 1 (fun _ _ _ => rfl) i).2.1 fun _ _ _ => rfl) 1

end Op
end GeneralLinearForms.Steinberg
