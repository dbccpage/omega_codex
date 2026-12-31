import Gln.GaussianModel.AllRanks.ShtukaLowerBound.FarCycle.SmallSystemAbsorption
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.FarCycles

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Varieties
open Fintype (card)
variable {Φ : Lin} [Tensor Φ] [Complete Φ] {ι I κ : Type} [Fintype ι] [Finite κ] {𝓕 : Varieties (fun _ : I => Φ) ι} {X : I → Sys Φ} {c v t s η Λ Λ' : ℝ}

theorem exists_kernel [Nonempty κ] {k : SubField Φ} (r : k.Rich) (A : Φ.Sub κ) (p : 0 < exc ⊤ A) :
    ∃ K, (sys ⊤ K).Over k ⊤ ∧ (∀ T : Class Φ, k.toClass ≤ T → T A → T K) ∧ ∀ h : Cost k, h.sys (sys ⊤ K) = h A / exc ⊤ A := by
  obtain ⟨S, c, o⟩ := exists_on A
  obtain ⟨P, q, m, o'⟩ := exists_packing r κ c
  have i := On.indep_compl o o'
  have e := q.excess_pack_eq_div_card Indep.top_left i
  have n : 0 < Nat.card κ := Nat.card_pos
  rw [q.packs.pack_top] at e
  refine ⟨pack P A, Sys.over_sys.2 ⟨k.top, trivial, by rw [e]; positivity⟩, fun T l a => T.pack (l m) a, fun h => ?_⟩
  have : h (pack P A) = h (A ⊓ (packBase P).pow κ) := le_antisymm
    (by grw [← q.packs.pack_inf_base, pack, h.map_le, h.inf_le, h.comap_le, h.const m, zero_add])
    (by grw [← q.packs.unpack_pack, unpack, h.map_le, h.inf_le, h.comap_le, h.const m, zero_add])
  rw [Cost.sys_sys, top_inf_eq, this, e, h.inf_pow r (k.packBase m) i.base, q.rk_base]; field_simp

theorem hullAt_div_anti (x : 𝓕.Over X) (p : 0 < s) (l : 0 < Λ) (le : Λ ≤ Λ') : 𝓕.hullAt X (fun _ => s) Λ' / Λ' * Λ ≤ 𝓕.hullAt X (fun _ => s) Λ := by
  obtain ⟨P, κ, pad, h⟩ := exists_isPad (X := fun _ : Unit => X) (fun _ => x) fun _ => p
  have l' := l.trans_le le
  rw [← (h ()).2 _ l.le, ← (h ()).2 _ l'.le]
  convert mul_hullIn_le (pad.box.even.over.mul x) pad.unit_pos l'.le (div_pos l l').le ((div_le_one l').2 le) using 1 <;> field_simp

theorem rational_prod {α : Type*} {X : α → I → Sys Φ} (x : ∀ j, 𝓕.Rational (X j)) (s : Finset α) :
    𝓕.Rational (∏ j ∈ s, X j) ∧ 𝓕.cls (∏ j ∈ s, X j) = ∑ j ∈ s, 𝓕.cls (X j) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.one, cls_one⟩
  | cons j s _ ih => rw [prod_cons, sum_cons, ← ih.2]; exact ⟨(x j).mul ih.1, cls_mul (x j) ih.1⟩

theorem exists_boxes (V : Variety Φ ι) (p : 0 < s) : ∃ E : ℝ → ι → Sys Φ, ∀ r > 0, Height.IsBox V.height (E r) (fun _ => s * r) r⁻¹ r⁻¹ := by
  choose! E _ h _ using fun r (q : 0 < r) => V.exists_pad ∅ (fun _ => mul_pos p q) (inv_pos.2 q)
  exact ⟨E, h⟩

theorem Densities.box (d : Densities) {V : Variety Φ ι} {E : ℕ → ι → Sys Φ}
    (h : ∀ᶠ n in d.𝒰, Height.IsBox V.height (E n) (fun _ => s * d.r n) (d.r n)⁻¹ (d.r n)⁻¹) : (inUnits V d.𝒰 d.r d.pos).Box (fun n => ∏ i, E n i) fun _ => s := by
  classical
  refine box_of_factors (V := fun i n => E n i) (even_of_isBox (d := fun _ _ => s) (a := fun _ => s) (fun _ => tendsto_const_nhds) fun ε e => ?_) (.of_forall fun _ => rfl)
  filter_upwards [h, d.tendsto.inv_tendsto_atTop.eventually_le_const e] with n h le
  exact h.mono (le.trans (le_mul_of_one_le_right e.le (d.one_le n))) le

theorem cls_le_of_near (V : Variety Φ ι) (top : V.field = ⊤) (d : Densities) (e : 0 < η) : ∃ δ > 0, ∀ (x : ℕ → InvertibleMatrixClass Φ) (G : ℕ → Sys Φ),
    let 𝓕 := inUnits V d.𝒰 d.r d.pos; Agree (fun n => sizeCostPlusError V top (d.r n)) d.𝒰 x x → 𝓕.Rational G →
    (∀ᶠ n in d.𝒰, ∃ (a : Auto Φ) (A : _), dist A a.1.graph ≤ 1 / 4 ∧ (∀ h : Cost V.const, h A ≤ 2 * h.sys (G n)) ∧
      ∀ i, tiltedCostHeight (V.height i) (d.r n) top (matrixClass a / x n).graph ≤ δ * d.r n) →
    (𝓕.cls fun n => pairSys V.const (x n)) ≤ (4 : ℝ) • 𝓕.cls G + η • 𝓕.rulings := by
  obtain ⟨δ, δ0, main⟩ := cost_nonincreasing_le_of_near V top
  obtain ⟨u, u0, small⟩ := exists_between (lt_min one_pos (show 0 < η / 68 by positivity))
  rw [lt_min_iff] at small
  refine ⟨δ * u, by positivity, fun x G self g near => ?_⟩
  have : ∀ᶠ n in d.𝒰, ∃ E, Height.IsBox V.height E (fun _ => u * d.r n) (d.r n)⁻¹ (d.r n)⁻¹ ∧ ∀ (M) {Λ : ℝ} (l : 0 ≤ Λ),
      let h := excess M V.rich l; h (x n).graph ≤ 4 * h.sys (G n) + 68 * h.sys (∏ i, E i) + 4 * h (x n / x n).graph := near.mono fun n ⟨a, A, near, le, t⟩ => by
    have p := d.pos n
    obtain ⟨E, b, h⟩ := main _ (mul_pos u0 p) _ (inv_pos.2 p) (x n) a A near fun i => le_trans (tiltHt_mono (abs_nonneg _) (by
      rw [abs_mul, abs_of_pos u0]; exact mul_le_of_le_one_left (abs_nonneg _) small.1.le) _) ((t i).trans_eq (mul_assoc ..))
    exact ⟨E, b, fun M Λ l => (h M l).trans (by linarith [le (excess M V.rich l)])⟩
  obtain ⟨E, h⟩ := this.choice
  have b := d.box (h.mono fun _ => And.left)
  have z := self.deg_eq d.pos
  refine le_trans ?_ (add_le_add_right (smul_le_smul_of_nonneg_right (show 68 * u ≤ η by linarith) (Nef.nonneg (nef_rulings _))) _)
  by_cases r : (inUnits V d.𝒰 d.r d.pos).Rational fun n => pairSys V.const (x n)
  swap
  · rw [cls_of_not r]; exact add_nonneg (smul_nonneg (by simp) (Nef.cls G).nonneg) (smul_nonneg (by positivity) (Nef.nonneg (nef_rulings _)))
  let X := ![G, fun n => ∏ i, E n i, fun n => pairSys V.const (x n / x n), fun n => pairSys V.const (x n), 1]
  have all (j) : (inUnits V d.𝒰 d.r d.pos).Rational (X j) := by fin_cases j; exacts [g, b.even.rational, z.1, r, .one]
  have o := eventually_all.2 fun j => (all j).over
  have := sum_cls_nonneg (X := X) (q := ![4, 68, 4, -1, -75]) (by norm_num [Fin.sum_univ_succ]) (fun j _ => all j) (fun _ => tendsto_const_nhds) (by
    filter_upwards [o, h] with n o h M m Λ l
    have u := h.2 M l
    have v := hull_mul_eq V.rich l (o 4) m
    simp only [hull_mul_eq V.rich l (o _) m]
    simp [X, Fin.sum_univ_succ, cost_sys_pairSys_eq_graph V.rich] at u v ⊢; linarith) (o.mono fun _ h j => (h j).source)
  rw [← sub_nonneg]; convert this using 1
  simp [X, Fin.sum_univ_succ, cls_eq_zero z.2, cls_one, b.cls_eq, rulings, ← smul_sum, mul_smul, sub_eq_add_neg, add_assoc]

variable [Nonempty ι]

theorem le_volume (c0 : 0 ≤ c) (h : ∀ᶠ s in 𝓕.slow, c • (𝓕.scale s).rulings ≤ 𝓕.up s (𝓕.cls X)) : c ^ card ι ≤ 𝓕.volume (𝓕.cls X) := by
  obtain ⟨s, h, e, n⟩ := (h.and ((volume_up (.cls X)).and (Nef.cls X).up)).exists
  obtain ⟨E, b⟩ := (𝓕.scale s).exists_box (a := fun _ => 1) fun _ => zero_le_one
  have one : 1 ≤ (𝓕.scale s).volume (𝓕.scale s).rulings := by simpa [b.hull_eq, b.cls_eq, rulings] using hull_pow_le b.even.rational zero_le_one
  grw [← e, ← volume_mono (Nef.smul c0 (nef_rulings _)) n h, volume_smul (nef_rulings _) c0, ← one, mul_one]

theorem eventually_hull_pow (x : 𝓕.Rational X) (v0 : 0 < v) (le : v ≤ 𝓕.volume (𝓕.cls X)) (t0 : 0 < t) : ∀ᶠ p : ℕ in atTop, ∀ s ≥ p / t, ∀ E,
    𝓕.Box E (fun _ => s) → (1 - t⁻¹) * (v * p ^ card ι) ≤ 𝓕.hull (X ^ p * E) (v * p ^ card ι) := by
  obtain ⟨δ, δ0, h⟩ := hullAt_le_hull_mul 𝓕 (ε := t⁻¹ / 2) (by positivity)
  obtain ⟨η, vol, η0, small⟩ := ((hasVolume x v v0.le (t⁻¹ / 2 * v) (by positivity)).and (Ioc_mem_nhdsGT (div_pos δ0 t0))).exists
  filter_upwards [vol, eventually_gt_atTop 0] with p vol p0 s big E b
  have u := h (x.over.pow p) b (b := fun _ => η * p) (Λ := v * p ^ card ι) (fun _ => ⟨by positivity, by grw [small, big]; exact le_of_eq (by ring)⟩) (by positivity)
  rw [min_eq_right le, abs_le, le_sub_iff_add_le, le_div_iff₀ (by positivity)] at vol
  linarith [vol.1]

end Grand.Lower
