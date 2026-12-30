import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.MultiscaleMean
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.Fixed
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Packing
open Shtuka₂ Shtuka₂.Count FiniteCoverTheory.Flags Real

section
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem clusters (q : ℕ) {ε : ℝ} (ε0 : 0 < ε) {C : ℕ} (hC : 421 ≤ C) :
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (V T δ : ℝ), ε⁻¹ ≤ T → 1 ≤ T → log (Fintype.card ι) ≤ T → 0 < δ →
      δ * (4 * T) ^ C ≤ 1 → 4 * exp (V / 2 - T) ≤ (δ / 8) ^ 2 →
      ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧ ∀ {N S : System} {α : Type} [Fintype α]
      {μ : α → ℝ} {Λ : ℝ → Rule N S α} {Ω : Type} [Finite Ω] [Nonempty Ω] (ρ : α → N.Flag Ω) (e : ι → α → N.Flag Ω)
      (K : α → ℝ) (σ : ℝ), N.Exact → S.Exact → IsFlow μ Λ → 0 < σ → (∀ a, Gaussian (V * σ ^ 2) (ρ a)) →
      (∀ x a, Gaussian (V * σ ^ 2) (e x a)) → (∀ x a, dist (ρ a) (e x a) ≤ σ) → (∀ a, (Set.range (e · a)).ncard ≤ exp (K a)) →
      (∀ x, σ * (1 - δ / 4) ≤ dist (blend Λ s Ω ρ) (blend Λ s Ω (e x))) →
      Clusters q (σ * (ε + δ)) (∑ a, μ a * K a + 2 * q) (blend Λ s Ω ρ) fun x => blend Λ s Ω (e x) := by
  intro ι _ _ V T δ εT hT hι δ0 δ1 tail
  have δ2 : δ ≤ 1 := (le_mul_of_one_le_right δ0.le (one_le_pow₀ (by linarith))).trans δ1
  have Tε : (4 * T)⁻¹ ≤ ε := inv_le_of_inv_le₀ ε0 (by linarith)
  obtain ⟨m, s, one, hs⟩ := clusters_capped q ι (M := 4 * T) (by linarith) (by linarith) δ0
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hC) δ0.le).trans δ1)
  refine ⟨m, s, one, fun {N S α _ μ Λ Ω _ _} ρ e K σ hN hS f σ0 gρ ge de few far => ?_⟩
  have σ1 := inv_pos.2 σ0
  have f' : IsFlow μ fun s => Λ (σ * s) := ⟨fun h => f.mean (mul_pos σ0 h), fun C a b => by
    rw [f.dil_eq C (mul_pos σ0 a) b, mul_left_comm]⟩
  have Φ := f'.blend hS one
  have t := N.total_eq Ω
  let Q (y : N.Flag Ω) := squeeze T ((σ⁻¹ : ℝ) • y : GaussianFoundations.Flag _)
  let u (y : S.Flag Ω) := GaussianFoundations.Flag.shift ((σ⁻¹ : ℝ) • y : GaussianFoundations.Flag _) (2 * T)
  have du (x y) : dist x y = σ * dist (u x) (u y) := by simp only [u, dist_shift, dist_dil σ1.le]; field_simp
  have close {C : α → N.Flag Ω} (g : ∀ a, Gaussian (V * σ ^ 2) (C a)) :
      dist (u (blend Λ s Ω C)) (blend (fun s => Λ (σ * s)) s Ω fun a => Q (C a)) ≤ δ / 8 := by
    have : u (blend Λ s Ω C) = blend (fun s => Λ (σ * s)) s Ω fun a => GaussianFoundations.Flag.shift ((σ⁻¹ : ℝ) • C a : GaussianFoundations.Flag _) (2 * T) := by
      rw [Φ.shift_const]
      simp only [u, blend, f.dil_eq C (mul_pos σ0 (one_pos.trans_le (one _))) σ1, inv_mul_cancel_left₀ σ0.ne']
      rw [dil_bar]
    rw [this]
    refine Φ.dist_le fun a => le_of_sq_le_sq ((Gaussian.dist_squeeze t ?_ (by linarith)).trans tail) (by positivity)
    obtain ⟨v, l, e⟩ := g a
    refine ⟨_, ?_, by rw [GaussianFoundations.Flag.smul_eq _ σ1.le, GaussianFoundations.Flag.law_comp, e, ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]⟩
    change σ⁻¹ ^ 2 * v ≤ V
    grw [l]
    exact le_of_eq (by field_simp)
  refine (hs (fun a => Q (ρ a)) (fun x a => Q (e x a)) K hN hS f' (fun _ => inCap_squeeze t (by linarith) _)
    (fun _ _ => inCap_squeeze t (by linarith) _) (fun _ _ => by simp only [Q, len_squeeze t]) (fun x a => ?_) (fun a => ?_)
    fun x => ?_).imp fun A ⟨a, b⟩ => ⟨fun i lt => ⟨(a i lt).1, fun x hx y hy => ?_⟩, b⟩
  · refine (dist_squeeze t _ _).trans ?_
    rw [dist_dil σ1.le]
    exact inv_mul_le_one_of_le₀ (de x a) σ0.le
  · refine le_trans (Nat.cast_le.2 ?_) (few a)
    rw [Set.range_comp' Q]
    exact Set.ncard_image_le (Set.finite_range _)
  · have a := far x
    rw [du, mul_le_mul_iff_right₀ σ0] at a
    have b := a.trans (dist_triangle4 _ (blend (fun s => Λ (σ * s)) s Ω fun a => Q (ρ a))
      (blend (fun s => Λ (σ * s)) s Ω fun a => Q (e x a)) _)
    grw [close gρ, dist_comm _ (u _), close (ge x)] at b
    nlinarith
  · have d := ((a i lt).2 x hx y hy).trans Tε
    have l := level_mem lt
    generalize ((i + 1) / (q + 2) : ℝ) = v at d l
    have k (x) := dist_along l (close gρ) (close (ge x))
    have au (R X) : along v (u R) (u X) = u (along v R X) := by
      simp only [along, u, GaussianFoundations.Flag.smul_shift _ l.1, GaussianFoundations.Flag.smul_shift _ (sub_nonneg.2 l.2), shift_add_shift, flag_smul_add, dil_comm σ⁻¹]
      congr 1; ring
    simp only [au] at k
    rw [du]
    gcongr
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three (k x) d ((dist_comm _ _).trans_le (k y))).trans ?_)
    linarith

end

open Equiv

open Dither in
theorem fixed_index (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) {C : ℕ} (hC : 421 ≤ C) :
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (B : ℕ) [NeZero B] (V T δ η : ℝ), 0 < log B → ε⁻¹ ≤ T → 1 ≤ T →
      log (Fintype.card ι) ≤ T → 0 < δ → δ * (4 * T) ^ C ≤ 1 → 4 * exp (V / 2 - T) ≤ (δ / 8) ^ 2 → 0 ≤ η →
      log (Fintype.card ι) + log B ≤ V * log B → 10000 * √(2 * (η * (V * log B) + 3 * √η)) ≤ √(log B) * δ / 8 →
      ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧ ∀ {N S : System} {α : Type} [Fintype α] {μ : α → ℝ}
      {Λ : ℝ → Rule N S α} {X : Type} [AddCommGroup X] [Finite X] {q : α → Setoid X} {k : ℕ} {K : α → ℝ},
      ι ≃ X → (∀ a, Dither (q a) B η k (K a)) → N.Exact → S.Exact → IsFlow μ Λ →
      ∃ Ξ : ℕ → Finset X, (∀ i, (Ξ i).Nonempty) ∧
        (∀ i < n, ∀ x ∈ Ξ i, ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (f : Ω → X),
          moved S (slide fun z : Ω × Fin B => f z.1 + z.2.1 • x) (S.oplus (S.oplus 0 (S.whole _ (-((i + 1) / (n + 2)))))
            (blend Λ s X fun a => (N.read (q a) + N.whole X (-1) : GaussianFoundations.Flag _))) ≤
          2 * √(log B) * (ε + 2 * δ) + 30000 * √(2 * log k)) ∧
        (∑ i ∈ Finset.range n, log (Fintype.card ι / (Ξ i).card)) / (n + 2) ≤ ∑ a, μ a * K a + 2 * n := by
  classical
  intro ι _ _ B _ V T δ η B0 εT nT hT δ0 δ1 tail η0 hV fano
  obtain ⟨m, s, one, hs⟩ := clusters n ε0 hC ι V T δ εT nT hT δ0 δ1 tail
  refine ⟨m, s, one, fun {N S α _ μ Λ X _ _ q k K} g D hN hS fl => ?_⟩
  have Φ := fl.blend hS one
  have σ0 := sqrt_pos.2 B0
  have σ2 := sq_sqrt B0.le
  generalize √(log B) = σ at *
  rw [← Nat.card_eq_fintype_card, Nat.card_congr g] at hV
  have p := isReading_blur D
  let Y (r : Setoid (Fin B)) (a) := N.read ((blur D a).prod r)
  let E (r) (x : X) (a) := N.move (plain D ((D a).rounding₂ x)).symm (Y r a)
  let Θ := blend Λ s _ fun a => N.read (blur D a)
  have root (x a) : E ⊥ x a = Y ⊥ a := by
    simp only [E, Y]
    rw [N.move_read _ ((p a).prod isReading_bot)]
    refine congrArg _ (Setoid.ext fun u v => and_congr_left fun e : u.2 = v.2 => ?_)
    change u.1.1 + u.2.1 • _ + (D a).v (u.1.2 a) = v.1.1 + v.2.1 • _ + (D a).v (v.1.2 a) ↔ _
    rw [e, add_right_comm, add_right_comm v.1.1, add_left_inj]
    rfl
  have gauss {r} (h : IsEquipartitionReading r) (x a) : Gaussian (V * σ ^ 2) (E r x a) := by
    have i := ((p a).prod h).comap (plain D ((D a).rounding₂ x))
    simp only [E, Y]
    rw [N.move_read _ ((p a).prod h)]
    refine ⟨_, ?_, N.displ_zero_chart i.isChart _⟩
    rw [Real.coe_toNNReal _ (sq_nonneg _), ← Spaces.read, N.size_read_sq i, ent_comap, σ2]
    exact (ent_le D N hN a h).trans hV
  have close {r} (h : IsEquipartitionReading r) (x) :
      dist (S.move (full D x).symm (S.oplus Θ (S.read r))) (blend Λ s _ (E r x)) ≤ σ * δ / 8 := by
    rw [Spaces.read, ← Φ.const_chart h.isChart, ← Φ.oplus, ← Φ.move]
    refine Φ.dist_le fun a => le_trans ?_ fano
    rw [← Spaces.read, N.oplus_read (p a) h]
    exact dist_move_read ((p a).prod h) ((ent_le D N hN a h).trans hV) η0 _ _ (rare D x a r)
  have close₀ (x) := close isReading_bot x
  have close₁ (x) := close isReading_top x
  simp only [fun x => funext (root x), S.read_bot, S.read_top] at close₀ close₁
  have unit (T : System) (h : T.Exact) (y : T.Flag (Sample D)) :
      dist (T.oplus y (T.whole (Fin B) 1)) (T.oplus y 0) = σ := by
    rw [T.dist_oplus_right _ _ _ h, ← sq_eq_sq₀ dist_nonneg σ0.le, ← FiniteCoverTheory.Flags.norm_eq_dist, T.size_whole_sq, σ2]
    simp
  obtain ⟨A, hA, sum⟩ := hs (Y ⊥) (fun x => E ⊤ (g x)) K σ hN hS fl σ0 (fun a => root 0 a ▸ gauss isReading_bot 0 a)
    (fun x a => gauss isReading_top _ a) (fun x a => by
      rw [← root (g x) a]
      simp only [E, Y]
      rw [N.dist_move, ← N.oplus_read (p a) isReading_bot, ← N.oplus_read (p a) isReading_top, N.read_bot, N.read_top,
        unit N hN])
    (fun a => le_trans (Nat.cast_le.2 <| (Set.ncard_le_ncard (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨g x, rfl⟩, rfl⟩)).trans
      (Set.ncard_image_le (f := fun x => N.move (plain D x).symm (Y ⊤ a)))) (D a).count) fun x => by
      have := dist_triangle4 (S.move (full D (g x)).symm (S.oplus Θ (S.whole _ 1))) (blend Λ s _ (Y ⊥))
        (blend Λ s _ (E ⊤ (g x))) (S.move (full D (g x)).symm (S.oplus Θ 0))
      rw [S.dist_move, unit S hS, dist_comm _ (S.move _ _)] at this
      linarith [close₀ (g x), close₁ (g x)]
  choose! c hc using fun i h => (hA i h).1
  refine ⟨fun i => if i < n then (A i).image fun x => g x - g (c i) else {0}, fun i => ?_, fun i lt x hx Ω _ _ f => ?_,
    le_trans (le_of_eq ?_) sum⟩
  · dsimp only
    split_ifs with h
    exacts [(hA i h).1.image _, Finset.singleton_nonempty _]
  · simp only [lt, ite_true] at hx
    obtain ⟨x, mx, rfl⟩ := Finset.mem_image.1 hx
    have d := (hA i lt).2 _ (hc i lt) x mx
    have l := level_mem lt
    generalize ((i + 1) / (n + 2) : ℝ) = u at d l
    have al (x) := dist_along l (close₀ x) (close₁ x)
    have e (x) : along u (S.move (full D x).symm (S.oplus Θ (S.whole _ 1))) (S.move (full D x).symm (S.oplus Θ 0)) =
        S.move (full D x).symm (S.oplus Θ (S.whole _ (1 - u))) := by
      rw [along, ← S.move_dil, ← S.move_dil, ← S.move_add₂, S.dil_oplus, S.dil_oplus, S.oplus_add_oplus₂ _ _ _ _ hS,
        ← GaussianFoundations.Flag.add_smul _ (sub_nonneg.2 l.2) l.1, S.dil_whole _ (sub_nonneg.2 l.2)]
      simp
    simp only [e] at al
    have t := (dist_triangle4 _ _ _ _).trans (add_le_add_three (al (g (c i))) d ((dist_comm _ _).trans_le (al (g x))))
    rw [← S.dist_move (full D (g x)), S.move_move, S.move_move, symm_trans_self, S.move_refl, ← moved] at t
    refine (Φ.moved_translation hS D p (g := Prod.fst) (fun a z z' (h : _ + _ = _ + _) => ⟨z.2 a, z'.2 a, ?_⟩)
      ((full D (g (c i))).symm.trans (full D (g x))) (fun b => b.1 • (g x - g (c i))) (fun ω => ?_) f u).trans ?_
    · rw [sub_eq_sub_iff_add_eq_add, ← h, add_comm]
    · change ω.1.1 - ω.2.1 • g (c i) + ω.2.1 • g x = _
      rw [smul_sub]; abel
    · nlinarith [mul_pos σ0 δ0]
  · congr 1
    refine Finset.sum_congr rfl fun i h => ?_
    simp only [Finset.mem_range.1 h, ite_true]
    rw [Finset.card_image_of_injective _ fun _ _ e => g.injective (sub_left_injective e)]

end FiniteCoverTheory.DivisibilityMarkings.Packing
