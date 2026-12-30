import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Poisson
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.DiagonalExistence
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CompactSupportLimits

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Norm (Size Jet jet Atlas)
open Capelli (Mat leafForms HasCharacter)

variable {n m κ : ℕ} {x : Point n} {B : FormOperator n} {ht : Mat n → ℝ}

theorem coeffAt_stretch {d} (l : Fin d → Bool × Period n) : ∃ k : ℕ, ∀ x (t : ℝ) w, coeffAt x l (stretch t w) = t ^ k * coeffAt x l w := by
  induction l using Fin.snocInduction with
  | elim0 => exact ⟨0, by simp [coeffAt, stretch_apply]⟩
  | snoc l a i =>
    obtain ⟨k, i⟩ := i
    refine ⟨k + Sum.elim (γ := ℕ) 0 1 a.2, fun x t w => ?_⟩
    have s (w) : coeffAt x (Fin.snoc l a) w = coeffAt x l (contractAt x a w) := by simp [coeffAt, List.ofFn_succ', -List.ofFn_succ]
    have c (b : Idx n) : contract b (stretch t w) = (t : ℂ) ^ isA b • stretch t (contract b w) := by
      ext s; by_cases m : b ∈ s <;> simp [stretch_apply, ExteriorFockSpace.contract_apply, m]; ring
    have : contractAt x a (stretch t w) = (t : ℂ) ^ Sum.elim (γ := ℕ) 0 1 a.2 • stretch t (contractAt x a w) := by
      simp only [contractAt, _root_.sum_apply, _root_.smul_apply]
      rcases a with ⟨e, a | a⟩ <;> simp [dualFrame, Capelli.single_apply, c, smul_sum, smul_comm t]
    rw [s, s, this, map_smul, i, smul_eq_mul]; ring

theorem enough_vanishing (b : B ∈ ops n) (κ : ℕ) : ∀ᶠ N in enough n, ∀ {ht : Mat n → ℝ} {U : ℕ → Forms n}, (∀ g, 0 ≤ ht g) →
    (∀ B ∈ N, B ∈ under (fun _ => ht) U) → (∀ i, dil 0 (B (U i)) = 0) → ∀ M, ∀ᶠ C in atTop, ∀ i, ∀ x ∈ dom n, size x ≤ M →
      Coeffs x (stretch (min 1 (rho x)) (B (U i) x)) (C * (ht x.1 / bulk x ^ κ * min 1 (rho x))) := by
  filter_upwards [enough_coeffs b κ, eventually_all.2 fun a : (Bool × Fin n) × Σ d : Fin (4 * n + 1), Fin d → Bool × Period n =>
    enough_mem (mul_mem (IsGen.der a.1.1 (dir (.inr a.1.2))).mem (mul_mem (probe_mem_ops 0 a.2.2) b))] with N c v ht U p u z M
  obtain ⟨C, C0, CM, c, v⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop M).and ((c (fun _ => p) u M).and
    (eventually_all.2 fun a => under_eventually (fun _ => p) (u _ (v a)) M)))).exists
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (2 * n * C * C * (1 + (1 * M) ^ 2) ^ κ)] with D l₁ l₂ i x hx s d l
  obtain ⟨k, e⟩ := coeffAt_stretch l
  replace c := (c i x hx s).1 d l
  have r := rho_nonneg x; have := p x.1; have := one_le_bulk x; have := C0.trans l₁
  rw [e]
  rcases le_total 1 (rho x) with g | g
  · simpa [g, mul_div_assoc] using c.trans (show _ ≤ D * ht x.1 / bulk x ^ κ by gcongr)
  rw [min_eq_right g, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r]
  rcases ne_or_eq k 0 with k | rfl
  · grw [pow_le_of_le_one r g k, c, l₁]; exact le_of_eq (by ring)
  have a (t) : ‖probe 0 l (B (U i)) (zoom t x) ∅‖ = ‖coeffAt x l (dil t (B (U i)) x)‖ := by simp [norm_weighted_coeff_eq, coeffAt_zoom, dil_apply, e]
  replace v (a) := v (a, ⟨d, l⟩) i
  simp only [Module.End.mul_apply] at v
  generalize probe 0 l (B (U i)) = V at a v
  have β (j) : ‖βC j x‖ ≤ rho x * C := by
    have q := norm_pos_iff.2 hx.1; have := len_nonneg (βC · x)
    grw [← CM, ← le_trans (a := ‖x.2.1‖⁻¹) (sub_nonneg.1 (by unfold size; ring_nf; positivity)) s, rho,
      ← (pi_norm_le_iff_of_nonneg (len_nonneg x.2.1)).2 (le_len _)]
    simpa [q.ne'] using le_len (βC · x) j
  have path (t : ℝ) : HasDerivAt (zoom · x) (∑ j, βC j x • frameAt x (dir (.inr j))) t := by
    convert ((hasDerivAt_id t).smul_const ((0, 0, x.2.2) : Point n)).const_add (zoom 0 x) using 1 <;>
      ext <;> simp [frameAt, dir, Prod.fst_sum, Prod.snd_sum, Pi.single_apply, sum_βC_mul hx]
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => V (zoom t x) ∅) (C := n * (rho x * C * (C * ht x.1) + rho x * C * (C * ht x.1)))
    (fun t _ => (hasDerivAt_pi.1 ((V.smooth.diff (x := zoom t x) hx).hasFDerivAt.comp_hasDerivAt (f := (zoom · x)) t (path t)) ∅).hasDerivWithinAt) fun t k => by
      have v (e j) := v (e, j) (zoom t x) hx (le_trans (add_le_add le_rfl (by
        simpa [abs_of_nonneg k.1] using mul_le_of_le_one_left (norm_nonneg (yAt x)) k.2.le)) s)
      simp only [wd_apply (x := zoom t x) hx] at v
      rw [map_sum, Finset.sum_apply]; simp only [fderiv_eq_wirtinger_add, wirtinger_smul_right]
      exact (norm_sum_le_of_le _ fun j _ => norm_add_le_of_le (norm_mul_le_of_le ((norm_tw ..).trans_le (β j)) (v _ j))
        (norm_mul_le_of_le ((norm_tw ..).trans_le (β j)) (v _ j))).trans_eq (by simp; ring)
  rw [show V (zoom 0 x) ∅ = 0 by simpa [z] using a 0, sub_zero, a, dil_one] at this
  grw [this, ← l₂, ← pow_le_pow_left₀ (by positivity) (bulk_le hx s g) κ]; exact le_of_eq (by field_simp; ring)

def jetOf (x : Point n) : Forms n →ₗ[ℂ] Jet n := ⟨⟨fun U => (U x, d₁ U x, d₂ U x, d₁ (d₂ U) x), by simp⟩, by simp⟩

theorem part_jetOf (k) (U : Forms n) : part k (jetOf x U) = partOp k U x := by fin_cases k <;> rfl

theorem jet_eq (hx : x ∈ dom n) (U : Forms n) : jet U x = jetOf x U :=
  have t := part_jet (U := U) hx .rfl
  Prod.ext (t 0) (Prod.ext (t 1) (Prod.ext (t 2) (t 3)))

theorem hasSum_scale : HasSum scale 2 := by simpa only [one_div] using! hasSum_geometric_two

theorem enough_summable (n) : ∀ᶠ N in enough n, ∀ {ht : Mat n → ℝ} {U : ℕ → Forms n}, (∀ g, 0 ≤ ht g) → (∀ B ∈ N, B ∈ under (fun _ => ht) U) →
    ∀ x ∈ dom n, Summable fun j => jetOf x ((scale j : ℂ) • U j) := by
  filter_upwards [eventually_all.2 fun k => enough_geometric (isDifferentialOfDegree_partOp (n := n) k).mem] with N g ht U p u x hx
  have s (k) : Summable fun j => partOp k ((scale j : ℂ) • U j) x := (g k (U := fun j => (scale j : ℂ) • U j) p
    (fun B b M => (u B b M).imp fun C l j x hx s => by
      simp only [map_smul, Forms.smul_apply]
      simpa [abs_of_pos (scale_pos j), mul_left_comm C] using mul_le_mul_of_nonneg_left (l j x hx s) (scale_pos j).le) x hx).elim
    fun C => (hasSum_scale.summable.mul_left C).of_norm_bounded
  exact ((s 0).hasSum.prodMk ((s 1).hasSum.prodMk ((s 2).hasSum.prodMk (s 3).hasSum))).summable

variable {P : Type} {Y : Tests.Space P} {F : Norm.Fibre Y} {y₀ : ℝ}

theorem series_limit {A : Atlas n F} (h : A.WeakAtlasBound y₀) (m) : ∀ᶠ a in atTop, ∀ᶠ N in enough n, ∀ {ht : Mat n → ℝ} {f Z} {U : ℕ → Forms n}, (∀ g, 0 < ht g) →
    Reduces A.Γ ht a → Inside A y₀ Z → (∀ γ ∈ A.Γ, Fixes γ f) → (∀ B ∈ N, B ∈ under (fun _ => ht) U) → (∀ j, U j ∈ leafForms n (2 * m)) →
    (∀ j γ, Fixes γ f → right γ (U j) = U j) → (∀ j, dil 0 (U j) = 0) → A.Limit Z m fun x => ∑' j, jetOf x ((scale j : ℂ) • U j) := by
  have D := isDifferentialOfDegree_partOp (n := n)
  filter_upwards [limit_of_regular_of_dims h m] with a limit
  filter_upwards [enough_summable n, eventually_all.2 fun k => enough_vanishing (D k).mem a] with N sum van ht f Z U p red ins fix u l r z
  have p' (g) := (p g).le
  let V (j i) := ∑ d ∈ range i, (scale (d + j) : ℂ) • U (d + j)
  have leaf (j i) : V j i ∈ leafForms n (2 * m) := sum_mem fun _ _ => Submodule.smul_mem _ _ (l _)
  have key (M) : ∃ C ≥ 0, ∀ j x Q δ, Scene (A.short x) x Q δ ∧ rho x ≤ δ ^ 3 → size x ≤ M → ∀ k i,
      Size (A.short x) (2 * m + partDeg k) (partOp k (V j i) x) (C * Q ^ (8 * n + 2 * m + 2) * (scale j * ht x.1 / bulk x ^ a * δ)) := by
    obtain ⟨C, C0, c⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun k => van k p' u ((D k).keeps (P := fun U => ∀ j, dil 0 (U j) = 0) (fun U z => by
      simp [d₁, d₂, dil_zero_homog (k := 0) (ops_le (del_mem _)) (del_level _), dil_zero_homog (k := 1) (ops_le (theta_mem _)) (theta_homog _), z]) z) M)).exists
    refine ⟨2 * Fintype.card (Finset (Idx n)) * C, by positivity, fun j x Q δ ⟨s, ρ⟩ g k i => ?_⟩
    have t : min 1 (rho x) ≤ δ := min_le_iff.2 ((le_total 1 δ).imp_right fun l => ρ.trans (pow_le_of_le_one s.small.le l three_ne_zero))
    have := s.loss_pos (2 * m + 2); have := p x.1; have := one_le_bulk x; have := s.small
    have one (j) := (((D k).hor (l j)).size s.mem s.toFits (le_min zero_le_one s.pos.le) s.α (c k j x s.mem g) (e := 2 * m + 2)
      (by fin_cases k <;> simp [partDeg])).of_le (d := loss n (2 * m + 2) Q * (C * (ht x.1 / bulk x ^ a * δ))) (by gcongr)
    refine .of_le (c := 2 * (scale j - scale (i + j)) * (loss n (2 * m + 2) Q * (C * (ht x.1 / bulk x ^ a * δ)))) ?_
      (by grw [sub_le_self _ (scale_pos _).le]; exact le_of_eq (by unfold loss; ring))
    induction i with
    | zero => simpa [V] using .zero
    | succ i h =>
      simp only [V, sum_range_succ, map_add, map_smul]
      exact (h.plus ((one _).smul _)).of_le (by
        rw [Complex.norm_real, Real.norm_of_nonneg (scale_pos _).le, Nat.add_right_comm i 1, ← scale_succ (i + j)]; linarith)
  refine limit (w := fun j => V 0 j) p' red ins fix (fun j => ⟨fun x hx _ => Forms.smooth _ x hx, (leaf 0 j).1, (leaf 0 j).2,
    fun γ z x => by simp only [← right_apply, V, map_sum, map_smul, r _ γ z]⟩) (fun M => ?_) fun M => ?_ <;> obtain ⟨C, C0, c⟩ := key M
  · refine ⟨C, C0, fun j x Q δ s g => ?_⟩
    have k (k) := c 0 x Q δ s g k j
    rw [scale_zero] at k; dsimp only; rw [jet_eq s.1.mem]; exact ⟨k 0, k 1, k 2, k 3⟩
  refine ⟨C + 1, by positivity, fun j x Q δ s g => ?_⟩
  have t := ((hasSum_nat_add_iff' j).2 (sum p' u x s.1.mem).hasSum).tendsto_sum_nat
  simp only [← map_sum] at t
  simp only [Pi.sub_apply, jet_eq s.1.mem]
  have k (k) := s.1.limit (fun i => (D k).hor (leaf j i)) (by
    simpa only [Function.comp_def, part_jetOf] using ((show Continuous (part k) by fin_cases k <;> unfold part <;> simp <;> fun_prop).tendsto _).comp t)
    (c j x Q δ s g k) (w := part k (∑' j, jetOf x ((scale j : ℂ) • U j) - jetOf x (∑ i ∈ range j, (scale i : ℂ) • U i)))
    (b := (C + 1) * Q ^ (8 * n + 2 * m + 2) * (scale j * ht x.1 / bulk x ^ a * δ))
    (by have := s.1.one; have := s.1.small; have := p x.1; have := one_le_bulk x; have := scale_pos j; gcongr; simp)
  exact ⟨k 0, k 1, k 2, k 3⟩

def newtonTerm (V : Forms n) : ℕ → Forms n
  | 0 => Z 0 V
  | j + 1 => (scale (j + 1) : ℂ)⁻¹ • (Z (j + 1) V - Z j V)

theorem sum_newtonTerm (V : Forms n) (j) : ∑ i ∈ range (j + 1), (scale i : ℂ) • newtonTerm V i = Z j V := by
  induction j with
  | zero => simp [newtonTerm]
  | succ j i => rw [sum_range_succ, i, newtonTerm, smul_inv_smul₀ (by simp), add_sub_cancel]

theorem enough_finite {P : Set (FormOperator n) → Prop} (p : ∀ᶠ S in enough n, P S) : ∃ S, P S ∧ S.Finite ∧ S ⊆ ops n := by
  obtain ⟨s, f, h⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 p
  exact ⟨Subtype.val '' s, h (Set.mem_iInter₂.2 fun B m => ⟨B, m, rfl⟩), f.image _, by rintro _ ⟨B, -, rfl⟩; exact B.2⟩

theorem closed_limit {A : Atlas (m + 2) F} (h : A.WeakAtlasBound y₀) : ∀ᶠ a in atTop, ∀ N, ∀ᶠ k in atTop, ∀ {ht : Mat (m + 2) → ℝ} {μ f D b}, IsModerate N ht →
    (∀ g, 0 < ht g) → HasCharacter μ f → BoundedBy ht f → Reduces A.Γ ht a → Inside A y₀ D → (∀ γ ∈ A.Γ, Fixes γ f) → b ≠ 0 →
    ∀ U, U = newtonTerm (seed μ k b (W f)) → ∃ ω₀ ω : _ → Jet _, A.Limit D (m + 1) ω ∧ ∀ x ∈ dom _,
      HasSum (fun j => jetOf x ((scale j : ℂ) • harmonic (U j))) (ω₀ x) ∧
      HasSum (fun j => jetOf x ((scale j : ℂ) • (U j + d₁ (d₂ (primitive (U j)))))) (ω₀ x + ω x) ∧ (ω₀ x + ω x).2 = 0 := by
  filter_upwards [series_limit h (m + 1)] with a limit N
  obtain ⟨S, ⟨limit, sum⟩, fin, s⟩ := enough_finite (limit.and (enough_summable _))
  obtain ⟨R, q, fin, r⟩ := enough_finite ((fin.eventually_all.2 fun B b => (enough_mem (s b)).and ((enough_primitive (s b)).and
    (enough_primitive (mul_mem (s b) IsDifferentialOfDegree.both.mem)))).and (eventually_all.2 fun k => enough_geometric (isDifferentialOfDegree_partOp k).mem))
  filter_upwards [fin.eventually_all.2 fun B b => converges (r b) N 1] with k c ht μ f D b mod p ch bd red ins fix z U e
  have i := isInput_W mod ch bd
  have y := i.ready mod (isCompact_singleton (x := b)) (by simpa) k
  replace c (B m) := c B m mod.isWeight _ y.d₁ y.d₂
  have grows {B : FormOperator (m + 2)} {V : ℕ → ({b} : Set ℂ) → Forms _} (h : Grows (fun x => ht x.1) (-(1 : ℕ)) fun j b => B (V j b)) :
      B ∈ under (fun j g => scale j * ht g) (V · ⟨b, rfl⟩) := fun M => (h M).imp fun C l j => by simpa [scale, mul_assoc] using l j ⟨b, rfl⟩
  have u (B) (o : B ∈ R) : B ∈ under (fun _ => ht) U := fun M => by
    obtain ⟨C, l⟩ := made_tame mod.isWeight (Z_made 0) y.tame B (r o) M
    obtain ⟨E, g⟩ := grows (c B o).step M
    refine ⟨max C (2 * E), fun j x hx s => ?_⟩
    have := p x.1
    obtain _ | j := j <;> rw [e, newtonTerm]
    · replace l := l ⟨b, rfl⟩ x hx s
      simp only [show ∀ (A : FormOperator (m + 2)) V (i : ({b} : Set ℂ)), each _ A V i = A (V i) from fun _ _ _ => rfl] at l
      exact l.trans (mul_le_mul_of_nonneg_right (le_max_left ..) this.le)
    have := scale_pos (j + 1)
    rw [map_smul, Forms.smul_apply, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg this.le]
    grw [g j x hx s, ← le_max_right]; simp only [← scale_succ j]; exact le_of_eq (by field_simp)
  have l (j) : U j ∈ leafForms _ (2 * (m + 1)) := by
    have := Z_leaf (i.seed_leaf k z)
    obtain _ | j := j <;> rw [e, newtonTerm]; exacts [this 0, Submodule.smul_mem _ _ (sub_mem (this _) (this _))]
  have hv (B b) := ((q.1 B b).2.1 mod u).2
  have v (B) (b : B ∈ S) : B ∈ under (fun _ => ht) fun j => U j + d₁ (d₂ (primitive (U j))) - harmonic (U j) := fun M => by
    obtain ⟨C, k⟩ := u B (q.1 B b).1 M; obtain ⟨E, l⟩ := ((q.1 B b).2.2 mod u).1 M; obtain ⟨G, o⟩ := hv B b M
    exact ⟨C + E + G, fun j x hx s => by simpa [add_mul] using norm_sub_le_of_le (norm_add_le_of_le (k j x hx s) (l j x hx s)) (o j x hx s)⟩
  refine ⟨fun x => ∑' j, jetOf x ((scale j : ℂ) • harmonic (U j)), _, limit p red ins fix v (fun j => ?_) (fun j γ z => ?_) fun j => dil_primitive (l j), fun x hx => ?_⟩
  · have t {V} (v : V ∈ leafForms (m + 2) (2 * m)) : d₁ (d₂ V) ∈ leafForms _ (2 * (m + 1)) :=
      ⟨made_isLeafForm (B := d₁ * d₂) d_one_mul_d_two_mem_generated v.1, (IsDegree.d₂ v.2).d₁⟩
    unfold primitive harmonic
    exact sub_mem (add_mem (l j) (t ((solve_projective _).leaf (etaPow_leaf m)))) ((berezinMean_projective _ _).leaf (etaPow_leaf _))
  · have t {B : FormOperator (m + 2)} (c : Commute (right γ) B) (V) : right γ (B V) = B (right γ V) := LinearMap.congr_fun c V
    have : right γ (U j) = U j := by
      obtain _ | j := j <;> simp only [e, newtonTerm, map_smul, map_sub, t (right_made γ (Z_made _)), t (right_seed ..), z.right W_nice]
    simp only [map_sub, map_add, t (right_ops γ d₁_mem), t (right_ops γ d₂_mem), right_primitive, this]
  have a := (sum mod.nonneg hv x hx).hasSum
  have t := a.add (sum mod.nonneg v x hx).hasSum
  simp only [← map_add, ← smul_add, add_sub_cancel] at t
  have zero (k) {V : ℕ → Forms _} (h : ∀ B ∈ R, B ∈ under (fun j g => scale j * ht g) V) : Tendsto (fun j => partOp k (V j) x) atTop (𝓝 0) :=
    (q.2 k mod.nonneg h x hx).elim fun C l => squeeze_zero_norm l (hasSum_scale.summable.mul_left C).tendsto_atTop_zero
  refine ⟨a, t, tendsto_nhds_unique (t.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).snd_nhds (((zero 0 fun B o => grows (c B o).d₁).prodMk_nhds
    ((zero 0 fun B o => grows (c B o).d₂).prodMk_nhds (zero 1 fun B o => grows (c B o).d₂))).congr fun j => ?_)⟩
  simp only [Function.comp, ← map_sum, smul_add, sum_add_distrib, e, sum_newtonTerm]
  simp [jetOf, partOp, d₂_d₁_apply]

end FormsAsCovers.Infinity.Thom
