import Gln.GaussianModel.AllRanks.LabelsAndSlopes.HorizontalChains
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Volume

namespace Grand.Label

open Matrix Set Tube Limit Filter Topology 𝔸
open scoped ComplexOrder

variable {n M : ℕ} [NeZero M] [HasField n] (P : Type) [Setting n P] {N : Window}

def HasTotal (h : 3 ≤ N.size) (Φ : GL (Fin n) 𝔸 → ℂ) (S : ℂ) : Prop := ∃ t : Index n N → ℂ, HasSum t S ∧ ∀ i, (¬(Chart.of h i).datum.Clean → t i = 0) ∧
  ((Chart.of h i).datum.Clean → ∃ f, ContinuousOn f (lattices (.of h i)) ∧ HasDegree P (.of h i) f (t i) ∧ ∀ p : P, (Chart.of h i).IsSharp (chain p) →
    ∀ G ∈ linearGL n, (Chart.of h i).Shows G ((Chart.of h i).g (chain p)) → f (of.symm ((Chart.of h i).g (chain p))) = Φ G)

def Decays (h : 3 ≤ N.size) (Φ : GL (Fin n) 𝔸 → ℂ) : Prop := ∃ ε : Index n N → ℝ, Negligible (fun i => (Chart.of h i).height) ε ∧
  ∀ (i) (p : P), (Chart.of h i).IsSharp (chain p) → (Chart.of h i).time (chain p) ≠ 0 →
    ∀ G ∈ linearGL n, (Chart.of h i).Shows G ((Chart.of h i).g (chain p)) → ‖Φ G‖ ≤ ε i

variable {P} {U U' : Chart n (.sym M)} {Φ Φ' : GL (Fin n) 𝔸 → ℂ} {D D' : P → ℂ} {c S S' : ℂ} {h : 3 ≤ (Window.sym M).size}

structure Represents (U : Chart n N) (Φ : GL (Fin n) 𝔸 → ℂ) (D : P → ℂ) : Prop where
  supports : U.Supports D
  clean {p : P} : D p ≠ 0 → U.datum.Clean
  eq {p : P} : U.IsSharp (chain p) → ∀ G ∈ linearGL n, U.Shows G (U.g (chain p)) → D p = Φ G * U.time (chain p)
  continuous : ∃ f : Square n → ℂ, ContinuousOn f (lattices U) ∧ ∀ p, U.IsSharp (chain p) → D p = f (of.symm (U.g (chain p))) * U.time (chain p)

theorem HasTotal.exists_represents (k : HasTotal P h Φ S) :
    ∃ D : Index n (.sym M) → P → ℂ, (∀ i, Represents (.of h i) Φ (D i)) ∧ HasSum (fun i => degree (.of h i) (D i)) S := by
  obtain ⟨t, sum, k⟩ := k
  have key (i) : ∃ D : P → ℂ, Represents (.of h i) Φ D ∧ degree (.of h i) D = t i := by
    by_cases cl : (Chart.of h i).datum.Clean
    · obtain ⟨f, cf, ⟨D, s, e, d⟩, v⟩ := (k i).2 cl
      exact ⟨D, ⟨s, fun _ => cl, fun m G l o => v _ m G l o ▸ e _ m, f, cf, e⟩, d⟩
    · exact ⟨_, ⟨supports_zero P _, fun a => a.irrefl.elim, fun _ _ _ o => (cl o.clean).elim, 0, continuousOn_const, by simp⟩,
        (degree_eq_zero fun _ _ => rfl).trans ((k i).1 cl).symm⟩
  choose D r e using key
  exact ⟨D, r, sum.congr_fun e⟩

theorem Represents.degree_eq (r : Represents U Φ D) (r' : Represents U' Φ' D') (d : fieldLevel n ∣ M) {A : linearGL n} {g : GL (Fin n) ℝ} {k : GL (Fin n) Zhat}
    (eA : A.1 = Chain.join g k) (e : ∀ G ∈ linearGL n, Φ' (A * G) = c * Φ G) {w w' : P → ℝ} (lw : U.IsLabel w) (lw' : U'.IsLabel w')
    (ew : U.datum.Clean → ∀ p, U.IsSharp (chain p) → w p = share U U' (chain p) g k)
    (ew' : U'.datum.Clean → ∀ p, U'.IsSharp (chain p) → w' p = share U' U (chain p) g⁻¹ k⁻¹) :
    degree U' (fun p => w' p * D' p) = absDet A.1 ^ frank n * c * degree U fun p => w p * D p := by
  have ch (p : P) : chain (A • p) = Chain.join g k • chain p := eA ▸ chain_smul A p
  have moves (p) (o : z p = 0) (ne : c * (w p * D p) ≠ 0) : Moves U U' (chain p) g k := by
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ne)
    have s := Chart.isSharp_of_ne r.supports b o
    exact moves_of_share (r.clean b) s (ew (r.clean b) p s ▸ Complex.ofReal_ne_zero.1 a)
  rw [mul_assoc, ← degree_mul c, degree_smul (D := fun p => c * (w p * D p)) (D' := fun p => w' p * D' p) eA ((lw.ofReal.mul r.supports).mul c).tame
    (lw'.ofReal.mul r'.supports).tame (fun p o => ?_) moves]
  · simp [(absDet_pos _).ne']
  by_cases m : Moves U U' (chain p) g k
  · obtain ⟨G, l, s⟩ := Chart.exists_shows d m.clean (isFixed p) m.sharp
    have s' : U'.IsSharp (chain (A • p)) := ch p ▸ m.sharp'
    rw [r.eq m.sharp G l s, r'.eq s' _ (mul_mem A.2 l) (by rw [ch, eA]; exact m.shows s), e G l, ew m.clean p m.sharp, ew' m.clean' _ s', ch]
    have := congrArg Complex.ofReal m.share_mul
    push_cast at this
    linear_combination c * Φ G * this
  rw [not_not.1 (mt (moves p o) m)]
  contrapose! m
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 m
  have s := Chart.isSharp_of_ne r'.supports b ((z_smul A p).trans o)
  have := (moves_of_share (r'.clean b) s (ew' (r'.clean b) _ s ▸ Complex.ofReal_ne_zero.1 a)).symm
  rwa [ch, join_inv_smul] at this

theorem HasTotal.move (t : HasTotal P h Φ S) (t' : HasTotal P h Φ' S') (d : fieldLevel n ∣ M) (dec : Decays P h Φ) {A} (m : A ∈ linearGL n)
    (int : finiteGL A ∈ integralGL _) (e : ∀ G ∈ linearGL n, Φ (A * G) = c * Φ' G) : S = absDet A ^ frank n * c * S' := by
  obtain ⟨g, k, eA⟩ : ∃ g k, A = Chain.join g k := let ⟨k, e⟩ := int; ⟨realGL A, k, by rw [Chain.join, e, joinGL_parts]⟩
  obtain ⟨D, r, sum⟩ := t.exists_represents
  obtain ⟨D', r', sum'⟩ := t'.exists_represents
  choose w lw ew using fun (i j : Index n (.sym M)) g k => exists_share P (.of h i) (.of h j) g k
  choose R hR using exists_heightLE_mk (n := n)
  let I (i : Index n (.sym M)) (g) := indices n (.sym M) (2 * (R g * (2 * (Chart.of h i).height)))
  have one (i g k) (cl) (p : P) (s) : ∑ j ∈ I i g, w i j g k p = 1 :=
    (Finset.sum_congr rfl fun j _ => ew i j g k cl p s).trans ((cover_eq_sum h ..).symm.trans (cover_eq_one (heightLE_act cl s (hR g) _) le_rfl))
  have zero {i Φ} {D : P → ℂ} (r : Represents (.of h i) Φ D) (g k j) (m : j ∉ I i g) : degree (.of h i) (fun p => w i j g k p * D p) = 0 :=
    degree_eq_zero fun p o => by_contra fun ne => by
      obtain ⟨a, b⟩ := mul_ne_zero_iff.1 ne
      have s := Chart.isSharp_of_ne r.supports b o
      rw [Complex.ofReal_ne_zero, ew i j g k (r.clean b) p s] at a
      exact m (mem_indices.2 (height_lt a (heightLE_act (r.clean b) s (hR g) _)).le)
  have row {i Φ} {D : P → ℂ} (r : Represents (.of h i) Φ D) (g k) : HasSum (fun j => degree (.of h i) fun p => w i j g k p * D p) (degree (.of h i) D) := by
    have t (j) (_ : j ∈ I i g) : Tame fun p => w i j g k p * D p := ((lw i j g k).ofReal.mul r.supports).tame
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (zero r g k) using 1
    rw [← degree_sum t]
    refine degree_congr r.supports.tame (.sum t) fun p o => ?_
    by_cases b : D p = 0; · simp [b]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, one i g k (r.clean b) p (Chart.isSharp_of_ne r.supports b o), Complex.ofReal_one, one_mul]
  obtain ⟨T, total⟩ : Summable fun x : Index n (.sym M) × Index n (.sym M) => degree (.of h x.1) fun p => w x.1 x.2 g⁻¹ k⁻¹ p * D x.1 p := by
    obtain ⟨ε, small, le⟩ := dec
    have zero (i j m) := norm_eq_zero.2 (zero (r i) g⁻¹ k⁻¹ j m)
    have card : Bounded (fun i => (Chart.of h i).height) fun i => ((I i g⁻¹).card : ℝ) :=
      bounded_indices (.const _) ((Bounded.const _).mul ((Bounded.const _).mul ((Bounded.const _).mul .self)))
    refine .of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun i => summable_of_ne_finset_zero (zero i), .of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
      ((card.mul_negligible ((Bounded.const 2).mul_negligible (small.abs.abs.mul_bounded (bounded_degree P (Chart.isBounded_of h)).norm))).summable counted_index)⟩)
    rw [tsum_eq_sum (zero i), ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j m => norm_degree_le ((lw i j _ _).ofReal.mul (r i).supports) fun p s => ?_
    have t0 := (Chart.of h i).time_nonneg (chain p)
    by_cases b : D i p = 0; · simpa [b] using mul_nonneg (abs_nonneg _) t0
    have w0 (j) : 0 ≤ w i j g⁻¹ k⁻¹ p := (Chart.ω_nonneg ..).trans (ew i j _ _ ((r i).clean b) p s).ge
    obtain ⟨G, l, o⟩ := Chart.exists_shows d ((r i).clean b) (isFixed p) s
    simp only [(r i).eq s G l o, norm_mul, Complex.norm_of_nonneg t0, Complex.norm_of_nonneg (w0 j)]
    refine (mul_le_of_le_one_left (by positivity) ((Finset.single_le_sum (fun j _ => w0 j) m).trans (one i _ _ ((r i).clean b) p s).le)).trans ?_
    exact mul_le_mul_of_nonneg_right ((le i p s (mt (r i).supports.eq_zero b) G l o).trans (le_abs_self _)) t0
  refine (sum.unique (total.prod_fiberwise fun i => row (r i) _ _)).trans (HasSum.unique ?_ (sum'.mul_left _))
  exact ((Equiv.prodComm _ _).hasSum_iff.2 total).prod_fiberwise fun j => ((row (r' j) g k).mul_left _).congr_fun fun i =>
    (r' j).degree_eq (r i) d (A := ⟨A, m⟩) eA e (lw ..) (lw ..) (ew _ _ _ _) (ew _ _ _ _)

theorem HasTotal.scale (t : HasTotal P h Φ S) (t' : HasTotal P h Φ' S') (d : fieldLevel n ∣ M) (dec : Decays P h Φ) {A} (m : A ∈ linearGL n)
    (one : finiteGL A = 1) (e : ∀ G ∈ linearGL n, Φ (A * G) = c * Φ' G) : S = absDet A ^ frank n * c * S' := t.move t' d dec m (one ▸ one_mem _) e

theorem exists_exceptional (h : 3 ≤ (Window.sym M).size) (d : fieldLevel n ∣ M) {G} (m : G ∈ linearGL n) : ∃ (p : P) (i : Index n (.sym M)), IsExceptional p ∧
    (Chart.of h i).IsSharp (chain p) ∧ 0 < (Chart.of h i).box.ω ((Chart.of h i).point (chain p)) ∧ (Chart.of h i).Shows G ((Chart.of h i).g (chain p)) := by
  obtain ⟨p, tube, exc : IsExceptional p⟩ := Setting.exceptional P
  obtain ⟨i, -, pos⟩ := exists_time_pos h (exists_mem_omega tube _).choose_spec
  obtain ⟨A, l, t, ht, ball⟩ := Horizontal.exists_isBall (N := .sym M) ⟨exc.z_eq, exc.fibreWeight_basePoint_eq_zero⟩ d (isFixed p) ⟨Chart.mem_patch _ pos.ne', exc.z_eq⟩ m
  rw [← chain_smul ⟨A, l⟩ p] at ht ball
  obtain ⟨R, le⟩ := exists_heightLE (B := (chain ((⟨A, l⟩ : linearGL n) • p)).ball (.sym M) t) (let ⟨_, _, _, _, e⟩ := ball; e ▸ Datum.rank_ball ..)
  obtain ⟨j, -, x, meets, ne⟩ := exists_chart h ht le
  have s : (Chart.of h j).IsSharp _ := ⟨meets.patch, (exc.smul ⟨A, l⟩).z_eq⟩
  obtain ⟨-, rfl⟩ := s.meets_iff.1 meets
  exact ⟨_, j, exc.smul _, s, (Box.nonneg ..).lt_of_ne' ne, (shows_iff s).2 (by rwa [meets.ball] at ball)⟩

theorem HasTotal.ne_zero (t : HasTotal P h Φ S) (d : fieldLevel n ∣ M) (pos : ∀ G ∈ linearGL n, ∃ r : ℝ, 0 ≤ r ∧ Φ G = c * r) {G} (m : G ∈ linearGL n)
    (ne : Φ G ≠ 0) : S ≠ 0 := by
  rintro rfl
  obtain ⟨a, a0, ea⟩ := pos G m
  obtain ⟨c0, ne⟩ := mul_ne_zero_iff.1 (ea ▸ ne)
  replace a0 := a0.lt_of_ne' (Complex.ofReal_ne_zero.1 ne)
  obtain ⟨D, r, sum⟩ := t.exists_represents
  let B (i p) := max (c⁻¹ * D i p).re 0
  have sB (i) : (Chart.of h i).Supports (B i) :=
    have s := ((r i).supports.mul c⁻¹).re
    s.of_le (s.tame.max .zero) fun p => by simpa only [B, Real.norm_eq_abs, max_self, sub_zero] using abs_max_sub_max_le_abs (c⁻¹ * D i p).re 0 0
  have eB (i) : degree (.of h i) (B i) = c⁻¹ * degree (.of h i) (D i) := by
    rw [← degree_mul, ← degree_ofReal]
    refine degree_congr (sB i).ofReal.tame ((r i).supports.mul _).tame fun p o => ?_
    by_cases b : D i p = 0; · simp [B, b]
    have s := Chart.isSharp_of_ne (r i).supports b o
    obtain ⟨G, l, o⟩ := Chart.exists_shows d ((r i).clean b) (isFixed p) s
    obtain ⟨a, a0, e⟩ := pos G l
    simp only [B]
    rw [(r i).eq s G l o, e, mul_assoc, inv_mul_cancel_left₀ c0, ← Complex.ofReal_mul, Complex.ofReal_re, max_eq_left (mul_nonneg a0 (Chart.time_nonneg ..))]
  have zero := (hasSum_zero_iff_of_nonneg (L := .unconditional _) fun i => degree_nonneg (sB i) fun _ => le_max_right _ _).1
    (by simpa only [eB, mul_zero] using (sum.mul_left c⁻¹).mul_left ((-1) ^ (frank n - 1)))
  obtain ⟨p, i, exc, s, pos, o⟩ := exists_exceptional (P := P) h d m
  obtain ⟨f, cf, ef⟩ := (r i).continuous
  have val : f (of.symm ((Chart.of h i).g (chain p))) = c * a := ea ▸ mul_right_cancel₀
    (Complex.ofReal_ne_zero.2 (s.time_eq ▸ (mul_pos (sub_pos.2 s.enter_lt) pos).ne')) ((ef p s).symm.trans ((r i).eq s G m o))
  have near := (Complex.continuous_re.comp_continuousOn (continuousOn_const (c := c⁻¹).mul cf) (of.symm ((Chart.of h i).g (chain p))) s.point_mem).eventually_const_le
    (u := a / 2) (by simp only [Function.comp_apply, Pi.mul_apply, val, inv_mul_cancel_left₀ c0]; exact half_lt_self a0)
  refine exc.degree_ne_zero d o.clean s pos (((show Continuous fun x : Coord n => of.symm x.g from Coord.continuous_g).tendsto _).eventually
    (eventually_nhdsWithin_iff.1 near)) (C := (a / 2)⁻¹) (sB i) (fun _ => by positivity) (fun q hq l => ?_) (by simpa using congrFun zero i)
  refine (le_inv_mul_iff₀ (half_pos a0)).2 (le_max_of_le_left ?_)
  rw [ef q hq, ← mul_assoc, Complex.re_mul_ofReal]
  exact mul_le_mul_of_nonneg_right (l (Chart.IsSharp.point_mem hq)) (Chart.time_nonneg ..)

end Grand.Label
