import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.SmallWidthPolynomials
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.CellValues

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Cost
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {N : Z → L.Sub Unit} {δ ξ η s e l H Δ : ℝ} {ι : Type} {w : ℕ}
  {φ α β : Z → ℝ} {p : Nat.Primes} {X : L.Sub Unit}

theorem exists_order [DecidableEq ι] (f : Finset ι → ℝ) (I : Finset ι) :
    ∃ t : ι → Finset ι, (∀ i ∈ I, i ∉ t i ∧ t i ⊆ I) ∧ ∑ i ∈ I, (f (t i) - f (insert i (t i))) = f ∅ - f I := by
  induction I using Finset.induction with
  | empty => simp
  | insert j I out ih =>
    obtain ⟨t, a, b⟩ := ih
    refine ⟨Function.update t j I, fun i m => by grind, ?_⟩
    rw [Finset.sum_insert out, Finset.sum_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m out)], b]; simp

theorem Spread.exists_pieces (h : Spread P w φ N p l s e H X) (o : IsOpenProfile β) (m : mass β < w) (free : ∀ z, φ z ≠ 0 → β z = 0) (thin : 2 * mass β ≤ l)
    {I : Finset ι} {U : ι → Set Z} (c : IsPartition β I U) (fin : ∀ i ∈ I, P.Fin ((U i).indicator β)) :
    ∃ Y : ι → L.Sub Unit, ∑ i ∈ I, (ht (Y i) - ht (Y i ⊓ P.K w ((U i).indicator β))) ≤ H ∧ ∀ i ∈ I, Y i ≤ X ∧ P.Rat (Y i) ∧ Bdl (Y i) ∧
      (s - e) * cork (P.K w ((U i).indicator β)) ≤ exc (Y i) (P.K w ((U i).indicator β)) ∧
        exc X (P.K w ((U i).indicator β)) ≤ (s + e) * cork (P.K w ((U i).indicator β)) := by
  classical
  have f := P.fibred o m
  let part (t : Finset ι) := (⋃ j ∈ t, U j).indicator β
  have op (t) : IsOpenProfile (part t) := o.onOpen (isOpen_biUnion fun j _ => c.isOpen j)
  have oi (i) := o.onOpen (c.isOpen i)
  have le (t) : part t ≤ β := indicator_le_self' fun z _ => o.1 z
  have zero : part ∅ = 0 := by ext; simp [part]
  have add {i t} (a : i ∈ I) (b : i ∉ t) (sub : t ⊆ I) : part (insert i t) = part t + (U i).indicator β ∧
      P.K w (part (insert i t)) = P.K w (part t) ⊓ P.K w ((U i).indicator β) := by
    have d : Disjoint (⋃ j ∈ t, U j) (U i) := disjoint_iUnion₂_left.2 fun j k => c.disjoint (sub k) a (ne_of_mem_of_not_mem k b)
    have e : part (insert i t) = part t + (U i).indicator β := by
      simp only [part, Finset.set_biUnion_insert]; rw [union_comm]; exact indicator_union_of_disjoint d β
    refine ⟨e, e ▸ P.K_add w (op t).profile (oi i).profile (funext fun z => ?_)⟩
    by_cases k : z ∈ U i
    · exact (congrArg (· ⊓ _) (indicator_of_notMem (d.notMem_of_mem_right k) β)).trans (inf_eq_left.2 ((oi i).1 z))
    · exact (congrArg (_ ⊓ ·) (indicator_of_notMem k β)).trans (inf_eq_right.2 ((op t).1 z))
  have bdl (t) : t ⊆ I → Bdl (P.K w (part t)) := by
    induction t using Finset.induction with
    | empty => simp [zero]
    | insert i t out ih =>
      rw [Finset.insert_subset_iff]; exact fun a => (add a.1 out a.2).2 ▸ Bdl.inf (ih a.2) (P.isBundle_K w (fin i a.1))
  have share {i t} (a : i ∈ I) (b : i ∉ t) (sub : t ⊆ I) : exc (X ⊓ P.K w (part t)) (P.K w ((U i).indicator β)) ∈
      Icc ((s - e) * cork (P.K w ((U i).indicator β))) ((s + e) * cork (P.K w ((U i).indicator β))) := by
    have := h.share (op t) (op (insert i t)) ((add a b sub).1 ▸ le_add_of_nonneg_right (oi i).1)
      (fun z n => ((le _ z).trans (free z n).le).antisymm ((op _).1 z)) (by linarith [mass_mono (op (insert i t)).profile o.profile (le _)])
    rw [(add a b sub).2, (add a b sub).1, mass_add (op t).profile (oi i).profile, ← inf_assoc, ← excess_eq_rank_sub_rank_inf₂, abs_le] at this
    rw [(f.restrict (c.isOpen i)).jetCorank_eq_mass_div₂, ← mul_div_assoc, ← mul_div_assoc, mem_Icc, div_le_iff₀ f.pos, le_div_iff₀ f.pos]
    constructor <;> linarith [this.1, this.2]
  obtain ⟨t, a, b⟩ := exists_order (fun t => ht (X ⊓ P.K w (part t))) I
  refine ⟨fun i => X ⊓ P.K w (part (t i)), ?_, fun i k => ⟨inf_le_left, P.Rat.inf h.rat (P.rat_K _ _), Bdl.inf h.bdl (bdl _ (a i k).2),
    (share k (a i k).1 (a i k).2).1, by simpa [zero] using (share (t := ∅) k (by simp) (by simp)).2⟩⟩
  rw [Finset.sum_congr rfl fun i k => by rw [inf_assoc, ← (add k (a i k).1 (a i k).2).2], b, zero, P.K_zero, inf_top_eq]
  linarith [h.ht_le, ht_nonneg (Bdl.inf h.bdl (bdl I subset_rfl))]

theorem isCompl_mult (o : IsOpenProfile α) (m : mass α < w) (p) : IsCompl (P.mult w p (w - mass α)) (P.K w α) := by
  have z := mass_nonneg o.profile
  have pw := z.trans_lt m
  have n : 0 < w := mod_cast pw
  have a := P.rk_van_K n (P.regular_prime p (w - mass α)) o.profile le_rfl
  rw [P.T_width n, inf_top_eq, P.integral_prime, max_eq_left (sub_nonneg.2 m.le)] at a
  have bot : P.mult w p (w - mass α) ⊓ P.K w α = ⊥ := by simpa [n.ne', Plane.mult] using a
  refine .of_eq bot (eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left ?_ pw))
  have := rk_sup_add_inf (P.mult w p (w - mass α)) (P.K w α)
  rw [bot, rk_bot, add_zero] at this
  rw [this, mul_add, P.rk_mult n p ⟨by linarith, by linarith⟩, P.mul_rk_K n o.profile m.le]; simp

theorem vanishes_mult (g : p ∈ P.good) (o : IsOpenProfile α) (m : mass α < w) (le : ∀ z, α z ≤ δ) (pos : ∀ z, α z ≠ 0 → Z.pos z ∈ Ioo ξ (ξ + log 2))
    (big : δ * log p < s) : Vanishes P p ((s - δ * log p) * exp ξ) (P.mult w p s) (P.K w α) := by
  filter_upwards [P.ae_at g, ae_liesOver P.D p] with v t r
  have a := mul_pos (mul_pos (sub_pos.2 big) (exp_pos ξ)) r.pos
  exact ((redLE_iff a).2 (t.mult o.profile m ((o.1 1).trans (le 1)) le fun z n =>
    Ioo_subset_Ioo_right (by gcongr; exact mod_cast p.2.two_le) (pos z n.ne'))).le r.regular a

theorem obeys {B : P.Band} (C : B.Crossing) (n : Stepwise N) (o : ∀ z, P.IsSubspaceOfW (N z)) (le : X ≤ cellwise (P.K B.w) B.ψ N) {q v} (t : C.At q v) {Y} (y : P.IsSubspaceOfW Y)
    (near : ∀ z, C.β z ≠ 0 → dist Y (N (z * (P.θ (q, v))⁻¹)) ≤ η) : exc (C.red q v X) (C.red q v Y ⊔ C.red q v C.K) ≤ η * cork C.K := by
  have := excess_hat_cellwise_le (N' := fun _ => Y) (d := η) t n (.const Y) o (fun _ => y) fun z a =>
    (Spec.excess_spec_le ..).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (near z a)))
  have e : cellwise (P.K B.w) C.β (fun _ => Y) = Y ⊔ C.K := C.probe.fibred.cellwise_const Y
  have r : C.red q v (Y ⊔ C.K) = C.red q v Y ⊔ C.red q v C.K := redAt_sup_indep (Indep.symm ⟨P.sites, P.on_K B.w C.β, y⟩)
  rw [e, Jets.excess_jets_eq_div_corank, C.corank_reduction, div_le_iff₀ C.corank_K_pos, C.hat_apply, C.hat_apply, val_jet, val_jet, r, sup_right_idem] at this
  exact (excess_mono₃ (le_sup_of_le_left ((C.red q v).mono le)) le_rfl).trans this

theorem countable_gaussian {A B : Type*} (f : GaussianInt → A) (g : B → GaussianInt) : (range fun x => f (g x)).Countable := by
  refine (countable_range fun x : ℤ × ℤ => f ⟨x.1, x.2⟩).mono ?_
  rintro _ ⟨x, rfl⟩; exact ⟨((g x).re, (g x).im), rfl⟩

theorem exc_sup_rank_relations {A : Type*} [Lattice A] [OrderBot A] [RankLattice A] {X X' Y K : A} (le : X' ≤ X) : exc X' K ≤ exc X' (Y ⊔ K) + exc Y K ∧
    exc X (Y ⊔ K) ≤ exc X K - exc X' K + exc X' (Y ⊔ K) ∧ exc Y (X' ⊔ K) = exc X' (Y ⊔ K) + exc Y K - exc X' K := by
  have e : exc Y (X' ⊔ K) = exc X' (Y ⊔ K) + exc Y K - exc X' K := by simp only [exc, sup_left_comm Y X']; ring
  refine ⟨by linarith [exc_nonneg Y (X' ⊔ K)], (excess_triangle₄ _ (X' ⊔ K) _).trans (add_le_add (le_of_eq ?_) ?_), e⟩
  · simp only [exc, ← sup_assoc, sup_eq_left.2 le]; ring
  · exact (excess_sup_le₂ ..).trans (by simp [excess_eq_zero₂.2 (le_sup_right (a := Y) (b := K))])

variable (T : Target P) (Box : GaussianInt → L.Sub Unit) (N)

def HasValues (c ξ e : ℝ) (α : Z → ℝ) (X X' : L.Sub Unit) : Prop := ∀ r ∈ Icc (1 / 50 : ℝ) (33 / 100), ∀ τ ∈ P.Gate, ∀ ϖ : GaussianInt,
  (∀ z, α z ≠ 0 → ∀ y ∈ T.H, |Z.pos y + c| ≤ 1 / 3 → ∀ g : GaussianInt, T.χ z * ϖ = T.χ y * g → dist (τ • Box g) (N y) ≤ 3 * e ^ 5) →
    ∃ Y, IsFit P (around (ξ + c) r) (exp (ξ - 1)) (fun ω => Box (primeOf T ω * ϖ)) (rk (Box 1)) (3 * e) Y ∧
      exc X (τ • Y ⊔ P.K T.w α) ≤ 4 * e * cork (P.K T.w α) ∧ exc (τ • Y) (X' ⊔ P.K T.w α) ≤ 5 * e * cork (P.K T.w α)

variable {T Box N}

set_option maxHeartbeats 400000 in
theorem hasValues {b m c : ℝ} {X' : L.Sub Unit} (h : Standard T Box N b m e) (hc : c ∈ Icc 0 (5 * b - 1)) (far : Remote T (ξ + c)) (one : 1 ≤ ξ)
    (sp : Spread P T.w (source T (-1 / 3 - c) two_thirds).ψ N p (e ^ 3) s e H X) (good : p ∈ P.good) (low : log p + 1 ≤ ξ + c) (pe : 0 < e)
    (small : 12 * e ≤ 1) (thin : 300 * δ ≤ 1) (thin' : δ * log p ≤ 1) (fin : P.Fin α) (mem : mass α ∈ Ioc 0 (e ^ 3)) (pδ : 0 < δ) (le : α ≤ stripOn T.H δ ξ δ)
    (sub : X' ≤ X) (rat : P.Rat X') (bdl : Bdl X') (lo : (rk (Box 1) - e) * cork (P.K T.w α) ≤ exc X' (P.K T.w α))
    (hi : exc X (P.K T.w α) ≤ (rk (Box 1) + e) * cork (P.K T.w α))
    (defect : ht X' - ht (X' ⊓ P.K T.w α) + 2 * (ht (P.K T.w α) - (T.w - e ^ 3 - δ * log p) * exp ξ * cork (P.K T.w α)) ≤
      e ^ 2 * cork (P.K T.w α) * exp ξ / 600) : HasValues N T Box c ξ e α X X' := by
  intro r hr τ gate ϖ near
  have w := (Nat.ofNat_le_cast (α := ℝ)).2 T.le_w
  have pow {k : ℕ} (n : k ≠ 0) : e ^ k ≤ e := pow_le_of_le_one pe.le (by linarith) n
  have e3 := pow three_ne_zero
  have hr' : r ∈ Icc (1 / 50) (1 / 3) := ⟨hr.1, by linarith [hr.2]⟩
  have o := fin.isOpen
  have mw : mass α < T.w := by linarith [mem.2]
  have l2 := log_two_gt_d9
  have supp {z} (n : α z ≠ 0) := (stripOn_ne_zero.1 (((o.1 z).lt_of_ne' n).trans_le (le z)).ne').1
  have short (z) (n : α z ≠ 0) : Z.pos z ∈ Ioo ξ (ξ + log 2) := Ioo_subset_Ioo_right (by linarith) (supp n).2
  have top (z) : α z ≤ δ := (le z).trans (Cells.slab_le_thickness pδ.le z)
  have inside {q v z} (i : q ∈ around (ξ + c) r) (n : α z ≠ 0) : |Z.pos (z * (P.θ (q, v))⁻¹) + c| < 1 / 3 := by
    have ⟨a, b⟩ := abs_lt.1 (mem_around.1 i).2
    rw [Z.pos_mul, Z.pos_inv, P.pos_θ, abs_lt]; constructor <;> linarith [(supp n).2.1, (supp n).2.2, hr.2]
  have ex : exp ξ = exp (ξ - 1) * exp 1 := by simp [← exp_add]
  let C : (source T (-1 / 3 - c) two_thirds).Crossing := ⟨α, o, ⟨mem.1, by linarith [mem.2]⟩, by rw [mass_source]; dsimp; linarith,
    ⟨-1 / 3 - c, by linarith [hc.1], fun z n => Ioo_subset_Ioo_right (by linarith) (stripOn_ne_zero.1 n).1.2⟩, ⟨ξ, one, short⟩, around (ξ + c) r,
    fun q => exp (ξ - 1) * (log q / q), fun q i => (far.good hr' q i).good, fun q _ => mul_pos (exp_pos _) (log_div_pos q), fun q i => by
      filter_upwards [far.ae hr' q i] with v t z n
      have a := abs_lt.1 (inside (v := v) i n.ne')
      rw [mul_inv_cancel_right] at a
      have pq : (0 : ℝ) < q := mod_cast q.2.pos
      have lq : 0 < log q := log_pos (mod_cast q.2.one_lt)
      have b := exp_lt_exp.2 (supp n.ne').2.1
      rw [Z.pos_mul, P.pos_θ, exp_add, exp_log pq] at b
      have : exp (ξ - 1) * (log q / q) / log q / Z.exp z ≤ 1 / 2 := by
        rw [Flow.exp]; field_simp; nlinarith [exp_one_gt_two, exp_pos (ξ - 1)]
      dsimp; rw [stripOn_apply, ite_eq_left ⟨(mul_mem_cancel_right t.1).1 (supp n.ne').1, by linarith [a.1], by linarith [a.2]⟩]
      linarith [top (z * P.θ (q, v))]⟩
  have pk : 0 < cork (P.K T.w α) := C.corank_K_pos
  have inW (g) : P.IsSubspaceOfW (τ • Box g) := Aut.on_smul gate.2 (h.box g).2
  have near : Over P (around (ξ + c) r) fun ω => ∀ z, α z ≠ 0 → z * (P.θ ω)⁻¹ ∈ T.zone (5 * b) ∧
      dist (τ • Box (primeOf T ω * ϖ)) (N (z * (P.θ ω)⁻¹)) ≤ 3 * e ^ 5 := (far.ae hr').mono fun ω i t z n =>
    have y := mul_mem (supp n).1 (inv_mem t.1)
    have a := inside (v := ω.2) i n
    ⟨⟨y, by have := abs_lt.1 a; rw [abs_le]; constructor <;> linarith [this.1, this.2, hc.1, hc.2]⟩,
      near z n _ y a.le _ (by rw [chi_div T (supp n).1 t.1, t.2, map_mul, mul_assoc])⟩
  have van := vanishes_mult (s := T.w - e ^ 3) good o mw top short (by linarith)
  have wt := far.weight r hr'
  obtain ⟨Y, ry, oy, y, le⟩ := exists_values (N := fun ω => τ • Box (primeOf T ω * ϖ)) (η := 3 * e ^ 5 * cork (P.K T.w α)) (far.nonempty hr')
    (exp_pos (ξ - 1)) (mul_nonneg (by linarith) (exp_pos ξ).le) (fun i => by linarith [(abs_lt.1 (mem_around.1 i).2).1, hr.2]) (fun _ => inW _) bdl
    (P.isBundle_K _ fin) (P.on_K _ _) (P.const_mult _ _ _) (P.on_mult _ _ _) (isCompl_mult o mw p) (van.mono (sub.trans sp.le_mult) le_rfl)
    (van.mono (P.mult_anti _ _ (by linarith [mem.2])) le_rfl)
    (fun q i => by
      filter_upwards [C.ae_at i, near q i] with v t k
      exact obeys C h.fine.1 (fun z => (h.constW z).2) (sub.trans sp.le) t (inW _) fun z n => (k z n).2)
    (countable_gaussian (τ • Box ·) _)
    rat (P.rat_K _ _) pe pk (by
      have q := mul_pos (pow_pos pe 2) pk
      have size : exp ξ ≤ 300 * (exp (ξ - 1) * weight (around (ξ + c) r)) := by nlinarith [exp_one_lt_three, exp_pos (ξ - 1), wt.1]
      refine (add_le_add (by nlinarith) ((div_le_iff₀ (by linarith [exp_pos ξ])).2 (by nlinarith))).trans (add_halves _).le)
  have family : Over P (around (ξ + c) r) fun ω => rk (τ • Box (primeOf T ω * ϖ)) ≤ rk (Box 1) + e := near.mono fun ω _ k => by
    obtain ⟨z, n⟩ := Function.ne_iff.1 (show α ≠ 0 from fun e => by simpa [e] using mem.1)
    nlinarith [(abs_le.1 (h.abs_rk (k z n).1)).2, (abs_le.1 ((abs_rk_sub_le _ _).trans (k z n).2)).2, pow four_ne_zero]
  obtain ⟨a₁, a₂, a₃⟩ := exc_sup_rank_relations (Y := Y) (K := P.K T.w α) sub
  have ey := (P.fibred o mw).hasShare oy isOpen_univ
  rw [indicator_univ] at ey
  have fit := IsFit.gate (s := rk (Box 1)) (e := 3 * e) ⟨y.mono (by linarith), ry, oy, le_of_mul_le_mul_right (by linarith) pk,
    family.mono fun _ _ _ => by linarith⟩ (inv_mem gate)
  refine ⟨τ⁻¹ • Y, by simpa using fit, ?_, ?_⟩ <;> rw [smul_inv_smul]
  · linarith
  · linarith [mul_le_mul_of_nonneg_right (y.rk_le family) pk.le]

end FiniteCoverTheory.Generic.Prime
