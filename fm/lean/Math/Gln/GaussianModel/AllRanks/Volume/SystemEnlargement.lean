import Gln.GaussianModel.AllRanks.Volume.SystemsNearUnits

noncomputable section

namespace Grand.Volume

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Variety MulOpposite _root_.Grand.Count Filter Topology Toric
open Submodule (span subset_span)
open Lower (pairSys)
open scoped Pointwise

section

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {S T R U : Finset F} {f g z : F} {Λ t : ℝ} {M N : I → Finset F}

theorem hull_smul_mono (h : sp K S ≤ sp K T) (q : F) : sp K (q • S) ≤ sp K (q • T) := by rw [finsetSpan_smul, finsetSpan_smul]; exact Submodule.map_mono h

theorem tail_smul_add_le (p : 0 < Λ) (l : S ⊆ T) (q : F) : tail K Λ (q • T) + tail K Λ S ≤ tail K Λ T + tail K Λ (q • S) :=
  sub_le_iff_le_add.1 <| le_tail p fun y => sub_le_comm.1 <| le_tail p fun w => by
    obtain ⟨c, ker, -⟩ := exists_cokernel w
    obtain ⟨i, dvd, r⟩ := exists_exact (c * q) y
    obtain ⟨j, dvd', r'⟩ := exists_exact c (q * y)
    obtain ⟨s, j', sup, inf, e⟩ := exists_lattice (K := K) (q * y) w
    obtain ⟨x, rfl⟩ : j ∈ ideal K j' := inf ▸ by simpa [ker] using (dvd' j).1 dvd_rfl
    have := corank_submodular (U := T) le_sup_left (le_inf (finsetSpan_mono l) le_rfl) (ideal K y) ((ideal K w).comap (lmul K q))
    have eq U Y : corank K (q • U) Y = corank K U (Y.comap (lmul K q)) := by rw [corank, finsetSpan_smul, QuaternionForms.Rk.map_left, corank]
    grw [← corank_mono (T := T) (Y := (ideal K s).comap (lmul K q)) le_rfl
      (sup ▸ sup_le (fun _ m => Submodule.mem_sup_left (mul_dvd_mul_left q m)) fun _ m => Submodule.mem_sup_right m),
      ← corank_mono (T := S) (Y := ideal K i) (Z := _ ⊓ _) le_rfl fun x m => (dvd x).2 ⟨m.1, mul_assoc c q x ▸ (ker _).2 m.2⟩, ← eq, ← eq] at this
    rw [mul_assoc] at r
    linear_combination tail_le (K := K) p (q • T) s + tail_le (K := K) p S i + e + r - r' + this / Λ + rank_mul_le_left j' x

theorem Counter.StableHullLe.single_mul (h : 𝓒.StableHullLe M N) (q : I → F) : 𝓒.StableHullLe (single q * M) (single q * N) := fun Λ p => by
  obtain ⟨P, κ, a, b, c, d⟩ := 𝓒.exists_reads [single q * (M ⊔ N), N, M ⊔ N, single q * N]
  have := le_of_tendsto_of_tendsto' ((a.tendsto p).add (b.tendsto p)) ((c.tendsto p).add (d.tendsto p)) fun n => by
    simpa [Finset.singleton_mul, smul_mul_assoc] using tail_smul_add_le (K := K) (mul_pos p (a.pos n)) (Finset.mul_subset_mul_right (t := P n) (M n).subset_union_right) (q n)
  rw [← mul_sup']; linarith [h Λ p]

theorem Counter.Sub.single_mul (h : 𝓒.Sub M N) (q : I → F) : 𝓒.Sub (single q * M) (single q * N) :=
  .of_fresh (M ⊔ N) fun V _ _ c => by simpa only [mul_assoc] using (h V (by apt) (by apt)).single_mul q

variable [Serves K F]

theorem exists_quotient (p : 0 < Λ) (h : sp K (f • S) ≤ sp K U) (a : ∀ s ∈ R, f ⫫ s) (l : S ⊆ R) :
    ∃ r : F, (∀ s ∈ R, r ⫫ s) ∧ r * f = 0 ∧ (∀ x, ‖x‖ ≤ ‖r * x‖ + ‖f‖) ∧ ‖f‖ * tail K Λ S + tail K Λ (r • U) ≤ tail K Λ U := by
  obtain ⟨r, ker, rank⟩ := exists_cokernel f
  obtain ⟨g, e, b⟩ := Sep.exists_copy (S := {f}) (T := R) (by simpa [Sep]) {r}
  have z : g • r * f = 0 := by rw [← e f (by simp), ← smul_mul', (ker f).2 dvd_rfl, smul_zero]
  refine ⟨_, by simpa [Sep] using b, z, fun x => by linarith [rank_sylvester (g • r) x, rank_smul g r], ?_⟩
  grw [le_tail_smul p (by simpa [Sep] using fun s m => a s (l m))]
  exact tail_add_le p h (Finset.forall_mem_image.2 (by simp [← mul_assoc, z]))

theorem le_tail_of_near (p : 0 < Λ) (a : ∀ s ∈ S ∪ T, f ⫫ s ∧ g ⫫ s ∧ z ⫫ s) (t0 : 0 ≤ t) (ts : t ≤ tail K Λ S) (tt : t ≤ tail K Λ T) :
    ‖z‖ * t + (‖f‖ - 2 * ‖g - f‖) * (tail K Λ (S ∪ T) - t) ≤ tail K Λ (f • S ∪ g • T ∪ z • S) := by
  obtain ⟨c, x, small, e, b⟩ : ∃ c x, ‖emb K F c‖ ≤ ‖g - f‖ ∧ (g - f) * emb K F c * x = g - f ∧ ∀ s ∈ S ∪ T, emb K F c ⫫ s := by
    obtain ⟨e, -, r⟩ := exists_idempotent K (norm_nonneg (g - f)) (Laurent.rank_le_one _)
    obtain ⟨γ, l⟩ := exists_rank_mul_const (K := K) (g - f) (emb K F e)
    obtain ⟨q, ker, -⟩ := exists_cokernel ((g - f) * emb K F γ * emb K F e)
    obtain ⟨i, dvd, s⟩ := exists_exact q (g - f)
    obtain ⟨y, v⟩ := (dvd _).2 ⟨by simp [mul_assoc], (ker _).2 dvd_rfl⟩
    simp only [v, OpHom.rank_map, r, min_self] at l
    obtain ⟨x, w⟩ := (ker (g - f)).1 (norm_le_zero_iff.1 (by linarith [rank_mul_le_left i y]))
    obtain ⟨j, fix, b⟩ := Sep.exists_copy (S := {g - f}) (T := S ∪ T) (fun _ e s m => Finset.mem_singleton.1 e ▸ (a s m).2.1.sub (a s m).1) {emb K F (γ * e)}
    refine ⟨j • (γ * e), j • x, by grw [OpHom.rank_map, rank_smul, rank_mul_le_right, r], ?_, b _ (by simp)⟩
    rw [← fix (g - f) (by simp), map_smul, ← smul_mul', ← smul_mul', map_mul, ← mul_assoc, ← w]
  obtain ⟨U, eq, hf, hg, hz⟩ : ∃ U, f • S ∪ g • T ∪ z • S = U ∧ sp K (f • S) ≤ sp K U ∧ sp K (g • T) ≤ sp K U ∧ sp K (z • S) ≤ sp K U :=
    ⟨_, rfl, by simp only [finsetSpan_union]; and_intros <;> order⟩
  have sub {V} (l : V ⊆ S ∪ T) (y : F) : sp K ((y * emb K F c) • V) ≤ sp K (y • V) :=
    mul_smul y _ V ▸ hull_smul_mono (hull_const_smul_le (by simpa [Sep] using fun s m => (b s (l m)).symm)) y
  have push {y : F} {V U : Finset F} (l : sp K (y • V) ≤ sp K U) (r : F) : sp K ((r * y) • V) ≤ sp K (r • U) := mul_smul r y V ▸ hull_smul_mono l r
  obtain ⟨r₁, a₁, z₁, n₁, l₁⟩ := exists_quotient p ((sub (by simp) f).trans hf) (fun s m => (a s m).1.mul (b s m)) (by simp)
  obtain ⟨r₂, a₂, z₂, n₂, l₂⟩ := exists_quotient p (push ((sub (by simp) g).trans hg) r₁) (fun s m => (a₁ s m).mul ((a s m).2.1.mul (b s m))) (by simp)
  have same : r₂ * (r₁ * g) = r₂ * (r₁ * f) := by
    rw [← sub_eq_zero, ← mul_sub, ← mul_sub, ← e, ← mul_assoc r₁, ← mul_assoc r₂]; simp [sub_mul, mul_sub, z₁, z₂]
  obtain ⟨r₃, a₃, -, n₃, l₃⟩ := exists_quotient (K := K) (U := r₂ • r₁ • U) p
    (by rw [Finset.smul_finset_union, finsetSpan_union]; exact sup_le (push (push hf _) _) (same ▸ push (push hg _) _)) (fun s m => (a₂ s m).mul ((a₁ s m).mul (a s m).1)) le_rfl
  obtain ⟨r₄, -, -, -, l₄⟩ := exists_quotient p (push (push (push hz r₁) r₂) r₃) (fun s m => (a₃ s m).mul ((a₂ s m).mul ((a₁ s m).mul (a s m).2.2))) (by simp)
  have tu := sub_nonneg.2 (ts.trans (tail_mono (finsetSpan_mono (S.subset_union_left (s₂ := T)))))
  have : ‖f‖ - 2 * ‖g - f‖ ≤ ‖r₂ * (r₁ * f)‖ := by
    linarith [n₁ f, n₂ (r₁ * f), rank_mul_le_right f (emb K F c), rank_mul_le_right g (emb K F c), rank_mul_le_right r₁ (g * emb K F c)]
  grw [this, eq, ← l₁, ← l₂, ← l₃, ← l₄, ← ts, ← tt, n₁ z, n₂ (r₁ * z), n₃ (r₂ * (r₁ * z)), ← tail_nonneg (K := K) (Λ := Λ) (S := r₄ • _)]
  exact le_of_eq (by ring)

theorem Counter.le_tail_of_near {f g a : I → F} {ρ : ℝ} (p : 0 < Λ) (i : ∀ n, IsUnit (a n)) (d : Apt (single f ⊔ single g ⊔ single fun _ => z) (M ⊔ single a * M))
    (big : ∀ᶠ n in 𝒰, ρ ≤ ‖f n‖ - 2 * ‖g n - f n‖) :
    ‖z‖ * 𝓒.tail M Λ + ρ * (𝓒.tail ((1 ⊔ single a) * M) Λ - 𝓒.tail M Λ) ≤ 𝓒.tail ((single f ⊔ single g * single a ⊔ single fun _ => z) * M) Λ := by
  obtain ⟨P, κ, m, b, c, e⟩ := 𝓒.exists_reads [M, (1 ⊔ single a) * M, (single f ⊔ single g * single a ⊔ single fun _ => z) * M, single f ⊔ single g ⊔ single fun _ => z]
  refine le_of_tendsto_of_tendsto (((m.tendsto p).const_mul _).add (((b.tendsto p).sub (m.tendsto p)).const_mul _)) (c.tendsto p) (big.mono fun n l => ?_)
  have s := (d.symm.mul e.apart.symm).1 n
  simp only [Pi.mul_apply, Pi.sup_apply, Finset.sup_eq_union, Finset.union_mul, mul_assoc, Pi.one_apply, one_mul] at s ⊢
  simp only [single_apply, Finset.singleton_mul] at s ⊢
  have := sub_nonneg.2 (Volume.tail_mono (K := K) (Λ := Λ * κ n) (finsetSpan_mono ((M n * P n).subset_union_left (s₂ := a n • (M n * P n)))))
  grw [l]
  refine Volume.le_tail_of_near (mul_pos p (m.pos n)) (fun x k => by and_intros <;> exact (s x k _ (by simp)).symm) Volume.tail_nonneg le_rfl ?_
  simpa [smul_smul] using tail_smul_le (K := K) (Λ := Λ * κ n) (i n).unit⁻¹.1 (a n • (M n * P n))

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I E : Type} [AddCommGroup E] [Module ℚ E] {φ : Scaling k} {H : Count.Sizes k}
  {𝒰 : Ultrafilter I} {u : E → I → InvertibleMatrixClass Ω} {d : ℕ} {P : Val E → ℝ} {ρ Λ : ℝ} {X X' Y : I → Sys Ω} {A B : Set E} {U : IsUnits φ H 𝒰 u} {𝓢 : Stable φ H 𝒰 d}

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

variable (H 𝒰) in
theorem exists_negligible_rep_apt (y : ∀ n, (Y n).Over k ⊤) (R : I → Finset (Op Ω)) : ∃ Q M, H.Negligible 𝒰 Q ∧ (∀ n, Rep k ((Q * Y) n) (M n)) ∧ 1 ≤ M ∧ Apt M R := by
  choose Q M c r o using fun n => exists_rep (y n)
  obtain ⟨g, a⟩ := exists_separatedFamilies_smul M R
  refine ⟨Q, _, fun s p => .of_forall fun n => ⟨(c n).top, ?_⟩, fun n => mul_comm Y Q ▸ (r n).copy _, one_le_copy (fun n => Finset.one_subset.2 (o n)) g, a⟩
  refine (Finset.sum_eq_zero fun h _ => ?_).trans_le p.le
  rw [← Lower.sys_tiltedCostHeight h zero_le_one rfl, Lower.Cost.sys, Lower.Cost.const _ (k.inf (c n).1 (c n).2), zero_div]

variable (k) in
theorem exists_row {β : Type} [Fintype β] (s : β → Op Ω) (o : β) : ∃ (y : Op Ω) (c : β → K), ‖c o‖ = (Fintype.card β : ℝ)⁻¹ ∧ ∀ b, y * ι (c b) = ι (c o) * s b := by
  classical
  have : Nonempty β := ⟨o⟩
  obtain ⟨e, mul, -, rank⟩ := exists_matrix_units K β
  obtain ⟨j, off⟩ := exists_apart_copy e s
  exact ⟨∑ b, s b * ι (j • e o b), (j • e · o), by simp [rank], fun b => by
    simpa [Finset.sum_mul, mul_assoc, -map_smul, ← map_mul, ← smul_mul', mul, apply_ite] using ((ι).apart (((off.apply o).apply o).symm.apply b).symm).commute.eq.symm⟩

theorem rank_mul_le_dist (y z v : Op Ω) : ‖z * v‖ ≤ ‖y * v‖ + dist z.ker y.ker := by
  simp only [← exc_range_ker_eq_norm_mul]
  linarith [excess_triangle₄ v.range y.ker z.ker, dist_eq_excess_add_excess z.ker y.ker, exc_nonneg z.ker y.ker]

variable [Unbounded (𝒰 : Filter I)]

namespace IsUnits

theorem Fills.over (h : U.Fills 𝓢 X A) (n) : (X n).Over k ⊤ := have ⟨_, r, o, _⟩ := h.holds; (r n).over (Finset.one_subset.1 (o n))

theorem Fills.hull_mul_le (h : U.Fills 𝓢 X A) (j : U.Fills 𝓢 X' B) (l : A ⊆ B) (y : ∀ n, (Y n).Over k ⊤) (p : 0 < Λ) : 𝓢.hull (X * Y) Λ ≤ 𝓢.hull (X' * Y) Λ := by
  obtain ⟨V, r, o, f⟩ := h.holds
  obtain ⟨W, s, e, g⟩ := j.holds
  obtain ⟨Q, M, q, m, i, a⟩ := exists_negligible_rep_apt H 𝒰 y (V ⊔ W)
  obtain ⟨a, b⟩ := separatedFamilies_sup_left.1 a.symm
  rw [← 𝓢.hull_negligible q (h.systems.mul (.of_forall y)) p.le, ← 𝓢.hull_negligible q (j.systems.mul (.of_forall y)) p.le, mul_left_comm Q, mul_left_comm Q,
    ← tail_eq 𝓢 (X := X * _) (fun n => (r n).mul (m n) (a.1 n)) (o.trans (le_mul_of_one i _)) p,
    ← tail_eq 𝓢 (X := X' * _) (fun n => (s n).mul (m n) (b.1 n)) (e.trans (le_mul_of_one i _)) p]
  exact mul_le_mul_of_nonneg_left ((f.sub g l M a b).tail_le p) p.le

variable (k u 𝓢) in
def _root_.Grand.Volume.Steps (X : I → Sys Ω) (ψ : E) (ρ : ℝ) : Prop := ∀ Y : I → Sys Ω, (∀ n, (Y n).Over k ⊤) → ∀ Λ > 0,
  (1 - ρ) * 𝓢.hull Y Λ + ρ * 𝓢.hull ((fun n => pairSys k (u ψ n)) * Y) Λ ≤ 𝓢.hull (X * Y) Λ

theorem Fills.steps (h : U.Fills 𝓢 X A) {V ψ} {z : Op Ω} {f g a : I → Op Ω} (nz : z ≠ 0) (v : (U.monos 𝓢).Fills V A) (mono : (U.monos 𝓢).Mono ψ a)
    (sub : (counter 𝓢).Sub (single f ⊔ single g * single a) V) (big : ∀ᶠ n in 𝒰, ρ * ‖z‖ ≤ ‖z * f n‖ - 2 * ‖z * g n - z * f n‖) :
    Steps k u 𝓢 ((fun _ => sys ⊤ z.ker) * X) ψ ρ := fun Y y Λ p => by
  obtain ⟨W, r, o, w⟩ := h.holds
  let Z (_ : I) := z
  obtain ⟨j, c⟩ := exists_separatedFamilies_smul (single fun n => ofMap (u ψ n).rep.1) (single (Z * f) ⊔ single (Z * g) ⊔ single Z)
  rw [copy_single] at c
  have mono' := (U.monos 𝓢).copy ⟨_, U.agrees_rep ψ, rfl⟩ j
  have pair n : Rep k (pairSys k (u ψ n)) ((1 ⊔ single (j • fun n => ofMap (u ψ n).rep.1)) n) := by
    simpa [← Finset.singleton_one, Finset.smul_finset_insert] using (rep_pairSys k (u ψ n).rep).copy (j n)
  generalize (j • fun n => ofMap (u ψ n).rep.1) = b at c mono' pair
  obtain ⟨b', -, e, e'⟩ := (U.monos 𝓢).inv mono'
  obtain ⟨i, off⟩ := exists_separatedFamilies_smul W (single Z)
  obtain ⟨Q, M, q, m, one, d⟩ := exists_negligible_rep_apt H 𝒰 y (single (Z * f) ⊔ single (Z * g) ⊔ single Z ⊔ single b ⊔ i • W)
  have incl := (((Counter.Sub.sup (.of_le le_sup_left) ((((U.monos 𝓢).sub mono' mono).single_mul g).trans (.of_le le_sup_right))).trans
    (sub.trans (v.sub (w.copy i) le_rfl))).sup (.of_le (one_le_copy o i))).single_mul Z
  rw [mul_sup', mul_sup', mul_one, ← mul_assoc, ← map_mul, ← map_mul] at incl
  have le := (Counter.le_tail_of_near (𝓒 := counter 𝓢) (M := M) (f := Z * f) (g := Z * g) (z := z) p (fun n => isUnit_iff_exists.2 ⟨_, congrFun e n, congrFun e' n⟩)
    (show Apt (_ ⊔ single Z) _ by apt) big).trans ((incl M (by apt) (by apt)).tail_le p)
  have rep n : Rep k (((fun _ : I => sys ⊤ z.ker) * X * (Q * Y)) n) ((single Z * i • W * M) n) :=
    (Rep.mul ⟨z, 1, one_ne_zero, realises_ker k z, by simp [Sep, Apart.one.symm], by simp [Z]⟩ ((r n).copy _) (off.symm.1 n)).mul (m n) ((show Apt (single Z * i • W) M by apt).1 n)
  have s : share k 𝒰 (single Z * i • W * M) = ‖z‖ := tendsto_nhds_unique (tendsto_share ..) <| tendsto_const_nhds.congr fun n => .symm <|
    (tail_one_mul (Finset.one_subset.1 (one n)) _).trans <| (tail_one_mul (Finset.one_subset.1 (one_le_copy o i n)) _).trans <| tail_one_eq (subset_span (by simp [Z])) (by simp [Z])
  rw [show (counter 𝓢).tail (_ * _ * M) Λ = _ from stableTail_eq 𝓢 rep p, s] at le
  have sy : Systems k 𝒰 Y := .of_forall y
  rw [← 𝓢.hull_negligible q sy p.le, ← 𝓢.hull_negligible q (.mul (.of_forall fun n => Lower.over_pairSys (Exact.rich k) (u ψ n)) sy) p.le,
    ← 𝓢.hull_negligible q (((Systems.const (Sys.over_sys.2 ⟨k.top, trivial, by simpa [excess_eq_rank_sub_rank_inf₂]⟩)).mul h.systems).mul sy) p.le, mul_left_comm Q, mul_left_comm Q,
    ← tail_eq 𝓢 m one p, ← tail_eq 𝓢 (X := (fun n => pairSys k (u ψ n)) * _) (fun n => (pair n).mul (m n) ((show Apt (1 ⊔ single b) M by apt).1 n))
      (le_sup_left.trans (le_mul_of_one one (1 ⊔ single b))) p, ← mul_le_mul_iff_right₀ (div_pos (norm_pos_iff.2 nz) p)]
  convert le using 1 <;> field_simp; exact (by intros; ring : ∀ x y : ℝ, (1 - ρ) * x + ρ * y = x + ρ * (y - x)) _ _

theorem Fills.steps_of_near (h : U.Fills 𝓢 X A) {V ψ} {y z : Op Ω} {a b : K} {w : I → Auto Ω} {g σ τ : I → Op Ω} (nz : z ≠ 0) (v : (U.monos 𝓢).Fills V A)
    (agree : U.Agrees ψ w) (near : dist z.ker y.ker ≤ ‖a‖ / 8) (one : y * ι a = ι a) (two : ∀ n, y * ι b * ofMap (w n)⁻¹.1 = ι a * g n)
    (mem : ∀ n, σ n ∈ sp K (V n) ∧ τ n ∈ sp K (V n) ∧ IsUnit (σ n)) (unit : ∀ n, IsUnit (g n)) (off : ∀ n, Sep (V n) {ι a} ∧ Sep (V n) {ι b} ∧ ofMap (w n)⁻¹.1 ⫫ σ n)
    (move : ∀ᶠ n in 𝒰, ‖g n * σ n - τ n‖ ≤ ‖a‖ / 8) : Steps k u 𝓢 ((fun _ => sys ⊤ z.ker) * X) ψ (‖a‖ / 4) := by
  refine h.steps nz v ⟨w, agree, rfl⟩ (f := fun n => ι a * τ n) (g := fun n => ι b * (σ n * ofMap (w n)⁻¹.1))
    (.of_span (.of_forall fun n => finsetSpan_le.2 ?_)) (move.mono fun n l => ?_)
  · have key {γ x} (s : Sep (V n) {ι γ}) (m : x ∈ sp K (V n)) : ι γ * x ∈ sp K (V n) := hull_const_smul_le s (by rw [finsetSpan_smul]; exact ⟨x, m, rfl⟩)
    simpa [mul_assoc, ← map_mul] using ⟨key (off n).1 (mem n).2.1, key (off n).2.1 (mem n).1⟩
  have full := rank_mul_unit ((unit n).mul (mem n).2.2) (ι a)
  have p := rank_mul_le_dist z y (ι a * τ n)
  have q := rank_mul_le_dist y z (ι b * (σ n * ofMap (w n)⁻¹.1) - ι a * τ n)
  replace l := (rank_mul_le_right (ι a) _).trans l
  simp only [mul_sub, ← (off n).2.2.commute.eq, ← mul_assoc, one, two, OpHom.rank_map, dist_comm y.ker] at p q l full ⊢
  grw [Laurent.rank_le_one z]
  linarith [(norm_sub_norm_le _ _).trans l]

variable (U 𝓢) in
theorem exists_steps {β : Type} [Fintype β] {ψ : β → E} (late : ∀ b, ∀ ε > 0, ∃ x, ∀ h ∈ H, ∀ᶠ n in 𝒰, h.matrixSizes (x / u (ψ b) n) ε ε)
    (p : IsPolytope P) (z : 0 ≤ P) (pos : 0 < vol (U.numbers 𝓢) P) : ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ (a : ℤ) X, U.Fills 𝓢 X ((2 : ℚ) ^ a • points P) →
      ∃ A : Ω.Sub Unit, ∀ᶠ A' in 𝓝 A, (sys ⊤ A').Over k ⊤ ∧ ∀ b, Steps k u 𝓢 ((fun _ => sys ⊤ A') * X) (ψ b) ρ := by
  obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (Fintype.card (Option β) : ℝ)⁻¹ = r := ⟨_, by positivity, Nat.cast_inv_le_one (Fintype.card (Option β)), rfl⟩
  obtain ⟨δ, d0, move⟩ := U.exists_fraction 𝓢 p z pos (ε := r / 8) (by positivity)
  refine ⟨r / 4, ⟨by positivity, by linarith⟩, fun a X fill => ?_⟩
  have t := zpow_pos (two_pos (α := ℝ)) a
  obtain ⟨ε, e0, small⟩ := exists_pos_mul_lt (mul_pos t d0) (H.card * (1 + 2 ^ a))
  choose x late using fun b => late b ε e0
  obtain ⟨y, c, rank, eq⟩ := exists_row k (fun b : Option β => b.elim 1 fun b => ofMap (x b).rep.1) none
  obtain rfl := rank.trans hr
  have one := (eq none).trans (mul_one _)
  refine ⟨y.ker, Metric.eventually_nhds_iff.2 ⟨‖c none‖ / 8, by positivity, fun A near => ?_⟩⟩
  obtain ⟨z, rfl⟩ := exists_ker A
  have nz : z ≠ 0 := norm_pos_iff.1 (by
    linarith [one ▸ rank_mul_le_dist z y (ι (c none)), rank_mul_le_left z (ι (c none)), (ι).rank_map (c none), dist_comm y.ker z.ker])
  refine ⟨Sys.over_sys.2 ⟨k.top, trivial, by simpa [excess_eq_rank_sub_rank_inf₂]⟩, fun b => ?_⟩
  choose w indep _ same using fun n => (u (ψ b) n).exists_indep (x b).rep 1
  obtain ⟨V, v, -, off, σ, τ, mem, off', move⟩ := move a (fun n => ofMap ((x b).rep * (w n)⁻¹).1) (fun n => {ι (c none)} ∪ {ι (c b)} ∪ {ofMap (w n)⁻¹.1}) <| by
    filter_upwards [H.eventually_all.2 (late b)] with n l
    refine (Finset.sum_le_card_nsmul _ _ (ε + 2 ^ a * ε) fun h m => ?_).trans (by rw [nsmul_eq_mul]; linarith)
    rw [graph_ofMap]
    exact (h.matrixSizes_matrixClass_iff.1 (by rw [matrixClass_mul_of_indep (Auto.indep_inv (indep n).symm).symm, matrixClass_inv, same, InvertibleMatrixClass.matrixClass_rep]; exact l h m)).2.tiltHt_le t.le
  refine fill.steps_of_near (b := c b) (w := w) nz v (by simpa [Agrees, same] using U.agrees_rep (ψ b)) near.le one (fun n => by simp [eq, mul_assoc]) mem
    (fun n => ((x b).rep * (w n)⁻¹).isUnit.map ofMap) (fun n => ?_) move
  have s := sep_union'.1 (sep_union'.1 (sep_union'.1 (off.1 n)).2).1
  exact ⟨s.1, s.2, off'.1 n _ (by simp) _ (by simp)⟩

end IsUnits

end Grand.Volume
