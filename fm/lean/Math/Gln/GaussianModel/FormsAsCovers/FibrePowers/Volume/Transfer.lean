import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.IntersectionNumbers
import Gln.GaussianModel.AllRanks.HodgeSign.NumberBounds

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Vol
open Grand.Volume (Exact vol Apt Rep single)
open Grand.Variety (late)
open Grand.Toric (points)
open Grand.Chow (of)
open scoped Pointwise Grand.Volume

theorem Vol.num_eq_zero {E : Type} [AddCommGroup E] [Module ℚ E] {d : ℕ} (Y : Numbers E d) {D : Val E → ℝ} (z : 0 ≤ D)
    (h : ∀ m, m + 1 = d → ∀ H, IsPolytope H → ∃ P, IsPolytope P ∧ Y.num (of D * of (H + P) ^ m) ≤ 0) (x) : Y.num (of D * x) = 0 := by
  refine Chow.induction x (fun _ _ a b => by simp [mul_add, a, b]) fun c m Q q => ?_
  suffices Y.num (of D * ∏ i, of (Q i)) = 0 by simp [this]
  by_cases e : m + 1 = d
  swap; · simpa [Fin.prod_univ_succ] using Y.graded (Fin.cons D Q) e
  obtain ⟨H, p, dom⟩ := Toric.exists_dominates fun i => (q i).toric
  obtain ⟨P, p', l⟩ := h m e H p
  exact abs_nonpos_iff.1 (l.trans' (Sign.abs_num_le Y (p.add p') (T := .univ) m (fun _ _ => Y.nonneg z) _
    (Set.mem_pow.2 ⟨fun i => ⟨_, Q i, ⟨trivial, (dom i).add_right p'⟩, rfl⟩, List.prod_ofFn⟩)))

namespace Compositum
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} {J : Type} {𝓕 : J → Factor} {φ : Flow k} (𝓚 : Compositum 𝓕 φ) {j : J}
  {N V : ℕ → Finset (Op (𝓕 j).F)}

abbrev sets (j) (N : ℕ → Finset (Op (𝓕 j).F)) (n : ℕ) : Finset (Op Ω) := (N n).image (𝓚.op j)

theorem one_le_sets (o : 1 ≤ N) : 1 ≤ 𝓚.sets j N := fun n => Finset.one_subset.2 (Finset.mem_image.2 ⟨1, Finset.one_subset.1 (o n), map_one _⟩)

theorem sets_mul : 𝓚.sets j (N * V) = 𝓚.sets j N * 𝓚.sets j V := funext fun _ => Finset.image_mul _

theorem sets_single (a) : 𝓚.sets j (single a) = single (𝓚.op j ∘ a) := funext fun _ => Finset.image_singleton ..

variable [Fintype J] [DecidableEq J] [Exact k] {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d : ℕ} {P P' : Val (𝓕 j).E → ℝ}

theorem sub_sets (p : IsPolytope P) (p' : IsPolytope P') (le : P ≤ P') (same : ∀ Q, IsPolytope Q → vol (𝓕 j).numbers (P' + Q) ≤ vol (𝓕 j).numbers (P + Q))
    (b : (𝓕 j).monos.Below N (points P')) (f : (𝓕 j).monos.Fills V (points P)) : 𝓢.counter.Sub (𝓚.sets j N) (𝓚.sets j V) := by
  obtain ⟨Z, ⟨Y, r, o, neg⟩, a, frac⟩ := (𝓕 j).exists_frac p p' le same (b.sup (f.1.mono (Toric.points_mono le))) f
  replace a : Apt (𝓚.sets j V) (𝓚.sets j Z) := ⟨fun n => sep_image _ (a.1 n)⟩
  refine .of_fresh (𝓚.sets j Z) fun C u v w Λ l => le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, q, small⟩ := 𝓢.stableTail_small (𝓚.sets j V * C) l (half_pos e)
  replace small : 𝓢.counter.tail _ Λ ≤ 𝓢.counter.tail _ Λ + _ :=
    small _ (𝓚.sets j Z) (fun n => rep_emb (𝓚.const j) (r n)) (𝓚.one_le_sets o) (𝓚.small_emb j (neg δ q)) 1 (by simpa using a.mul w.symm)
  rw [one_smul, ← w.commute.right_comm] at small
  suffices 𝓢.counter.tail ((𝓚.sets j N ⊔ 𝓚.sets j V) * C) Λ ≤ 𝓢.counter.tail (𝓚.sets j V * 𝓚.sets j Z * C) Λ + ε / 2 by rw [← Volume.sup_mul']; linarith
  obtain ⟨B, κ, x, y, s, t⟩ := 𝓢.counter.exists_reads [(𝓚.sets j N ⊔ 𝓚.sets j V) * C, 𝓚.sets j V * 𝓚.sets j Z * C, 𝓚.sets j N ⊔ 𝓚.sets j V, 𝓚.sets j V * 𝓚.sets j Z]
  refine le_of_tendsto_of_tendsto (x.tendsto l) ((y.tendsto l).add_const _) ((frac _ (half_pos e)).mono fun n h => ?_)
  replace h := h.emb (𝓚.const j)
  simp only [Pi.sup_apply, Pi.mul_apply, Finset.sup_eq_union, Finset.image_union, Finset.image_mul] at h
  simpa only [Pi.mul_apply, mul_assoc] using! h.tail_le (C := C n * B n) (((u.sup v).symm.mul s.apart.symm).symm.1 n) (((v.mul w).symm.mul t.apart.symm).symm.1 n)

theorem above_sets (p : IsPolytope P) (f : (𝓕 j).monos.Fills V (points P)) : (𝓚.monos 𝓢).Above (𝓚.sets j V) (points (lift j P)) := by
  unfold lift; rw [points_comp p]
  refine Set.forall_mem_image.2 fun ψ m a h => let ⟨b, mono⟩ := (𝓕 j).monos.exists_mono ψ; ((𝓚.monos 𝓢).sub h (𝓚.mono_op 𝓢 mono)).trans ?_
  exact 𝓚.sets_single b ▸ 𝓚.sub_sets 𝓢 p p le_rfl (by simp) (.of_mono mono m) f

theorem exists_sets (p : IsPolytope P) : ∃ V, (𝓕 j).monos.Fills V (points P) ∧ (𝓚.monos 𝓢).Below (𝓚.sets j V) (points (lift j P)) := by
  obtain ⟨ψ, m⟩ := p.nonempty
  have q := p.sub_lin ψ
  obtain ⟨X, x, -, y⟩ := 𝓚.exists_box 𝓢 j q (sub_nonneg.2 m)
  obtain ⟨V, r, o, f⟩ := x.holds
  obtain ⟨W, r', o', f'⟩ := y 1 one_pos
  rw [φ.along_one] at r'
  rw [one_smul] at f'
  have sub := f'.1.sub (𝓚.above_sets 𝓢 q f)
  replace f' := f'.congr (W' := 𝓚.sets j V) (fun C a b Λ l => ?_) sub
  · obtain ⟨a, mono⟩ := (𝓕 j).monos.exists_mono ψ
    have e : {ψ} + points (P - Toric.lin ψ) = points P := by rw [← Toric.points_lin, ← Toric.points_add (by simp) q, add_sub_cancel]
    refine ⟨_, e ▸ f.mono_mul mono, ?_⟩
    have := (f'.mono_mul (𝓚.mono_op 𝓢 mono)).1
    unfold lift at this ⊢
    rwa [sets_mul, sets_single, points_comp p, ← e, Set.image_add, Set.image_singleton, ← points_comp q]
  choose Y c using fun n => Volume.exists_sys k (C n)
  refine (sup_comm (W * C) _ ▸ sub C b a Λ l).trans ((𝓢.stableTail_eq (M := 𝓚.sets j V * C) (fun n => (rep_emb (𝓚.const j) (r n)).mul (c n) (a.1 n)) l).trans <|
    .trans ?_ (𝓢.stableTail_eq (M := W * C) (fun n => (r' n).mul (c n) (b.1 n)) l).symm).le
  rw [a.commute.eq, b.commute.eq]
  simp only [Volume.share, Pi.mul_apply, Volume.tail_one_mul (Finset.one_subset.1 (o' _)), Volume.tail_one_mul (Finset.one_subset.1 (𝓚.one_le_sets o _)), Function.comp]

theorem below_sets (p : IsPolytope P) (b : (𝓕 j).monos.Below N (points P)) : (𝓚.monos 𝓢).Below (𝓚.sets j N) (points (lift j P)) :=
  let ⟨_, f, h⟩ := 𝓚.exists_sets 𝓢 p; h.of_sub (𝓚.sub_sets 𝓢 p p le_rfl (by simp) b f)

theorem fills_sets (p : IsPolytope P) (f : (𝓕 j).monos.Fills N (points P)) : (𝓚.monos 𝓢).Fills (𝓚.sets j N) (points (lift j P)) :=
  ⟨𝓚.below_sets 𝓢 p f.1, 𝓚.above_sets 𝓢 p f⟩

theorem num_lift_eq_zero (e : 𝓢.D = d) {D : Val (𝓕 j).E → ℝ} (t : IsToric D) (z : 0 ≤ D)
    (h : ∀ H, IsPolytope H → (𝓕 j).numbers.num (of D * of H ^ ((𝓕 j).d - 1)) ≤ 0) : ∀ x, (𝓚.numbers 𝓢 e).num (of (lift j D) * x) = 0 := by
  replace h := num_eq_zero (𝓕 j).numbers z fun m e H p => ⟨0, .zero, by simpa [← e] using h H p⟩
  obtain ⟨P, p, q⟩ := isToric_iff.1 t
  obtain ⟨V, v, -⟩ := 𝓚.exists_sets 𝓢 p
  obtain ⟨N, n, -⟩ := 𝓚.exists_sets 𝓢 q
  have sub := 𝓚.sub_sets 𝓢 p q (le_add_of_nonneg_left z) (fun Q r => ?_) n.1 v
  swap
  · obtain ⟨x, eq⟩ := sub_dvd_pow_sub_pow (of D + of (P + Q)) (of (P + Q)) (𝓕 j).d
    rw [Volume.vol, add_assoc, Chow.of_add t (p.add r).toric, sub_eq_iff_eq_add.1 eq, add_sub_cancel_right, map_add, h, zero_add]; rfl
  refine num_eq_zero _ (fun _ => z _) fun m eq H r => ⟨_, isPolytope_lift p, ?_⟩
  subst eq
  obtain ⟨W, w, -⟩ := (𝓚.filled 𝓢 e).fill r
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul W (𝓚.sets j N ⊔ 𝓚.sets j V)
  obtain ⟨a, b⟩ := Volume.separatedFamilies_sup_right.1 a
  have lo := r.add (isPolytope_lift p)
  have hi := r.add (isPolytope_lift q)
  have x := 𝓚.hasMult 𝓢 e hi (Toric.points_add r (isPolytope_lift q) ▸ (w.copy g).mul (𝓚.fills_sets 𝓢 q n) a)
  have y := 𝓚.hasMult 𝓢 e lo (Toric.points_add r (isPolytope_lift p) ▸ (w.copy g).mul (𝓚.fills_sets 𝓢 p v) b)
  have pos := y.nonneg.trans_lt (lt_add_one _)
  have le : vol (𝓚.numbers 𝓢 e) (H + lift j (D + P)) ≤ vol (𝓚.numbers 𝓢 e) (H + lift j P) := by
    have := mul_le_mul_of_nonneg_left ((sub.mul_left a.symm b.symm).le.tail_le pos) pos.le
    rw [x _ pos, y _ pos] at this; grind
  have big := (𝓚.numbers 𝓢 e).prod_mono (s := .univ) (F := Fin.cons (H + lift j (D + P)) fun _ : Fin m => H + lift j P) (F' := fun _ => H + lift j (D + P))
    (fun i _ => Fin.cases hi (fun _ => lo) i) (fun _ _ => hi) fun i _ => Fin.cases le_rfl (fun _ G => add_le_add le_rfl (le_add_of_nonneg_left (z _))) i
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin] at big
  replace big := big.trans ((div_le_div_iff_of_pos_right (by positivity)).1 le)
  rwa [show H + lift j (D + P) = lift j D + (H + lift j P) from add_left_comm .., Chow.of_add (D := lift j D) (t.comp _) lo.toric, add_mul, map_add, pow_succ', add_le_iff_nonpos_left] at big

end Compositum
end FormsAsCovers.Powers
