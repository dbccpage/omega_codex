import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.DeepBandEdges
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ConvexDivisors

noncomputable section
namespace FormsAsCovers.Summit.Exact.Theta
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex SizeLE units)
variable {P ι : Type} [Divisors P] [Fintype ι] {z w : P → ℝ}

theorem convex_square {H u W : P → ℝ} (a : (whole P).Dominates H u) (b : (whole P).Dominates H W) (l : ∀ p, |u p| ≤ W p) : IsConvex fun p => 4 * H p + u p ^ 2 / W p := by
  have pos p := (abs_nonneg _).trans (l p)
  have ratio p : ∃ r, |r| ≤ 1 ∧ u p = r * W p := ⟨u p / W p, by rw [abs_div, abs_of_nonneg (pos p)]; exact div_le_one_of_le₀ (l p) (pos p),
    (div_mul_cancel_of_imp fun z => by simpa [z] using l p).symm⟩
  choose r le e using ratio
  have sq p : u p ^ 2 / W p = r p ^ 2 * W p := by rw [e]; by_cases z : W p = 0 <;> [simp [z]; field_simp]
  have op : Grand.Limit.IsOperation 2 ![u, W] fun p => r p ^ 2 * W p := fun p => ⟨![2 * r p, -r p ^ 2],
    Fin.forall_fin_two.2 ⟨by simpa using le p, by simp; nlinarith [abs_le.1 (le p)]⟩, by simp [e]; ring, fun q => by simp [e]; nlinarith [mul_nonneg (pos q) (sq_nonneg (r p - r q))]⟩
  exact (op.convex (H := ![H, H]) (Fin.forall_fin_two.2 ⟨⟨a.1, a.2⟩, b.1, b.2⟩)).congr fun p => by simp [sq]; ring

def dial (z w : P → ℝ) (l : ℕ) (p : P) : ℝ := max (min (w p / z p) (l + 2)) 0

omit [Divisors P] in
theorem dial_mem (l : ℕ) (p) : dial z w l p ∈ Set.Icc 0 (l + 2 : ℝ) := ⟨le_max_right .., max_le (min_le_right ..) (by positivity)⟩

omit [Divisors P] in
theorem mul_dial (pz : 0 ≤ z) (l p) : z p * dial z w l p = max (min (w p) ((l + 2) * z p)) 0 := by
  obtain e | pos := (show 0 ≤ z p from pz p).eq_or_lt'
  · simp [e]
  rw [dial, mul_max_of_nonneg _ _ pos.le, mul_min_of_nonneg _ _ pos.le, mul_div_cancel₀ _ pos.ne', mul_zero, mul_comm]

variable (z w) in
structure IsCurvedDivisor (Z : P → ℝ) : Prop where
  fibre : (whole P).Dominates Z z
  first (l : ℕ) : (whole P).Dominates ((l + 2 : ℝ) ^ 4 • Z) (z * dial z w l)
  second (l : ℕ) : (whole P).Dominates ((l + 2 : ℝ) ^ 4 • Z) (z * dial z w l ^ 2)

theorem IsCurvedDivisor.mono {Z Z'} (h : IsCurvedDivisor z w Z) (c : IsConvex (Z' - Z)) : IsCurvedDivisor z w Z' :=
  have k (l : ℕ) := smul_sub ((l + 2 : ℝ) ^ 4) Z' Z ▸ (whole P).Convex.smul_mem (by positivity) c
  ⟨h.1.mono c, fun l => (h.2 l).mono (k l), fun l => (h.3 l).mono (k l)⟩

theorem exists_isCurvedDivisor_mem_Icc (cz : IsConvex z) (pz : 0 ≤ z) (unit : w ∈ units P) : ∃ Z, IsCurvedDivisor z w Z ∧ ∃ C ≥ 0, ∀ p, Z p ∈ Set.Icc 0 (C * (z p + max (-w p) 0)) := by
  have pole : IsConvex fun p => max (-w p) 0 := (IsConvex.of_unit (neg_mem unit)).max .zero
  have each (l : ℕ) : ∃ E, (∀ p, E p ∈ Set.Icc 0 (34 * (l + 1) * (z p + max (-w p) 0))) ∧ (whole P).Dominates E z ∧ (whole P).Dominates E (z * dial z w l) ∧
      (whole P).Dominates ((l + 2 : ℝ) • E) (z * dial z w l ^ 2) := by
    have pl : (0 : ℝ) < l + 2 := by positivity
    have top := cz.const_mul pl.le; have crease := (top.add (.of_unit (neg_mem unit))).max .zero
    let H p := max (-w p) 0 + max ((l + 2) * z p + -w p) 0 + (l + 2) * z p
    have eq p : z p * dial z w l p = H p - 2 * max ((l + 2) * z p + -w p) 0 := by
      have := mul_nonneg pl.le (pz p); rw [mul_dial pz]; dsimp only [H]; generalize (l + 2) * z p = a at this; clear * - this; grind
    have first : (whole P).Dominates H (z * dial z w l) := ⟨((pole.add top).const_mul zero_le_two).congr fun p => by simp only [Pi.add_apply, Pi.mul_apply, eq, H]; ring,
      (crease.const_mul zero_le_two).congr fun p => by simp [eq]⟩
    have square : IsConvex fun p => 4 * H p + z p * dial z w l p ^ 2 / (l + 2) := (convex_square (W := (l + 2 : ℝ) • z) first
      ⟨((pole.add crease).add top).add top, (pole.add crease).congr (by simp [H])⟩ fun p =>
        (abs_of_nonneg (mul_nonneg (pz p) (dial_mem l p).1)).trans_le ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_right (dial_mem l p).2 (pz p)))).congr fun p => by
      by_cases e : z p = 0 <;> [simp [e]; (dsimp; field_simp)]
    have cH : IsConvex H := first.convex; have more := square.add (cH.const_mul (show (0 : ℝ) ≤ 3 by simp))
    refine ⟨fun p => 8 * H p + z p * dial z w l p ^ 2 / (l + 2), fun p => ?_, Space.Dominates.mono (H := z) ⟨cz.add cz, by simp⟩
      ((more.add ((pole.add crease).add (cz.const_mul (Nat.cast_add_one_pos l).le))).congr fun p => by dsimp [H]; ring), first.mono (more.congr fun p => by dsimp; ring),
      (square.const_mul (mul_pos two_pos pl).le).congr fun p => by dsimp; field_simp; ring, (cH.const_mul (show (0 : ℝ) ≤ 8 * (l + 2) by positivity)).congr fun p => by dsimp; field_simp; ring⟩
    obtain ⟨a, b⟩ := dial_mem (z := z) (w := w) l p; have : 0 ≤ z p := pz p
    refine ⟨by positivity, ?_⟩
    dsimp only [H]
    grw [b, show max ((l + 2) * z p + -w p) 0 ≤ (l + 2) * z p + max (-w p) 0 from max_le (by simp) (by positivity), sq, ← mul_assoc, mul_div_cancel_right₀ _ pl.ne', ← sub_nonneg]
    ring_nf; positivity
  choose E size fibre first second using each
  obtain ⟨⟨S, sum⟩, M, bound⟩ := And.intro ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)) (cz.add pole).exists_size
  let g (l : ℕ) p := ((l + 1 : ℝ) ^ 3)⁻¹ * E l p
  have mem l p : g l p ∈ Set.Icc 0 ((((l + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (34 * (z p + max (-w p) 0))) :=
    ⟨mul_nonneg (by positivity) (size l p).1, (mul_le_mul_of_nonneg_left (size l p).2 (by positivity)).trans_eq (by push_cast; field_simp)⟩
  have total p := (sum.mul_right _).summable.of_nonneg_of_le (mem · p |>.1) (mem · p |>.2)
  have rest (l : ℕ) {c : ℝ} (le : (l + 1) ^ 3 ≤ c) : IsConvex (c • (fun p => ∑' l, g l p) - E l) := by
    have pc : 0 < c := le.trans_lt' (by positivity)
    have convex k : IsConvex (g k) := IsConvex.const_mul (fibre k).convex (by positivity)
    refine (((IsConvex.tsum (f := fun k : {k // k ∉ ({l} : Finset ℕ)} => g k) (convex ·) (fun k p => ?_) ((sum.mul_right (34 * M)).summable.subtype _)).const_mul pc.le).add
      ((convex l).const_mul (sub_nonneg.2 le))).congr fun p => ?_
    · grw [Real.norm_of_nonneg (mem k p).1, (mem k p).2, show z p + max (-w p) 0 ≤ _ from le_of_abs_le (bound p)]; apply le_of_eq; dsimp; ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← (total p).sum_add_tsum_subtype_compl {l}, Finset.sum_singleton]
    generalize ∑' k : {k // k ∉ ({l} : Finset ℕ)}, g k p = x; dsimp only [g]; field_simp; ring
  refine ⟨fun p => ∑' l, g l p, ⟨(fibre 0).mono (by simpa using! rest 0 (c := 1) (by simp)), fun l => (first l).mono (rest l (le_trans (b := (l + 2 : ℝ) ^ 3) (by gcongr; simp)
      (pow_le_pow_right₀ (by linarith [l.cast_nonneg (α := ℝ)]) (by simp)))),
    fun l => (second l).mono (((rest l (c := (l + 2) ^ 3) (by gcongr; simp)).const_mul (show (0 : ℝ) ≤ l + 2 by positivity)).congr fun _ => by dsimp; ring)⟩,
    S * 34, mul_nonneg (sum.nonneg fun _ => by positivity) (by simp), fun p => ⟨tsum_nonneg (mem · p |>.1), (hasSum_le (mem · p |>.2) (total p).hasSum (sum.mul_right _)).trans_eq (by ring)⟩⟩

variable {F : Setup (whole P)} {l : Filter P} {S : Set P} {u : ι → P → ℝ}

theorem semi_of_touch {f : P → ℝ} {c : P → ι → ℝ} (tame : ∀ i, u i ∈ F.Tame) (lim : Tendsto c l (𝓝 0)) (mem : S ∈ l) (le : ∀ p ∈ S, ∀ q ∈ S, ∑ i, c q i * u i p ≤ f p)
    (eq : ∀ p ∈ S, ∑ i, c p i * u i p = f p) : F.Semi l f := fun ε pε => by
  choose R _ dom using tame
  have sizes {u} (h : u ∈ (whole P).Div) : ∃ M, SizeLE u M :=
    let ⟨_, a, b⟩ := Near.Copy.isWhole.div.1 h
    ⟨_, fun p => le_of_eq_of_le (congrArg _ (by dsimp; ring)) (((a.exists_size.choose_spec.sub b.exists_size.choose_spec).const_mul (show (0 : ℝ) ≤ 2⁻¹ by simp)) p)⟩
  choose M size using fun i => sizes (dom i).div
  have sum (a : ι → ℝ) {r} (h : ‖a‖ ≤ r) : SizeLE (fun p => ∑ i, a i * u i p) (r * ∑ i, M i) := fun p => by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact norm_sum_le_of_le (E := ℝ) _ fun i _ => (norm_mul_le_of_le ((norm_le_pi_norm a i).trans h) (size i p)).trans_eq (mul_assoc ..).symm
  let T := {p ∈ S | ‖c p‖ ≤ 1 ∧ ∑ i, |c p i| * R i ≤ ε}
  refine ⟨T, inter_mem mem (lim.eventually (((continuous_norm.tendsto' 0 0 norm_zero).eventually_le_const one_pos).and
    ((Continuous.tendsto' (f := fun a : ι → ℝ => ∑ i, |a i| * R i) (by fun_prop) 0 0 (by simp)).eventually_le_const pε))), ?_⟩
  cases isEmpty_or_nonempty T
  · exact ⟨0, zero_mem _, fun p m => isEmptyElim (⟨p, m⟩ : T)⟩
  obtain ⟨v, cv, -, top⟩ := Polar.Family.exists_sup (V := fun (q : T) p => ε * F.H p + ∑ i, c q i * u i p) ⟨fun q =>
    ((Polar.convex_sum (s := .univ) fun i _ => (Space.Dominates.smul (dom i) (le_refl |c q i|)).1).add (IsConvex.const_mul F.dom.convex (sub_nonneg.2 q.2.2.2))).congr fun p => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]; ring,
    fun q => (IsConvex.const_mul F.dom.convex pε.le).exists_size.choose_spec.add (sum _ q.2.2.1), fun δ pδ => by
      obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pδ (∑ i, M i)
      obtain ⟨I, _, i, net⟩ := Patch.exists_finite_net (fun q : T => c q) (·.2.2.1) pη
      exact ⟨I, ‹_›, i, fun x y e => by simpa [sub_mul] using (sum _ (net x y e)).mono ((mul_comm ..).trans_le small.le)⟩⟩
  exact ⟨v, cv, fun p m => ((top p).1 ⟨⟨p, m⟩, congrArg (ε * F.H p + ·) (eq p m.1)⟩).antisymm ((top p).2 (Set.forall_mem_range.2 fun q => add_le_add le_rfl (le p m.1 q q.2.1)))⟩

theorem semi_squares {f : ι → P → ℝ} (a : ι → ℝ) (tame : ∀ i, u i ∈ F.Tame) (lim : ∀ i, Tendsto (f i) l (𝓝 0)) (mem : S ∈ l) (eq : ∀ p ∈ S, ∀ i, u i p = F.z p * f i p)
    (pos : ∀ p ∈ S, ∀ q ∈ S, 0 ≤ ∑ i, a i * (f i p - f i q) ^ 2) : F.Semi l fun p => F.z p * ∑ i, a i * f i p ^ 2 := by
  have key p (m : p ∈ S) q : ∑ i, Sum.elim (fun i => 2 * a i * f i q) (fun i => -a i * f i q ^ 2) i * Sum.elim u (fun _ => F.z) i p =
      F.z p * ∑ i, a i * f i p ^ 2 - F.z p * ∑ i, a i * (f i p - f i q) ^ 2 := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, eq p m, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; congr with i; ring
  exact semi_of_touch (u := Sum.elim u fun _ : ι => F.z) (Sum.rec tame fun _ => ⟨1, zero_le_one, by simpa [Norm.Fibre.Dom] using F.dom⟩)
    (tendsto_pi_nhds.2 (Sum.rec (fun i => by simpa using (lim i).const_mul (2 * a i)) fun i => by simpa using ((lim i).pow 2).const_mul (-a i))) mem
    (fun p m q n => (key p m q).trans_le (sub_le_self _ (mul_nonneg (F.nonneg p) (pos p m q n)))) fun p m => (key p m p).trans (by simp)

theorem over_of_points {n} {A : Norm.Atlas n F.toFibre} {x c} {f : P → Point n → ℝ} (h : ∀ U : Ultrafilter P, A.Converges U x → ∃ E, F.z ≤ᶠ[U] E ∧ E ∈ (whole P).Div ∧
    ∃ v ∈ (whole P).Convex, Near.Arch.Around A x fun p y => 0 < E p → v p = c * F.H p + f p y) : F.Over A.At x c f := by
  classical
  choose E le div v cv eq using fun U : {U : Ultrafilter P // A.Converges U x} => h U U.2
  obtain ⟨S, m, s, fin, cover⟩ := ((basis_sets _).disjoint_iff (hasBasis_iInf_principal_finite fun U => {p | E U p < F.z p})).1 <|
    show Disjoint (map Prod.fst (comap Prod.snd (𝓝 x) ⊓ 𝓟 {q | A.At q.1 q.2})) _ from by_contra fun no => by
      have := neBot_iff.2 (disjoint_iff.not.1 no)
      obtain ⟨U, a, b⟩ := (@Ultrafilter.exists_le _ _ this).imp fun _ => le_inf_iff.1
      have conv : A.Converges U x := fun N o => a (mem_inf_principal.2 (mem_of_superset (preimage_mem_comap o) fun q i k => ⟨q.2, i, k⟩))
      obtain ⟨p, a, b⟩ := (Eventually.and (le ⟨U, conv⟩) (b (mem_iInf_of_mem ⟨U, conv⟩ (mem_principal_self _)))).exists
      exact a.not_gt b
  obtain ⟨N, o, sub⟩ := mem_comap.1 (mem_inf_principal.1 m)
  refine ⟨_, inter_mem o (fin.eventually_all.2 fun U _ => eq U), fin.toFinset.image E, fun p y i a => ?_, ?_⟩
  · simpa using cover.notMem_of_mem_left (sub (a := (p, y)) i.1 a)
  exact Finset.forall_mem_image.2 fun U m => ⟨div U, _, cv U, fun p y i => i.2 U (by simpa using m) p⟩

end FormsAsCovers.Summit.Exact.Theta
