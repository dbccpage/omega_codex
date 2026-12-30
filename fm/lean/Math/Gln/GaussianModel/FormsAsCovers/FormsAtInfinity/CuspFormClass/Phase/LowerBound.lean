import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.ReesSiuInequality
import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Volume
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.NullSetPrinciples

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology Set
open FormsAsCovers.Near.Cross (under_majorant)
variable {d m : ℕ} {P : Type} [Meets d P] {D A H K : P → ℝ} {l : Filter P} {S : Set P} {x : Graph.Cycle P}

open scoped Pointwise in
theorem isPoly_sum {ι : Type} (s : Finset ι) {H : ι → P → ℝ} (h : ∀ i, Graph.IsPoly (H i)) : Graph.IsPoly fun p => ∑ i ∈ s, H i p := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨{0}, by simp, by simp, by simp⟩
  | insert i s no ih =>
    obtain ⟨⟨a, x, u, e⟩, b, y, v, e'⟩ := And.intro (h i) ih
    refine ⟨a + b, x.add y, Finset.forall_mem_image₂.2 fun _ i _ j => add_mem (u _ i) (v _ j), fun p => ?_⟩
    refine ((s.sum_insert no).trans (congrArg₂ _ (e p) (e' p))).trans (le_antisymm ?_ (Finset.sup'_le _ _ <| Finset.forall_mem_image₂.2
      fun _ i _ j => add_le_add (a.le_sup' (· p) i) (b.le_sup' (· p) j)))
    obtain ⟨⟨_, i, k⟩, _, j, k'⟩ := And.intro (a.exists_mem_eq_sup' x (· p)) (b.exists_mem_eq_sup' y (· p))
    exact k ▸ k' ▸ (a + b).le_sup' (· p) (Finset.add_mem_add i j)

theorem self_under (hD : IsDivisor D) (D₀ : ∀ p, 0 ≤ D p) : D ∈ under D := ⟨hD, 1, fun p => by simp [abs_of_nonneg (D₀ p)]⟩

theorem deg_pow_mono (hD : IsDivisor D) (D₀ : ∀ p, 0 ≤ D p) (a : IsConvex H) (b : IsConvex (K - H)) (m : ℕ) (n : Nef x) :
    deg (cl D * (cl H ^ m * x)) ≤ deg (cl D * (cl K ^ m * x)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, mul_assoc, mul_assoc]
    refine le_trans ?_ (ih (n.cons ((b.add a).congr (by simp))))
    simpa [sub_mul, mul_sub] using ((Made.pow a m).mul (n.cons b)).nonneg hD D₀

theorem exists_local {X X' : Type} [PseudoMetricSpace X] [PseudoMetricSpace X'] {g : P → X} {g' : P → X'} (hD : IsDivisor D) (D₀ : ∀ p, 0 ≤ D p)
    (W : Times (almost P) D g) (W' : Times (almost P) D g') {o r o' r'} (seen : ∃ᶠ p in almost P, dist (g p) o < r ∧ dist (g' p) o' < r' ∧ 0 < D p) :
    ∃ (l : _) (T : Local l D) (H : _), l ≤ almost P ∧ (∀ᶠ p in l, dist (g p) o < r ∧ dist (g' p) o' < r') ∧ Graph.IsPoly H ∧ 0 < T.B D (cl H ^ d) := by
  let T : Local (almost P) D := ⟨(global P).B, fun a => (global P).nonneg (under_majorant a.1), fun _ _ _ => le_rfl,
    fun a b => (global P).symm (under_majorant a.1) (under_majorant b.1), fun a => (global P).apart (under_majorant a.1)⟩
  have bump {X : Type} [PseudoMetricSpace X] (o : X) (r) : ∃ f : X → ℝ, IsWeight f ∧ ∀ y, 0 < f y ↔ dist y o < r :=
    ⟨_, ((Lip.const r).sub (.dist o)).isWeight_cutoffFunction, by simp [cutoffFunction]⟩
  obtain ⟨⟨f, w, ball⟩, f', w', ball'⟩ := And.intro (bump o r) (bump o' r')
  have mD := self_under hD D₀
  let T' := (T.weigh W w).weigh (W'.mono inf_le_left) w'
  suffices ∃ H, Graph.IsPoly H ∧ 0 < T'.B D (cl H ^ d) from ⟨_, T', this.imp fun _ h => ⟨inf_le_left.trans inf_le_left,
    by simp +contextual [eventually_inf_principal, ball, ball'], h⟩⟩
  by_contra! no
  have div := (W.mem f (W'.mul f' D)).1
  have eq : ∀ᶠ p in almost P, W.mul f (W'.mul f' D) p = f (g p) * (f' (g' p) * D p) := by
    filter_upwards [W.eq w.signed (W'.mem f' D), W'.eq w'.signed mD] with p a b using b ▸ a
  have null := almost_nonpos (u := W.mul f (W'.mul f' D)) fun H q ε pε => ⟨_, div.abs, fun _ => abs_nonneg _, fun _ => le_abs_self _, by
    rw [Near.Cross.deg_congr div.abs div (eq.mono fun p e => abs_of_nonneg (e ▸ mul_nonneg (w.2 _).1 (mul_nonneg (w'.2 _).1 (D₀ p))))]
    refine (prod_le_pow (T'.B D) (fun x => T'.nonneg mD (.of_forall D₀)) fun i => (q i).convex).trans ?_
    rw [Fintype.card_fin]
    exact (no _ (isPoly_sum _ q)).trans pε.le⟩
  obtain ⟨p, ⟨a, b, c⟩, e, le⟩ := (seen.and_eventually (eq.and null)).exists
  exact le.not_gt (e ▸ mul_pos ((ball _).2 a) (mul_pos ((ball' _).2 b) c))

theorem exists_lower (T : Local l D) (hD : IsDivisor D) (D₀ : ∀ p, 0 ≤ D p) (poly : Graph.IsPoly H) (pos : 0 < T.B D (cl H ^ (2 * m))) (hA : IsConvex A)
    {k} (rank : k = m + 1) {y : Fin k → P → ℝ} (flat : ∀ i, FlatOn S (y i)) (aff : Graph.IsAffine S)
    (h : ∀ᶠ p in l, 0 < D p → p ∈ S ∧ ∃ E, IsLeast (range (y · p)) (E + A p) ∧ D p ≤ 2 * E ∧ E ≤ 2 * D p) :
    ∃ M, IsConvex M ∧ ∃ c > 0, ∀ {A' A'' M' u : P → ℝ} {r : ℝ}, IsConvex A' → IsConvex (A'' - A') → IsConvex (M' - M) → u ∈ units P →
      (∀ᶠ p in l, 0 < D p → A' p = r * (A p + u p)) → c * r ^ m ≤ deg (cl D * (cl M' ^ m * cl A'' ^ m)) := by
  subst rank
  rw [two_mul] at pos
  obtain ⟨K, hK, least⟩ := exists_concave flat
  obtain ⟨c, hc⟩ : ∃ c : P → ℝ, ∀ p, max (min (-(A p + K p)) (2 * D p)) 0 = c p := ⟨_, fun _ => rfl⟩
  have c₀ (p) : 0 ≤ c p := hc p ▸ le_max_right ..
  have le (p) : c p ≤ 2 * D p := hc p ▸ max_le (min_le_right ..) (by linarith [D₀ p])
  have mem : c ∈ under D := ⟨(((hA.add hK).isDivisor.neg.min (hD.const_mul 2)).max .zero).congr hc, 2, fun p => (abs_of_nonneg (c₀ p)).trans_le (le p)⟩
  replace h : ∀ᶠ p in l, 0 < D p → D p ≤ 2 * c p ∧ p ∈ S ∧ c p = -(A p + K p) ∧ IsLeast (range (y · p)) (-K p) := h.mono fun p h z => by
    obtain ⟨s, E, k, a, b⟩ := h z
    have e := least p s _ k
    obtain rfl : E = c p := by rw [← hc, min_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    exact ⟨a, s, by linarith, e ▸ k⟩
  have hM : IsConvex (K + A) := hK.add hA
  have big : 0 < T.B c (cl A ^ m * cl (K + A) ^ m) := (T.nonneg mem (.of_forall c₀) ((Made.pow hA m).mul (.pow hM m))).lt_of_ne' fun zero => by
    have a := rees_split T mem c₀ hA hK flat aff (h.mono fun p h z => (h (by linarith [le p])).2) (by rwa [map_add] at zero) poly
    have b := T.mono (self_under hD D₀) ((under D).smul_mem 2 mem) (h.mono fun p h => (lt_or_ge 0 (D p)).elim (h · |>.1)
      (·.trans (mul_nonneg zero_le_two (c₀ p)))) (.pow poly.convex (m + m))
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at b
    linarith
  refine ⟨_, hM, _, half_pos big, fun {A' A'' M' u r} hA' hA'' hM' unit eq => ?_⟩
  have e := T.res_congr (S := {p | 0 < D p}) hA'.isDivisor ((hA.isDivisor.add (.of_unit unit)).const_mul r) eq
  rw [cl_mul, cl_add, cl_unit unit, add_zero] at e
  replace e := T.eq_of_res (S := {p | 0 < D p}) (x := cl A' ^ m * cl (K + A) ^ m) (y := (r • cl A) ^ m * cl (K + A) ^ m) mem
    (.of_forall fun p ne => show 0 < D p by linarith [(c₀ p).lt_of_ne' ne, le p]) (by simp only [map_mul, map_pow, e])
  have n := (Made.pow hA' m).mul (.pow hM m)
  have a := e.symm.trans_le ((T.le mem c₀ n).trans (n.mono mem.1 (hD.const_mul 2) le))
  simp only [cl_mul, smul_pow, smul_mul_assoc, map_smul, smul_eq_mul] at a
  have b := deg_pow_mono hD D₀ hA' hA'' m (.pow hM m)
  rw [mul_comm (cl A'' ^ m)] at b
  linarith [deg_pow_mono hD D₀ hM hM' m (.pow (H := A'') ((hA''.add hA').congr (by simp)) m)]

end FormsAsCovers.Infinity.Phase
