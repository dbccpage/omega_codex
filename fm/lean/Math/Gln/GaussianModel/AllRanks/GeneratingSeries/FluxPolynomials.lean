import Gln.GaussianModel.AllRanks.GeneratingSeries.Estimates

noncomputable section

namespace Grand.Series

open Limit Tube Label Finset
open Zero (Mat value)

variable {n k d d' : ℕ} [HasField n] {P ι α : Type} [Setting n P] {R : ι → ℝ}

section

variable {M : ι → ℕ} [∀ i, NeZero (M i)] {U : ∀ i, Chart n (.sym (M i))} {X Y : ι → Class P}

variable (R U) in
def IsProductOfExactDivisors (d : ℕ) (X : ι → Class P) : Prop := ∃ u v : Fin d → ι → P → ℝ,
  (∀ a, BoundedTame R (u a) ∧ IsExact R (v a) ∧ ∀ i p, chain p ∈ (U i).patch → u a i p = v a i p) ∧ ∀ i, X i = ∏ a, cls (u a i)

theorem IsProductOfExactDivisors.single {u v : ι → P → ℝ} (t : BoundedTame R u) (x : IsExact R v) (e : ∀ i p, chain p ∈ (U i).patch → u i p = v i p) :
    IsProductOfExactDivisors R U 1 fun i => cls (u i) := ⟨fun _ => u, fun _ => v, fun _ => ⟨t, x, e⟩, by simp⟩

theorem IsProductOfExactDivisors.mul (h : IsProductOfExactDivisors R U d X) (h' : IsProductOfExactDivisors R U d' Y) : IsProductOfExactDivisors R U (d + d') fun i => X i * Y i :=
  let ⟨⟨u, v, a, e⟩, u', v', a', e'⟩ := And.intro h h'
  ⟨Fin.append u u', Fin.append v v', Fin.addCases (by simpa using a) (by simpa using a'), by simp [e, e', Fin.prod_univ_add]⟩

theorem IsProductOfExactDivisors.prod {X : α → ι → Class P} (h : ∀ a, IsProductOfExactDivisors R U 1 (X a)) (s : Finset α) : IsProductOfExactDivisors R U s.card fun i => ∏ a ∈ s, X a i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Fin.elim0, Fin.elim0, (·.elim0), fun _ => (Fin.prod_univ_zero _).symm⟩
  | cons a s _ ih => simpa only [card_cons, prod_cons, mul_comm] using ih.mul (h a)

theorem IsProductOfExactDivisors.erase {X : Fin (d + 1) → ι → Class P} (h : ∀ a, IsProductOfExactDivisors R U 1 (X a)) (c) : IsProductOfExactDivisors R U d fun i => ∏ a ∈ univ.erase c, X a i := by
  simpa using IsProductOfExactDivisors.prod h (univ.erase c)

variable (P) (h : Chart.IsBounded R U) (j : ι → ℤ) {w : ι → Jet 2 (Mat n)}
include h

theorem isProductOfExactDivisors_x : IsProductOfExactDivisors R U 1 fun i => xCls P (U i) (j i) :=
  .single (bounded_xFun h j) (.hodge (φ := fun _ => unitFn n) (bounded_of_sym h.size) (bounded_clamp h j) fun _ => .const _) fun _ _ m => xFun_eq m _

variable {P} in
theorem IsProductOfExactDivisors.label (x : IsProductOfExactDivisors R U d X) (b : Bounded R w) : IsPoly d R fun i => cls (value (U i) (w i) * weightedExceptionalDivisor (U i) (j i) 1) * X i :=
  let ⟨_, _, a, e⟩ := x
  (Zero.isPoly_value h b ((smooth_rise h j).mul (.const (.const 1))) (a · |>.1) (a · |>.2.1) (a · |>.2.2)).congr fun i => by rw [e]; rfl

theorem isPoly_S (b : Bounded R w) : IsPoly k R fun i => cls (value (U i) (w i) * weightedExceptionalDivisor (U i) (j i) 1) * powers (k + 1) P (U i) (j i) := by
  simp only [powers, mul_sum]
  exact .sum_fixed fun c => (IsProductOfExactDivisors.erase (fun _ => isProductOfExactDivisors_x P h _) c).label h j b

theorem isPoly_Z (b : Bounded R w) : IsPoly k R fun i => cls (z : P → ℝ) * (cls (value (U i) (w i) * weightedExceptionalDivisor (U i) (j i) 1) * powers k P (U i) (j i)) := by
  simp only [powers, mul_sum]
  refine .sum_fixed fun c => ?_
  have := (IsProductOfExactDivisors.prod (fun a => isProductOfExactDivisors_x P h fun i => cutAt (j i) c a) (univ.erase c)).mul (.single tame_z.bounded .fibre fun _ _ _ => rfl)
  rw [card_erase_add_one (mem_univ c), card_fin] at this
  exact (this.label h j b).congr fun i => by ring

theorem isPoly_stepPoly2 {φ : ι → Fin (k + 1) → Test (Fin n) ℝ} (lev : ∀ i a, (φ i a).level ∣ M i) (u : ∀ a, Uniformly (φ · a)) :
    IsPoly k R fun i => singleStepPoly P (U i) (j i) 0 (φ i) := by
  simp only [singleStepPoly, telescope, aCls, Pi.zero_apply]
  unfold halfAt
  simp only [cls_ofReal]
  refine .sum_fixed fun c => ?_
  obtain ⟨_, _, a, e⟩ := IsProductOfExactDivisors.erase (U := U) (fun a => .single (bounded_half P h (fun i => cutAt (j i) c a) (lev · a) (u a).bounded)
    (.half (bounded_of_sym h.size) (bounded_clamp h _) (lev · a) (u a).bounded) fun _ _ m => Complex.ofReal_injective (halfAt_cut m small_zero _ _)) c
  refine (IsPoly.term (.half (exceptional_stepOf (a := fun _ => 0) h j (.const _)) (fun i => fits_sym (lev i c)) (u c).bounded) (a · |>.1) (a · |>.2.1)
    fun b i p z => (a b).2.2 i p (by_contra fun m => z (Complex.ofReal_eq_zero.1 ((congrFun (halfAt_step ..) p).trans ?_)))).congr fun i => congrArg _ (e i).symm
  simp [weightedExceptionalDivisor, (U i).E_of_notMem m]

end

variable (P) in
theorem isPoly_W [NeZero n] {M : ℕ} [NeZero M] {U : ι → Chart n (.sym M)} {L : ι → ℕ} [∀ i, NeZero (L i)] (h : Chart.IsBounded R U) (hL : Bounded R fun i => (L i : ℝ))
    (j : ι → ℤ) {φ : ι → Fin (k + 1) → Test (Fin n) ℝ} (lev : ∀ i a, (φ i a).level ∣ L i) (u : ∀ a, Uniformly (φ · a)) :
    IsPoly k R fun i => (weightedDivisorKind k P (j i)).W (L i) (U i) (prodTest (φ i)) := by
  have b := bounded_Θ h hL (fun i => level_prodTest (lev i)) (.prodTest u)
  simp only [Kind.W_prod _ _ (lev _)]
  exact (IsPoly.sum_finset (card_sheets hL U) (isPoly_stepPoly2 P (bounded_sheets h hL) _ (fun x a => level_act _ (lev x.1 a)) fun a => ((u a).comp Sigma.fst).act _)).add
    ((isPoly_S P h j b).sub (.sum_finset (card_sheets hL U) (isPoly_S P (bounded_sheets h hL) _ (b.comp _))))

end Grand.Series
