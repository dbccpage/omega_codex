import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FlatExpansion
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FlatConfigurationPoint
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly

theorem sum_blocks {M : Type} [AddCommMonoid M] {k : ℕ} (ms : Fin k → ℕ) (F : Fin (∑ j, ms j) → M) :
    ∑ a, F a = ∑ j, ∑ b : Fin (ms j), F (finSigmaFinEquiv ⟨j, b⟩) := by
  rw [← Equiv.sum_comp finSigmaFinEquiv F, Fintype.sum_sigma]

theorem prod_blocks {M : Type} [CommMonoid M] {k : ℕ} (ms : Fin k → ℕ) (F : Fin (∑ j, ms j) → M) :
    ∏ a, F a = ∏ j, ∏ b : Fin (ms j), F (finSigmaFinEquiv ⟨j, b⟩) := by
  rw [← Equiv.prod_comp finSigmaFinEquiv F, Fintype.prod_sigma]

theorem blocks_lt {k : ℕ} (ms : Fin k → ℕ) {x y : Σ j, Fin (ms j)} (h : x.1 < y.1) :
    finSigmaFinEquiv x < finSigmaFinEquiv y := by
  let f : ℕ → ℕ := fun t => if h : t < k then ms ⟨t, h⟩ else 0
  have hv : ∀ z : Σ j, Fin (ms j),
      (finSigmaFinEquiv z : ℕ) = (∑ t ∈ Finset.range z.1.val, f t) + z.2.val := by
    intro z
    rw [finSigmaFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (t : ℕ) < k := lt_trans t.isLt z.1.isLt
    simp only [f, dif_pos this]
    rfl
  rw [Fin.lt_def, hv, hv]
  have h1 : ∑ t ∈ Finset.range (x.1.val + 1), f t ≤ ∑ t ∈ Finset.range y.1.val, f t :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
  have h2 : f x.1.val = ms x.1 := by simp [f]
  rw [Finset.sum_range_succ, h2] at h1
  have := x.2.isLt
  omega

theorem blk_inj {r : ℕ} (s : Finset (Fin r)) {j j' : Fin (s.card + 1)} (h : blk s j = blk s j') : j = j' := by
  unfold blk at h
  by_cases h0 : (j : ℕ) = 0
  · by_cases h1 : (j' : ℕ) = 0
    · exact Fin.ext (h0.trans h1.symm)
    · rw [dif_pos h0, dif_neg h1] at h; cases h
  · by_cases h1 : (j' : ℕ) = 0
    · rw [dif_neg h0, dif_pos h1] at h; cases h
    · rw [dif_neg h0, dif_neg h1, Option.some.injEq] at h
      have := ((s.sort_nodup (· ≤ ·)).getElem_inj_iff).1 h
      exact Fin.ext (by omega)

theorem lt_and_ne_iff {k : ℕ} (ms : Fin k → ℕ) {j j' : Fin k} (a : Fin (ms j)) (b : Fin (ms j')) :
    finSigmaFinEquiv (⟨j, a⟩ : Σ j, Fin (ms j)) < finSigmaFinEquiv ⟨j', b⟩ ∧ j ≠ j' ↔ j < j' := by
  refine ⟨fun ⟨h, hne⟩ => ?_, fun h => ⟨blocks_lt ms h, ne_of_lt h⟩⟩
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact h'
  · exact absurd h (not_lt.2 (blocks_lt ms (x := ⟨j', b⟩) (y := ⟨j, a⟩) h').le)

theorem map_prod_swap {α ι M : Type} [Fintype ι] [CommMonoid M] (l : List α) (h : α → ι → M) :
    (l.map fun x => ∏ b, h x b).prod = ∏ b, (l.map fun x => h x b).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, ih, Finset.prod_mul_distrib]

theorem flatMap_prod {α β M : Type} [CommMonoid M] {n : ℕ} (f : Fin n → α) (g : α → List β) (h : β → M) :
    (((List.ofFn f).flatMap g).map h).prod = ∏ a, ((g (f a)).map h).prod := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, Fin.prod_univ_succ, ih]

theorem flatMap_sum {α β M : Type} [AddCommMonoid M] {n : ℕ} (f : Fin n → α) (g : α → List β) (h : β → M) :
    (((List.ofFn f).flatMap g).map h).sum = ∑ a, ((g (f a)).map h).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, Fin.sum_univ_succ, ih]

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem J_flat {n : ℕ} (f : Fin n → KindPoint B) : W.J ((List.ofFn f).flatMap kindPointMembers) = ∑ a, chG W (f a) :=
  flatMap_sum f kindPointMembers W.chg

theorem cross_ofFn {k : ℕ} (G : Fin k → Grp B) :
    cross W (List.ofFn G) = ∏ j, ∏ j', if j < j' then
      ((G j).2.map fun x => ((G j').2.map fun y => W.pf ((G j).1 + (G j').1) x y).prod).prod else 1 := by
  induction k with
  | zero => simp [cross]
  | succ k ih =>
    rw [List.ofFn_succ, cross, ih, List.map_ofFn, List.prod_ofFn]
    simp [Fin.prod_univ_succ, Function.comp_def]

theorem grp_pair {n m : ℕ} (f : Fin n → KindPoint B) (g : Fin m → KindPoint B) (α : ℂ) :
    (((List.ofFn f).flatMap kindPointMembers).map fun x => (((List.ofFn g).flatMap kindPointMembers).map fun y => W.pf α x y).prod).prod
      = ∏ a, ∏ b, pfG W α (f a) (g b) := by
  rw [flatMap_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [flatMap_prod]
  exact map_prod_swap _ _

theorem sh_sum {ι : Type} [Fintype ι] (f : ι → B.P → ℂ) (u : ℂ) : sh (∑ j, f j) u = ∑ j, sh (f j) u := by
  funext p
  simp [sh, Finset.sum_apply, Finset.sum_mul]

theorem pr_sum_right₂ {ι : Type} [Fintype ι] (a : B.P → ℂ) (F : Finset B.P) (hF : ∀ p ∉ F, a p = 0) (f : ι → B.P → ℂ) :
    pr a (∑ j, f j) = ∑ j, pr a (f j) := by
  have h : ∀ g : B.P → ℂ, pr a g = ∑ p ∈ F, a p * g (bar p) := fun g =>
    tsum_eq_sum fun p hp => by simp [hF p hp]
  simp only [h, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem pr_sh_comm (hnm : ∀ p : B.P, nm (bar p) = nm p) (a b : B.P → ℂ) (u : ℂ) : pr (sh a u) b = pr a (sh b u) := by
  unfold pr sh
  refine tsum_congr fun p => ?_
  rw [hnm p]
  ring

theorem gammaS_flatMap_mems {n : ℕ} (f : Fin n → KindPoint B) (α : ℂ) (o : W.Ω i) :
    W.Γs i α ((List.ofFn f).flatMap kindPointMembers) o = ∏ a, W.Γs i α (kindPointMembers (f a)) o :=
  flatMap_prod f kindPointMembers _

end ArtinGaloisProofs.FlatConfigurationPoint
