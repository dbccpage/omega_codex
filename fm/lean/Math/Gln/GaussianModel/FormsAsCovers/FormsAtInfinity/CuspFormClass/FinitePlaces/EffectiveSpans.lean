import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.Subtheory
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticeTubes
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main

namespace FormsAsCovers.Infinity.True.Finite

open Tests Sheaves Filter Grand.Limit
open Near.Copy (whole isWhole)
open Tests.Global (space)

variable {X : Type} [Divisors X] (Ω : Set X)

theorem exists_poles {ι : Type} [Fintype ι] {u : ι → X → ℝ} (d : ∀ i, u i ∈ (whole X).Div) : ∃ E ∈ (whole X).Div, 0 ≤ E ∧ on Ω E = 0 ∧
    ∀ g ∈ Submodule.span ℝ (.range u), 0 ≤ on Ω g → ∃ c ≥ (0 : ℝ), 0 ≤ g + c • E := by
  choose H d using fun i => Tests.Space.exists_dominates (d i)
  have cH : ∑ i, H i ∈ (whole X).Convex := sum_mem fun i _ => (d i).convex
  have size i : ∃ M, ∀ p, |u i p| ≤ M * majorant p := let ⟨a, x⟩ := Divisors.exists_le (d i).1; let ⟨b, y⟩ := Divisors.exists_le (d i).convex
    ⟨a + b, fun p => by have := x p; have := y p; simp only [Pi.add_apply, abs_le] at *; constructor <;> linarith⟩
  choose M size using size
  let C : Set (ι → ℝ) := {a | ‖a‖ ≤ 1 ∧ on Ω (∑ i, a i • u i) ≤ 0}
  have zero : 0 ∈ C := by simp [C]
  have : Nonempty C := ⟨⟨0, zero⟩⟩
  have lip (a b : ι → ℝ) p : (∑ i, a i • u i) p ≤ (∑ i, b i • u i) p + dist a b * (|∑ i, M i| * majorant p) := by
    have := majorant_pos p
    grw [← le_abs_self]
    simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul]
    gcongr 1 with i
    grw [← size, ← dist_le_pi_dist a b i, Real.dist_eq, ← abs_mul, ← le_abs_self]; linarith
  let E p := ⨆ a : C, (∑ i, a.1 i • u i) p
  have le {a} (m : a ∈ C) : ∑ i, a i • u i ≤ E := fun p => le_ciSup (f := fun a : C => (∑ i, a.1 i • u i) p)
    ⟨|∑ i, M i| * majorant p, Set.forall_mem_range.2 fun a => (lip a 0 p).trans (by
      have := majorant_pos p; simpa using mul_le_of_le_one_left (b := |∑ i, M i| * majorant p) (by positivity) a.2.1)⟩ ⟨a, m⟩
  have pos : 0 ≤ E := by simpa using le zero
  refine ⟨E, mem_span_cone.2 ⟨_, cH, Divisors.limit_mem fun ε e => ?_⟩, pos, funext fun p => le_antisymm (ciSup_le fun a : C => a.2.2 p) (pos _), fun g m k => ?_⟩
  · obtain ⟨δ, pδ, lt⟩ := exists_pos_mul_lt e |∑ i, M i|
    obtain ⟨t, sub, fin, net⟩ := Metric.finite_approx_of_totallyBounded
      ((isCompact_closedBall (0 : ι → ℝ) 1).totallyBounded.subset (s₁ := C) fun a m => by simpa using m.1) δ pδ
    obtain ⟨v, c, l, k⟩ : ∃ v, ∑ i, H i + v ∈ (whole X).Convex ∧ v ≤ E ∧ ∀ a ∈ t, ∑ i, a i • u i ≤ v := by
      refine fin.induction_on_subset _ ⟨0, by simpa, pos, nofun⟩ fun {a _} m _ _ ⟨v, c, l, k⟩ =>
        ⟨_, ?_, sup_le l (le (sub m)), Set.forall_mem_insert.2 ⟨le_sup_right, fun a m => le_sup_of_le_left (k a m)⟩⟩
      rw [add_sup, ← Finset.sum_add_distrib]
      exact (whole X).sup_mem c (sum_mem fun i _ => by simpa using ((d i).smul (c := a i) ((norm_le_pi_norm a i).trans (sub m).1)).1)
    refine ⟨_, c, fun p => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.2 (l p)), sub_le_iff_le_add']
    refine ciSup_le fun a => ?_
    obtain ⟨b, m, near⟩ := Set.mem_iUnion₂.1 (net a.2)
    have := majorant_pos p
    grw [lip a b, k b m p, (Metric.mem_ball.1 near).le, ← lt]; linarith
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 m
  have p : 0 < ‖a‖ + 1 := by positivity
  have e : ∑ i, (-((‖a‖ + 1)⁻¹ • a)) i • u i = (‖a‖ + 1)⁻¹ • -∑ i, a i • u i := by simp [Finset.smul_sum, mul_smul]
  refine ⟨_, p.le, neg_le_iff_add_nonneg'.1 ((inv_smul_le_iff_of_pos p).1 (e ▸ le ⟨?_, ?_⟩))⟩
  · rw [norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg p.le, inv_mul_le_one₀ p]; simp
  · rw [e, map_smul, map_neg]; exact smul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.2 k)

theorem exists_tame {s : Set (X → ℝ)} (count : s.Countable) (d : s ⊆ (whole X).Div) : ∃ t ⊆ ((whole X).Div : Set (X → ℝ)), t.Countable ∧ s ⊆ t ∧ IsTame Ω (.span ℝ t) := by
  have := count.to_subtype
  choose E div pos zero k using fun f : Finset s => exists_poles Ω (u := fun i : f => i.1.1) fun i => d i.1.2
  refine ⟨s ∪ .range E, Set.union_subset d (Set.range_subset_iff.2 div), count.union (Set.countable_range _), Set.subset_union_left, ?_⟩
  rw [Submodule.span_union]
  intro _ m p
  obtain ⟨g, a, _, b, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 b
  obtain ⟨v, e⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := ℝ) (v := (Subtype.val : s → _)) (x := g)).1 (by simpa)
  obtain ⟨c, n, l⟩ := k v.support g (e ▸ Submodule.sum_mem _ fun i m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, m⟩, rfl⟩))
    (by simpa [Finsupp.sum, zero] using p)
  have mem (c : ℝ) f : c • E f ∈ Submodule.span ℝ (.range E) := Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  refine ⟨c • E v.support + ∑ f ∈ w.support, |w f| • E f, Submodule.mem_sup_right (add_mem (mem _ _) (sum_mem fun _ _ => mem _ _)),
    add_nonneg (smul_nonneg n (pos _)) (Finset.sum_nonneg fun _ _ => smul_nonneg (abs_nonneg _) (pos _)), by simp [zero], ?_⟩
  rw [add_add_add_comm, Finsupp.sum, ← Finset.sum_add_distrib]
  exact add_nonneg l (Finset.sum_nonneg fun f _ => add_smul (w f) _ (E f) ▸ smul_nonneg (add_abs_nonneg _) (pos _))

variable (X) in
def ample : Filter (Sheaves X) where
  sets := {A | ∃ H, IsConvex H ∧ ∀ᶠ S in (whole X).rich, S.H - H ∈ S.Nef → S ∈ A}
  univ_sets := ⟨0, (whole X).Convex.zero_mem, by simp⟩
  sets_of_superset := fun ⟨H, c, h⟩ l => ⟨H, c, h.mono fun _ h n => l (h n)⟩
  inter_sets := fun ⟨H, c, h⟩ ⟨H', c', h'⟩ => ⟨H + H', Divisors.add_mem c c', by
    filter_upwards [h, h', (whole X).eventually_nef c, (whole X).eventually_nef c'] with T h h' c c' n
    exact ⟨h (by convert add_mem n c' using 1; abel), h' (by convert add_mem n c using 1; abel)⟩⟩

theorem ample_le : ample X ≤ (whole X).rich := fun _ h => ⟨0, (whole X).Convex.zero_mem, Eventually.mono h fun _ m _ => m⟩

def ForFinite (P : ∀ S : Sheaves X, (S.Ob → Prop) → ℕ → Prop) : Prop :=
  ∃ t ⊆ ((whole X).Div : Set (X → ℝ)), t.Countable ∧ ∀ᶠ S in ample X, ∀ ⦃Y : Tests.Space X⦄ ⦃Q C⦄, t ⊆ Y.Div → IsFinite Y S Ω Q C → P S Q C

variable {Ω}

theorem ForFinite.mp {P P'} (h : ForFinite Ω P) (k : ∀ᶠ S in ample X, ∀ Q C, P S Q C → (P' S Q C : Prop)) : ForFinite Ω P' :=
  let ⟨t, d, c, h⟩ := h; ⟨t, d, c, (h.and k).mono fun _ h _ _ _ m f => h.2 _ _ (h.1 m f)⟩

theorem exists_inside {P : Sheaves Ω → Prop} (h : ∀ᶠ T in (space Ω).rich, P T) {s : Set (X → ℝ)} (count : s.Countable) (d : s ⊆ (whole X).Div) {H}
    (cH : H ∈ (space Ω).Convex) : ForFinite Ω fun S Q C =>
      ∃ (V : Submodule ℝ (X → ℝ)) (T : Sheaves Ω) (ι : T.Ob → S.Ob), Inside Q V ι ∧ s ⊆ V ∧ T.C = C ∧ T.H - H ∈ T.Nef ∧ P T := by
  obtain ⟨t, sub, few, h⟩ := Tests.Space.exists_countable_of_eventually_rich h
  choose! f cf ef using fun v (m : v ∈ t) => sub m
  obtain ⟨H, cH, rfl⟩ := cH
  obtain ⟨G, cG, dom⟩ := Tests.exists_dominates (few.image f) (Set.forall_mem_image.2 cf)
  choose! c pos dom using dom
  let A := insert G (insert H (f '' t))
  have cA : A.Countable := ((few.image f).insert _).insert _
  have all : ∀ v ∈ A, IsConvex v := Set.forall_mem_insert.2 ⟨cG, Set.forall_mem_insert.2 ⟨cH, Set.forall_mem_image.2 cf⟩⟩
  obtain ⟨W, div, cW, le, tame⟩ := exists_tame Ω (count.union cA) (Set.union_subset d fun v m => Tests.Space.mem_div (all v m))
  have mem {v} (m : v ∈ A) : v ∈ Submodule.span ℝ W := Submodule.subset_span (le (.inr m))
  refine ⟨W, div, cW, G + H, Divisors.add_mem cG cH, ?_⟩
  filter_upwards [(eventually_countable_ball cW).2 fun _ m => Tests.Space.eventually_div (div m), (eventually_countable_ball cA).2 fun v m => (whole X).eventually_nef (all v m),
    (eventually_countable_ball (few.image f)).2 fun v m => (whole X).eventually_nef (dom v m)] with S inS nef dom below Y Q C div fin
  have nG := nef G (.inl rfl); have nH := nef H (.inr (.inl rfl))
  let s : Small Y S Ω Q C := ⟨_, G + H, fin, Submodule.span_le.2 div, tame, Submodule.span_le.2 inS, add_mem (mem (.inl rfl)) (mem (.inr (.inl rfl))), add_mem nG nH, below⟩
  refine ⟨_, s.sheaves, _, s.inside, fun _ m => Submodule.subset_span (le (.inl m)), rfl,
    ⟨G, ⟨mem (.inl rfl), nG, 1, by simpa [s]⟩, (congrArg (on Ω) (add_sub_cancel_right G H)).symm⟩, h _ fun v m => ?_⟩
  have i := Set.mem_image_of_mem f m
  exact ⟨f v, ⟨mem (.inr (.inr i)), nef _ (.inr (.inr i)), c (f v), by convert add_mem (dom _ i) (S.Nef.smul_mem (pos _ i).le nH) using 1; simp only [s]; module⟩, (ef v m).symm⟩

end FormsAsCovers.Infinity.True.Finite
