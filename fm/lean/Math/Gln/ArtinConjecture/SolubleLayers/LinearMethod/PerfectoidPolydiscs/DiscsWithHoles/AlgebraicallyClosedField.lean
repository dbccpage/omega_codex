import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.StandardClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.MayerVietoris
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
open Filter Topology Set
open Polynomial (X CAlgHom)
open scoped Polynomial
namespace ArtinSoluble.L.BerkovichSpaces.Hole
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [NormedField H] [NormedAlgebra ℂ_[p] H] [IsUltrametricDist H] [IsAlgClosed H] [Fintype ι]

section
variable {K K' : Set (Pt p H[X])} {ω : AlexanderSpanierDeRhamCochain p H[X]} {k : ℤ} {a b : H} {r ε : ℝ}

abbrev inn (K : Set (Pt p H[X])) (a : H) (r : ℝ) : Set (Pt p H[X]) := K ∩ {y | ds y a ≤ r}
abbrev out (K : Set (Pt p H[X])) (a : H) (r : ℝ) : Set (Pt p H[X]) := K ∩ {y | r ≤ ds y a}
theorem Fib.inn (h : Fib K) (a r) : Fib (inn K a r) := ⟨h.1.inter_right (isClosed_le (Pt.continuous_val _) continuous_const), fun y m => h.2 y m.1⟩
theorem Fib.out (h : Fib K) (a r) : Fib (out K a r) := ⟨h.1.inter_right (isClosed_le continuous_const (Pt.continuous_val _)), fun y m => h.2 y m.1⟩

def Whole (K : Set (Pt p H[X])) (a : H) (r : ℝ) : Prop := ∀ y, Over y → ds y a = r → y ∈ K
theorem Whole.inn (w : Whole K a r) : Whole (inn K a r) a r := fun y o e => ⟨w y o e, e.le⟩
theorem Whole.out (w : Whole K a r) : Whole (out K a r) a r := fun y o e => ⟨w y o e, e.ge⟩

theorem Whole.pole (w : Whole K a r) (r0 : 0 < r) (e0 : 0 < ε) (l : ∀ y ∈ K, ε < ds y b) :
    (‖b - a‖ < r ∧ ∀ y : Pt p H[X], Over y → r ≤ ds y a → ε < ds y b) ∨ r < ‖b - a‖ ∧ ∀ y : Pt p H[X], Over y → ds y a ≤ r → ε < ds y b := by
  obtain ⟨z, o, d, -⟩ := exists_gauss p a r0
  have h1 := l z (w z o d)
  have h2 := o.iso a b
  have ne : ‖b - a‖ ≠ r := fun e => (exists_pt p b).elim fun y h => by simpa [h.2, e0.not_gt] using l y (w y h.1 ((h.2 a).trans e))
  clear l
  refine ne.lt_or_gt.imp ?_ ?_ <;> exact fun lt => ⟨lt, fun y o le => by have := o.iso a b; grind⟩

theorem Whole.exists_good_exact_sub_inn (w : Whole K a r) (f : Fib K) (r0 : 0 < r) (h : Good (Hole.inn K a r) k ω) : ∃ e, Good K k e ∧ deRhamComplex.Exact (Hole.inn K a r) k (ω - e) := by
  induction h with
  | pure c => exact ⟨_, .pure c, ex_of .zero⟩
  | ex e => exact ⟨_, .ex .zero, ex_of e⟩
  | add _ _ a b => obtain ⟨_, g, e⟩ := a; obtain ⟨_, g', e'⟩ := b; exact ⟨_, g.add g', ex_of (e.add e')⟩
  | log b c e0 l =>
    obtain ⟨-, h⟩ | ⟨lt, -⟩ := w.inn.pole r0 e0 l
    · exact ⟨_, .log b c e0 fun y m => (le_total _ _).elim (h y (f.2 y m)) fun k => l y ⟨m, k⟩, ex_of .zero⟩
    · exact ((f.inn a r).outer c e0 l r0 lt fun _ m => m.2).elim fun _ h => ⟨_, .pure h.1, h.2⟩

theorem Whole.lift_out (w : Whole K a r) (f : Fib K) (r0 : 0 < r) (h : Good (Hole.out K a r) k ω) : ∃ e φ ψ, Good K k e ∧ deRhamComplex.Exact (Hole.inn K a r) k e ∧
    deRhamComplex.Closed {base p H} k φ ∧ deRhamComplex.Closed {base p H} (k - 1) ψ ∧ deRhamComplex.Exact (Hole.out K a r) k (ω - e - (AlexanderSpanierDeRhamCochain.map CAlgHom φ + lo (r / 2) a ψ)) := by
  induction h with
  | pure c => exact ⟨0, _, 0, .ex .zero, .zero, c, .zero, ex_of .zero (by simp [lo])⟩
  | ex e => exact ⟨0, 0, 0, .ex .zero, .zero, .zero, .zero, by simpa [lo]⟩
  | add _ _ a b =>
    obtain ⟨_, _, _, a1, a2, a3, a4, a5⟩ := a; obtain ⟨_, _, _, b1, b2, b3, b4, b5⟩ := b
    exact ⟨_, _, _, a1.add b1, a2.add b2, a3.add b3, a4.add b4, ex_of (a5.add b5) (by simp only [lo, map_add, add_mul]; abel)⟩
  | log b c e0 l =>
    obtain ⟨lt, -⟩ | ⟨lt, h⟩ := w.out.pole r0 e0 l
    · exact ⟨0, 0, _, .ex .zero, .zero, .zero, c, by simpa using (f.out a r).inner c e0 l lt fun _ m => m.2⟩
    replace l (y) (m : y ∈ K) := (le_total _ _).elim (h y (f.2 y m)) fun k => l y ⟨m, k⟩
    obtain ⟨φ, c', e⟩ := (f.inn a r).outer c e0 (fun y m => l y m.1) r0 lt fun _ m => m.2
    exact ⟨_, φ, 0, .add (.log b c e0 l) (.pure c'.neg), ex_of e (by rw [map_neg, sub_eq_add_neg]), c', .zero, ex_of .zero (by simp [lo])⟩

theorem Whole.glue (w : Whole K a r) (f : Fib K) (r0 : 0 < r)
    (ih : ∀ η, deRhamComplex.Closed (Hole.inn (Hole.out K a r) a r) (k - 1) η → Good (Hole.inn (Hole.out K a r) a r) (k - 1) η)
    (h : Good (Hole.inn K a r) k ω) (h' : Good (Hole.out K a r) k ω) : Good K k ω := by
  have fo := f.out a r
  have fc := fo.inn a r
  have c1 : ClosedIn _ (Hole.inn K a r) := closedIn_of fc.1 fun _ m => ⟨m.1.1, m.2⟩
  have c2 := closedIn_of fc.1 inter_subset_left
  suffices ∃ e, Good K k e ∧ deRhamComplex.Exact (Hole.inn K a r) k (ω - e) ∧ deRhamComplex.Exact (Hole.out K a r) k (ω - e) by
    obtain ⟨e, g, ⟨d, u, cu, nu⟩, -, v, cv, nv⟩ := this
    obtain ⟨z, gz, ez⟩ := w.out.exists_good_exact_sub_inn fo r0 (ih (u - v) ⟨SoftComplexes.chain_sub (SoftComplexes.chain_res cu c1) (SoftComplexes.chain_res cv c2),
      fun y m => by simpa using sub_mem (nv y m.1) (nu y ⟨m.1.1, m.2⟩)⟩)
    obtain ⟨t, ct, nt⟩ := SoftComplexes.exists_prim isSoft_deRham (fun _ _ => ⟨_, le_rfl, fo.1, self_mem_nhdsWithin⟩) inter_subset_left ez
    obtain ⟨c, cc, n1, n2⟩ := SoftComplexes.glue isSoft_deRham (fun _ _ => ⟨_, le_rfl, f.1, self_mem_nhdsWithin⟩) (closedIn_of (f.inn a r).1 inter_subset_left)
      (closedIn_of fo.1 inter_subset_left) cu (SoftComplexes.chain_add (SoftComplexes.chain_add cv (gz.closed fo).1) (SoftComplexes.closed_d isSoft_deRham ct).1)
      fun y m => by simpa only [sub_sub] using nt y ⟨m.2, m.1.2⟩
    refine g.of ⟨d, c, cc, fun y m => ?_⟩
    obtain l | l := le_total (ds y a) r
    · convert add_mem (nu y ⟨m, l⟩) (isSoft_deRham.d_null _ _ (n1 y ⟨m, l⟩)) using 1; rw [map_sub]; abel
    · convert sub_mem (add_mem (nv y ⟨m, l⟩) (isSoft_deRham.d_null _ _ (n2 y ⟨m, l⟩))) ((gz.closed fo).2 y ⟨m, l⟩) using 1
      simp only [map_sub, map_add, isSoft_deRham.d_d]; abel
  obtain ⟨e, g, x⟩ := w.exists_good_exact_sub_inn f r0 h
  obtain ⟨e', φ, ψ, g', x', cφ, cψ, z⟩ := w.lift_out f r0 (h'.add (g.neg.mono fo.1 inter_subset_left))
  have lt (y) (m : y ∈ Hole.out K a r) : r / 2 < ds y a := (half_lt_self r0).trans_le m.2
  obtain ⟨z1, z2⟩ := fc.inj ((exists_gauss p a r0).imp fun y h => w.out.inn y h.1 h.2.1) (ι := Unit) (fun _ => r0) (fun _ y m => lt y m.1) (by simp)
    (fun _ y o d _ => w.out.inn y o d) (ex_of (((x.sub x').restrict c1).sub (z.restrict c2)) (by rw [holeSum, Fintype.sum_unique, lo]; abel)) cφ fun _ => cψ
  exact ⟨_, g.add g', ex_of (x.sub x'), ex_of (z.add ((z1.map fo.proper).add (ex_dlog ((z2 ()).map fo.proper) lt))) (by rw [lo]; abel)⟩

def Tame (K : Set (Pt p H[X])) : Prop := ∀ a, ∀ᶠ r in cofinite, ∀ y ∈ K, ∀ z ∈ K, Over y → Over z → ds y a < r → r < ds z a → Whole K a r

theorem Tame.inn (h : Tame K) (b s) : Tame (inn K b s) := fun a => by
  filter_upwards [h a, eventually_cofinite_ne ‖b - a‖] with r h ne y ⟨y1, (y2 : ds y b ≤ s)⟩ z ⟨z1, (z2 : ds z b ≤ s)⟩ oy oz l l' x o e
  refine ⟨h y y1 z z1 oy oz l l' x o e, show ds x b ≤ s from ?_⟩
  clear h; have := oy.iso a b; have := oz.iso a b; have := o.iso a b; obtain _ | _ := ne.lt_or_gt <;> grind

theorem Tame.out (h : Tame K) (b s) : Tame (out K b s) := fun a => by
  filter_upwards [h a, eventually_cofinite_ne ‖b - a‖] with r h ne y ⟨y1, (y2 : s ≤ ds y b)⟩ z ⟨z1, _⟩ oy oz l l' x o e
  refine ⟨h y y1 z z1 oy oz l l' x o e, show s ≤ ds x b from ?_⟩
  clear h; have := oy.iso a b; have := o.iso a b; obtain _ | _ := ne.lt_or_gt <;> grind

theorem bisect {P : Set (Pt p H[X]) → Prop} (empty : P ∅) (mono : ∀ {K K'}, P K → IsCompact K' → K' ⊆ K → P K')
    (glue : ∀ K a r, Fib K → Tame K → 0 < r → Whole K a r → P (inn K a r) → P (out K a r) → P K) (f : Fib K) (t : Tame K)
    (loc : ∀ y ∈ K, ∀ᶠ U in (𝓝 y).smallSets, IsCompact U → P U) : P K := by
  have slack {K a r s} (f : Fib K) (t : Tame K) (r0 : 0 ≤ r) (lt : r < s) (h : P (inn K a s)) (h' : P (out K a r)) : P K := by
    obtain ⟨c, m, w⟩ := ((Ioo_infinite lt).frequently_cofinite.and_eventually (t a)).exists
    by_cases! hy : ∀ y ∈ K, r ≤ ds y a
    · exact mono h' f.1 fun y m => ⟨m, hy y m⟩
    by_cases! hz : ∀ y ∈ K, ds y a ≤ s
    · exact mono h f.1 fun y m => ⟨m, hz y m⟩
    obtain ⟨y, y1, y2⟩ := hy; obtain ⟨z, z1, z2⟩ := hz
    exact glue K a c f t (r0.trans_lt m.1) (w y y1 z z1 (f.2 y y1) (f.2 z z1) (y2.trans m.1) (m.2.trans z2))
      (mono h (f.inn _ _).1 fun _ h => ⟨h.1, le_trans h.2 m.2.le⟩) (mono h' (f.out _ _).1 fun _ h => ⟨h.1, m.1.le.trans h.2⟩)
  let F : Filter ((H → ℝ) × (H → ℝ)) :=
    { sets := {W | ∀ K, Fib K → Tame K → (∀ K' ⊆ K, Fib K' → Tame K' → (∀ y ∈ K', ∀ z ∈ K', (ds y, ds z) ∈ W) → P K') → P K}
      univ_sets := fun K f t h => h K le_rfl f t (by simp)
      sets_of_superset := fun a le K f t h => a K f t fun K' l f t s => h K' l f t fun y m z n => le (s y m z n)
      inter_sets := fun a b K f t h => a K f t fun K l f t s => b K f t fun K l' f t s' =>
        h K (l'.trans l) f t fun y m z n => ⟨s y (l' m) z (l' n), s' y m z n⟩ }
  have le : F ≤ uniformity _ := by
    simp only [Pi.uniformity, le_iInf_iff, ← tendsto_iff_comap, Metric.uniformity_basis_dist_le.tendsto_right_iff]
    intro a ε e0 K f t h
    have key (n : ℕ) : ∀ K' ⊆ K, Fib K' → Tame K' → (∀ y ∈ K', ds y a ≤ (n + 1) * (ε / 2)) → P K' := by
      induction n with intro K' l f t b
      | zero => exact h K' l f t fun y m z n => (Real.dist_le_of_mem_Icc ⟨y.nonneg _, b y m⟩ ⟨z.nonneg _, b z n⟩).trans (by push_cast; linarith)
      | succ n ih =>
        exact slack (a := a) (r := n * (ε / 2)) (s := (n + 1) * (ε / 2)) f t (by positivity) (by linarith)
          (ih _ (inter_subset_left.trans l) (f.inn _ _) (t.inn _ _) fun _ m => m.2) (h _ (inter_subset_left.trans l) (f.out _ _) (t.out _ _)
            fun y m z n => (Real.dist_le_of_mem_Icc ⟨m.2, b y m.1⟩ ⟨n.2, b z n.1⟩).trans (by push_cast; linarith))
    obtain ⟨B, hB⟩ := (f.1.image (Pt.continuous_val (X - Polynomial.C a))).bddAbove
    obtain ⟨n, hn⟩ := Archimedean.arch B (half_pos e0)
    exact key n K le_rfl f t fun y m => (hB ⟨y, m, rfl⟩).trans (by rw [nsmul_eq_mul] at hn; linarith)
  have inj {y z : Pt p H[X]} (oy : Over y) (oz : Over z) (e : ∀ a, y (X - Polynomial.C a) = z (X - Polynomial.C a)) : y = z := Pt.ext fun Q => by
    rw [(IsAlgClosed.splits Q).eq_prod_roots]; simp [map_multiset_prod, oy _, oz _, e]
  choose U hU good using fun y : K => eventually_smallSets.1 (loc y y.2)
  obtain ⟨W, hW, h⟩ := lebesgue_number_lemma (f.1.image (f := ds) (continuous_pi fun _ => Pt.continuous_val _))
    (fun y => ((f.1.diff (isOpen_interior (s := U y))).image (f := ds) (continuous_pi fun _ => Pt.continuous_val _)).isClosed.isOpen_compl)
    (forall_mem_image.2 fun y m => mem_iUnion.2 ⟨⟨y, m⟩, fun ⟨z, n, e⟩ => n.2 (by
      rw [inj (f.2 z n.1) (f.2 y m) (congrFun e)]; exact mem_interior_iff_mem_nhds.2 (hU ⟨y, m⟩))⟩)
  refine le hW K f t fun K' l f _ s => ?_
  obtain rfl | ⟨y, m⟩ := K'.eq_empty_or_nonempty
  · exact empty
  obtain ⟨x, hx⟩ := h _ ⟨y, l m, rfl⟩
  exact good x K' (fun z n => interior_subset (by_contra fun k => hx (s y m z n) ⟨z, ⟨l n, k⟩, rfl⟩)) f.1

theorem Tame.good (t : Tame K) (f : Fib K) (c : deRhamComplex.Closed K k ω) : Good K k ω := by
  induction k using Int.strongRec (m := 0) generalizing K ω with
  | lt k l => exact .ex (ex_of .zero (AddSubgroup.mem_bot.1 ((isSoft_deRham.deg_neg k l).le c.deg)).symm)
  | ge k _ ih =>
    exact bisect (P := (Good · k ω)) (.ex ⟨c.deg, 0, SoftComplexes.chain_zero, nofun⟩) Good.mono
      (fun K a r f t r0 w => w.glue f r0 fun _ => ih _ (by omega) ((t.out a r).inn a r) ((f.out a r).inn a r)) f t
      fun y m => ((f.2 y m).good (c.restrict (closedIn_of isCompact_singleton (by simpa)))).nhds

theorem fib_disc (r : ℝ) : Fib (inn {y : Pt p H[X] | Over y} 0 r) := by
  have (P : H[X]) : ∃ B, ∀ y ∈ inn {y : Pt p H[X] | Over y} 0 r, y P ≤ B :=
    P.induction_on' (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun y m => (y.add_le _ _).trans (max_le_max (a y m) (b y m))⟩) fun n a => ⟨‖a‖ * r ^ n, fun y m => by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, m.1 a]; gcongr; simpa [ds] using m.2⟩
  choose B h using this
  exact ⟨(Pt.isCompact_le B).of_isClosed_subset (.inter (by simp only [over_iff]; exact isClosed_eq (Pt.continuous_comap _) continuous_const)
    (isClosed_le (Pt.continuous_val _) continuous_const)) fun y m P => h P y m, fun _ m => m.1⟩
end

theorem holds_base {ρ : ℝ} {a : ι → H} {r : ι → ℝ} (h : IsDiscWithHoles {base p H} ρ a r) : Holds {base p H} ρ a r := by
  classical
  have (s : Finset ι) : ∃ K : Set (Pt p H[X]), Fib K ∧ Tame K ∧ ∀ {y}, y ∈ K ↔ Over y ∧ ds y 0 ≤ ρ ∧ ∀ j ∈ s, r j ≤ ds y (a j) :=
    s.induction ⟨_, fib_disc ρ, .inn (fun _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ o _ => o) _ _, by simp⟩
      fun j s _ ⟨K, f, t, e⟩ => ⟨_, f.out (a j) (r j), t.out _ _, by simp [e]; tauto⟩
  obtain ⟨K, f, t, e⟩ := this .univ
  obtain rfl : K = discWithHoles {base p H} ρ a r := by ext; simp [e, discWithHoles, over_iff, ds]
  refine ⟨fun k ω c => ?_, fun k φ ψ => f.inj ?_ (fun j => (h.rad j).1) (fun j y m => (half_lt_self (h.rad j).1).trans_le (m.2.2 j)) (h.apart _ rfl)
    fun j y o d ra => e.2 ⟨o, (o.dist_le_max 0 (a j)).trans (max_le (d.trans_le (h.rad j).2) (by rw [sub_zero]; exact h.mem _ rfl j)), fun i _ => ?_⟩⟩
  · replace c := t.good f c
    induction c with
    | pure c => exact ⟨_, 0, ex_of .zero (by simp [holeSum]), c, fun _ => .zero⟩
    | ex e => exact ⟨0, 0, by simpa [holeSum], .zero, fun _ => .zero⟩
    | add _ _ a b =>
      obtain ⟨_, _, a1, a2, a3⟩ := a; obtain ⟨_, _, b1, b2, b3⟩ := b
      exact ⟨_, _, ex_of (a1.add b1) (by simp only [holeSum, map_add, add_mul, Finset.sum_add_distrib]; abel), a2.add b2, fun j => (a3 j).add (b3 j)⟩
    | @log ψ ε b c e0 l =>
      obtain lt | le := lt_or_ge ρ ‖b - 0‖
      · exact (f.outer c e0 l h.pos lt fun _ m => (e.1 m).2.1).imp fun φ k => ⟨0, by simpa [holeSum] using k.2, k.1, fun _ => .zero⟩
      by_cases! far : ∀ j, r j ≤ ‖b - a j‖
      · obtain ⟨y, o, d⟩ := exists_pt p b
        exact absurd (l y (e.2 ⟨o, (d _).trans_le le, by simpa [d]⟩)) (by simp [d, e0.le])
      obtain ⟨j, lt⟩ := far
      exact ⟨0, fun i => if i = j then ψ else 0, by simpa [holeSum, apply_ite (AlexanderSpanierDeRhamCochain.map _)] using f.inner c e0 l lt fun _ m => m.2.2 j, .zero,
        fun i => by dsimp only; split_ifs; exacts [c, .zero]⟩
  · obtain ⟨y, k⟩ := exists_gauss p (0 : H) h.pos
    exact ⟨y, e.2 ⟨k.1, k.2.1.le, fun j _ => (h.rad j).2.trans (k.2.2.ge.trans (rad_le _))⟩⟩
  · have le : ds y (a j) ≤ ds y (a i) := (d.trans ra.symm).trans_le (rad_le _)
    obtain rfl | ne := eq_or_ne j i
    exacts [d.ge, (h.apart _ rfl j i ne).trans ((o.norm_le (a j) (a i)).trans (max_le le le_rfl))]

end ArtinSoluble.L.BerkovichSpaces.Hole
