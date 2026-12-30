import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.FinitePlaces

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space Filter Finset
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)

variable {P Λ : Type} [Divisors P] [PseudoMetricSpace Λ] {Ω : Set P} {Z D : P → ℝ} {u : Ω → ℝ} {k d : ℕ} [NeZero d] {w : Weight Λ} {c : ℝ}

theorem up_div (u : Ω → ℝ) : up u ∈ (whole P).Div := (exists_up u).choose_spec.1

theorem up_nonneg (h : 0 ≤ u) : 0 ≤ up u := (exists_up u).choose_spec.2.1 h

theorem on_up (h : u ∈ (space Ω).Div) : on Ω (up u) = u := (exists_up u).choose_spec.2.2 h

theorem on_div (h : D ∈ (whole P).Div) : on Ω D ∈ (space Ω).Div := Period.total_comp D h

section
variable (π : Patch (space Ω) k Λ)

theorem outer_div : outer π ∈ (whole P).Div := sum_mem fun _ _ => up_div _

theorem outer_nonneg : 0 ≤ outer π := sum_nonneg fun _ _ => up_nonneg (π.piece_nonneg _ _)

theorem le_outer (p : Ω) : π.e p ≤ outer π p := by
  obtain ⟨i, j, e⟩ := π.exists_piece p
  rw [← e, ← on_up (π.piece_div i j)]
  exact single_le_sum (f := fun x : Fin k × Fin k => up (π.piece x.1 x.2)) (fun _ _ => up_nonneg (π.piece_nonneg _ _)) (mem_univ (i, j)) p

theorem form_mem (w i j) : π.form w i j ∈ MvPolynomial.supported ℝ (space Ω).Div := by
  have m {u} (h : u ∈ (space Ω).Div) : MvPolynomial.X u ∈ MvPolynomial.supported ℝ ((space Ω).Div : Set (Ω → ℝ)) := Algebra.subset_adjoin ⟨u, h, rfl⟩
  have b := neg_mem (m (π.right.div j))
  exact sub_mem (mul_mem (m (π.weigh_a w i)) (sum_mem fun _ _ => mul_mem (pow_mem (m (π.left.div i)) _) (pow_mem b _))) (mul_mem (m (π.weigh_b w j)) (pow_mem b _))

end

namespace IsFar
variable {π : Patch (space Ω) k Λ} {T : Sheaves P} {χ χ' t t' : T.Ob → ℝ} (h : IsFar π T w Z χ t)
include h

theorem eventually_main : ∀ᶠ m : ℕ in atTop, ∀ M, T.LiesOn (Z - (m : ℝ) • outer π) M → t M = 0 :=
  eventually_atTop.2 (h.main.imp fun _ k _ l M o => k M (o.mono fun p _ => sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (outer_nonneg π p)) _))

theorem linear (k : IsFar π T w Z χ' t') (r s : ℝ) : IsFar π T w Z (r • χ + s • χ') (r • t + s • t') :=
  ⟨(h.1.smul r).add (k.1.smul s), fun x y => by simp [h.cycle x y, k.cycle x y], (h.eventually_main.and k.eventually_main).exists.imp fun _ h M x => by simp [h.1 M x, h.2 M x]⟩

theorem act (x) : IsFar π T w Z (T.act x χ) (T.act x t) := by
  refine ⟨(thick_liesOn Z).additive_act h.1 x, fun a b => ?_, h.main.imp fun _ z M m => by simpa using (thick_liesOn _).act_congr (χ' := 0) z x m⟩
  rw [((thick_liesOn Z).and (thick_liesOn _)).act_congr (fun _ m => h.cycle m.1 m.2) x ⟨a, b⟩, op_apply, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul]; rfl

end IsFar

theorem far_congr (π : Patch (space Ω) k Λ) (z : Z ∈ (whole P).Div) (div : D ∈ (whole P).Div) : ∀ᶠ T in (whole P).rich, ∀ ⦃w χ χ' t t'⦄,
    IsFar π T w Z χ t → IsFar π T w Z χ' t' → (∀ M, T.LiesOn Z M → T.LiesOn D M → χ M = χ' M) → ∀ M, T.LiesOn Z M → T.LiesOn D M → t M = t' M := by
  have cover (m : ℕ) := eventually_cover (fun x : Option (Fin k × Fin k) => x.elim (Z - (m : ℝ) • outer π) fun x => up (π.piece x.1 x.2)) (inf_div z div)
    (Option.rec (sub_mem z (Submodule.smul_mem _ _ (outer_div π))) fun _ => up_div _) (2 * m * (k * k) + 2) fun p q => by
      have : NeZero k := ⟨by have := π.two_le; omega⟩
      obtain ⟨x, big⟩ := Finite.exists_max fun x : Fin k × Fin k => up (π.piece x.1 x.2) p
      have le : outer π p ≤ k * k * up (π.piece x.1 x.2) p := by simpa [outer] using sum_le_sum (s := univ) fun x _ => big x
      have pos : 0 ≤ up (π.piece x.1 x.2) p := up_nonneg (π.piece_nonneg _ _) p
      have := (lt_min_iff.1 q).1
      obtain l | l := le_total (Z p) (2 * m * outer π p)
      · exact ⟨some x, inf_le_left.trans (by grw [l, le]; dsimp; linarith)⟩
      · exact ⟨none, inf_le_left.trans (by dsimp; nlinarith [show (0 : ℝ) ≤ m * (k * k) by positivity])⟩
  filter_upwards [eventually_countable_forall.2 cover, eventually_inf z div] with T cover inf w χ χ' t t' h h' e M x y
  obtain ⟨m, a, b⟩ := (h.eventually_main.and h'.eventually_main).exists
  refine sub_eq_zero.1 (cover m _ ((h.1.sub h'.1).mono fun _ m => m.mono (by simp)) (fun i N l => ?_) M (inf M x y))
  have x := l.mono fun _ _ => inf_le_left.trans inf_le_left
  have y := l.mono fun _ _ => inf_le_right
  obtain _ | i := i
  · simp [a N y, b N y]
  · rw [Pi.sub_apply, h.cycle x y, h'.cycle x y, sub_eq_zero]
    exact ((thick_liesOn Z).and (thick_liesOn D)).op_congr (fun _ m => e _ m.1 m.2) _ ⟨x, l.mono fun _ _ => inf_le_left.trans inf_le_right⟩

theorem inner_op {ζ : Tests.Poly Ω} (m : ζ ∈ MvPolynomial.supported ℝ (space Ω).Div) :
    ∀ᶠ I in inner Ω Z d, ∀ ⦃χ⦄, I.S.Additive (I.S.LiesOn Z) χ → I.S.op (ζ.rename up) χ ∘ I.ι = I.T.op ζ (χ ∘ I.ι) := by
  induction m using Algebra.adjoin_induction with
  | algebraMap c => filter_upwards with _ _ _; ext; simp
  | add _ _ _ _ a b => filter_upwards [a, b] with I a b χ t; simp only [map_add, LinearMap.add_apply, ← a t, ← b t]; rfl
  | mul _ _ _ _ a b => filter_upwards [a, b] with I a b χ t; rw [map_mul, op_mul, a (I.inside.thick.additive_op t _), b t, op_mul]
  | mem _ m =>
    obtain ⟨u, m, rfl⟩ := m
    filter_upwards [inner_mem (up_div u), eventually_inner_of_rich (eventually_div m)] with I a b χ t
    simpa [on_up m] using I.inside.op (Algebra.subset_adjoin ⟨up u, ⟨a, by rwa [on_up m]⟩, rfl⟩) t

theorem inner_far {π : Patch (space Ω) k Λ} (z : Z ∈ (whole P).Div) (adm : π.Admits w (on Ω Z) c) : ∀ᶠ I in inner Ω Z d, ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ →
    (∃ t, IsFar π I.S w Z χ t) ∧ ∀ ⦃t⦄, IsFar π I.S w Z χ t → t ∘ I.ι = π.test I.T w (on Ω Z) (χ ∘ I.ι) := by
  filter_upwards [eventually_inner_of_rich (π.isFar adm), inner_whole (eventually_theories_of_rich (far_congr π z z)),
    eventually_all.2 fun i => eventually_all.2 fun j => (inner_op (Z := Z) (d := d) (form_mem π w i j)).and (inner_mem (up_div (π.piece i j))),
    eventually_countable_forall.2 fun m : ℕ => inner_mem (Ω := Ω) (Z := Z) (d := d) (sup_div (sub_mem z (Submodule.smul_mem _ (m : ℝ) (outer_div π))) (zero_mem _))]
    with I far unique op main a χ test
  replace far := far a _ ((I.isTest_iff.2 test).mono fun M _ => I.liesOn M)
  suffices h : IsFar π I.S w Z χ (I.extend (π.test I.T w (on Ω Z) (χ ∘ I.ι))) from
    ⟨⟨_, h⟩, fun t k => funext fun M => (unique k h (by simp) _ (I.inside.mem M) (I.inside.mem M)).trans (I.extend_apply ..)⟩
  refine ⟨I.additive_iff.1 (by simpa using far.1), fun {i j M} x y => ?_, far.main.imp fun m h M x => ?_⟩
  · obtain ⟨M, rfl⟩ := I.inside.range.1 x
    rw [← I.inside.liesOn (op i j).2 (up_nonneg (π.piece_nonneg i j)), on_up (π.piece_div i j)] at y
    rw [I.extend_apply, far.cycle (I.liesOn M) y, ← (op i j).1 test.1]; rfl
  obtain ⟨M, rfl⟩ := I.inside.range.1 (x.mono fun p _ => sub_le_self _ (mul_nonneg m.cast_nonneg (outer_nonneg π p)))
  rw [← liesOn_sup_zero, ← I.inside.liesOn (main m) le_sup_right] at x
  replace x : I.T.LiesOn (on Ω (Z - (m : ℝ) • outer π)) M := liesOn_sup_zero (T := I.T) ▸ x
  exact (I.extend_apply ..).trans (h M (x.mono fun p _ => sub_le_sub_left (mul_le_mul_of_nonneg_left (le_outer π p) m.cast_nonneg) _))

theorem far_vanishes {π : Patch (space Ω) k Λ} (node : IsNode Ω Z) (adm : π.Admits w (on Ω Z) c) (div : D ∈ (whole P).Div) {C : ℝ} (pos : 0 ≤ C)
    (le : ∀ p : Ω, 0 < D p → 0 < π.e p → w (π.label p) ≠ 0 → D p ≤ C * π.main p) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ t⦄, T.IsTest (T.LiesOn Z) a χ → IsFar π T w Z χ t → ∀ M, T.LiesOn Z M → T.LiesOn D M → t M = 0 := node.of_inner <| by
  filter_upwards [inner_far node.div adm, eventually_inner_of_rich (π.isFar adm), eventually_inner_of_rich (π.vanishes adm.div (on_div div) pos le), inner_mem (sup_div div (zero_mem _))]
    with I eq far zero m a χ t test h
  have k := (I.isTest_iff.2 test).mono (Q' := I.T.LiesOn (on Ω Z ⊓ π.e)) fun M _ => I.liesOn M
  refine I.forall_iff.2 fun M x => (congrFun ((eq test).2 h) M).trans (zero a _ _ k (far a _ k) M (I.liesOn M) ?_)
  rw [← liesOn_sup_zero] at x ⊢
  exact (I.inside.liesOn m le_sup_right).2 x

end FormsAsCovers.Summit.Fibres
