import Gln.GaussianModel.ArthurParameters.BottSamelson.Plucker

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word Loop RamanujanBound
open scoped LaurentSeries
variable (w : List C.Node) (k : Type) [Field k] [Algebra k R] (j : ℕ) (b : n) {m m' : Gal R}

theorem entry_mem_invariants {P : Type} [AddCommGroup P] (T : Tower k P) {j d} (l : j < d) : univ k j 1 0 ∈ T.invariants d :=
  fun _ _ _ _ _ h => by simp [h j l]

theorem exists_model : ∃ M : (G.tower w k).Model w.length, (∀ j < w.length, univ k j 1 0 ∈ M.A) ∧ ∀ j ≤ w.length, ∀ b S, G.plucker w k j b S ∈ M.A := by
  obtain ⟨M, -, h⟩ := ((G.tower w k).nonempty_model w.length).some.exists_larger
    (Set.finite_range (Sum.elim (fun j : Fin w.length => univ k j 1 0) fun p : Σ (j : Fin (w.length + 1)) (b : n), G.Rows w k j b => G.plucker w k _ _ p.2.2))
    (Set.range_subset_iff.2 (Sum.forall.2 ⟨fun _ => ⟨_, entry_mem _ _ 1⟩, fun _ => ⟨_, G.plucker_mem_forms _ _ _ _ _⟩⟩))
    (Set.range_subset_iff.2 (by rintro (j | p); exacts [entry_mem_invariants k _ j.2, G.plucker_mem w k _ _ p.1.is_le _]))
  exact ⟨M, fun j l => h ⟨.inl ⟨j, l⟩, rfl⟩, fun j l b S => h ⟨.inr ⟨⟨j, Nat.lt_succ_of_le l⟩, b, S⟩, rfl⟩⟩

def model : (G.tower w k).Model w.length := (G.exists_model w k).choose

abbrev B : Variety k := (G.model w k).X

def divisor (j : Fin w.length) : (G.B w k).Form :=
  ⟨plain _ _ ((G.tower w k).γ j 1), ⟨_, (G.exists_model w k).choose_spec.1 j j.2⟩, forms_comp _ (entry_mem _ _ 1)⟩

def pluckerForm (l : j ≤ w.length) (S : G.Rows w k j b) : (G.B w k).Form :=
  ⟨plain _ _ (G.hodge w k j b), ⟨_, (G.exists_model w k).choose_spec.2 j l b S⟩, by
    have := forms_comp (plain _ w.length) (G.plucker_mem_forms w k j b S)
    simp only [map_add, map_sum, map_sub, show ∀ p, plain _ w.length (G.rowWt p) = 0 from fun _ => rfl, sub_self, Finset.sum_const_zero, add_zero] at this
    exact this⟩

theorem span_plucker (m : Gal R) : Ideal.span (.range fun S => value m (G.plucker w k j b S)) = ⊤ := by
  obtain ⟨V, h, e⟩ := G.exists_isBasis w k j b m
  obtain ⟨U, f⟩ := h.split
  have : (U * V).det = ∑ S : G.Rows w k j b, (∏ i, U i (S i)) * (V.submatrix S id).det := by
    simp only [← det_mul_column]
    exact .trans (congrArg det (by ext; simp [mul_apply])) (detRowAlternating.map_sum fun i q => U i q • V q)
  rw [f, det_one] at this
  exact (Ideal.eq_top_iff_one _).2 (Set.mem_of_eq_of_mem this (Ideal.sum_mem _ fun S _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨S, e S⟩)))

theorem exists_plucker_notMem (l : j ≤ w.length) (x : (G.B w k).Point) : ∃ S, (G.pluckerForm w k j b l S).val ∉ x.ideal := by
  obtain ⟨m, e⟩ := (G.model w k).coords_surjective x.coords
  by_contra! no
  exact top_ne_bot ((G.span_plucker w k j b m).symm.trans (Ideal.span_eq_bot.2 (Set.forall_mem_range.2 fun S =>
    congr(($e).eval (G.pluckerForm w k j b l S).val).trans (Ideal.algebraMap_residueField_eq_zero.2 (no S)))))

theorem generated_hodge (l : j ≤ w.length) : (G.B w k).Generated (plain _ _ (G.hodge w k j b)) := fun x =>
  have ⟨S, h⟩ := G.exists_plucker_notMem w k j b l x; ⟨(G.pluckerForm w k j b l S).val, (G.pluckerForm w k j b l S).mem, h⟩

variable {G b} in
theorem IsBasis.le_of_minors {g g' : GL n R⸨X⸩} {N V V' S c} (p : G.IsBasis b g N V) (p' : G.IsBasis b g' N V') (u : IsUnit (V.submatrix S id).det)
    (h : ∀ S, (V.submatrix S id).det = (V'.submatrix S id).det * c) : G.lattice b g ≤ G.lattice b g' := fun v mem => by
  have cramer (V : Matrix (window n N) (G.inside b N) R) (q i) : (V * (V.submatrix S id).adjugate) q i = (V.submatrix (Function.update S i q) id).det := by
    convert cramer_transpose_apply (V.submatrix S id) (V q) i
    · rw [cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]; rfl
    · ext r s; by_cases e : r = i <;> simp [e]
  have : V * (V.submatrix S id).adjugate = V' * (c • (V'.submatrix S id).adjugate) := by ext; simp [cramer, h, mul_comm]
  obtain ⟨x, f⟩ := p.exists_trunc mem
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det (V.submatrix S id).adjugate).2 (det_adjugate (V.submatrix S id) ▸ u.pow _)) x
  obtain ⟨z, deep, g⟩ := embed_trunc (W := window n N) (ψ := fun _ => N + 1) (G.lattice_le b p.1 mem) (by simp; omega)
  rw [mulVec_mulVec, this, ← mulVec_mulVec] at f
  exact (add_mem_cancel_right (G.le_lattice b p'.2 deep)).1 (g ▸ (p'.mem _).2 ⟨_, f⟩)

variable {w j b} in
theorem lattice_le_of_plucker [IsLocalRing R] {c} (h : ∀ S, value m (G.plucker w k j b S) = value m' (G.plucker w k j b S) * c) :
    G.lattice b (G.chamber w m j) ≤ G.lattice b (G.chamber w m' j) := by
  obtain ⟨S, u⟩ : ∃ S, IsUnit (value m (G.plucker w k j b S)) := by
    by_contra! no
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (G.span_plucker w k j b m ▸ Ideal.span_le.2 (Set.range_subset_iff.2 no)))
  obtain ⟨⟨V, p, e⟩, V', p', e'⟩ := And.intro (G.exists_isBasis w k j b m) (G.exists_isBasis w k j b m')
  simp only [e, e'] at h u
  exact p.le_of_minors p' u h

def swapRow (q : window n (G.width w k j)) : G.Rows w k j b := Function.update (G.top _ _) ⟨(b, 0), by simp [inside, depth]⟩ q

variable {G w j} in
theorem Birkhoff.coeff_mul_tau {p} (h : G.Birkhoff (G.chamber w m j) p) (q : window n _) :
    (p q.1.1 b).coeff q.1.2 * value m (G.tau w k j b) = value m (G.plucker w k j b (G.swapRow w k j b q)) := by
  obtain ⟨V, p, e⟩ := G.exists_isBasis w k j b m
  rw [e, e]; exact p.coeff_mul_top h q

variable {G w j} in
theorem Birkhoff.bounded {p} (h : G.Birkhoff (G.chamber w m j) p) : (loop R).Bounded (G.width w k j) p := fun a b => by
  obtain ⟨V, q, -⟩ := G.exists_isBasis w k j b m
  simpa using q.1.mul ((G.mem_hyper _).1 (G.I_le_hyper _ (inv_mem h.2))).2 a b

end ArthurParameters.Chevalley
