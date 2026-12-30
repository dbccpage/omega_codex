import Gln.GaussianModel.FormsAsCovers.HallTheorem.NaturalSubspaces
import Gln.GaussianModel.FormsAsCovers.HallTheorem.SplittingIdentity

namespace FormsAsCovers.Hall.Leibniz

open GaussianFoundations GaussianFoundations.Laurent RamanujanBound Set Filter Topology

variable {A J : Type} {H T S : Set Site} {η : ℝ}

structure Layout (A : Type) (H T : Set Site) where
  e : Site × Kind A × ℕ ≃ Site
  γ : Site → A → Laurent.Sym
  n : Site → ℕ
  home : ∀ x ∈ H ∪ T, kind e x = .home
  fix (s a) : ∀ x ∈ H, γ s a x = x
  cell (s a) : ∀ x ∈ T, γ s a x = e (s, .cell a, n x)

theorem nonempty_layout (A : Type) [Countable A] (h : H.Countable) (t : T.Countable) (d : Disjoint H T) : Nonempty (Layout A H T) := by
  classical
  have : Countable (Kind A) := Function.Surjective.countable (f := fun o : Option (Option A) => o.elim Kind.plain (·.elim .home .cell))
    fun | .plain => ⟨none, rfl⟩ | .home => ⟨some none, rfl⟩ | .cell a => ⟨some (some a), rfl⟩
  have : Nonempty (Kind A) := ⟨.home⟩
  obtain ⟨n, inj⟩ := countable_iff_exists_injOn.1 (h.union t)
  obtain ⟨e, home⟩ : ∃ e : Site × Kind A × ℕ ≃ Site, ∀ x ∈ H ∪ T, kind e x = .home := by
    obtain ⟨e⟩ : Nonempty (Site × Kind A × ℕ ≃ Site) := Cardinal.eq.1 <| by
      rw [← Cardinal.mul_def]; exact Cardinal.mul_eq_left (by simp) (Cardinal.mk_le_aleph0.trans (by simp)) (Cardinal.mk_ne_zero _)
    obtain ⟨g, p⟩ := Site.exists_extend (h.union t) (f := fun s => e (s, .home, 0)) fun _ _ _ _ => by simp
    exact ⟨e.trans g.symm, fun x m => by simp [kind, p x m]⟩
  have this (s a) := Site.exists_extend (h.union t) (f := fun x => if x ∈ H then x else e (s, .cell a, n x)) fun x p y q => by
    dsimp only; split_ifs <;> intro k
    exacts [k, by simpa [k] using home x p, by simpa [← k] using home y q, inj p q (by simpa using k)]
  choose γ p using this
  exact ⟨e, γ, n, home, fun s a x m => by simp [p s a x (.inl m), m], fun s a x m => by simp [p s a x (.inr m), disjoint_right.1 d m]⟩

variable {R : Type} [OpField R] {B : Type*} [Ring B] {ρ : R →+* B} {φ : B} {t : Rˣ} {g h : Laurent.Sym} {θ : R}

variable (ρ φ t g) in
def copy : B := ρ (g • ↑t) * φ * ρ (g • ↑t⁻¹)

theorem lies_inv (o : Lies S (t : R)) : Lies S (↑t⁻¹ : R) := o.of fun g e => Units.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul']; simp)

theorem copy_wild (m : φ ∈ wild ρ H) (o : Lies S (t : R)) (g : Laurent.Sym) : copy ρ φ t g ∈ wild ρ (H ∪ g '' S) :=
  mul_mem (mul_mem (wild_of_lies ((o.image g).mono subset_union_right)) (wild_mono m subset_union_left)) (wild_of_lies (((lies_inv o).image g).mono subset_union_right))

theorem copy_carry {x : R} (c : Commute (ρ x) φ) (e : θ * g • (t : R) = h • (t : R) * x) : ρ θ * copy ρ φ t g = copy ρ φ t h * ρ θ := by
  have a : g • (t : R) * g • (↑t⁻¹ : R) = 1 := by rw [← smul_mul']; simp
  have b : h • (↑t⁻¹ : R) * h • (t : R) = 1 := by rw [← smul_mul']; simp
  have k : x * g • (↑t⁻¹ : R) = h • (↑t⁻¹ : R) * θ := by
    rw [← one_mul x, ← b, mul_assoc _ _ x, ← e, mul_assoc, mul_assoc, a, mul_one]
  replace e := congrArg ρ e; replace k := congrArg ρ k
  simp only [map_mul] at e k
  simp only [copy, ← mul_assoc, e]; simp only [mul_assoc, c.left_comm, k]

variable {L N : Lin} [Tensor L] [Complete L] [Products L] [Ranked N] {ρ : Op L →+* Op N} {φ : Op N} {t : (Op L)ˣ}

namespace Layout

variable (Y : Layout A H T) {s : Site} {a : A} {x : Op L}

theorem lies (o : Lies (H ∪ T) x) (s a) : Lies (H ∪ Y.γ s a '' T) (Y.γ s a • x) := by
  simpa [image_union, Site.image_of_fix (Y.fix s a)] using o.image (Y.γ s a)

theorem mem_cell {x} (m : x ∈ Y.γ s a '' T) : kind Y.e x = .cell a ∧ column Y.e x = s := by obtain ⟨x, m, rfl⟩ := m; simp [Y.cell s a x m]

theorem cells (m : φ ∈ wild ρ H) (o : Lies (H ∪ T) (t : Op L)) : Cells Y.e ρ (Y.γ · · • (t : Op L)) fun s a => copy ρ φ t (Y.γ s a) where
  lies s a := (Y.lies o s a).mono fun x => .imp (fun m => Y.home x (.inl m)) Y.mem_cell
  smul G s a one := (mul_smul ..).symm.trans <| o.congr fun x m => by
    have k := Y.home x m
    rcases m with m | m
    · obtain ⟨⟨s, c⟩, rfl⟩ := Y.e.surjective x
      rw [kind_apply] at k; simp [Y.fix _ _ _ m, show c.1 = .home from k, one]
    · simp [Y.cell _ _ _ m]
  carry l := copy_carry (mem_wild.1 m _ (l.mono fun x n m => n (Y.home x (.inl m))))

theorem exists_back (c : T.Countable) {F : Set Site} (f : F.Countable) (sub : H ⊆ F) (d : Disjoint F T) (d' : Disjoint F (Y.γ s a '' T)) {α : Type} [Countable α]
    [Nonempty α] {x : α → Op L} (o : ∀ i, Lies (H ∪ T) (x i)) : ∃ τ : (Op L)ˣ, Lies Fᶜ (τ : Op L) ∧ ∀ i, τ * Y.γ s a • x i = x i * τ := by
  obtain ⟨g, p, q⟩ := Site.exists_glue₂ f (c.image (Y.γ s a)) 1 (Y.γ s a)⁻¹ d' (by simpa [image_image] using d)
  obtain ⟨k, onto⟩ := exists_surjective_nat α
  obtain ⟨θ, u, l, e⟩ := OpField.swaps g F (fun n => Y.γ s a • x (k n)) f p
  refine ⟨u.unit, l, onto.forall.2 fun n => (e n).trans (congrArg (· * θ) ((mul_smul ..).symm.trans ((o _).fixed fun x m => ?_)))⟩
  rcases m with m | m
  · simp [Y.fix s a x m, p x (sub m)]
  · simp [q _ ⟨x, m, rfl⟩]

end Layout

variable [IsHard L] [Finite J]

theorem splits_copy (h : H.Countable) (c : T.Countable) (d : Disjoint H T) (m : φ ∈ wild ρ H) (ot : Lies (H ∪ T) (t : Op L)) {y z : J → Op L}
    (oy : ∀ l, Lies H (y l)) (oz : ∀ l, Lies T (z l)) (comm : ∀ l, Commute (ρ (y l)) φ) (carry : ∀ l, z l * t = t * y l) (pos : 0 < η) :
    Splits ρ (copy ρ φ t 1) z (8 * η) := by
  classical
  have : Maass.IsRich L := ⟨Products.out.rich⟩
  obtain ⟨n, main⟩ := exists_relation_in (L := L) J pos
  obtain ⟨Y⟩ := nonempty_layout (Fin n) h c d
  obtain ⟨j, hj⟩ := exists_emb ρ
  have cells := Y.cells m ot
  obtain ⟨i, plain⟩ := cells.exists_plain hj
  obtain ⟨o⟩ : Nonempty Site := inferInstance
  have apart {s s' a a'} (n : (a, s) ≠ (a', s')) : Disjoint (H ∪ Y.γ s a '' T) (Y.γ s' a' '' T) := disjoint_right.2 fun x p q => by
    have := Y.mem_cell p
    rcases q with q | q
    exacts [by simpa [this] using Y.home x (.inl q), n (by simpa [this, eq_comm] using Y.mem_cell q)]
  obtain ⟨r, nq, nΦ⟩ := main (cells.swaps hj) i plain (fun l a => Y.γ o a • z l) (fun l a => natural_graph hj (I := {o})
    (((oz l).image _).mono fun x m => by simp [dom, Y.mem_cell m]) fun I _ b => .sum_right _ _ _ fun s _ => by
      by_cases e : (b, s) = (a, o)
      · cases e; exact copy_carry (comm l) (by rw [← smul_mul', carry, smul_mul', (oy l).fixed (Y.fix _ _)])
      · exact copy_carry (wild_commute m ((oz l).image _) ((apart e).mono_left subset_union_left))
          (((oz l).image _).apart (Y.lies ot s b) (apart e).symm).commute) o
  obtain ⟨Q, off, cQ, oq⟩ := (lies_pi.2 fun s => lies_pi.2 fun a => (lies_of_natural (nq s a)).inter (r.lies s a)).exists_countable
  simp only [lies_pi] at oq
  have small := (norm_nonneg _).trans_lt (r.inverse true)
  obtain ⟨I, mem, dq, dΦ⟩ := ((eventually_ge_atTop {o}).and <| (eventually_all.2 fun s =>
    (tendsto_finsetSum .univ fun a _ => tendsto_commutator hj (nq s a) {a | r.side a}).eventually_le_const (Finset.sum_const_zero.trans_lt small)).and <|
    (tendsto_commutator hj (nΦ true) {a | r.side a}).eventually_le_const small).exists
  simp only [← Finset.sum_product' (f := fun a s => copy ρ φ t (Y.γ s a))] at dq dΦ
  set K := ({a | r.side a} : Finset (Fin n)) ×ˢ I
  let F (K : Finset (Fin n × Site)) := H ∪ Q ∪ ⋃ k ∈ K, Y.γ k.2 k.1 '' T
  have cF (K) : (F K).Countable := (h.union cQ).union (K.countable_toSet.biUnion fun _ _ => c.image _)
  have dF (K) : Disjoint (F K) T := disjoint_right.2 fun x p => by
    have := Y.home x (.inr p)
    simp only [F, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨⟨disjoint_right.1 d p, fun q => (off q).1 this⟩, fun _ _ q => by simpa [this] using Y.mem_cell q⟩
  have sub {K : Finset (Fin n × Site)} {k} (m : k ∈ K) : H ∪ Y.γ k.2 k.1 '' T ⊆ F K := fun x => .imp .inl fun p => mem_iUnion₂.2 ⟨k, m, p⟩
  have this (a) := Y.exists_back (s := o) (a := a) (x := fun l : Option J => l.elim (t : Op L) z) c (cF (K.erase (a, o))) (fun _ m => .inl (.inl m)) (dF _)
    (disjoint_right.2 fun x p => by
      have := Y.mem_cell p
      simp only [F, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨⟨fun q => by simpa [this] using Y.home x (.inl q), fun q => (off q).2 this.2⟩,
        fun k m q => disjoint_right.1 (apart (Finset.ne_of_mem_erase m)) p (.inr q)⟩)
    (Option.rec ot fun l => (oz l).mono subset_union_right)
  choose τ oτ back using this
  have rest (K : Finset (Fin n × Site)) : ∑ k ∈ K, copy ρ φ t (Y.γ k.2 k.1) ∈ wild ρ (F K) := sum_mem fun k p =>
    wild_mono (copy_wild m ot _) (subset_trans (by simp [image_union, Site.image_of_fix (Y.fix _ _)]) (sub p))
  refine r.splits (h.union c) (cF K) subset_union_right (dF K) (wild_mono (copy_wild m ot 1) (by simp)) oz
    (fun s a => (oq s a).mono fun x q p => (off q).1 (Y.home x p)) (fun s a => (oq s a).mono fun _ q => .inl (.inr q)) τ
    (fun s a b => ((oq s a).apart (oτ b) (disjoint_compl_right_iff_subset.2 fun _ q => .inl (.inr q))).commute) (fun l a => back a (some l))
    (fun a => wild_mono (rest (K.erase (a, o))) (union_subset_union_right _ (biUnion_subset_biUnion_left (K.erase_subset _)))) (fun a => ?_) dq dΦ
  have others : Commute (ρ (τ a)) (∑ k ∈ K.erase (a, o), copy ρ φ t (Y.γ k.2 k.1)) := mem_wild.1 (rest _) _ (oτ a)
  rw [add_mul, ← others.eq]
  cases e : r.side a
  · rw [Finset.erase_eq_of_notMem (by simp [K, e])]; simp
  rw [← K.add_sum_erase _ (a := (a, o)) (by simpa [K, e] using mem), mul_add]
  exact congrArg (· + _) (copy_carry (mem_wild.1 m _ ((oτ a).mono fun _ n m => n (.inl (.inl m)))) (by simpa using back a none))

theorem splits_op (c : S.Countable) (m : φ ∈ wild ρ S) {y : J → Op L} (comm : ∀ l, Commute (ρ (y l)) φ) (pos : 0 < η) : Splits ρ φ y η := by
  obtain ⟨U, u, oy⟩ := exists_lies y
  obtain ⟨g, d⟩ := Site.exists_disjoint u (c.union u)
  obtain ⟨_, ⟨t, rfl⟩, -, e⟩ := exists_swap_on (g := g) not_countable_univ (by simp) y
  obtain ⟨V, v, ot⟩ := exists_lies (t : Op L)
  have := splits_copy (H := S ∪ U ∪ V \ g '' U) ((c.union u).union (v.mono sdiff_le)) (u.image g) (d.union_left disjoint_sdiff_left) (wild_mono m (by grind))
    (ot.mono (by grind)) (fun l => (oy.apply l).mono (by grind)) (fun l => (oy.apply l).image g) comm (fun l => (e l).symm) (η := η / 8) (by positivity)
  exact .conj t (by simpa [copy, e, mul_div_cancel₀] using this)

end FormsAsCovers.Hall.Leibniz
