import Gln.GaussianModel.Arakelov.Lattices.KernelCokernelMass

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent GaussianCohomology Function Submodule
open scoped ENNReal
variable [Ground] {ι J : Type} {U U' X X' Y : Submodule Tame (J →₀ Tame)} {S : Set Site} {g : Equiv.Perm Site} {u : J →₀ Tame} {φ : Tame →+* Tame}

def copy (φ : Tame →+* Tame) (U : Submodule Tame (J →₀ Tame)) : Submodule Tame (J →₀ Tame) := .span _ (Finsupp.mapRange φ φ.map_zero '' U)

def old (S : Set Site) (U : Submodule Tame (J →₀ Tame)) : Set (J →₀ Tame) := {u | u ∈ U ∧ ∀ j, Lies S (u j)}

def LiesOn (S : Set Site) (U : Submodule Tame (J →₀ Tame)) : Prop := U ≤ .span _ (old S U)

@[gcongr] theorem copy_mono (h : U' ≤ U) : copy φ U' ≤ copy φ U := span_mono (Set.image_mono h)

theorem copy_span (s : Set (J →₀ Tame)) : copy φ (span _ s) = span _ (Finsupp.mapRange φ φ.map_zero '' s) :=
  let f : (J →₀ Tame) →ₛₗ[φ] J →₀ Tame := Finsupp.mapRange.linearMap φ.toSemilinearMap
  le_antisymm (span_le.2 (image_span_subset_span f s)) (span_mono (Set.image_mono subset_span))

scoped instance movesModules : MulAction (Equiv.Perm Site) (Submodule Tame (J →₀ Tame)) where
  smul g U := ⟨U.toAddSubmonoid.comap (DistribSMul.toAddMonoidHom _ g⁻¹), fun a u h => by
    have := U.smul_mem (g⁻¹ • a) (x := g⁻¹ • u) h
    rwa [show (g⁻¹ • a) • g⁻¹ • u = g⁻¹ • a • u from Finsupp.ext fun _ => (smul_mul' ..).symm] at this⟩
  one_smul U := Submodule.ext fun u => show (1 : Equiv.Perm Site)⁻¹ • u ∈ U ↔ _ by simp
  mul_smul g h U := Submodule.ext fun u => show (g * h)⁻¹ • u ∈ U ↔ h⁻¹ • g⁻¹ • u ∈ U by simp [mul_smul]

theorem mem_moved : u ∈ g • U ↔ g⁻¹ • u ∈ U := .rfl

theorem moved_eq : g • U = copy (MulSemiringAction.toRingHom _ _ g) U :=
  le_antisymm (fun u h => subset_span ((Set.mem_image ..).2 ⟨_, mem_moved.1 h, smul_inv_smul g u⟩)) (span_le.2 (Set.image_subset_iff.2 fun u h => show g⁻¹ • g • u ∈ U by simpa))

theorem moved_span (s : Set (J →₀ Tame)) : g • span Tame s = span _ ((g • ·) '' s) := moved_eq.trans (copy_span s)

theorem moved_sup : g • (X ⊔ Y) = g • X ⊔ g • Y := by rw [← X.span_eq, ← Y.span_eq]; simp only [← span_union, moved_span, Set.image_union]

theorem lies_sup (h : Lies S X) (k : Lies S Y) : Lies S (X ⊔ Y) := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual [moved_sup])
theorem lies_inf (h : Lies S X) (k : Lies S Y) : Lies S (X ⊓ Y) := (lies_prod.2 ⟨h, k⟩).of fun _ e => congr(($e).1 ⊓ ($e).2)
theorem lies_bot : Lies S (⊥ : Submodule Tame (J →₀ Tame)) := .of_fixed fun _ => by simpa using moved_span (J := J) ∅

theorem lies_vector (h : ∀ j, Lies S (u j)) : Lies S u := by
  rw [← u.sum_single]
  exact Finset.sum_induction _ (Lies S) (fun _ _ a b => (lies_prod.2 ⟨a, b⟩).of (by simp +contextual)) (.of_fixed smul_zero) fun j _ => (h j).of (by simp +contextual)

def IsOld (S : Set Site) (U : Submodule Tame (J →₀ Tame)) : Prop := ∀ X ≤ U, X.FG → ∃ Y ≤ U, Y.FG ∧ Lies S Y ∧ X ≤ Y

theorem LiesOn.isOld (h : LiesOn S U) : IsOld S U := by
  have sup {X X'} : (∃ Y ≤ U, Y.FG ∧ Lies S Y ∧ X ≤ Y) → (∃ Y ≤ U, Y.FG ∧ Lies S Y ∧ X' ≤ Y) → ∃ Y ≤ U, Y.FG ∧ Lies S Y ∧ X ⊔ X' ≤ Y :=
    fun ⟨_, a, b, c, d⟩ ⟨_, a', b', c', d'⟩ => ⟨_, sup_le a a', b.sup b', lies_sup c c', sup_le_sup d d'⟩
  intro X l x
  induction X, x using fg_induction with
  | sup _ _ _ _ p q => exact sup (p (le_sup_left.trans l)) (q (le_sup_right.trans l))
  | singleton u =>
    refine span_induction (fun u m => ⟨_, by simpa using m.1, fg_span_singleton u, (lies_vector m.2).of (by simp +contextual [moved_span]), le_rfl⟩)
      ⟨⊥, bot_le, fg_bot, lies_bot, by simp⟩ (fun _ _ _ _ p q => (sup p q).imp (by simp +contextual [add_mem]))
      (fun _ _ _ p => p.imp (by simp +contextual [smul_mem])) (h (l (mem_span_singleton_self u)))

theorem isOld_univ : IsOld .univ U := LiesOn.isOld fun _ h => subset_span ⟨h, fun _ => Nominal.lies _⟩

variable [Fintype ι] {A B : L.Sub ι} {e : ι ↪ J}

theorem mem_block : u ∈ block e A ↔ (∀ j, (∀ i, e i ≠ j) → u j = 0) ∧ (fun i => u (e i)) ∈ vectors A :=
  ⟨fun ⟨v, h, k⟩ => k ▸ ⟨fun _ => emb_of_ne v, by simpa⟩, fun h => ⟨_, h.2, emb_coords h.1⟩⟩

theorem smul_mem_vectors {v : ι → Tame} : g • v ∈ vectors (perm g A) ↔ v ∈ vectors A := by
  have this (M : ι → ι → Op L) (v : ι → Tame) : v ∈ vectors (Op.null M) ↔ ∀ k, ∑ i, (v i).val * Mirror.of (M k i) = 0 := by
    have z (x : Ops) : x = 0 ↔ ∀ w, app x w = 0 := ⟨by simp +contextual, app_ext (y := 0)⟩
    simp only [mem_vectors, Op.mem_null, z, app_sum]; exact forall_comm
  obtain ⟨M, rfl⟩ := Op.exists_null A
  rw [show perm g (Op.null M) = Op.null (g • M) by simp [Op.null], this, this]
  exact forall_congr' fun k => by rw [← smul_eq_zero_iff_eq g (x := ∑ i, (v i).val * _), Finset.smul_sum]; simp only [smul_mul']; rfl

theorem moved_block : g • block e A = block e (perm g A) := by
  ext u; simp [mem_moved, mem_block, ← smul_mem_vectors (g := g) (A := A), smul_eq_zero_iff_eq, Pi.smul_def]

theorem lies_block (a : Bdl A) : Lies S (block e A) ↔ On S A := by
  have this (g : Equiv.Perm Site) : g • block e A = block e A ↔ perm g A = A := by
    simp only [moved_block, le_antisymm_iff, block_le_iff a, block_le_iff ((subbundle_perm_iff g).2 a)]
  simp only [Lies, this]; rfl

variable (S) in
@[simps] def heightOn : Height (Submodule Tame (J →₀ Tame)) :=
  ⟨fun X => X.FG ∧ Lies S X, hgt, ⟨fg_bot, lies_bot⟩, fun h k => ⟨h.1.sup k.1, lies_sup h.2 k.2⟩, fun h k => ⟨fg_inf h.1 k.1, lies_inf h.2 k.2⟩,
    fun _ => height_submodule_nonneg _, fun h k => height.submodular h.1 k.1⟩

theorem IsOld.matches (h : IsOld S U) : (heightOn S).Matches height id U U where
  part x := ⟨⟨x.1.1, x.2⟩, le_rfl⟩
  mono _ _ := id
  cofinal z := have ⟨Y, a, b, c, d⟩ := h _ z.2 z.1; ⟨Y, ⟨⟨b, c⟩, a⟩, d⟩
  lift {X Y Z} x y z p q := by
    obtain ⟨W, u, w, o, l⟩ := h _ z.2 z.1
    obtain ⟨s, ⟨A, a, e⟩, B, b, rfl⟩ := ((eventually_block (x.sup y).1.1).and (eventually_block w)).exists
    obtain ⟨C, c, k, rfl⟩ := exists_block z.1 l
    have m := (block_le_iff a).1 (e.trans_le (sup_le p q))
    have t : IsSubbundlePair A B := ⟨a, b, m.trans k⟩
    refine ⟨_, ⟨⟨fg_block (bundle_step t 0), (lies_block (bundle_step t 0)).2 (on_step t ((lies_block a).1 (e ▸ (x.sup y).1.2)) ((lies_block b).1 o) 0)⟩,
      (block_mono (step_le t 0)).trans u⟩, e ▸ block_mono (le_step t 0), ?_⟩
    have := (le_h0 t c m k (-0)).trans_eq (h0_step t 0)
    simp only [heightOn_toFun, height_toFun, height_block c, height_block (bundle_step t 0)]; linarith

theorem IsOld.exists_near (h' : IsOld S U') (h : IsOld S U) (l : U' ≤ U) (fin : mass U' U ≠ ∞) (x' : X'.FG) (x : X.FG) (k' : X' ≤ U') (k : X ≤ U) {ε : NNReal} (p : 0 < ε) :
    ∃ (s : Finset J) (A B : L.Sub s), IsSubbundlePair A B ∧ On S A ∧ On S B ∧ block (within s) A ∈ Set.Icc X' U' ∧ block (within s) B ∈ Set.Icc X U ∧
      mass (block (within s) A) (block (within s) B) ≤ mass U' U + ε ∧ rank (block (within s) B) (block (within s) A) ≤ rank U U' + ε := by
  have m := h'.matches.mass h.matches l l
  obtain ⟨P, hp, xp⟩ := h.matches.cofinal ⟨x, k⟩
  obtain ⟨Y, y, py, all⟩ := hp.exists_coherent l (m ▸ fin) (ε := ε) p
  obtain ⟨Z, zl, z, r⟩ := exists_kernel y.1.1 U' (ε := ε) (by simpa using p.ne')
  obtain ⟨Q, q, xq⟩ := h'.matches.cofinal ⟨x'.sup z, sup_le k' (zl.trans inf_le_right)⟩
  obtain ⟨Y', y', qy, e⟩ := all Q q
  have w := y.sup (y'.mono l)
  have self {X : Submodule Tame (J →₀ Tame)} (c : X.FG ∧ Lies S X) : IsOld S X := fun _ l _ => ⟨X, le_rfl, c.1, c.2, l⟩
  rw [← m, ← (self y'.1).matches.mass (self w.1).matches le_sup_right le_sup_right] at e
  obtain ⟨s, ⟨A, a, rfl⟩, B, b, t⟩ := ((eventually_block y'.1.1).and (eventually_block w.1.1)).exists
  refine ⟨s, A, B, ⟨a, b, (block_le_iff a).1 (t ▸ le_sup_right)⟩, (lies_block a).1 y'.1.2, (lies_block b).1 (t ▸ w.1.2), ⟨le_sup_left.trans (xq.trans qy), y'.2⟩, ?_⟩
  rw [t, rank.sup_self]
  exact ⟨⟨le_sup_of_le_left (xp.trans py), w.2⟩, by simpa using e, by grw [← y.2, ← r]; exact rank.anti_right (le_sup_right.trans (xq.trans qy))⟩

theorem exists_le_copy (h : X.FG) (l : X ≤ copy φ U) : ∃ Y ≤ U, Y.FG ∧ X ≤ copy φ Y := by
  classical
  obtain ⟨s, rfl⟩ := h
  obtain ⟨_, m, e⟩ := subset_span_finite_of_subset_span (span_le.1 l)
  obtain ⟨t, k, rfl⟩ := Finset.subset_set_image_iff.1 m
  exact ⟨_, span_le.2 k, ⟨t, rfl⟩, by simpa [copy_span, span_le] using e⟩

theorem mass_copy (h : ∀ s : Finset Tame, ∃ g : Equiv.Perm Site, ∀ x ∈ s, φ x = g • x) (l : U' ≤ U) : mass (copy φ U') (copy φ U) ≤ mass U' U := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε p fin => mass_le_of_cofinal (copy_mono l) fun X' k' X k x' x => ?_
  obtain ⟨Y', l', y', e'⟩ := exists_le_copy x' k'
  obtain ⟨Y, l'', y, e⟩ := exists_le_copy x k
  obtain ⟨s, A, B, q, -, -, a, b, m, -⟩ := isOld_univ.exists_near isOld_univ l fin.ne y' y l' l'' p
  refine ⟨_, _, e'.trans (copy_mono a.1), copy_mono a.2, e.trans (copy_mono b.1), copy_mono b.2, copy_mono (block_mono q.3), ?_⟩
  obtain ⟨t, ht⟩ := fg_block (e := within s) q.1
  obtain ⟨t', ht'⟩ := fg_block (e := within s) q.2
  obtain ⟨g, hg⟩ := h ((t ∪ t').biUnion Finsupp.frange)
  have this (r) (i : r ⊆ t ∪ t') : copy φ (span _ r) = g • span Tame (r : Set (J →₀ Tame)) := by
    rw [copy_span, moved_span]
    exact congrArg _ (Set.image_congr fun u m => Finsupp.ext fun j => (em (u j = 0)).elim (by simp +contextual) fun n =>
      hg _ (Finset.mem_biUnion.2 ⟨u, i m, Finsupp.mem_frange.2 ⟨n, j, rfl⟩⟩))
  rwa [← ht, ← ht', this t (by simp), this t' (by simp), ht, ht', moved_block, moved_block,
    mass_block ⟨(subbundle_perm_iff g).2 q.1, (subbundle_perm_iff g).2 q.2, (perm g).mono q.3⟩, slopes_perm g q, ← mass_block (e := within s) q]

end Arakelov.Lattice
