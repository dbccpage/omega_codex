import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Laurent
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Local
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalFibre

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Series Rigidity WithZero

structure NormalCover (K G : Type) (n : ℕ) (F : Type) [Field K] [Group G] [Fintype G] [Field F] [Algebra K F]
    [IsFunctionField K F] [MulSemiringAction G F] where
  x : F
  expand : F →ₐ[K] Series G n K
  pole : G × Fin n ↪ Place K F
  cover : Cover G n K
  pos : 0 < n
  expand_x : expand x = coord
  expand_smul : ∀ (γ : G) f, expand (γ • f) = γ • expand f
  isExpansion : ∀ i, IsExpansion (pole i).valuation ((sheet i).comp (expand : F →+* Series G n K))
  exists_pole : ∀ v : Place K F, x ∉ v.ring → ∃ i, pole i = v
  range_eq : expand.range = cover.fractions
  mem_ring : ∀ f, expand f ∈ cover.ring ↔ ∀ v : Place K F, x ∈ v.ring → f ∈ v.ring

variable {K G F : Type} {n : ℕ} [Field K] [IsAlgClosed K] [CharZero K] [Group G] [Fintype G] [Field F] [Algebra K F]
  [IsFunctionField K F] [MulSemiringAction G F] [SMulCommClass G K F]

theorem eq_of_forall_le_exp {a b : ℤᵐ⁰} (h : ∀ m : ℤ, a ≤ exp m ↔ b ≤ exp m) : a = b := by
  wlog H : a ≤ b
  · exact (this (fun m => (h m).symm) (not_le.1 H).le).symm
  refine H.eq_of_not_lt fun H => ?_
  have key (c : ℤᵐ⁰) : c ≤ exp (log b - 1) ↔ c < b := by
    rw [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add, sub_add_cancel, exp_log H.ne_zero]
  exact ((key b).1 ((h _).1 ((key a).2 H))).false

omit [IsAlgClosed K] [CharZero K] [Fintype G] in
theorem isExpansion_coordinate {E : Type} [CommRing E] [Algebra K E] [Nodal.IsFunctionRing K E]
    [MulSemiringAction G E] (j : Nodal.Coordinate K G n E) (i) :
    IsExpansion (j.pole i).valuation ((sheet i).comp (j.expand : E →+* Series G n K)) :=
  ⟨fun a => by simp, fun f => eq_of_forall_le_exp fun m => valuation_le_exp_iff.trans (j.mem_stalk_pole i f m).symm⟩

omit [IsAlgClosed K] [CharZero K] [Fintype G] in
theorem valuation_smul_place (γ : G) (v : Place K F) (f : F) : (γ • v).valuation f = v.valuation (γ⁻¹ • f) :=
  Nodal.Point.valuation_comap_equiv (MulSemiringAction.toAlgEquiv K F γ⁻¹) v f

section points
omit [IsAlgClosed K] [CharZero K] [Fintype G]

def toPoint : Place K F ≃ Nodal.Point K F :=
  .ofBijective (.ofPlace (.id K F) Function.surjective_id)
    ⟨fun v w e => Place.eq_of_ring_le fun f => by
      have : v.valuation f = w.valuation f := (Nodal.Point.valuation_ofPlace _ _ v f).symm.trans
        (congr(($e).valuation f).trans (Nodal.Point.valuation_ofPlace _ _ w f))
      simp [← Place.valuation_le_one_iff, this],
    fun P => P.exists_ofPlace_eq (Nodal.Component.eq_of_restrict fun f => by simp)⟩

@[simp] theorem valuation_toPoint (v : Place K F) : (toPoint v).valuation = v.valuation :=
  Valuation.ext (Nodal.Point.valuation_ofPlace _ _ v)

theorem mem_stalk_toPoint {v : Place K F} {f : F} : f ∈ (toPoint v).stalk 0 ↔ f ∈ v.ring := by
  rw [Nodal.Point.mem_stalk, valuation_toPoint, exp_zero, v.valuation_le_one_iff]

theorem smul_toPoint (γ : G) (v : Place K F) : γ • toPoint v = toPoint (γ • v) :=
  Nodal.Point.ext_valuation fun f => by simp [valuation_smul_place]

variable (K F) in
def noNodes : Nodal.Gluing K F := ⟨id, fun _ => rfl, ∅, by simp⟩

omit [IsFunctionField K F] in
theorem isNonconstant_of_transcendental {x : F} (hx : Transcendental K x) : Nodal.IsNonconstant K x := fun c =>
  mt (isAlgebraic_algHom_iff c.restrict c.restrict.injective).1 hx

end points

omit [CharZero K] [SMulCommClass G K F] in
theorem NormalCover.exists_of_presents {X : Nodal.Gluing K F} {j : Nodal.Coordinate K G n F} {W : Cover G n K}
    (h : X.Presents j W) (hX : X.branches = ∅) (hn : 0 < n) : ∃ N : NormalCover K G n F,
      N.x = j.x ∧ N.expand = j.expand ∧ N.cover = W ∧ ∀ i, toPoint (N.pole i) = j.pole i := by
  have (P : Nodal.Point K F) : X.partner P = P := by simpa [hX] using X.mem_branches P
  refine ⟨⟨j.x, j.expand, j.pole.trans toPoint.symm.toEmbedding, W, hn, j.expand_x, j.expand_smul, fun i => ?_,
    fun v hv => ?_, h.range_eq, fun f => ?_⟩, rfl, rfl, rfl, by simp⟩
  · rw [← valuation_toPoint]
    simpa [-valuation_toPoint] using isExpansion_coordinate j i
  · exact (j.exists_pole _ (mt mem_stalk_toPoint.1 hv)).imp fun i e => by simp [e]
  · simp [h.mem_ring, toPoint.surjective.forall, Nodal.Gluing.mem_regular, this, mem_stalk_toPoint]

namespace NormalCover

theorem exists_pole_eq {x : F} (hn : 0 < n) (hG : ∀ γ : G, γ • x = x) (p : G × Fin n ↪ Place K F)
    (hp : ∀ (γ : G) i, γ • p i = p (γ * i.1, i.2)) (h₁ : ∀ i, (p i).valuation x = exp 1)
    (h₂ : ∀ v : Place K F, x ∉ v.ring → ∃ i, p i = v) : ∃ N : NormalCover K G n F, N.x = x ∧ N.pole = p := by
  have hx := (p (1, ⟨0, hn⟩)).transcendental_of_ord_ne_zero (f := x) (by simp [Place.ord, h₁])
  obtain ⟨j, rfl, e⟩ := Nodal.Coordinate.exists_pole_eq (isNonconstant_of_transcendental hx) hG
    (p.trans toPoint.toEmbedding) (fun γ i => by simp [smul_toPoint, hp]) (fun i => by simp [h₁])
    (toPoint.surjective.forall.2 fun v hv => (h₂ v (mt mem_stalk_toPoint.2 hv)).imp fun i e => by simp [e])
  obtain ⟨W, hW⟩ := (noNodes K F).exists_presents j (fun _ _ => rfl) (by simp [noNodes])
  obtain ⟨N, hx, -, -, h⟩ := exists_of_presents hW rfl hn
  exact ⟨N, hx, DFunLike.ext _ _ fun i => by simpa [e] using h i⟩

theorem exists_of_isSmooth {g : ℕ} {C : GaloisCurve K g G} {W : Cover G n K} (h : W.IsSmooth g)
    (j : C.Presentation W) : ∃ N : NormalCover K G n C.F, N.expand = j.expand ∧ N.cover = W := by
  obtain ⟨Δ, h, hΔ⟩ := h
  have := (sheet (A := K) ((1 : G), (⟨0, h.pos⟩ : Fin n))).domain_nontrivial
  obtain ⟨c, e⟩ := W.exists_coordinate j.expand j.expand.injective j.expand_smul j.range_eq
  obtain ⟨X, hX, -⟩ := h.exists_models c (e ▸ j.range_eq)
  obtain ⟨N, -, h₁, h₂, -⟩ := exists_of_presents hX.toPresents (hX.separable_iff.1 hΔ) h.pos
  exact ⟨N, h₁.trans e, h₂⟩

variable (N : NormalCover K G n F)

section
omit [IsAlgClosed K] [CharZero K] [SMulCommClass G K F]

theorem valuation_pole (i) : (N.pole i).valuation N.x = exp 1 :=
  (N.isExpansion i).valuation_eq_exp_one (by simp [N.expand_x])

theorem notMem_pole (i) : N.x ∉ (N.pole i).ring := by
  simp [← Place.valuation_le_one_iff, valuation_pole, ← exp_zero]

def first : G × Fin n := (1, ⟨0, N.pos⟩)

theorem injective : Function.Injective N.expand :=
  have := (sheet (A := K) N.first).domain_nontrivial
  N.expand.injective

theorem expand_aeval (p : Polynomial K) : N.expand (Polynomial.aeval N.x p) = poly p := by
  rw [← Polynomial.aeval_algHom_apply, N.expand_x]

theorem mem_degreeLE {f : F} {m : ℤ} : N.expand f ∈ degreeLE G n K m ↔ ∀ i, (N.pole i).valuation f ≤ exp m :=
  forall_congr' fun i => (N.isExpansion i).le_exp_iff.symm

theorem exists_expand_eq {w : Series G n K} (hw : w ∈ N.cover.ring) : ∃ f, N.expand f = w :=
  N.range_eq.ge ⟨1, Polynomial.monic_one, by simpa⟩

theorem smul_x (γ : G) : γ • N.x = N.x := N.injective (by rw [N.expand_smul, N.expand_x, smul_coord])

def coordinate : Nodal.Coordinate K G n F where
  __ := N
  pole := N.pole.trans toPoint.toEmbedding
  injective := N.injective
  mem_stalk_pole i f m := by
    simpa [Nodal.Point.mem_stalk, coeff_apply] using (N.isExpansion i).le_exp_iff (f := f) (m := m)
  exists_pole := toPoint.surjective.forall.2 fun v hv =>
    (N.exists_pole v (mt mem_stalk_toPoint.2 hv)).imp fun i e => by simp [e]

theorem transcendental : Transcendental K N.x :=
  (N.pole N.first).transcendental_of_ord_ne_zero (by simp [Place.ord, valuation_pole])

end

theorem smul_pole (γ : G) (i) : γ • N.pole i = N.pole (γ * i.1, i.2) :=
  toPoint.injective ((smul_toPoint ..).symm.trans (N.coordinate.smul_pole γ i))

omit [CharZero K] [SMulCommClass G K F] in
theorem presents : (noNodes K F).Presents N.coordinate N.cover :=
  ⟨N.range_eq, by simp [noNodes], fun f => by
    simp [coordinate, N.mem_ring, toPoint.surjective.forall, Nodal.Gluing.mem_regular, noNodes, mem_stalk_toPoint]⟩

theorem expand_derivative (f : F) : N.expand (derivative K N.x f) = deriv (N.expand f) :=
  (congrArg N.expand (Nodal.ext_restrict K fun c => by rw [Nodal.restrict_derivation, map_derivative]; rfl)).trans
    (N.coordinate.expand_derivation f)

theorem mem_dualizing {f : F} : N.expand f ∈ N.cover.dualizing ↔
    ∀ v : Place K F, N.x ∈ v.ring → v.valuation f ≤ exp (canonicalDivisor K N.x v) := by
  have hx := isNonconstant_of_transcendental N.transcendental
  refine N.presents.mem_dualizing.trans (toPoint.surjective.forall.trans
    (forall_congr' fun v => imp_congr mem_stalk_toPoint ?_))
  have e : (toPoint v).ordDiff N.x = canonicalDivisor K N.x v := Nodal.Point.ordDiff_ofPlace _ _ _ hx
  rw [← e, ← valuation_toPoint, ← Nodal.Point.mem_stalk]
  simp +contextual [coordinate, Nodal.Gluing.canonical, noNodes, Nodal.Point.residue_eq_zero hx]

omit [IsAlgClosed K] [CharZero K] [SMulCommClass G K F] in
theorem mem_sections {f : F} {m : ℤ} : f ∈ sections (m • (principalDivisor K N.x)⁻) ↔
    N.expand f ∈ N.cover.ring ∧ N.expand f ∈ degreeLE G n K m := by
  have h₁ (i) : (m • (principalDivisor K N.x)⁻) (N.pole i) = m := by
    simp [negPart_principalDivisor_apply, Place.ord, valuation_pole]
  have h₂ {v : Place K F} (hv : N.x ∈ v.ring) : exp ((m • (principalDivisor K N.x)⁻) v) = 1 := by
    simp [negPart_principalDivisor_apply, v.ord_nonneg_iff.2 hv]
  rw [N.mem_ring, N.mem_degreeLE]
  refine ⟨fun h => ⟨fun v hv => v.valuation_le_one_iff.1 (h₂ hv ▸ h v), fun i => (h _).trans_eq (by rw [h₁])⟩,
    fun h v => ?_⟩
  by_cases hv : N.x ∈ v.ring
  · exact h₂ hv ▸ v.valuation_le_one_iff.2 (h.1 v hv)
  · obtain ⟨i, rfl⟩ := N.exists_pole v hv
    rw [h₁]; exact h.2 i

omit [CharZero K] [SMulCommClass G K F] in
theorem connected : N.cover.ring.toSubmodule ⊓ degreeLE G n K 0 = 1 := by
  have (f : F) := N.mem_sections (f := f) (m := 0)
  simp only [zero_smul, sections_zero, Submodule.mem_one] at this
  refine le_antisymm (fun w hw => ?_) (Submodule.one_le.2 (by simpa using (this 1).1 ⟨1, map_one _⟩))
  obtain ⟨f, rfl⟩ := N.exists_expand_eq hw.1
  obtain ⟨c, rfl⟩ := (this f).2 hw
  simp

theorem separable {g : ℕ} {Δ : Polynomial K} (h : N.cover.IsStable g Δ) : Δ.Separable := by
  obtain ⟨X, hX, -⟩ := h.exists_models N.coordinate N.range_eq
  refine hX.separable_iff.2 (Finset.eq_empty_of_forall_notMem fun P hP => ?_)
  have h₁ := (X.mem_branches P).1 hP
  have h₂ := hX.finite P hP
  have h₃ := hX.finite (X.partner P) (by simpa [X.mem_branches] using h₁.symm)
  obtain ⟨w, hw⟩ := toPoint.surjective (X.partner P)
  obtain ⟨v, rfl⟩ := toPoint.surjective P
  have ne {u : Place K F} (hu : N.x ∈ u.ring) : N.pole N.first ≠ u := fun e => N.notMem_pole _ (e ▸ hu)
  obtain ⟨f, hf, e⟩ := exists_mem_sections_valuation_eq
    (D := .single (N.pole N.first) (2 * genus K F + 1) - .single w 1) (by simp [-Finsupp.single_mul]) v
  have H := (hX.mem_ring f).1 ((N.mem_ring f).2 fun u hu => u.valuation_le_one_iff.1 <|
    (hf u).trans (exp_le_exp (b := 0) |>.2 (by by_cases e : w = u <;> simp [ne hu, e]))) _ h₂
  rw [Nodal.Gluing.mem_regular] at H
  rw [← hw] at H h₁ h₃
  refine Nodal.Point.coeff_ne_zero ?_ (H.2.2.symm.trans (Nodal.Point.coeff_eq_zero (m := -1) ?_))
  · simpa [ne (mem_stalk_toPoint.1 h₂), ne_of_apply_ne _ h₁] using e
  · simpa [Nodal.Point.mem_stalk, ne (mem_stalk_toPoint.1 h₃)] using hf w

end NormalCover
end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
