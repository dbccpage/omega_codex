import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Example
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
theorem isDiscreteValuationRing_of_int_order {L : Type} [Field L] (O : ValuationSubring L) (o : L → ℤ) (h : ∀ x, x ∈ O ↔ 0 ≤ o x)
    (m : ∀ x y, x ≠ 0 → y ≠ 0 → o (x * y) = o x + o y) (t : O ≠ ⊤) : IsDiscreteValuationRing O := by
  have : IsPrincipalIdealRing O := ⟨fun I => by
    by_cases e : I = ⊥
    · exact e ▸ bot_isPrincipal
    obtain ⟨a, a1, a2⟩ := I.ne_bot_iff.1 e
    obtain ⟨x, ⟨x1, x2⟩, x3⟩ := (measure fun z : O => (o z).toNat).wf.has_min {z | z ∈ I ∧ z ≠ 0} ⟨a, a1, a2⟩
    refine ⟨x, le_antisymm (fun y y1 => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 x1)⟩
    by_cases y2 : y = 0
    · exact y2 ▸ zero_mem _
    have x0 : (x : L) ≠ 0 := fun e => x2 (Subtype.ext e)
    have y0 : (y : L) ≠ 0 := fun e => y2 (Subtype.ext e)
    have h1 : ¬ (o y).toNat < (o x).toNat := x3 y ⟨y1, y2⟩
    have h2 := m (y / x) x (div_ne_zero y0 x0) x0
    rw [div_mul_cancel₀ _ x0] at h2
    have h3 := (h x).1 x.2
    have h4 := (h y).1 y.2
    exact Submodule.mem_span_singleton.2 ⟨⟨y / x, (h _).2 (by omega)⟩, Subtype.ext (div_mul_cancel₀ _ x0)⟩⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∉ O := not_forall.1 fun a => t (top_le_iff.1 fun z _ => a z)
  have h1 : (⟨y⁻¹, (O.mem_or_inv_mem y).resolve_left hy⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
    O.coe_mem_nonunits_iff.1 (O.mem_nonunits_iff_or.2 (.inr (by simpa using hy)))
  refine ⟨fun e => hy ?_⟩
  rw [e] at h1
  exact (inv_eq_zero.1 (congrArg Subtype.val h1) : y = 0) ▸ O.zero_mem

theorem exists_place_order_function {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] {n : ℕ} (h : IsFunctionFieldOfGenus k M n) :
    ∃ (W : Place k M) (o : M → ℤ), (∀ x, x ∈ W.1 ↔ 0 ≤ o x) ∧ ∀ x y, x ≠ 0 → y ≠ 0 → o (x * y) = o x + o y := by
  obtain ⟨i, j, l, -⟩ := h
  obtain ⟨V⟩ := FunctionFieldAdelesRiemannRoch.exists_place (k := k) (F := M)
  exact ⟨V, _, FunctionFieldAdelesRiemannRoch.mem_iff_ord V, fun x y a b => FunctionFieldAdelesRiemannRoch.ord_mul V a b⟩

theorem puncturedGenusTwo_example : MemJ := by
  intro p _ P h2
  obtain ⟨K, Ω, E, _, _, _, _, _, -, L, -, C, _, _, _, _, -, j, -, sp, -, cv, -, -, jk, ⟨x, hx, y, hy, na⟩, -⟩ := main_members.2.2.2.2.1 p h2
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have := cv.2.2.2.1
  obtain ⟨⟨n, hn⟩, -⟩ := geometricGroup_comparison p K Ω L C cv
  obtain ⟨W, o, o1, o2⟩ := exists_place_order_function hn
  obtain ⟨V, hV⟩ := rep_ext (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω) W.1
  have e : V ≠ ⊤ := fun t => W.2.2 (top_unique fun z _ => (hV z).1 (t.ge trivial))
  have fc := cv.2.2.2.2.insert (V.comap (algebraMap L Ω))
  obtain ⟨-, nm, cl, -⟩ := kl_main p P K Ω L L le_rfl _ _ cv.1 cv.1 cv.2.1 fc rfl
  obtain ⟨E', _, _, _, _, i, i1, i2, i3⟩ := mvQ nm cl
  refine ⟨K, Ω, E', _, ‹_›, _, _, ‹_›, L, ‹_›, _, _, _, ‹_›, ‹_›, i, V, sp, cv.1, cv.2.1, fc, i1, i2, i3, ⟨⟨x, hx⟩, ⟨y, hy⟩, fun u => na ?_⟩,
    ⟨e, fun z hz => (hV (algebraMap (algebraicClosure K Ω) _
      ⟨z, mem_algebraicClosure_iff.2 hz⟩)).2 (W.2.1 _)⟩, Set.mem_insert _ _, ?_⟩
  · have le : NuS L (insert (V.comap (algebraMap L Ω)) C) {p} ≤ NuS L C {p} :=
      sInf_le_sInf fun U hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun A a b => hU.2.2.2 A a fun c => b (Set.mem_insert_of_mem _ c)⟩
    have v := le u
    rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C Fact.out] at v
    have w : j (x * y * x⁻¹ * y⁻¹) = 1 := jk.ge ⟨_, v, rfl⟩
    simpa [mul_inv_eq_iff_eq_mul] using w
  · exact isDiscreteValuationRing_of_int_order _ (fun z => o (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L z)) (fun z => (hV (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L z)).trans (o1 _)) (fun a b c d => by
      rw [map_mul]; exact o2 _ _ ((map_ne_zero _).2 c) ((map_ne_zero _).2 d)) fun t => e (valuationSubring_eq_top_of_isAlgebraic (A := L) V fun z => t.ge (ValuationSubring.mem_top z))
end ProPGrothendieck.ProSigmaSurfaceGroups
