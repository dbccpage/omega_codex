import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.LevelDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part11

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck IntermediateField CurvesBelowTowersStatements
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem trdeg_eq_one_and_isAlgebraic_of_curve {L : IntermediateField K Ω} {C} (hc : Cv L C) (F : IntermediateField K Ω) {x : Ω} (hx : x ∈ F)
    (ht : Transcendental K x) : Algebra.trdeg K F = 1 ∧ Algebra.IsAlgebraic F Ω := by
  have := hc.2.2.2.1
  have h1 : Algebra.trdeg K Ω = 1 := by rw [← trdeg_add_eq K L, hc.2.1, trdeg_eq_zero, add_zero]
  have : Algebra.Transcendental K F := ⟨⟨⟨x, hx⟩, fun ha => ht (ha.algHom F.val)⟩⟩
  have h2 : Algebra.trdeg K F ≠ 0 := (trdeg_pos K F).ne'
  rw [← trdeg_add_eq K F] at h1
  have h3 : Algebra.trdeg K F = 1 := le_antisymm (h1 ▸ self_le_add_right _ _) (Cardinal.one_le_iff_ne_zero.2 h2)
  refine ⟨h3, trdeg_eq_zero_iff.1 ?_⟩
  rw [h3] at h1
  by_contra h4
  have h5 : (1 : Cardinal) + 1 ≤ 1 + Algebra.trdeg F Ω := by gcongr; exact Cardinal.one_le_iff_ne_zero.2 h4
  rw [h1, one_add_one_eq_two] at h5
  norm_num at h5

theorem completeCurve_of_le_of_transcendental {L M : IntermediateField K Ω} {C} (hc : Cv L C) (hM : M ≤ L) {x : Ω} (hx : x ∈ M)
    (ht : Transcendental K x) : Cv M ∅ := by
  classical
  obtain ⟨h1, h2⟩ := trdeg_eq_one_and_isAlgebraic_of_curve hc M hx ht
  refine ⟨?_, h1, ?_, h2, Set.finite_empty⟩
  · obtain ⟨-, h3⟩ := trdeg_eq_one_and_isAlgebraic_of_curve hc K⟮x⟯ (mem_adjoin_simple_self K x) ht
    obtain ⟨s, hs⟩ := hc.1
    have h4 : FiniteDimensional K⟮x⟯ (adjoin K⟮x⟯ (s : Set Ω)) :=
      finiteDimensional_adjoin fun y _ => (h3.isAlgebraic y).isIntegral
    have h5 : K⟮x⟯ ≤ M := adjoin_simple_le_iff.2 hx
    have h6 : extendScalars h5 ≤ adjoin K⟮x⟯ (s : Set Ω) := fun y hy => by
      have : y ∈ (adjoin K⟮x⟯ (s : Set Ω)).restrictScalars K := by
        rw [restrictScalars_adjoin_eq_sup, hs]; exact (le_sup_right : L ≤ _) (hM hy)
      exact this
    have h7 : FiniteDimensional K⟮x⟯ (extendScalars h5) :=
      Module.Finite.of_injective (inclusion h6).toLinearMap (inclusion_injective h6)
    obtain ⟨t, ht⟩ : (extendScalars h5).FG :=
      fg_of_fg_toSubalgebra _ (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 h7))
    refine ⟨insert x t, ?_⟩
    rw [Finset.coe_insert, Set.insert_eq, ← adjoin_adjoin_left, ht]; rfl
  · refine eq_bot_iff.2 fun y hy => ?_
    have h3 : (inclusion hM y) ∈ algebraicClosure K L :=
      mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 hy).algHom _)
    rw [hc.2.2.1] at h3
    obtain ⟨c, e⟩ := mem_bot.1 h3
    exact mem_bot.2 ⟨c, Subtype.ext (congrArg (fun w : L => w.1) e)⟩

theorem map_mem_constantExtension (L : IntermediateField K Ω) (s : Ω ≃ₐ[L] Ω) {x : Ω} (hx : x ∈ GeometricFunctionField L) : s x ∈ GeometricFunctionField L := by
  induction hx using adjoin_induction with
  | mem x hx => exact subset_adjoin _ _ (by rw [show s x = x from s.commutes ⟨x, hx⟩]; exact hx)
  | algebraMap c =>
    exact (GeometricFunctionField L).algebraMap_mem ⟨s c, mem_algebraicClosure_iff.2
      ((mem_algebraicClosure_iff.1 c.2).algHom (s.restrictScalars K : Ω →ₐ[K] Ω))⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem geometricGroup_fixes_constantExtension (L : IntermediateField K Ω) (s : Ge L) {x : Ω} (hx : x ∈ GeometricFunctionField L) : s.1 x = x := by
  induction hx using adjoin_induction with
  | mem x hx => exact s.1.commutes ⟨x, hx⟩
  | algebraMap c => exact (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic L _).1 s.2 _ (mem_algebraicClosure_iff.1 c.2)
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem exists_curve_below_of_stable_subfield [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
    {L : IntermediateField K Ω} {C} (hc : Cv L C) {n : ℕ} (hn : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n)
    (E : IntermediateField (algebraicClosure K Ω) Ω) (hE : E ≤ GeometricFunctionField L) (hb : E ≠ ⊥)
    (hs : ∀ s : Ω ≃ₐ[L] Ω, ∀ z ∈ E, s z ∈ E) : ∃ M ≤ L, Cv M ∅ ∧ GeometricFunctionField M = E := by
  have := hc.2.2.2.1
  have := FinitelyGeneratedFields.isGalois_of_isAlgClosed_of_isAlgebraic₂ L
  obtain ⟨y, hy, hy'⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hb)
  have hk : ∀ s : Ω ≃ₐ[L] Ω, ∀ z, s.toRingEquiv z ∈ GeometricFunctionField L ↔ z ∈ GeometricFunctionField L := fun s z =>
    ⟨fun h => by simpa using map_mem_constantExtension L s.symm h, map_mem_constantExtension L s⟩
  have hN : GeometricFunctionField L = adjoin (algebraicClosure K Ω) (L : Set Ω) := rfl
  have key : E = GeometricFunctionField (E.restrictScalars K ⊓ L) := by
    refine le_antisymm ?_ (adjoin_le_iff.2 fun z hz => hz.1)
    generalize GeometricFunctionField L = N at hn hE hk hN
    let E' : IntermediateField (algebraicClosure K Ω) N := E.comap N.val
    let L' : Subfield N := L.toSubfield.comap N.val.toRingHom
    let c : Subfield N := (algebraMap (algebraicClosure K Ω) N).fieldRange
    let Γ : Set (RingAut N) := {γ | ∃ s : Ω ≃ₐ[L] Ω, ∀ z : N, (γ z).1 = s z.1}
    have hfin : FiniteDimensional E' N := (finiteDimensional_and_genus_of_subfield_ne_bot (M' := E') hn ⟨⟨y, hE hy⟩, hy⟩ fun h => hy' <| by
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 h
      exact IntermediateField.mem_bot.2 ⟨x, congrArg Subtype.val hx⟩).1
    have : FiniteDimensional E'.toSubfield N := hfin
    have ht : c ⊔ Subfield.closure (L' : Set N) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have h1 : w.1 ∈ (adjoin (algebraicClosure K Ω) (L : Set Ω)).toSubfield := by rw [← hN]; exact w.2
      rw [adjoin_toSubfield] at h1
      have h2 : Subfield.closure (Set.range (algebraMap (algebraicClosure K Ω) Ω) ∪ L) ≤
          (c ⊔ Subfield.closure (L' : Set N)).map N.val.toRingHom := by
        rw [Subfield.closure_le]
        rintro z (⟨x, rfl⟩ | hz)
        · exact ⟨algebraMap _ N x, (le_sup_left : c ≤ _) ⟨x, rfl⟩, rfl⟩
        · have : z ∈ N := by rw [hN]; exact subset_adjoin _ _ hz
          exact ⟨⟨z, this⟩, (le_sup_right : Subfield.closure (L' : Set N) ≤ _) (Subfield.subset_closure hz), rfl⟩
      obtain ⟨w', hw', e⟩ := h2 h1
      rwa [← (Subtype.ext e : w' = w)]
    have key := eq_sup_inf_fixed_of_stable L' c E'.toSubfield Γ (L' : Set N) (fun _ h => h) ht
      (by rintro _ ⟨x, rfl⟩; exact E'.algebraMap_mem x)
      (fun z => ⟨by
        rintro hz γ ⟨s, h2⟩
        exact Subtype.ext ((h2 z).trans (s.commutes ⟨z.1, hz⟩)), fun h => by
        obtain ⟨w, hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) z.1).2 fun s =>
          congrArg Subtype.val (h (dn_res N s.toRingEquiv (hk s)) ⟨s, fun _ => rfl⟩)
        show z.1 ∈ L
        rw [← hw]; exact w.2⟩)
      (by
        rintro γ ⟨s, h2⟩ z hz
        have : (γ z).1 ∈ E := by rw [h2]; exact hs s _ hz
        exact this)
    have h3 : c ⊔ (E'.toSubfield ⊓ L') ≤ (GeometricFunctionField (E.restrictScalars K ⊓ L)).toSubfield.comap N.val.toRingHom := by
      refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact (GeometricFunctionField _).algebraMap_mem x
      · exact fun w hw => subset_adjoin (algebraicClosure K Ω) _ hw
    rw [← key] at h3
    exact fun z hz => h3 (show (⟨z, hE hz⟩ : N) ∈ E'.toSubfield from hz)
  refine ⟨_, inf_le_right, ?_, key.symm⟩
  by_contra h
  refine hb (key.trans (eq_bot_iff.2 (adjoin_le_iff.2 fun z hz => ?_)))
  have : IsAlgebraic K z := by
    by_contra ht
    exact h (completeCurve_of_le_of_transcendental hc inf_le_right hz ht)
  exact mem_bot.2 ⟨⟨z, mem_algebraicClosure_iff.2 this⟩, rfl⟩
end ProPGrothendieck
