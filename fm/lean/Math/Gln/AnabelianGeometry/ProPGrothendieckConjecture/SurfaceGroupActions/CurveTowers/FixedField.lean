import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.InertiaGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FixedFields.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
open scoped Classical
theorem fx_holds₂ : FX := by
  intro k L G _ _ _ _ _ _ _ af h g hi hc ⟨_, _, _, hh⟩ ⟨_, _, _, hg⟩
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have mem := mem_fixedField_iff_of_linear_action k G L af ⟨hc, fun _ => isOpen_discrete _⟩ ⊤
  let : MulSemiringAction G L := MulSemiringAction.compHom L af
  have : IsGaloisGroup G (fx k af ⊤) L :=
    { faithful := ⟨fun e => hi (RingEquiv.ext e)⟩
      commutes := ⟨fun d a z => show af d (a.1 * z) = a.1 * af d z by rw [map_mul, (mem _).1 a.2 d trivial]⟩
      isInvariant := ⟨fun z hz => ⟨⟨z, (mem z).2 fun d _ => hz d⟩, rfl⟩⟩ }
  have := IsGaloisGroup.finiteDimensional G (fx k af ⊤) L
  have := IsGaloisGroup.isGalois G (fx k af ⊤) L
  let φ := IsGaloisGroup.mulEquivAlgEquiv G (fx k af ⊤) L
  have := Fintype.ofFinite G
  obtain ⟨f1, f2⟩ := fund (k := k) (F := fx k af ⊤) L
  let e : Place k L → ℤ := fun O => 1 + ∑ d ∈ Finset.univ.erase 1, if O ∈ {O | ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O} then 1 else 0
  obtain ⟨r1, r2⟩ := rh (k := k) (F := fx k af ⊤) L e fun O V t a b => by
    have h1 := (card_placeDecompositionGroup a b).1
    have h2 := (f2 V t b).2.1 O a
    rw [← Nat.card_congr (φ.toEquiv.subtypeEquiv (p := fun d => ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O) fun d => Iff.rfl), Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), if_pos (show ProfiniteSurfaceGroupLocal.MapsPlaceTo af 1 O O from fun z => by simp)] at h1
    rw [← Int.toNat_of_nonneg (zero_le_one.trans h2), ← h1]
    simp [e]
  simp only [e, add_sub_cancel_left] at r1 r2
  have fin : ∀ d ≠ 1, {O : Place k L | ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O}.Finite := fun d hd => r1.subset fun O hO c => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 c d (by simp [hd])
    rw [if_pos hO] at this; exact one_ne_zero this
  refine ⟨fun O => ?_, fin, ?_⟩
  · obtain ⟨V, hV⟩ := f1 O
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    obtain ⟨ε, e1, e2⟩ := NodalCurveReduction.exists_compatible_primitiveRoots₂ k
    obtain ⟨ν, n, -⟩ := stab (k := k) L {m | m ≠ 0} ε O.1 V t (fun E _ _ d hd => ne_zero_of_dvd_ne_zero Module.finrank_pos.ne' hd) e1 (fun m n _ h => e2 m n h) hV ht
    obtain ⟨u, rfl⟩ := φ.surjective ν
    refine ⟨u, fun d => (n (φ d)).symm.trans ?_⟩
    rw [(Set.toFinite _).isClosed.closure_eq]
    exact exists_congr fun m => by beta_reduce; rw [← map_zpow, φ.injective.eq_iff]
  · rw [finsum_sum_comm _ _ fun d hd => (NodalCurveReduction.finsum_indicator_one_eq_ncard₂ (fin d (Finset.mem_erase.1 hd).1)).1, Finset.sum_congr rfl fun d hd => (NodalCurveReduction.finsum_indicator_one_eq_ncard₂ (fin d (Finset.mem_erase.1 hd).1)).2,
      hh, hg, ← IsGaloisGroup.card_eq_finrank G] at r2
    rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.univ.erase 1) _ fun _ => by simp]
    zify
    linarith
end ProPGrothendieck.TowerLevels₃
