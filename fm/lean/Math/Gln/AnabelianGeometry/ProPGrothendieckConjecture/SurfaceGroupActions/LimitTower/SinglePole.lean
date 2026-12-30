import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.UnbranchedTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Classical
open scoped IntermediateField
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem finrank_adjoin_eq_pole_order_of_single_pole (V : Place k F) (f : F) (hf : Transcendental k f) (h : ∀ W : Place k F, W ≠ V → f ∈ W.1) :
    (Module.finrank k⟮f⟯ F : ℤ) = max 0 (-ord V f) := by
  rw [(poleDivisorDegree_holds₂ f hf).2, finsum_eq_single _ V]
  intro W hW
  have := (mem_iff_ord W f).1 (h W hW)
  omega

theorem mem_LS_single_of_finrank_le (V : Place k F) (m : ℕ) (f : F) (h : ∀ W : Place k F, W ≠ V → f ∈ W.1) (hd : Module.finrank k⟮f⟯ F ≤ m) :
    f ∈ RiemannRochSubspace₄ (Finsupp.single V (m : ℤ)) := by
  rw [mem_riemannRochSpace_iff₆]
  refine Or.inr fun W => ?_
  by_cases hW : W = V
  · subst hW
    rw [Finsupp.single_eq_same]
    by_cases hf : IsAlgebraic k f
    · obtain ⟨c, rfl⟩ := const_of_algebraic hf
      rw [ord_const]
      omega
    · have := finrank_adjoin_eq_pole_order_of_single_pole W f hf h
      omega
  · rw [Finsupp.single_eq_of_ne hW]
    simpa using (mem_iff_ord W f).1 (h W hW)

theorem single_pole_and_finrank_le_of_mem_LS (V : Place k F) (m : ℕ) (f : F) (hf : f ∈ RiemannRochSubspace₄ (Finsupp.single V (m : ℤ))) :
    (∀ W : Place k F, W ≠ V → f ∈ W.1) ∧ ((∃ c, algebraMap k F c = f) ∨ Module.finrank k⟮f⟯ F ≤ m) := by
  rcases (mem_riemannRochSpace_iff₆ _ _).1 hf with rfl | hf
  · exact ⟨fun W _ => W.1.zero_mem, Or.inl ⟨0, map_zero _⟩⟩
  have h : ∀ W : Place k F, W ≠ V → f ∈ W.1 := fun W hW => by
    have := hf W
    rw [Finsupp.single_eq_of_ne hW] at this
    exact (mem_iff_ord W f).2 (by simpa using this)
  refine ⟨h, ?_⟩
  by_cases ha : IsAlgebraic k f
  · obtain ⟨c, rfl⟩ := const_of_algebraic ha
    exact Or.inl ⟨c, rfl⟩
  · have h1 := finrank_adjoin_eq_pole_order_of_single_pole V f ha h
    have h2 := hf V
    rw [Finsupp.single_eq_same] at h2
    right
    omega

theorem finrank_LS_single_add_genus (V : Place k F) (m : ℕ) (hm : 2 * gen k F ≤ m) :
    Module.finrank k (RiemannRochSubspace₄ (Finsupp.single V (m : ℤ))) + gen k F = m + 1 := by
  obtain ⟨-, -, h1, h2⟩ := rr (Finsupp.single V (m : ℤ))
  have h3 : dm k (WW (Finsupp.single V (m : ℤ))) = 0 := by
    rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub]
    apply dim_riemannRoch_eq_zero_of_deg_neg
    rw [deg_sub, deg_single, deg_eq_finsum]
    simp only [form_divisor_apply_eq_formOrder]
    rw [(h2 1 one_ne_zero).2]
    omega
  rw [h3, deg_single, dim_eq_finrank_riemannRochSpace] at h1
  omega
end

variable {k Q L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {af : Q →* RingAut L}

theorem relfinrank_adjoin_val_eq_finrank (E : IntermediateField k L) (f : E) :
    IntermediateField.relfinrank k⟮f.1⟯ E = Module.finrank k⟮f⟯ E := by
  rw [← IntermediateField.relfinrank_top_right, ← IntermediateField.relfinrank_map_map _ _ E.val,
    IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  simp

theorem fix_fx_top (h : ProfiniteSurfaceGroupLocal.Lin k af) : ProfiniteSurfaceGroupLocal.Fix af (fx k af ⊤).val := fun z => by
  have := (finiteOrbitsTranscendenceOne_holds k Q L af h).2.1 ⊤ z
  simp only [Subgroup.mem_top, forall_const] at this
  rw [← this]
  exact ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩

def hasOnlyPoleBelow (af : Q →* RingAut L) (O : Place k L) (f : L) : Prop :=
  ∀ O' : Place k L, f ∉ O'.1 → ∀ z ∈ fx k af ⊤, z ∈ O.1 ↔ z ∈ O'.1

theorem hasOnlyPoleBelow_iff (h : ProfiniteSurfaceGroupLocal.Lin k af) (O : Place k L) (V : Place k (fx k af ⊤))
    (hV : O.1.comap ((fx k af ⊤).val : fx k af ⊤ →+* L) = V.1) (f : fx k af ⊤) :
    hasOnlyPoleBelow af O f.1 ↔ ∀ W : Place k (fx k af ⊤), W ≠ V → f ∈ W.1 := by
  obtain ⟨h1, h2, -⟩ := ProfiniteSurfaceGroupLocal.place_orbits_holds k _ Q L af _ h (fix_fx_top h)
  constructor
  · intro hf W hW
    obtain ⟨O', hO'⟩ := h1 W
    by_contra hn
    refine hW (Subtype.ext ?_)
    rw [← hO'] at hn ⊢
    rw [← hV]
    ext z
    exact (hf O' hn z.1 z.2).symm
  · intro hf O' hn z hz
    obtain ⟨W, hW⟩ := h2 O'
    have : W = V := by
      by_contra hne
      have := hf W hne
      rw [← hW] at this
      exact hn this
    subst this
    exact SetLike.ext_iff.1 (hV.trans hW.symm) ⟨z, hz⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_linearIndependent_hasOnlyPoleBelow (h : ProfiniteSurfaceGroupLocal.Lin k af) {n : ℕ} (hn : IsFunctionFieldOfGenus k (fx k af ⊤) n) (O : Place k L) (m : ℕ) (hm : 2 * n ≤ m) :
    ∃ f : Fin (m + 1 - n) → L, LinearIndependent k f ∧ ∀ i, f i ∈ fx k af ⊤ ∧ hasOnlyPoleBelow af O (f i) ∧
      ((∃ c, algebraMap k L c = f i) ∨ dN k af ⊤ (f i) ≤ m) := by
  obtain ⟨i1, i2, i3, rfl⟩ := hn
  obtain ⟨V, hV⟩ := (ProfiniteSurfaceGroupLocal.place_orbits_holds k _ Q L af _ h (fix_fx_top h)).2.1 O
  have := riemannRochSpace_finiteDimensional (Finsupp.single V (m : ℤ))
  have h1 := finrank_LS_single_add_genus V m hm
  let b := Module.finBasisOfFinrankEq k (RiemannRochSubspace₄ (Finsupp.single V (m : ℤ))) (n := m + 1 - gen k (fx k af ⊤)) (by omega)
  refine ⟨fun i => (b i).1.1, ?_, fun i => ⟨(b i).1.2, ?_⟩⟩
  · exact (b.linearIndependent.map' _ (Submodule.ker_subtype _)).map' (fx k af ⊤).val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  · obtain ⟨h2, h3⟩ := single_pole_and_finrank_le_of_mem_LS V m _ (b i).2
    refine ⟨(hasOnlyPoleBelow_iff h O V hV _).2 h2, h3.imp (fun ⟨c, hc⟩ => ⟨c, congrArg Subtype.val hc⟩) fun h3 => ?_⟩
    exact (relfinrank_adjoin_val_eq_finrank _ _).trans_le h3

theorem card_add_le_of_linearIndependent_hasOnlyPoleBelow (h : ProfiniteSurfaceGroupLocal.Lin k af) {n : ℕ} (hn : IsFunctionFieldOfGenus k (fx k af ⊤) n) (O : Place k L) (m : ℕ) (hm : 2 * n ≤ m) {r : ℕ}
    (f : Fin r → L) (hf : LinearIndependent k f) (h0 : ∀ i, f i ∈ fx k af ⊤ ∧ hasOnlyPoleBelow af O (f i) ∧ dN k af ⊤ (f i) ≤ m) :
    r + n ≤ m + 1 := by
  obtain ⟨i1, i2, i3, rfl⟩ := hn
  obtain ⟨V, hV⟩ := (ProfiniteSurfaceGroupLocal.place_orbits_holds k _ Q L af _ h (fix_fx_top h)).2.1 O
  have := riemannRochSpace_finiteDimensional (Finsupp.single V (m : ℤ))
  have h1 := finrank_LS_single_add_genus V m hm
  let g : Fin r → RiemannRochSubspace₄ (Finsupp.single V (m : ℤ)) := fun i => ⟨⟨f i, (h0 i).1⟩, mem_LS_single_of_finrank_le V m _
    ((hasOnlyPoleBelow_iff h O V hV ⟨f i, (h0 i).1⟩).1 (h0 i).2.1) ((relfinrank_adjoin_val_eq_finrank _ _).symm.trans_le (h0 i).2.2)⟩
  have hg : LinearIndependent k g := LinearIndependent.of_comp
    ((fx k af ⊤).val.toLinearMap ∘ₗ (RiemannRochSubspace₄ (Finsupp.single V (m : ℤ))).subtype) hf
  have := hg.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

def placeComapAction (h : ProfiniteSurfaceGroupLocal.Lin k af) (d : Q) (O : Place k L) : Place k L :=
  ⟨O.1.comap (af d : L ≃+* L), fun c => by
    change af d _ ∈ O.1
    rw [h.1]
    exact O.2.1 c, fun ht => O.2.2 (by
      ext z
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have : (af d).symm z ∈ O.1.comap (af d : L ≃+* L) := by rw [ht]; trivial
      simpa using this)⟩

theorem mem_placeComapAction_iff (h : ProfiniteSurfaceGroupLocal.Lin k af) (d : Q) (O : Place k L) (z : L) : z ∈ (placeComapAction h d O).1 ↔ af d z ∈ O.1 := Iff.rfl
end ProPGrothendieck.SurfaceActionLimitTower.C
