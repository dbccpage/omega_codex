import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.ActionOnRoots


namespace AbsoluteGrothendieck.CrossedProductTowers.LN
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem lineAction_mul_atEveryPrime (hE : T.E = ⊤) (d d' : X.F) (z : T.KK) : lnAAtEveryPrime T hE (d * d') z = lnAAtEveryPrime T hE d (lnAAtEveryPrime T hE d' z) := by
  rw [map_mul]; rfl

theorem line_action_inv_apply_apply_atEveryPrime (hE : T.E = ⊤) (d : X.F) (z : T.KK) : lnAAtEveryPrime T hE d⁻¹ (lnAAtEveryPrime T hE d z) = z := by
  rw [← lineAction_mul_atEveryPrime, inv_mul_cancel, map_one]; rfl

theorem lineAction_apply_inv_atEveryPrime (hE : T.E = ⊤) (d : X.F) (z : T.KK) : lnAAtEveryPrime T hE d (lnAAtEveryPrime T hE d⁻¹ z) = z := by
  rw [← lineAction_mul_atEveryPrime, mul_inv_cancel, map_one]; rfl

theorem mem_fixedField_iff_lineAction_atEveryPrime (hE : T.E = ⊤) (V : Subgroup X.F) (z : T.KK) : z ∈ T.M V ↔ ∀ d ∈ V, lnAAtEveryPrime T hE d z = z :=
  ⟨fun h d hd => action_eq_lineAction_atEveryPrime T hE d z ▸ h d ⟨mem_geometricSubgroup_of_eq_top_atEveryPrime T hE d, hd⟩, fun h d hd => (action_eq_lineAction_atEveryPrime T hE d z).trans (h d hd.2)⟩

theorem moves_place_iff_lineAction_atEveryPrime (hE : T.E = ⊤) (d : X.F) (O O' : Place (Qb p) T.KK) :
    T.MapsPlaceTo₃ d O O' ↔ ∀ z, z ∈ O.1 ↔ lnAAtEveryPrime T hE d z ∈ O'.1 := by
  simp only [Pre0AtEveryPrime.MapsPlaceTo₃, action_eq_lineAction_atEveryPrime T hE, mem_geometricSubgroup_of_eq_top_atEveryPrime T hE d, true_and]

def lnPAtEveryPrime (hE : T.E = ⊤) (t : X.F) (O : Place (Qb p) T.KK) : Place (Qb p) T.KK :=
  ⟨O.1.comap (lnAAtEveryPrime T hE t⁻¹).toRingHom, fun c => by
    show lnAAtEveryPrime T hE t⁻¹ _ ∈ O.1
    rw [lineAction_algebraMap_atEveryPrime]
    exact O.2.1 c, fun h => O.2.2 (eq_top_iff.2 fun z _ => by
      have : lnAAtEveryPrime T hE t z ∈ O.1.comap (lnAAtEveryPrime T hE t⁻¹).toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      change lnAAtEveryPrime T hE t⁻¹ _ ∈ O.1 at this
      rwa [line_action_inv_apply_apply_atEveryPrime] at this)⟩

theorem mem_translatedPlace_atEveryPrime (hE : T.E = ⊤) (t : X.F) (O : Place (Qb p) T.KK) (z : T.KK) :
    z ∈ (lnPAtEveryPrime T hE t O).1 ↔ lnAAtEveryPrime T hE t⁻¹ z ∈ O.1 := Iff.rfl

theorem stabilizes_translatedPlace_iff_atEveryPrime (hE : T.E = ⊤) (t g : X.F) (O : Place (Qb p) T.KK) :
    T.MapsPlaceTo₃ g (lnPAtEveryPrime T hE t O) (lnPAtEveryPrime T hE t O) ↔ T.MapsPlaceTo₃ (t⁻¹ * g * t) O O := by
  simp only [moves_place_iff_lineAction_atEveryPrime T hE, mem_translatedPlace_atEveryPrime, lineAction_mul_atEveryPrime]
  exact ⟨fun h z => by rw [← h, line_action_inv_apply_apply_atEveryPrime], fun h z => by rw [h, lineAction_apply_inv_atEveryPrime]⟩

theorem exists_finset_fixer_le_of_isOpen_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hE : T.E = ⊤) {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) :
    ∃ B : Finset T.KK, ∀ d : X.F, (∀ z ∈ B, lnAAtEveryPrime T hE d z = z) → d ∈ N := by
  classical
  obtain ⟨hfin, -, h3, -⟩ := hG X A T N hN
  obtain ⟨B, hB⟩ := (Module.finite_def.1 hfin)
  refine ⟨B.image Subtype.val, fun d hd => ?_⟩
  have hall : ∀ z : T.M N, lnAAtEveryPrime T hE d z = z := by
    intro z
    have hz : z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (T.M N)) := hB ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx => exact hd _ (Finset.mem_image_of_mem _ hx)
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | smul r x _ hx =>
      rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, hx]
      congr 1
      exact T.fixX _ rfl r
  obtain ⟨d', ⟨h1, h2⟩, -⟩ := h3 { lnAAtEveryPrime T hE d with commutes' := hall }
  rw [eq_of_lineAction_eq_atEveryPrime T hE (d := d) (d' := d') fun z => (h2 z).trans (action_eq_lineAction_atEveryPrime T hE d' z)]
  exact h1.2

theorem exists_ratFunc_equiv_fixedField_atEveryPrime {τ : T.KK} (h1 : Transcendental (Qb p) τ)
    (h2 : ∀ z, z ∈ T.M ⊤ ↔ z ∈ IntermediateField.adjoin (Qb p) {τ}) :
    ∃ ψ : RatFunc (Qb p) ≃+* T.M ⊤, (ψ RatFunc.X : T.KK) = τ ∧
      ∀ c, (ψ (RatFunc.C c) : T.KK) = algebraMap (Qb p) T.KK c := by
  let e := RatFunc.algEquivOfTranscendental τ h1
  let e2 : IntermediateField.adjoin (Qb p) {τ} ≃+* T.M ⊤ :=
    { toFun := fun z => ⟨z, (h2 _).2 z.2⟩
      invFun := fun z => ⟨z, (h2 _).1 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨e.toRingEquiv.trans e2, RatFunc.algEquivOfTranscendental_X τ h1, fun c => ?_⟩
  show ((e (RatFunc.C c) : _) : T.KK) = _
  rw [← RatFunc.algebraMap_eq_C, e.commutes]
  rfl

theorem exists_embedding_algClosure_line_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hE : T.E = ⊤) {τ : T.KK} (h1 : Transcendental (Qb p) τ)
    (h2 : ∀ z, z ∈ T.M ⊤ ↔ z ∈ IntermediateField.adjoin (Qb p) {τ}) :
    ∃ (ι : T.KK →+* RatFuncAlgClosure p) (π : RatFuncAbsGaloisGroup p →* X.F), ι τ = tt p ∧ (∀ c, ι (algebraMap (Qb p) T.KK c) = cst p c) ∧
      Continuous π ∧ Function.Surjective π ∧ (∀ γ z, γ (ι z) = ι (lnAAtEveryPrime T hE (π γ) z)) ∧
      (∀ T0 : T.KK ≃+* T.KK, ∃ T1 : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p, ∀ z, T1 (ι z) = ι (T0 z)) ∧
      (∀ ω : RatFuncAlgClosure p, (∀ γ : RatFuncAbsGaloisGroup p, π γ = 1 → γ ω = ω) → ∃ z, ι z = ω) ∧
      ∀ O O' : ValuationSubring (RatFuncAlgClosure p), (∀ z, ι z ∈ O ↔ ι z ∈ O') →
        ∃ γ : RatFuncAbsGaloisGroup p, π γ = 1 ∧ ∀ ω, ω ∈ O ↔ γ ω ∈ O' := by
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_ratFunc_equiv_fixedField_atEveryPrime T h1 h2
  obtain ⟨-, hgal, h3, -⟩ := hG X A T ⊤ isOpen_univ
  obtain ⟨ι, e1, e2, e3, e4, e5⟩ := exists_embedding_valuationSubring_conj p (T.M ⊤) T.KK ψ
  have hex : ∀ γ : RatFuncAbsGaloisGroup p, ∃ d : X.F, ∀ z, γ (ι z) = ι (lnAAtEveryPrime T hE d z) := fun γ => by
    obtain ⟨g, hg⟩ := e2 γ
    obtain ⟨d, ⟨-, hd⟩, -⟩ := h3 g
    exact ⟨d, fun z => by rw [hg, hd, action_eq_lineAction_atEveryPrime]⟩
  choose π0 hπ0 using hex
  have huq : ∀ (γ : RatFuncAbsGaloisGroup p) (d : X.F), (∀ z, γ (ι z) = ι (lnAAtEveryPrime T hE d z)) → π0 γ = d := fun γ d h =>
    eq_of_lineAction_eq_atEveryPrime T hE fun z => ι.injective ((hπ0 γ z).symm.trans (h z))
  let π : RatFuncAbsGaloisGroup p →* X.F := MonoidHom.mk' π0 fun γ γ' => huq _ _ fun z => by
    rw [AlgEquiv.mul_apply, hπ0, hπ0, lineAction_mul_atEveryPrime]
  have h1' : ∀ γ : RatFuncAbsGaloisGroup p, (∀ z, γ (ι z) = ι z) → π γ = 1 := fun γ h => huq γ 1 fun z => by rw [h, map_one]; rfl
  refine ⟨ι, π, ?_, fun c => ?_, ?_, fun d => ?_, hπ0, e3, fun ω h => e4 ω fun γ hγ => h γ (h1' γ hγ),
    fun O O' h => ?_⟩
  · rw [← hψ1]; exact e1 _
  · rw [← hψ2]; exact e1 _
  · refine continuous_of_continuousAt_one π fun W hW => ?_
    rw [map_one] at hW
    obtain ⟨W', hW1, hW2, hW3⟩ := mem_nhds_iff.1 hW
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW2 hW3
    obtain ⟨B, hB⟩ := exists_finset_fixer_le_of_isOpen_atEveryPrime T hG hE N.isOpen
    have ho : IsOpen (⋂ z ∈ B, {γ : RatFuncAbsGaloisGroup p | γ (ι z) = ι z}) :=
      isOpen_biInter_finset fun z _ => open_eval (F := RatFunc (Qb p)) (ι z) fun w => w = ι z
    refine Filter.mem_map.2 <| Filter.mem_of_superset 
      (ho.mem_nhds (x := 1) (Set.mem_iInter₂.2 fun _ _ => rfl)) fun γ hγ => hW1 (hN (hB _ fun z hz => ?_))
    exact ι.injective ((hπ0 γ z).symm.trans (Set.mem_iInter₂.1 hγ z hz))
  · obtain ⟨T1, hT⟩ := e3 (lnAAtEveryPrime T hE d)
    refine ⟨{ T1 with commutes' := fun r => ?_ }, huq _ _ hT⟩
    rw [← e1]
    refine (hT _).trans (congrArg ι ?_)
    exact (mem_fixedField_iff_lineAction_atEveryPrime T hE ⊤ _).1 (ψ r).2 d (Subgroup.mem_top d)
  · obtain ⟨γ, h6, h7⟩ := e5 O O' h
    exact ⟨γ, h1' γ h6, h7⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.LN
