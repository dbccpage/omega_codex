import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisAction

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.LN
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.LN
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.LN
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem ratFunc_mem_iff_of_over_same_point {O O' : ValuationSubring (RatFuncAlgClosure p)} {a : Option (Qb p)} (h : IsPlaceOverPoint₃ p O a) (h' : IsPlaceOverPoint₃ p O' a)
    (f : RatFunc (Qb p)) :
    algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f ∈ O ↔ algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f ∈ O' := by
  by_cases hf : f = 0
  · simp [hf]
  have key : ∀ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O a →
      (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f ∈ O ↔ 0 ≤ lineOrd p a f) := fun O h => by
    rw [← O.valuation_le_one_iff, valuation_algebraMap_eq_uniformizer_pow p h hf]
    have h0 : 0 < O.valuation (un p a) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (un_ne_zero₂ p a))
    exact zpow_le_one_iff_right_of_lt_one₀ h0 h.2
  rw [key O h, key O' h']

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.LN
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.LN
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}
variable {X : Base p} {A : Arith X} (T : Pre0 A)
def lnA (hE : T.E = ⊤) : X.F →* RingAut T.KK :=
  T.act.comp (SemidirectProduct.inl.codRestrict T.E fun _ => hE ▸ Subgroup.mem_top _)

theorem mem_deck_of_eq_top (hE : T.E = ⊤) (d : X.F) : d ∈ T.D := show _ ∈ T.E from hE ▸ Subgroup.mem_top _

theorem deckAction_eq_fullAction (hE : T.E = ⊤) (d : X.F) (z : T.KK) : T.a d z = lnA T hE d z := dif_pos (mem_deck_of_eq_top T hE d)

theorem eq_of_fullAction_eq (hE : T.E = ⊤) {d d' : X.F} (h : ∀ z, lnA T hE d z = lnA T hE d' z) : d = d' :=
  SemidirectProduct.inl_injective (congrArg Subtype.val (T.faith (RingEquiv.ext h)))

theorem fullAction_algebraMap_const (hE : T.E = ⊤) (d : X.F) (s : Qb p) :
    lnA T hE d (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := T.semi _ s

theorem exists_open_fullAction_eq_self (hE : T.E = ⊤) (z : T.KK) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ N, lnA T hE d z = z := by
  obtain ⟨N, U, h1, -, h3⟩ := T.cont z
  exact ⟨N, h1, fun d hd => h3 _ hd U.one_mem⟩

theorem fullAction_padic_pow_root (hE : T.E = ⊤) {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e) {s : T.KK} {k : ℕ} (h u : ℤ_[p])
    (hs : lnA T hE (e (Multiplicative.ofAdd h)) s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p k) * s) :
    lnA T hE (e (Multiplicative.ofAdd (h * u))) s = algebraMap (Qb p) T.KK (rootOfUnityPadicPow₂ p u k) * s := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, hN, hfix⟩ := exists_open_fullAction_eq_self T hE s
  have hpow : ∀ a : ℕ, lnA T hE (e (Multiplicative.ofAdd (h * a))) s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p k ^ a) * s := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_comm, ofAdd_add, map_mul, map_mul]
      show lnA T hE _ (lnA T hE _ s) = _
      rw [ih, map_mul, fullAction_algebraMap_const, hs, ← mul_assoc, ← map_mul, pow_succ]
  have hc : Continuous fun v : ℤ_[p] => e (Multiplicative.ofAdd (h * (v - u))) :=
    he.comp (continuous_ofAdd.comp (by fun_prop))
  have ho : IsOpen ({v : ℤ_[p] | e (Multiplicative.ofAdd (h * (v - u))) ∈ N} ∩
      Metric.ball u ((p : ℝ) ^ (-(k : ℤ)))) := (hN.preimage hc).inter Metric.isOpen_ball
  obtain ⟨a, ha1, ha2⟩ := PadicInt.denseRange_natCast.exists_mem_open ho
    ⟨u, by simp [N.one_mem], Metric.mem_ball_self (zpow_pos (by exact_mod_cast hp.pos) _)⟩
  have h1 : PadicInt.toZModPow k u = (a : ZMod (p ^ k)) := by
    rw [← map_natCast (PadicInt.toZModPow k), eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact (mem_ball_iff_norm.1 ha2).le
  have h2 : e (Multiplicative.ofAdd (h * a)) =
      e (Multiplicative.ofAdd (h * u)) * e (Multiplicative.ofAdd (h * (a - u))) := by
    rw [← map_mul, ← ofAdd_add]
    congr 2
    ring
  have h3 := hpow a
  rw [h2, map_mul] at h3
  change lnA T hE _ (lnA T hE _ s) = _ at h3
  rw [hfix _ ha1] at h3
  rw [h3, rootOfUnityPadicPow₂, h1, algClosureRootOfUnity_pow_val_natCast]

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.LN
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.LN
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A)
theorem fullAction_mul_apply (hE : T.E = ⊤) (d d' : X.F) (z : T.KK) : lnA T hE (d * d') z = lnA T hE d (lnA T hE d' z) := by
  rw [map_mul]; rfl

theorem towerAction_inv_apply₂ (hE : T.E = ⊤) (d : X.F) (z : T.KK) : lnA T hE d⁻¹ (lnA T hE d z) = z := by
  rw [← fullAction_mul_apply, inv_mul_cancel, map_one]; rfl

theorem fullAction_fullAction_inv (hE : T.E = ⊤) (d : X.F) (z : T.KK) : lnA T hE d (lnA T hE d⁻¹ z) = z := by
  rw [← fullAction_mul_apply, mul_inv_cancel, map_one]; rfl

theorem mem_fixedField_iff_fullAction (hE : T.E = ⊤) (V : Subgroup X.F) (z : T.KK) : z ∈ T.M V ↔ ∀ d ∈ V, lnA T hE d z = z :=
  ⟨fun h d hd => deckAction_eq_fullAction T hE d z ▸ h d ⟨mem_deck_of_eq_top T hE d, hd⟩, fun h d hd => (deckAction_eq_fullAction T hE d z).trans (h d hd.2)⟩

theorem moves_iff_fullAction (hE : T.E = ⊤) (d : X.F) (O O' : Place (Qb p) T.KK) :
    T.MapsTowerPlaceTo d O O' ↔ ∀ z, z ∈ O.1 ↔ lnA T hE d z ∈ O'.1 := by
  simp only [Pre0.MapsTowerPlaceTo, deckAction_eq_fullAction T hE, mem_deck_of_eq_top T hE d, true_and]

def lnP (hE : T.E = ⊤) (t : X.F) (O : Place (Qb p) T.KK) : Place (Qb p) T.KK :=
  ⟨O.1.comap (lnA T hE t⁻¹).toRingHom, fun c => by
    show lnA T hE t⁻¹ _ ∈ O.1
    rw [fullAction_algebraMap_const]
    exact O.2.1 c, fun h => O.2.2 (eq_top_iff.2 fun z _ => by
      have : lnA T hE t z ∈ O.1.comap (lnA T hE t⁻¹).toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      change lnA T hE t⁻¹ _ ∈ O.1 at this
      rwa [towerAction_inv_apply₂] at this)⟩

theorem mem_translatedPlace_iff (hE : T.E = ⊤) (t : X.F) (O : Place (Qb p) T.KK) (z : T.KK) :
    z ∈ (lnP T hE t O).1 ↔ lnA T hE t⁻¹ z ∈ O.1 := Iff.rfl

theorem moves_translatedPlace_iff (hE : T.E = ⊤) (t g : X.F) (O : Place (Qb p) T.KK) :
    T.MapsTowerPlaceTo g (lnP T hE t O) (lnP T hE t O) ↔ T.MapsTowerPlaceTo (t⁻¹ * g * t) O O := by
  simp only [moves_iff_fullAction T hE, mem_translatedPlace_iff, fullAction_mul_apply]
  exact ⟨fun h z => by rw [← h, towerAction_inv_apply₂], fun h z => by rw [h, fullAction_fullAction_inv]⟩

theorem exists_finset_fullAction_fixing_mem_open (hG : GaloisTheoryStatement p) (hE : T.E = ⊤) {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) :
    ∃ B : Finset T.KK, ∀ d : X.F, (∀ z ∈ B, lnA T hE d z = z) → d ∈ N := by
  classical
  obtain ⟨hfin, -, h3, -⟩ := hG X A T N hN
  obtain ⟨B, hB⟩ := (Module.finite_def.1 hfin)
  refine ⟨B.image Subtype.val, fun d hd => ?_⟩
  have hall : ∀ z : T.M N, lnA T hE d z = z := by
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
  obtain ⟨d', ⟨h1, h2⟩, -⟩ := h3 { lnA T hE d with commutes' := hall }
  rw [eq_of_fullAction_eq T hE (d := d) (d' := d') fun z => (h2 z).trans (deckAction_eq_fullAction T hE d' z)]
  exact h1.2

theorem exists_ringEquiv_ratFunc_fixedField_top {τ : T.KK} (h1 : Transcendental (Qb p) τ)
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

theorem exists_embedding_algebraicClosure_line (hG : GaloisTheoryStatement p) (hE : T.E = ⊤) {τ : T.KK} (h1 : Transcendental (Qb p) τ)
    (h2 : ∀ z, z ∈ T.M ⊤ ↔ z ∈ IntermediateField.adjoin (Qb p) {τ}) :
    ∃ (ι : T.KK →+* RatFuncAlgClosure p) (π : RatFuncAbsGaloisGroup p →* X.F), ι τ = tt p ∧ (∀ c, ι (algebraMap (Qb p) T.KK c) = cst p c) ∧
      Continuous π ∧ Function.Surjective π ∧ (∀ γ z, γ (ι z) = ι (lnA T hE (π γ) z)) ∧
      (∀ T0 : T.KK ≃+* T.KK, ∃ T1 : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p, ∀ z, T1 (ι z) = ι (T0 z)) ∧
      (∀ ω : RatFuncAlgClosure p, (∀ γ : RatFuncAbsGaloisGroup p, π γ = 1 → γ ω = ω) → ∃ z, ι z = ω) ∧
      ∀ O O' : ValuationSubring (RatFuncAlgClosure p), (∀ z, ι z ∈ O ↔ ι z ∈ O') →
        ∃ γ : RatFuncAbsGaloisGroup p, π γ = 1 ∧ ∀ ω, ω ∈ O ↔ γ ω ∈ O' := by
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_ringEquiv_ratFunc_fixedField_top T h1 h2
  obtain ⟨-, hgal, h3, -⟩ := hG X A T ⊤ isOpen_univ
  obtain ⟨ι, e1, e2, e3, e4, e5⟩ := exists_embedding_valuationSubring_conj p (T.M ⊤) T.KK ψ
  have hex : ∀ γ : RatFuncAbsGaloisGroup p, ∃ d : X.F, ∀ z, γ (ι z) = ι (lnA T hE d z) := fun γ => by
    obtain ⟨g, hg⟩ := e2 γ
    obtain ⟨d, ⟨-, hd⟩, -⟩ := h3 g
    exact ⟨d, fun z => by rw [hg, hd, deckAction_eq_fullAction]⟩
  choose π0 hπ0 using hex
  have huq : ∀ (γ : RatFuncAbsGaloisGroup p) (d : X.F), (∀ z, γ (ι z) = ι (lnA T hE d z)) → π0 γ = d := fun γ d h =>
    eq_of_fullAction_eq T hE fun z => ι.injective ((hπ0 γ z).symm.trans (h z))
  let π : RatFuncAbsGaloisGroup p →* X.F := MonoidHom.mk' π0 fun γ γ' => huq _ _ fun z => by
    rw [AlgEquiv.mul_apply, hπ0, hπ0, fullAction_mul_apply]
  have h1' : ∀ γ : RatFuncAbsGaloisGroup p, (∀ z, γ (ι z) = ι z) → π γ = 1 := fun γ h => huq γ 1 fun z => by rw [h, map_one]; rfl
  refine ⟨ι, π, ?_, fun c => ?_, ?_, fun d => ?_, hπ0, e3, fun ω h => e4 ω fun γ hγ => h γ (h1' γ hγ),
    fun O O' h => ?_⟩
  · rw [← hψ1]; exact e1 _
  · rw [← hψ2]; exact e1 _
  · refine continuous_of_continuousAt_one π fun W hW => ?_
    rw [map_one] at hW
    obtain ⟨W', hW1, hW2, hW3⟩ := mem_nhds_iff.1 hW
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW2 hW3
    obtain ⟨B, hB⟩ := exists_finset_fullAction_fixing_mem_open T hG hE N.isOpen
    have ho : IsOpen (⋂ z ∈ B, {γ : RatFuncAbsGaloisGroup p | γ (ι z) = ι z}) :=
      isOpen_biInter_finset fun z _ => open_eval (F := RatFunc (Qb p)) (ι z) fun w => w = ι z
    refine Filter.mem_map.2 <| Filter.mem_of_superset 
      (ho.mem_nhds (x := 1) (Set.mem_iInter₂.2 fun _ _ => rfl)) fun γ hγ => hW1 (hN (hB _ fun z hz => ?_))
    exact ι.injective ((hπ0 γ z).symm.trans (Set.mem_iInter₂.1 hγ z hz))
  · obtain ⟨T1, hT⟩ := e3 (lnA T hE d)
    refine ⟨{ T1 with commutes' := fun r => ?_ }, huq _ _ hT⟩
    rw [← e1]
    refine (hT _).trans (congrArg ι ?_)
    exact (mem_fixedField_iff_fullAction T hE ⊤ _).1 (ψ r).2 d (Subgroup.mem_top d)
  · obtain ⟨γ, h6, h7⟩ := e5 O O' h
    exact ⟨γ, h1' γ h6, h7⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.LN
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.W83.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.LN AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X} (T : Pre0 A)
theorem exists_embedding_algebraicClosure_fixedField_top (hG : CrossedProductTowers.GaloisTheoryStatement p) (hE : T.E = ⊤) :
    ∃ (ι : T.KK →+* AlgebraicClosure (T.M ⊤)) (π : GaM (T.M ⊤) →* X.F),
      (∀ r : T.M ⊤, ι r = algebraMap (T.M ⊤) (AlgebraicClosure (T.M ⊤)) r) ∧
      Continuous π ∧ Function.Surjective π ∧ (∀ γ z, γ (ι z) = ι (lnA T hE (π γ) z)) ∧
      (∀ T0 : T.KK ≃+* T.KK, ∃ T1 : AlgebraicClosure (T.M ⊤) ≃+* AlgebraicClosure (T.M ⊤),
        ∀ z, T1 (ι z) = ι (T0 z)) ∧
      ∀ O O' : ValuationSubring (AlgebraicClosure (T.M ⊤)), (∀ z, ι z ∈ O ↔ ι z ∈ O') →
        ∃ γ : GaM (T.M ⊤), π γ = 1 ∧ ∀ ω, ω ∈ O ↔ γ ω ∈ O' := by
  obtain ⟨-, hgal, h3, -⟩ := hG X A T ⊤ isOpen_univ
  have : CharZero (T.M ⊤) := algebraRat.charZero _
  obtain ⟨ι, e1, e2, e3, e5⟩ := exists_embedding_valuationSubring_conj₂ (T.M ⊤) T.KK
  have hex : ∀ γ : GaM (T.M ⊤), ∃ d : X.F, ∀ z, γ (ι z) = ι (lnA T hE d z) := fun γ => by
    obtain ⟨g, hg⟩ := e2 γ
    obtain ⟨d, ⟨-, hd⟩, -⟩ := h3 g
    exact ⟨d, fun z => by rw [hg, hd, deckAction_eq_fullAction]⟩
  choose π0 hπ0 using hex
  have huq : ∀ (γ : GaM (T.M ⊤)) (d : X.F), (∀ z, γ (ι z) = ι (lnA T hE d z)) → π0 γ = d := fun γ d h =>
    eq_of_fullAction_eq T hE fun z => ι.injective ((hπ0 γ z).symm.trans (h z))
  let π : GaM (T.M ⊤) →* X.F := MonoidHom.mk' π0 fun γ γ' => huq _ _ fun z => by
    rw [AlgEquiv.mul_apply, hπ0, hπ0, fullAction_mul_apply]
  have h1' : ∀ γ : GaM (T.M ⊤), (∀ z, γ (ι z) = ι z) → π γ = 1 := fun γ h => huq γ 1 fun z => by rw [h, map_one]; rfl
  refine ⟨ι, π, e1, ?_, fun d => ?_, hπ0, e3, fun O O' h => ?_⟩
  · refine continuous_of_continuousAt_one π fun W hW => ?_
    rw [map_one] at hW
    obtain ⟨W', hW1, hW2, hW3⟩ := mem_nhds_iff.1 hW
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW2 hW3
    obtain ⟨B, hB⟩ := exists_finset_fullAction_fixing_mem_open T hG hE N.isOpen
    have ho : IsOpen (⋂ z ∈ B, {γ : GaM (T.M ⊤) | γ (ι z) = ι z}) :=
      isOpen_biInter_finset fun z _ => open_eval (F := T.M ⊤) (ι z) fun w => w = ι z
    refine Filter.mem_map.2 <| Filter.mem_of_superset 
      (ho.mem_nhds (x := 1) (Set.mem_iInter₂.2 fun _ _ => rfl)) fun γ hγ => hW1 (hN (hB _ fun z hz => ?_))
    exact ι.injective ((hπ0 γ z).symm.trans (Set.mem_iInter₂.1 hγ z hz))
  · obtain ⟨T1, hT⟩ := e3 (lnA T hE d)
    refine ⟨{ T1 with commutes' := fun r => ?_ }, huq _ _ hT⟩
    rw [← e1]
    refine (hT _).trans (congrArg ι ?_)
    exact (mem_fixedField_iff_fullAction T hE ⊤ _).1 r.2 d (Subgroup.mem_top d)
  · obtain ⟨γ, h6, h7⟩ := e5 O O' h
    exact ⟨γ, h1' γ h6, h7⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.W83.En
end
