import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.LocalHeights
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.Uniqueness
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.GlobalInducedSections.F
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂
open AutomorphicRepresentationsGL (FiniteAdeles₄ GA finitePlaceEmbeddingGL Cusp)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {π : Cusp E (Fin n)}
theorem WK_pair_eq_WK_rt (χ : AddChar (AdeleRingProduct E) ℂ) (f : RankinSelbergTheory.G E n → ℂ) (g h) :
    RankinSelbergTheory.PartialWhittakerCoefficient χ 1 f ((g, h) : RankinSelbergTheory.G E n) = RankinSelbergTheory.PartialWhittakerCoefficient χ 1 (rt ((1, h) : RankinSelbergTheory.G E n) f) (g, 1) := by
  rw [RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂]; congr 1; exact Prod.ext (mul_one g).symm (one_mul h).symm
theorem pack (hc : ∀ w, Continuous (ψ.loc w)) (h1 : ∀ w, ψ.loc w ≠ 1) (hn : 0 < n) (hu : π.Unitary) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (τ : Representation ℂ (RankinSelbergTheory.GF E n) Y) (l : Y →ₗ[ℂ] ℂ),
    (∀ v, AutomorphicRepresentationsGL.Generic (π.loc v) (ψ.loc v)) ∧ (∀ᶠ v in cofinite, SphOne (NN (E := E) n v) (ch ψ v) ((rpK E n).Kc v 0)) ∧
    (∀ v, IsWhittakerModel (NN n v) (ch ψ v) (LocalWhittakerSpan ψ π v)) ∧ (∀ᶠ v in cofinite, ∃ W ∈ LocalWhittakerSpan ψ π v, Sph ((rpK E n).Kc v 0) W) ∧
    (∀ y, (fun h => l (τ h y)) ∈ (rpK E n).Span (LocalWhittakerSpan ψ π)) ∧
    (∀ Z, (rpK E n).Pure (LocalWhittakerSpan ψ π) Z → ∃ y, ∀ h, l (τ h y) = ∏ᶠ v, Z v ((rpK E n).ev v h)) ∧
    ∀ φ : π.1, Smf φ.1 → ∃ (m : ℕ) (e : Fin m → Y) (ι : Fin m → Y →ₗ[ℂ] (RankinSelbergTheory.G E n → ℂ)) (c : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n → Fin m → ℂ),
      ∑ a, ι a (e a) = φ.1 ∧ (∀ a j, ι a j ∈ π.1 ∧ ι a j ∈ Sp φ.1) ∧
      ∀ g a y h, RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 (ι a y) (g, h) = c g a * l (τ h y) := by
  have hχ := ψ.ps
  obtain ⟨Y, _, _, τ, ad, ir, un, ⟨φ0, n0, s0⟩, D⟩ := dec (π := π) hn hu
  obtain ⟨m, e, ι, i1, i2⟩ := D φ0 s0
  obtain ⟨g0, hg⟩ : ∃ g, RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 φ0.1 g ≠ 0 := by
    by_contra! z
    exact n0 (Subtype.ext (RankinSelbergTheory.WhittakerModels.eq_zero_of_WK_eq_zero hn hχ φ0.2 z))
  have cι : ∀ a y, Continuous (ι a y) := fun a y => π.cont (i2 a y).1
  obtain ⟨a0, ha⟩ : ∃ a, RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 (ι a (e a)) g0 ≠ 0 := by
    by_contra! z
    apply hg
    rw [← i1, WK_finset_sum hχ _ (fun a => cι a _)]
    exact Finset.sum_eq_zero fun a _ => z a
  have hw := wh_Lf hχ (cι a0) (fun y => (i2 a0 y).1) (fun h y => (i2 a0 y).2.2 h) g0.1
  have l0 : WhittakerValueFunctional hχ (ι a0) (cι a0) (g0.1, 1) ≠ 0 := fun z => ha (by
    have := LinearMap.congr_fun z (τ g0.2 (e a0))
    rw [whittakerLinearForm_apply, (i2 a0 _).2.2, ← WK_pair_eq_WK_rt] at this
    exact this)
  have hl : ∀ y, ι a0 y = 0 → WhittakerValueFunctional hχ (ι a0) (cι a0) (g0.1, 1) y = 0 := fun y z => by rw [whittakerLinearForm_apply, z]; exact WK_map_zero _ _
  have hT := fun v => exists_local_intertwiner_comp_ne_zero ad ir un (π := π) (fun y => (i2 a0 y).1) (fun h y => (i2 a0 y).2.2 h) l0 hl v
  obtain ⟨uq, a1, a2, a3, a4, a5⟩ := stR hc h1 ad ir un hw l0 hT ψ.unram
  refine ⟨Y, _, _, τ, _, gen hc h1 ad ir un hw l0 hT, a1, a2, a3, a4, a5, fun φ s => ?_⟩
  obtain ⟨m', e', ι', j1, j2⟩ := D φ s
  have cι' : ∀ a y, Continuous (ι' a y) := fun a y => π.cont (j2 a y).1
  choose c hc' using fun (g : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n) a => uq _ (wh_Lf hχ (cι' a) (fun y => (j2 a y).1) (fun h y => (j2 a y).2.2 h) g)
  refine ⟨m', e', ι', c, j1, fun a j => ⟨(j2 a j).1, (j2 a j).2.1⟩, fun g a y h => ?_⟩
  rw [WK_pair_eq_WK_rt, ← (j2 a y).2.2 h]
  exact LinearMap.congr_fun (hc' g a) (τ h y)
end UnitaryWhittaker.GlobalInducedSections.F
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
variable {P : ∀ w : Ov v, Submodule ℂ (LocalGLFunctions n w)}
theorem fixed_line (h : ∀ w, IsRightInvariantSpace (P w)) (hs : ∀ w, ∀ W ∈ P w, FSmooth W) (Z0 : ∀ w : Ov v, LocalGLFunctions n w)
    (hZ : ∀ w, ∀ X ∈ P w, (∀ k ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) 0, rt k X = X) → ∀ g, X g = Z0 w g * X 1)
    {W} (hW : W ∈ PlaceTensorSpan P) (hK : ∀ j ∈ ProductCongruenceSubgroup n v 0, rt j W = W) (a) : W a = tensorOverPlaces Z0 a * W 1 := by
  have hR := rightInvariant_placeTensorSpan h
  have sY := smooth_rep hR fun W hW => fSmooth_of_mem_PV hs hW
  have hT : Eqv (fun w => (h w).rep) hR.rep (tensorOnSubspaces h) fun w => ins w := by
    intro x w k y
    apply Subtype.ext
    have e : ∀ y' : P w, (fun u => (Function.update x w y' u).1) = Function.update (fun u => (x u).1) w y'.1 :=
      fun y' => funext fun u => Function.apply_update (fun u (p : P u) => p.1) x w y' u
    simp only [tenP_coe_eq_tensorOverPlaces, IsRightInvariantSpace.rep_val, e, rightTranslate_placeInsertion_tensorOverPlaces]
  have hJ' : ∀ w : Ov v, ∀ k ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) 0, ins w k ∈ ProductCongruenceSubgroup n v 0 := fun w k hk => mem_productCongruenceSubgroup.2 fun u => by
    by_cases e : u = w
    · subst e; rwa [placeComponent_placeInsertion_self]
    · rw [placeComponent_placeInsertion_of_ne e]; exact one_mem _
  have hK' : ∀ j ∈ ProductCongruenceSubgroup n v 0, ∃ k : ∀ w : Ov v, GL (Fin n) (Fv E w.1), (∀ w, k w ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) 0) ∧
      ∀ y, hR.rep j (tensorOnSubspaces h y) = tensorOnSubspaces h fun w => (h w).rep (k w) (y w) := fun j hj =>
    ⟨fun w => gw w j, mem_productCongruenceSubgroup.1 hj, fun y => Subtype.ext (by simp only [IsRightInvariantSpace.rep_val, tenP_coe_eq_tensorOverPlaces, rt_tensorOverPlaces₃])⟩
  have m := fixed_span sY (isCompact_productCongruenceSubgroup 0) (fun w => smooth_rep (h w) (hs w))
    (fun w => principalCongruenceSubgroupGL_compact 0) hT hJ' hK' (mem_span_range_tenP h hW) (F := ⟨W, hW⟩)
    (fun j hj => Subtype.ext (hK j hj))
  refine Submodule.span_induction (p := fun F _ => F.1 a = tensorOverPlaces Z0 a * F.1 1) ?_ (by simp) (fun x y _ _ p q => ?_)
    (fun c x _ p => ?_) m
  · rintro _ ⟨x, hx, rfl⟩
    rw [tenP_coe_eq_tensorOverPlaces, tensorOverPlaces_one]
    simp only [tensorOverPlaces]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => hZ w _ (x w).2 (fun k hk => ?_) _
    exact congrArg Subtype.val (hx w k hk)
  · simp only [Submodule.coe_add, Pi.add_apply, p, q]; ring
  · simp only [Submodule.coe_smul, Pi.smul_apply, p, smul_eq_mul]; ring
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.GlobalInducedSections.F
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ UnitaryLift
open AutomorphicRepresentationsGL (Cusp)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift.Fl (LocalGLFunctions tensorOverPlaces_mem rt_tensorOverPlaces₃ tensorOverPlaces_one mem_productCongruenceSubgroup)
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {π : Cusp E (Fin n)}
abbrev Zs (E : Type) [Field E] [NumberField E] (n : ℕ) := ∀ w : Pl E, GL (Fin n) (Fv E w) → ℂ
abbrev pr (Z : Zs E n) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ℂ := ∏ᶠ w, Z w ((rpK E n).ev w h)
abbrev resT (Z : Zs E n) (v : V E) : ∀ w : Ov v, LocalGLFunctions n w := fun w => Z w.1
theorem gw_pLv_eq_ev (v : V E) (w : Ov v) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : gw w (pLv v h) = (rpK E n).ev w.1 h :=
  Units.ext (Matrix.ext fun i j => rfl)
theorem ev_V {p : Pl E → Prop} (h : ∀ᶠ w in cofinite, p w) : ∀ᶠ v : V E in cofinite, ∀ w : Ov v, p w.1 := by
  have hf := Filter.eventually_cofinite.1 h
  refine Filter.eventually_cofinite.2 ((hf.image orb).subset ?_)
  intro v hv
  simp only [mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, hw⟩ := hv
  exact ⟨w.1, hw, Pl.orb_eq w.2⟩
theorem sphL_tensorOverPlaces {v : V E} {X : ∀ w : Ov v, LocalGLFunctions n w} (h : ∀ w, Sph ((rpK E n).Kc w.1 0) (X w)) : IsNormalizedSphericalFunction (UnitaryLift.tensorOverPlaces X) :=
  ⟨by rw [tensorOverPlaces_one]; exact Finset.prod_eq_one fun w _ => (h w).1, fun k hk => by
    rw [rt_tensorOverPlaces₃]; congr 1; funext w
    refine (h w).2 _ ?_
    show gw w k ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) 0
    rw [principalCongruenceSubgroupGL_zero]; exact UnitaryLift.mem_semilocalIntegralGL_iff.1 hk w⟩
theorem sph_ev {v : V E} {W : FnL n v} (h : IsNormalizedSphericalFunction W) {k} (hk : k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v) : W k = 1 := by
  have := congrFun (h.2 k hk) 1
  simp only [rt, one_mul] at this
  rw [this, h.1]
theorem pLv_mem (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ∀ᶠ v : V E in cofinite, pLv v h ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v :=
  (ev_V ((rpK E n).ae h)).mono fun v e => UnitaryLift.mem_semilocalIntegralGL_iff.2 fun w => by
    rw [gw_pLv_eq_ev]
    have := e w
    rwa [show (rpK E n).Kc w.1 0 = IntegralGLSubgroup w.1 (Fin n) from principalCongruenceSubgroupGL_zero] at this
theorem pr_eq_PP_tensorOverPlaces {Z : Zs E n} (hZ : ∀ᶠ w in cofinite, Sph ((rpK E n).Kc w 0) (Z w)) :
    pr Z = PP (fun v => UnitaryLift.tensorOverPlaces (resT Z v)) := funext fun h => by
  have hF : (Function.mulSupport fun w => Z w ((rpK E n).ev w h)).Finite :=
    Filter.eventually_cofinite.1 ((rpK E n).ae_one hZ h)
  rw [pr, ← finprod_V _ hF]
  refine finprod_congr fun v => ?_
  simp only [UnitaryLift.tensorOverPlaces, gw_pLv_eq_ev]
theorem UV_false_eq_PV_Uw (v : V E) : UV ψ π false v = PlaceTensorSpan fun w : Ov v => LocalWhittakerSpan ψ π w.1 := by simp [UV]
theorem L1 {Z : Zs E n} (hZ : (rpK E n).Pure (LocalWhittakerSpan ψ π) Z) : IsRestrictedWhittakerFamily ψ π false (fun v => UnitaryLift.tensorOverPlaces (resT Z v)) :=
  ⟨fun v => by rw [UV_false_eq_PV_Uw]; exact tensorOverPlaces_mem fun w => hZ.1 w.1, (ev_V hZ.2).mono fun v e => sphL_tensorOverPlaces e⟩
theorem PP_update_eq_mul_finprod {W : ∀ v : V E, FnL n v} (a : V E) (U : FnL n a) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (hf : ∀ᶠ v in cofinite, W v (pLv v h) = 1) :
    PP (Function.update W a U) h = U (pLv a h) * ∏ᶠ (v) (_ : v ≠ a), W v (pLv v h) := by
  have fin : (Function.mulSupport fun v => Function.update W a U v (pLv v h)).Finite :=
    Filter.eventually_cofinite.1 ((hf.and (Filter.eventually_cofinite_ne a)).mono fun v e => by
      show Function.update W a U v (pLv v h) = 1
      rw [Function.update_of_ne e.2]; exact e.1)
  rw [PP, ← mul_finprod_cond_ne a fin, Function.update_self]
  congr 1
  exact finprod_congr fun v => finprod_congr fun hv => by rw [Function.update_of_ne hv]
abbrev PureWhittakerProductSpan (ψ : UnitaryLift.UnramifiedTraceCharacter E) (π : Cusp E (Fin n)) : Submodule ℂ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ) :=
  Submodule.span ℂ {P | ∃ Z, (rpK E n).Pure (LocalWhittakerSpan ψ π) Z ∧ P = pr Z}
theorem L2core (Z0 : Zs E n) (hZ0 : ∀ w, Z0 w ∈ LocalWhittakerSpan ψ π w) (S0 : Finset (V E))
    (hG : ∀ v ∉ S0, ∀ w : Ov v, Sph ((rpK E n).Kc w.1 0) (Z0 w.1)) (S : Finset (V E)) : ∀ W : ∀ v : V E, FnL n v, S ⊆ S0 →
    (∀ v ∈ S, W v ∈ PlaceTensorSpan fun w : Ov v => LocalWhittakerSpan ψ π w.1) →
    (∀ v ∉ S, ∃ X : ∀ w : Ov v, LocalGLFunctions n w, (∀ w, X w ∈ LocalWhittakerSpan ψ π w.1) ∧ W v = UnitaryLift.tensorOverPlaces X) →
    (∀ v ∉ S0, W v = UnitaryLift.tensorOverPlaces (resT Z0 v)) → PP W ∈ PureWhittakerProductSpan ψ π := by
  induction S using Finset.induction_on with
  | empty =>
    intro W _ _ h2 h3
    choose X hX eX using fun v => h2 v (Finset.notMem_empty v)
    let X' : ∀ v : V E, ∀ w : Ov v, LocalGLFunctions n w := fun v => if v ∈ S0 then X v else resT Z0 v
    have hX' : ∀ v w, X' v w ∈ LocalWhittakerSpan ψ π w.1 := fun v w => by
      by_cases o : v ∈ S0
      · simp only [X', if_pos o]; exact hX v w
      · simp only [X', if_neg o]; exact hZ0 _
    have eX' : ∀ v, W v = UnitaryLift.tensorOverPlaces (X' v) := fun v => by
      by_cases o : v ∈ S0
      · simp only [X', if_pos o]; exact eX v
      · simp only [X', if_neg o]; exact h3 v o
    let Z : Zs E n := fun w => X' (orb w) ⟨w, Pl.mem_orb w⟩
    have eZ : ∀ (v : V E) (w : Ov v), Z w.1 = X' v w := by
      rintro v ⟨w, hw⟩
      obtain rfl := Pl.orb_eq hw
      rfl
    have pz : (rpK E n).Pure (LocalWhittakerSpan ψ π) Z := ⟨fun w => hX' (orb w) ⟨w, Pl.mem_orb w⟩, by
      have e : ∀ᶠ w : Pl E in cofinite, orb w ∉ S0 := Filter.eventually_cofinite.2
        ((S0.biUnion fun v => v.1).finite_toSet.subset fun w hw => Finset.mem_biUnion.2 ⟨orb w, not_not.1 hw, Pl.mem_orb w⟩)
      refine e.mono fun w hw => ?_
      have : Z w = Z0 w := by simp only [Z, X', if_neg hw]
      rw [this]; exact hG _ hw ⟨w, Pl.mem_orb w⟩⟩
    have : PP W = pr Z := by
      rw [pr_eq_PP_tensorOverPlaces pz.2]; congr 1; funext v; rw [eX' v]; congr 1; funext w; exact (eZ v w).symm
    rw [this]; exact Submodule.subset_span ⟨Z, pz, rfl⟩
  | insert a S ha ih =>
    intro W hs h1 h2 h3
    have ha0 : a ∈ S0 := hs (Finset.mem_insert_self _ _)
    have hs' : S ⊆ S0 := (Finset.subset_insert _ _).trans hs
    have hone : ∀ h, ∀ᶠ v in cofinite, W v (pLv v h) = 1 := fun h =>
      ((pLv_mem h).and S0.eventually_cofinite_notMem).mono fun v e => by
        rw [h3 v e.2]; exact sph_ev (sphL_tensorOverPlaces (hG v e.2)) e.1
    let R : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ := fun h => ∏ᶠ (v) (_ : v ≠ a), W v (pLv v h)
    have key : ∀ U ∈ PlaceTensorSpan (fun w : Ov a => LocalWhittakerSpan ψ π w.1), (fun h => U (pLv a h) * R h) ∈ PureWhittakerProductSpan ψ π := fun U hU => by
      refine Submodule.span_induction (p := fun U _ => (fun h => U (pLv a h) * R h) ∈ PureWhittakerProductSpan ψ π) ?_ ?_
        (fun x y _ _ p q => ?_) (fun c x _ p => ?_) hU
      · rintro _ ⟨X, hX, rfl⟩
        have hone' : ∀ h, PP (Function.update W a (UnitaryLift.tensorOverPlaces X)) h = UnitaryLift.tensorOverPlaces X (pLv a h) * R h := fun h => PP_update_eq_mul_finprod a _ h (hone h)
        have := ih (Function.update W a (UnitaryLift.tensorOverPlaces X)) hs' (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
        · rwa [funext hone'] at this
        · rw [Function.update_of_ne (fun e : v = a => ha (e ▸ hv))]; exact h1 v (Finset.mem_insert_of_mem hv)
        · by_cases o : v = a
          · subst o; exact ⟨X, hX, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne o]; exact h2 v (by simp [o, hv])
        · rw [Function.update_of_ne (fun e : v = a => hv (e ▸ ha0))]; exact h3 v hv
      · have e : (fun h => (0 : FnL n a) (pLv a h) * R h) = 0 := funext fun h => by simp
        rw [e]; exact zero_mem _
      · have e : (fun h => (x + y) (pLv a h) * R h) = (fun h => x (pLv a h) * R h) + fun h => y (pLv a h) * R h :=
          funext fun h => add_mul _ _ _
        rw [e]; exact add_mem p q
      · have e : (fun h => (c • x) (pLv a h) * R h) = c • fun h => x (pLv a h) * R h := funext fun h => mul_assoc _ _ _
        rw [e]; exact Submodule.smul_mem _ c p
    have := key (W a) (h1 a (Finset.mem_insert_self _ _))
    have e : PP W = fun h => W a (pLv a h) * R h := funext fun h => by
      have := PP_update_eq_mul_finprod a (W a) h (hone h)
      rwa [Function.update_eq_self] at this
    rwa [e]
theorem L2 (hS : ∀ᶠ v in cofinite, SphOne (NN (E := E) n v) (ch ψ v) ((rpK E n).Kc v 0))
    (hM : ∀ v, IsWhittakerModel (NN n v) (ch ψ v) (LocalWhittakerSpan ψ π v)) (hE : ∀ᶠ v in cofinite, ∃ W ∈ LocalWhittakerSpan ψ π v, Sph ((rpK E n).Kc v 0) W)
    {W : ∀ v : V E, FnL n v} (hW : IsRestrictedWhittakerFamily ψ π false W) : PP W ∈ PureWhittakerProductSpan ψ π := by
  let Z0 : Zs E n := fun w => if h : ∃ X ∈ LocalWhittakerSpan ψ π w, Sph ((rpK E n).Kc w 0) X then h.choose else 0
  have z1 : ∀ w, Z0 w ∈ LocalWhittakerSpan ψ π w := fun w => by
    by_cases h : ∃ X ∈ LocalWhittakerSpan ψ π w, Sph ((rpK E n).Kc w 0) X
    · simp only [Z0, dif_pos h]; exact h.choose_spec.1
    · simp only [Z0, dif_neg h]; exact zero_mem _
  have z2 : ∀ᶠ w in cofinite, Sph ((rpK E n).Kc w 0) (Z0 w) ∧ SphOne (NN (E := E) n w) (ch ψ w) ((rpK E n).Kc w 0) :=
    (hE.and hS).mono fun w e => ⟨by simp only [Z0, dif_pos e.1]; exact e.1.choose_spec.2, e.2⟩
  have z3 := (ev_V z2).and hW.2
  have hS0 : ∀ v ∉ (Filter.eventually_cofinite.1 z3).toFinset, (∀ w : Ov v, Sph ((rpK E n).Kc w.1 0) (Z0 w.1) ∧
      SphOne (NN (E := E) n w.1) (ch ψ w.1) ((rpK E n).Kc w.1 0)) ∧ IsNormalizedSphericalFunction (W v) := fun v hv => by
    simpa only [Finite.mem_toFinset, mem_ofPred_eq, not_not] using hv
  have eqW : ∀ v ∉ (Filter.eventually_cofinite.1 z3).toFinset, W v = UnitaryLift.tensorOverPlaces (resT Z0 v) := fun v hv => funext fun a => by
    have := UnitaryLift.Fl.fixed_line (P := fun w : Ov v => LocalWhittakerSpan ψ π w.1) (fun w => rinv_Uw_place w.1) (fun w => (hM w.1).1.2.2.1) (resT Z0 v)
      (fun w X hX hf g => LocalHarmonicAnalysis.RestrictedProductData.line ((hS0 v hv).1 w).2 (hM w.1) (z1 w.1) ((hS0 v hv).1 w).1 hX hf g)
      (by simpa only [UV_false_eq_PV_Uw] using hW.1 v) (fun j hj => (hS0 v hv).2.2 j (UnitaryLift.mem_semilocalIntegralGL_iff.2 fun w => by
        have := mem_productCongruenceSubgroup.1 hj w
        rwa [principalCongruenceSubgroupGL_zero] at this)) a
    rw [this, (hS0 v hv).2.1, mul_one]
  exact L2core Z0 z1 _ (fun v hv w => ((hS0 v hv).1 w).1) _ W (Finset.Subset.refl _)
    (fun v _ => by simpa only [UV_false_eq_PV_Uw] using hW.1 v) (fun v hv => ⟨resT Z0 v, fun w => z1 _, eqW v hv⟩) eqW
end UnitaryWhittaker.GlobalInducedSections.F
end
end
section
open NumberField Matrix Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.GlobalInducedSections
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ UnitaryLift F
open AdelicSymplecticBasics (Pl Fv)
theorem flathE : WhittakerFlathTheorem := by
  intro E _ _ _ n ψ π hn hC hOK
  have hc : ∀ w, Continuous (ψ.loc w) := fun w => (hOK (orb w)).cont ⟨w, Pl.mem_orb w⟩
  have h1 : ∀ w, ψ.loc w ≠ 1 := fun w => (hOK (orb w)).ne ⟨w, Pl.mem_orb w⟩
  obtain ⟨Y, _, _, τ, l, p1, p2, p3, p4, p5, p6, p7⟩ := pack hc h1 hn ⟨0, rfl, hC⟩
  refine ⟨p1, fun φ hφ s g => ?_, fun φ hφ s W hW => ?_⟩
  · obtain ⟨m, e, ι, c, i1, i2, i3⟩ := p7 ⟨φ, hφ⟩ s
    have ct : ∀ a j, Continuous (ι a j) := fun a j => π.cont (i2 a j).1
    have wk : ∀ x, RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 φ x = ∑ a, RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 (ι a (e a)) x := fun x => by
      rw [← WK_finset_sum ψ.ps _ fun a => ct a _, i1]
    have e1 : (fun h => RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 φ (g.1, h)) = ∑ a, c g.1 a • fun h => l (τ h (e a)) := funext fun h => by
      rw [wk, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => i3 _ _ _ _
    rw [e1]
    refine sum_mem fun a _ => Submodule.smul_mem _ _ ?_
    refine (Submodule.span_le.2 ?_ : (rpK E n).Span (LocalWhittakerSpan ψ π) ≤ _) (p5 _)
    rintro _ ⟨Z, hZ, rfl⟩
    exact Submodule.subset_span ⟨_, F.L1 hZ, pr_eq_PP_tensorOverPlaces hZ.2⟩
  · obtain ⟨m, e, ι, c, i1, i2, i3⟩ := p7 ⟨φ, hφ⟩ s
    have ct : ∀ a j, Continuous (ι a j) := fun a j => π.cont (i2 a j).1
    have wk : ∀ x, RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 φ x = ∑ a, RankinSelbergTheory.PartialWhittakerCoefficient ψ.χ 1 (ι a (e a)) x := fun x => by
      rw [← WK_finset_sum ψ.ps _ fun a => ct a _, i1]
    obtain ⟨y, hy⟩ : ∃ y, ∀ h, l (τ h y) = PP W h := by
      refine Submodule.span_induction (p := fun F _ => ∃ y, ∀ h, l (τ h y) = F h) ?_ ⟨0, fun h => by simp⟩
        (fun a b _ _ p q => ?_) (fun z a _ p => ?_) (F.L2 p2 p3 p4 hW)
      · rintro _ ⟨Z, hZ, rfl⟩
        exact p6 Z hZ
      · obtain ⟨x, hx⟩ := p
        obtain ⟨y, hy⟩ := q
        exact ⟨x + y, fun h => by simp [hx, hy]⟩
      · obtain ⟨x, hx⟩ := p
        exact ⟨z • x, fun h => by simp [hx]⟩
    refine ⟨∑ a, ι a (l (e a) • y), sum_mem fun a _ => (i2 a _).1, sum_mem fun a _ => (i2 a _).2, fun g h => ?_⟩
    rw [WK_finset_sum ψ.ps _ fun a => ct a _, wk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [i3, i3, map_smul, map_smul, map_one, Module.End.one_apply, smul_eq_mul, hy]
    ring
end UnitaryWhittaker.GlobalInducedSections
end
end
