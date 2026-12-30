import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.Extension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.IntegralFunctionValue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (Pre0 SplitWeightOneHoms closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers (closedSurfaceTowers_Dim)
open AbsoluteGrothendieck.CrossedProductTowers (LogFormPullbackAt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N (RamifiedPretower closedSurfaceTowers_Om1)
theorem place_iff_algebraMap_mem_and_ne_top {k M : Type} [Field k] [IsAlgClosed k] [Field M] [Algebra k M] (V : ValuationSubring M) : IsPlaceTrivialOnConstants k V ↔ (∀ c, algebraMap k M c ∈ V) ∧ V ≠ ⊤ :=
  ⟨fun h => ⟨fun c => h.2 _ (isAlgebraic_algebraMap c), h.1⟩, fun h => ⟨h.2, fun x o => let ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral)); e ▸ h.1 c⟩⟩
theorem hf_up {k M N : Type} [Field k] [IsAlgClosed k] [Field M] [Algebra k M] [Field N] [Algebra k N] (i : M →ₐ[k] N) (a : i.toRingHom.IsIntegral) (u f : M) : IsRegularDifferential (Ω := k) (i u) (i f) ↔ IsRegularDifferential (Ω := k) u f := by
  have l : ∀ (W : ValuationSubring N) z, W.valuation (i z) < 1 ↔ (W.comap i.toRingHom).valuation z < 1 := fun W z => by
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀]; rfl
  have q : ∀ W : ValuationSubring N, IsPlaceTrivialOnConstants k W ↔ IsPlaceTrivialOnConstants k (W.comap i.toRingHom) := fun W => by
    rw [place_iff_algebraMap_mem_and_ne_top, place_iff_algebraMap_mem_and_ne_top]
    refine and_congr (forall_congr' fun c => by rw [← i.commutes]; rfl) (not_congr ⟨fun e => e ▸ rfl, fun e => eq_top_iff.2 fun z _ => ?_⟩)
    obtain ⟨P, m, o⟩ := a z
    let j : M →+* W := i.toRingHom.codRestrict W fun x => (e.ge trivial : x ∈ W.comap i.toRingHom)
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral W z from ⟨P.map j, m.map j, by rw [Polynomial.eval₂_map]; exact o⟩)
    exact y.2
  have r : ∀ W : ValuationSubring N, ((∀ c, W.valuation (i u - algebraMap k N c) < 1 → W.valuation (i f * (i u - algebraMap k N c)) < 1) ∧ (i u ∉ W → W.valuation (i f * i u) < 1)) ↔
      (∀ c, (W.comap i.toRingHom).valuation (u - algebraMap k M c) < 1 → (W.comap i.toRingHom).valuation (f * (u - algebraMap k M c)) < 1) ∧ (u ∉ W.comap i.toRingHom → (W.comap i.toRingHom).valuation (f * u) < 1) := fun W => by
    simp only [← l, map_mul i, map_sub i, i.commutes]; rfl
  refine ⟨fun h V v => ?_, fun h W w => (r W).2 (h _ ((q W).1 w))⟩
  obtain ⟨W, rfl⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension i.toRingHom V
  exact (r W).1 (h W ((q W).2 v))
theorem isRegularDifferential_of_differential_ne_zero {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    {u : M} (h : dx k M u ≠ 0) (g : M) : IsRegularDifferential (Ω := k) u (g / dx k M u) ↔ g ∈ WW (0 : Dv k M) := by
  obtain rfl | g0 := eq_or_ne g 0
  · exact iff_of_true (fun V _ => by simp) (.inl rfl)
  have s : ∀ (V : Place k M) c, ord V (u - algebraMap k M c) ≠ 0 → (V.1.valuation (g / dx k M u * (u - algebraMap k M c)) < 1 ↔ 0 ≤ formOrder₂ V g) := fun V c n => by
    have e := ((NodalCurveReduction.ord_and_residue_by_logDeriv V _ n).2 g).1 g0
    have z : u - algebraMap k M c ≠ 0 := fun z => h (by rw [sub_eq_zero.1 z, Derivation.map_algebraMap])
    rw [map_sub, Derivation.map_algebraMap, sub_zero, mul_div_assoc, mul_comm] at e
    rw [val_lt_one_iff, ← e, or_iff_right (mul_ne_zero (div_ne_zero g0 h) z)]
    omega
  have a : ∀ (V : Place k M) c, V.1.valuation (u - algebraMap k M c) < 1 → ord V (u - algebraMap k M c) ≠ 0 := fun V c o => by
    have := ((val_lt_one_iff V _).1 o).resolve_left fun z => h (by rw [sub_eq_zero.1 z, Derivation.map_algebraMap])
    omega
  have b : ∀ V : Place k M, u ∉ V.1 → (V.1.valuation (g / dx k M u * u) < 1 ↔ 0 ≤ formOrder₂ V g) := fun V o => by
    simpa only [map_zero, sub_zero] using s V 0 (by rw [map_zero, sub_zero]; exact fun e => o ((mem_iff_ord V u).2 e.ge))
  refine ⟨fun r => .inr fun V => ?_, fun w V v => ?_⟩
  · have := r V.1 ((place_iff_algebraMap_mem_and_ne_top _).2 V.2)
    by_cases m : u ∈ V.1
    · obtain ⟨c, o⟩ := exists_value_thm V m
      exact (s V c (a V c o)).1 (this.1 c o)
    · exact (b V m).1 (this.2 m)
  · have w := w.resolve_left g0 ⟨V, (place_iff_algebraMap_mem_and_ne_top _).1 v⟩
    exact ⟨fun c o => (s ⟨V, _⟩ c (a ⟨V, _⟩ c o)).2 w, fun o => (b ⟨V, _⟩ o).2 w⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedSurfaceGroupGalois.L0.Base p} {A : CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith X} (P : RamifiedPretower A) (hD : P.D = ⊤)
include hD
theorem hf_nat (j : P.KK ≃ₐ[Qb p] P.KK) (κ : X.F →* X.F) (kc : Continuous κ) (ha : ∀ d z, j (P.a (κ d) z) = P.a d (j z)) (Dx : Derivation (Qb p) P.KK P.KK) (hDx : Dx P.x = 1)
    {u g : P.KK} (hu : j u = u) (h0 : Dx u ≠ 0) {w} (o : P.IsSplitFormOfHom ⊤ w g) : P.IsSplitFormOfHom ⊤ (w ∘ κ) (j (g / Dx u) * Dx u) := by
  have := isAlgebraic_ratFunc_towerField P.toPre0
  have tx : Transcendental (Qb p) P.x := fun h => RatFunc.transcendental_X ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (Qb p) (RatFunc (Qb p)) P.KK) (RingHom.injective _)).1 h)
  let D' : Derivation (Qb p) P.KK P.KK := .mk' (j.symm.toLinearMap ∘ₗ Dx.toLinearMap ∘ₗ j.toLinearMap) fun a b => by simp
  have c : D' u - D' P.x • Dx u = 0 := derivation_eq_zero_of_transcendental_eq_zero SmoothCurveNoNode.TowerAssembly₂.trdeg_eq_one_of_isAlgebraic_ratFunc (D' - D' P.x • Dx) tx (by simp [hDx]) u
  have c : Dx u = Dx (j P.x) * j (Dx u) := by
    have c : j.symm (Dx (j u)) - j.symm (Dx (j P.x)) * Dx u = 0 := c
    simpa [hu, sub_eq_zero] using congrArg j c
  have n := mul_ne_zero_iff.1 (c ▸ h0)
  obtain ⟨h, c', R, o1, o2, H⟩ := o
  have H1 : LogFormPullbackAt p (j P.x) P.a (P.D ⊓ ⊤ : Subgroup X.F) c' (R ∘ κ) ![1] ![j g] := by
    intro n G io q L x0 F hL D h1 h2 h3 h4 ⟨T, hT, h5⟩
    obtain ⟨g1, g2⟩ := H n G (io.comp (j : P.KK →+* P.KK)) (κ ∘ q) L x0 F hL D (fun s => (congrArg io (j.commutes s)).trans (h1 s)) h2 h3 h4
      ⟨T, hT, fun σ hσ => ⟨⟨hD.ge trivial, trivial⟩, fun z => ((h5 σ hσ).2 _).trans (congrArg io (ha _ z).symm)⟩⟩
    exact ⟨g1, fun k => (g2 k).trans (by simp)⟩
  have H2 := CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerConjugation.om_logFormPullbackAt_cxT (closedSurfaceTowers_Pnt p) P.toPre0 _ Dx hDx n.1 _ _ _ _ _ H1
  rw [show (fun i => (![j g] : Fin 1 → P.KK) i * Dx (j P.x)) = ![j (g / Dx u) * Dx u] from funext fun i => by
    fin_cases i
    show j g * _ = j (g / Dx u) * Dx u
    rw [map_div₀, div_mul_eq_mul_div, eq_div_iff n.2, mul_assoc, ← c]] at H2
  exact ⟨h, c', R ∘ κ, fun i => ⟨(o1 i).1.comp kc.continuousOn fun _ _ => trivial, fun x _ y _ => (congrArg (R · i) (map_mul κ x y)).trans ((o1 i).2 _ trivial _ trivial)⟩, fun v _ => o2 _ trivial, H2⟩
theorem hf_pre (ur : ∀ (O : Place (Qb p) P.KK) d, P.SplitTowerMapsPlace d O O → d = 1) (gn : IsFunctionFieldOfGenus (Qb p) (P.M ⊤) X.g) {u : P.KK} (um : u ∈ P.M ⊤) (ut : Transcendental (Qb p) u) :
    ∃ ω : (X.F → ℂ_[p]) → P.KK, Set.BijOn ω (SplitWeightOneHoms A ⊤) {f | f ∈ P.M ⊤ ∧ IsRegularDifferential (Ω := Qb p) u f} ∧ ∀ w ∈ SplitWeightOneHoms A ⊤, (∀ c : Qb p, c • w ∈ SplitWeightOneHoms A ⊤ ∧ ω (c • w) = c • ω w) ∧
      ∀ (j : P.KK ≃ₐ[Qb p] P.KK) (κ : X.F →* X.F), Continuous κ → (∀ d z, j (P.a (κ d) z) = P.a d (j z)) → j u = u → w ∘ κ ∈ SplitWeightOneHoms A ⊤ → ω (w ∘ κ) = j (ω w) := by
  have hG := closedSurfaceTowers_Gal p
  have hO := closedSurfaceTowers_Om1 p
  have hI := (differential_forms_all_statements p).2.1
  have hV : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  obtain ⟨fd, ga, -, -, -, ge, -⟩ := hG X A P.toPre0 ⊤ hV
  obtain ⟨Dx, hDx, dM⟩ := (hO X A P ⊤ hV).2
  have := isAlgebraic_ratFunc_towerField P.toPre0
  have h0 : Dx u ≠ 0 := fun e => one_ne_zero (hDx.symm.trans (derivation_eq_zero_of_transcendental_eq_zero SmoothCurveNoNode.TowerAssembly₂.trdeg_eq_one_of_isAlgebraic_ratFunc Dx ut e _))
  have h1 : dx (Qb p) (P.M ⊤) ⟨u, um⟩ ≠ 0 := fun e => h0 ((dM ⟨u, um⟩).trans (congrArg _ e))
  have rg : ∀ g : P.M ⊤, IsRegularDifferential (Ω := Qb p) u (g / Dx u) ↔ g ∈ WW (0 : Dv (Qb p) (P.M ⊤)) := fun g => by
    rw [← isRegularDifferential_of_differential_ne_zero h1, ← hf_up (IsScalarTower.toAlgHom (Qb p) (P.M ⊤) P.KK) fun z => (ga.to_normal.isIntegral z), dM ⟨u, um⟩]; rfl
  have dm' : Dx u ∈ P.M ⊤ := dM ⟨u, um⟩ ▸ Subtype.mem _
  choose! g hg using fun w (hw : w ∈ SplitWeightOneHoms A ⊤) => exists_form_of_character hG hO P hV hw
  have ww : ∀ w ∈ SplitWeightOneHoms A ⊤, ∃ g0 ∈ WW (0 : Dv (Qb p) (P.M ⊤)), g0.1 = g w := fun w hw => by
    obtain ⟨g0, e, r⟩ := (((hO X A P ⊤ hV).1 w hw).2 _ (hg w hw)).2.1
    refine ⟨g0, or_iff_not_imp_left.2 fun n b => ?_, e⟩
    obtain ⟨O, o⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension (algebraMap (P.M ⊤) P.KK) b.1
    let O' : Place (Qb p) P.KK := ⟨O, fun c => (o.ge (b.2.1 c) :), fun t => b.2.2 (o ▸ t ▸ rfl)⟩
    obtain ⟨ν, v, -⟩ := (ge O').2
    obtain rfl := ur O' ν ((v.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).2
    exact ((r b O' 1 o v).1.resolve_left n).2 (by simpa using hw.2.1 1 trivial 1 trivial)
  have ad := fun w hw w' hw' s => om_add_mul hG hO P hV hw hw' (hg w hw) (hg w' hw') s
  refine ⟨fun w => g w / Dx u, ⟨fun w hw => ?_, fun w hw w' hw' e => ?_, fun f ⟨fm, fr⟩ => ?_⟩, fun w hw => ⟨fun c => ?_, fun j κ kc ha ju m => ?_⟩⟩
  · obtain ⟨g0, a, e⟩ := ww w hw
    exact ⟨div_mem (e ▸ g0.2) dm', show IsRegularDifferential u (g w / Dx u) from e ▸ (rg g0).2 a⟩
  · obtain ⟨a, b⟩ := ad w hw w' hw' (-1)
    rw [(div_left_inj' h0).1 e, map_neg (algebraMap _ P.KK), map_one, neg_one_mul, add_neg_cancel] at b
    exact funext fun v => by simpa [add_neg_eq_zero] using hI X A P ⊤ hV _ a b v ⟨hD.ge trivial, trivial⟩
  · obtain ⟨v, hv, vi⟩ := closedSurfaceTowers_Dim p X A ⊤ hV
    have hm := ClosedSurfaceTowers.TowerLevelForms.towerLevel_gV hV
    choose f0 f1 f2 using fun i => ww _ (hv.1 i)
    have sm := fun c => om_sum₂ hG hO P hV (hv.1 ⟨0, by omega⟩) hv.1 (fun i => hg _ (hv.1 i)) c Finset.univ
    have cs : ∀ c : _ → Qb p, ∑ i, algebraMap (Qb p) P.KK (c i) * g (v i) = (∑ i, c i • f0 i :) := fun c => by
      simp only [← f2, ← Algebra.smul_def, AddSubmonoidClass.coe_finsetSum]; rfl
    have li : LinearIndependent (Qb p) f0 := Fintype.linearIndependent_iff.2 fun c hc => congrFun (vi c fun x _ => hI X A P ⊤ hV _ (sm c).1 (by have := (sm c).2; rwa [cs, hc] at this) x ⟨hD.ge trivial, trivial⟩)
    have := (riemannRochTheorem_holds (Qb p) (P.M ⊤) 0).2.1
    have sp : Submodule.span (Qb p) (Set.range f0) = Submodule.span (Qb p) (WW (0 : Dv (Qb p) (P.M ⊤))) := Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.range_subset_iff.2 f1)) (by
      rw [finrank_span_eq_card li, Fintype.card_fin]
      have e : X.g = gen (Qb p) (P.M ⊤) := (((gn_holds₂ (Qb p) (P.M ⊤) (P.M ⊤) _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (.refl _) (.refl _) fun _ => rfl) _).1 gn
      refine Eq.trans ?_ e
      simp only [ClosedSurfaceTowers.gV, Subgroup.index_top] at hm ⊢
      omega)
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp.ge (Submodule.subset_span ((rg ⟨f * Dx u, mul_mem fm dm'⟩).1 (by rwa [mul_div_cancel_right₀ _ h0]))))
    exact ⟨_, (sm c).1, (div_eq_iff h0).2 ((om_unique hG hO P hV (sm c).1 (hg _ (sm c).1) (sm c).2).trans ((cs c).trans (congrArg Subtype.val e)))⟩
  · obtain ⟨a, b⟩ := ad w hw w hw (c - 1)
    rw [show (fun v => w v + algebraMap (Qb p) ℂ_[p] (c - 1) * w v) = c • w from funext fun v => by rw [Pi.smul_apply, Algebra.smul_def, map_sub, map_one]; ring] at a b
    refine ⟨a, ?_⟩
    show g _ / _ = c • (g w / _)
    rw [om_unique hG hO P hV a (hg _ a) b, Algebra.smul_def, map_sub, map_one]; ring
  · exact (div_eq_iff h0).2 (om_unique hG hO P hV m (hg _ m) (hf_nat P hD j κ kc ha Dx hDx ju h0 (hg w hw)))
omit hD
theorem exists_surface_quotient_maxProPUnramifiedKernel {p : ℕ} [Fact p.Prime] {K Ω V : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} (hC : Cv L ∅) (p2 : p ≠ 2) (ι' : Nonempty (algebraicClosure K Ω →+* Qb p))
    [AddCommGroup V] [Module ℚ_[p] V] (ι : V →ₗ[ℚ_[p]] Ge L → ℚ_[p]) (i1 : Function.Injective ι) (i2 : ∀ v, ι v ∈ PadicH1OfSubfield p L) (h3 : 3 ≤ Module.finrank ℚ_[p] V) :
    ∃ (S : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (h : Ge L →* S.Q), Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel L ∅ p := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨⟨g, _, _, _, rfl⟩, ha, -, -, ψ, S, -, c1, -, s1, s2⟩ := geometricGroup_comparison p K Ω L ∅ hC
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V o => (s1 V).1 o
  have := cof_cl _ Ω ha
  obtain ⟨-, ⟨E, _, _, _, _, _, _, π, hπ⟩, hP⟩ := CurveSurfaceGroup.curveGroupExists_holds p (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) Ω ∅
  obtain ⟨α, β, c, w⟩ := pk p _ _ Ω E _ ∅ ι' hπ
  obtain ⟨ρ, r1, s, k⟩ : ∃ ρ : Ge L →* E, Continuous ρ ∧ Function.Surjective ρ ∧ ∀ γ, γ ∈ (MaxProPUnramifiedKernel L ∅ p : Set (Ge L)) ↔ ρ γ = 1 :=
    ⟨π.comp ψ.symm.toMonoidHom, hπ.1.comp c1, hπ.2.1.comp ψ.symm.surjective, fun γ => by
      obtain ⟨γ, rfl⟩ := ψ.surjective γ
      exact (s2 γ).trans ((hπ.2.2 γ).symm.trans (Eq.congr_left (congrArg π (ψ.symm_apply_apply γ).symm)))⟩
  choose x hx using fun j => s (Sum.elim α β j)
  have q := bijOn_continuous_additive_comp_generators (R := ℚ_[p]) (c := c) w (hP E π hπ).1 r1 s k hx
  have d := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.funLeft ℚ_[p] ℚ_[p] x ∘ₗ ι) fun a b e => i1 (q.injOn (h1_mem.1 (i2 a)) (h1_mem.1 (i2 b)) e)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at d
  refine ⟨{ Q := E, g := _, a := α, b := β, odd := p2, pro := fun U => ?_, sf := ⟨by omega, (ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators α β c).symm.trans w.1, fun G _ _ o a b r => ?_⟩ }, ρ, r1, s, Subgroup.ext fun γ => (k γ).symm⟩
  · obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
    obtain ⟨e, he⟩ := (hP E π hπ).1 N.toSubgroup N.isOpen' N.isNormal'
    exact ((Nat.dvd_prime_pow Fact.out).1 (he ▸ Subgroup.index_dvd_of_le n)).imp fun _ => And.right
  · obtain ⟨t, ⟨k0, ka, kb, -⟩, hu⟩ := w.2 G o a b Fin.elim0 ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators a b _).trans r)
    exact ⟨t, ⟨k0, funext ka, funext kb⟩, fun t1 ⟨k0, ka, kb⟩ => hu t1 ⟨k0, congrFun ka, congrFun kb, fun c => c.elim0⟩⟩
theorem hf_tw {p : ℕ} [Fact p.Prime] (S : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) S.Q) (f : T.IsFreeOnPlacesWithGenus S.g) {u : T.KK} (y : T.KK) (um : ∀ d, T.af d u = u) (ut : Transcendental (Qb p) u) :
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (ρ : G1 →* MulAut S.Q) (r : G1 → RingAut T.KK) (W : Set (S.Q → ℂ_[p])) (ω : (S.Q → ℂ_[p]) → T.KK), IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧ (∀ σ : G1, T.LiesOverWithActionFixing σ.1 (r σ) (ρ σ) ∅ ∧ r σ u = u ∧ r σ y = y) ∧
      (∀ w, w ∈ W ↔ Continuous w ∧ (∀ a b, w (a * b) = w a + w b) ∧ ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : G1, σ.1 ∈ U → ∀ v, w (ρ σ v) = chi p σ * σ.1 • w v) ∧
      Set.BijOn ω W {f | (∀ d, T.af d f = f) ∧ IsRegularDifferential (Ω := Qb p) u f} ∧ ∀ w ∈ W, (∀ c : Qb p, c • w ∈ W ∧ ω (c • w) = c • ω w) ∧
      ∀ (j : T.KK ≃ₐ[Qb p] T.KK) (κ : S.Q →* S.Q), Continuous κ → (∀ d z, j (T.af (κ d) z) = T.af d (j z)) → j u = u → w ∘ κ ∈ W → ω (w ∘ κ) = j (ω w) := by
  classical
  have h := SurfaceActionWeightCriterion.sg_tp_generators S
  obtain ⟨st, B, hB⟩ := sta_holds p S.Q _ _ h T _ ⟨T, .id _ _, f, fun _ _ => rfl, rfl⟩
  obtain ⟨G1, H0, ρ1, ρ, r, -, ha, hs, h1, h2, -⟩ := sec_holds p S.Q _ _ h T (insert u (insert y B)) ⊤ st isOpen_univ
  have h4 := loc_chi ha hs fun σ _ τ κ o => (hB σ τ κ (liesOver_of_subset o fun _ m => by simp [m])).2
  obtain ⟨P, e, hD, he⟩ := tow_main (fam_base h h1 h2 h4) (fam_arith h h1 h2 h4 ha) T r (loc_sc hs (Finset.empty_subset _))
  have m : ∀ z, z ∈ P.M ⊤ ↔ ∀ d, T.af d (e z) = e z := fun z => ⟨fun o d => (he d z).symm.trans (congrArg e (o d ⟨hD.ge trivial, trivial⟩)), fun o d _ => e.injective ((he d z).trans (o d))⟩
  have m' : ∀ z, z ∈ P.M ⊤ ↔ e z ∈ fx (Qb p) T.af ⊤ := fun z => (m z).trans (by simp [(ga_holds₂ (Qb p) S.Q T).1 ⊤])
  let i : P.M ⊤ →+* fx (Qb p) T.af ⊤ := (e.toRingEquiv.toRingHom.comp (algebraMap (P.M ⊤) P.KK)).codRestrict _ fun z => (m' z).1 z.2
  have ib : Function.Bijective i := ⟨i.injective, fun z => ⟨⟨e.symm z, (m' _).2 (by simp)⟩, Subtype.ext (e.apply_symm_apply _)⟩⟩
  obtain ⟨u, rfl⟩ := e.surjective u
  obtain ⟨ω, b, n⟩ := hf_pre P hD (fun O d o => by
      obtain ⟨O', k⟩ := TowerLevels₃.exists_place_comap_of_semilinear_equiv (.refl _) e.symm.toRingEquiv e.symm.commutes O
      refine f.2 O' d fun z => ?_
      obtain ⟨z, rfl⟩ := e.surjective z
      rw [← he, k, k]
      simpa using o.2 z)
    (TowerLevels₃.genus_transport_constants (RingEquiv.refl _).symm (RingEquiv.ofBijective i ib).symm (TowerLevels₃.symm_algebraMap_of_semilinear_equiv _ _ fun c => Subtype.ext (e.commutes c)) f.1) ((m u).2 um) fun a => ut (a.algHom e.toAlgHom)
  have up := hf_up e.toAlgHom (RingHom.isIntegral_of_surjective _ e.surjective) u
  refine ⟨G1, ρ1, r, _, e ∘ ω, ha.1, fun σ => ⟨liesOver_of_subset (hs.1 σ) (Finset.empty_subset _), (hs.1 σ).2.2 _ (by simp), (hs.1 σ).2.2 _ (by simp)⟩, fun w => ?_,
    Set.BijOn.comp ⟨fun z o => ⟨(m z).1 o.1, (up z).2 o.2⟩, e.injective.injOn, fun z o => ?_⟩ b, fun w hw => ⟨fun c => ⟨((n w hw).1 c).1, (congrArg e ((n w hw).1 c).2).trans (map_smul e _ _)⟩, fun j κ kc a ju o => ?_⟩⟩
  · exact ⟨fun ⟨a, b, U, c, d⟩ => ⟨continuousOn_univ.1 a, fun x y => b x trivial y trivial, U, c, fun σ s v => (d σ s v trivial).2⟩,
      fun ⟨a, b, U, c, d⟩ => ⟨a.continuousOn, fun x _ y _ => b x y, U, c, fun σ s v _ => ⟨trivial, d σ s v⟩⟩⟩
  · obtain ⟨z, rfl⟩ := e.surjective z
    exact ⟨z, ⟨(m z).2 o.1, (up z).1 o.2⟩, rfl⟩
  · exact (congrArg e ((n w hw).2 (e.trans (j.trans e.symm)) κ kc (fun d z => e.injective (by simp [he, a])) (by simp [ju]) o)).trans (by simp)
end ProPGrothendieck.AbsoluteGenusZero.N
