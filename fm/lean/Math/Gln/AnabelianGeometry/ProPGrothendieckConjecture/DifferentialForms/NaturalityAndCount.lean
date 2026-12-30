import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.SpanningForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.FullTowerNoNode

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (GaloisSemidirectProduct Pre0 SplitWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers (Spn DimensionStatement closedSurfaceTowers_Dim)
open AbsoluteGrothendieck.ClosedSurfaceTowers (gV Ind)
open AbsoluteGrothendieck.CrossedProductTowers (LogFormPullbackAt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N (RamifiedPretower Pts1 DifferentialOfCharacter)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA (towerAction_eq_act_of_inl_mem₂ splitGeometricRingAut_apply splitGeometricRingAut)
open AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters (fxI le_of_independent_combinations additiveOn_pow le_of_index_le)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂ (invariant_class_extends_to_zpowers_sup)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerRegularForms (weightOne_mem_congr differential_of_eqOn)
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem isAlgebraic_of_trdeg_one_of_transcendental_mem {k K : Type} [Field k] [Field K] [Algebra k K] (h1 : Algebra.trdeg k K = 1) (E : IntermediateField k K)
    {y : K} (hy : Transcendental k y) (h0 : y ∈ E) (x : K) : IsAlgebraic E x := by
  have hb : IsTranscendenceBasis k ![y] :=
    (algebraicIndependent_iff_transcendental.2 hy).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h1])
  have hle : Algebra.adjoin k (Set.range ![y]) ≤ E.toSubalgebra := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact h0)
  exact (hb.isAlgebraic.1 x).tower_top_of_subalgebra_le hle

theorem derivation_eq_zero_of_transcendental_eq_zero {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] (h1 : Algebra.trdeg k K = 1) (D : Derivation k K K)
    {y : K} (hy : Transcendental k y) (h0 : D y = 0) (x : K) : D x = 0 := by
  let E : IntermediateField k K :=
    { carrier := {z | D z = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D _ = 0 by rw [D.leibniz, ha, hb]; simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D _ = 0 by rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun c => D.map_algebraMap c
      inv_mem' := fun a (ha : D a = 0) => show D _ = 0 by rw [D.leibniz_inv, ha, smul_zero] }
  have hx : IsAlgebraic E x := isAlgebraic_of_trdeg_one_of_transcendental_mem h1 E hy h0 x
  let l : K →ₗ[E] K := ⟨⟨D, D.map_add⟩, fun c z => show D (c * z) = c * D z by
    rw [D.leibniz, show D (c : K) = 0 from c.2]; simp⟩
  let D' : Derivation E K K := Derivation.mk' l fun a b => D.leibniz a b
  have : CharZero E := algebraRat.charZero _
  have h2 := D'.map_aeval (minpoly E x) x
  rw [minpoly.aeval, map_zero] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval E x))

theorem isAlgebraic_ratFunc_towerField (T : Pre0 A) : Algebra.IsAlgebraic (RatFunc (Qb p)) T.KK := ⟨fun z => by
  obtain ⟨V, h1, h2⟩ := (closedSurfaceTowers_Gal p X A T ⊤ isOpen_univ).2.2.2.2.1 z
  have := (closedSurfaceTowers_Gal p X A T V h1).1
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨z, h2⟩ : T.M V))⟩

theorem nat_of (hO : DifferentialOfCharacter p) : FormMapNatural p := by
  intro X A P P' j V hD hD' ha hV
  have hG := closedSurfaceTowers_Gal p
  have := (hG X A P'.toPre0 V hV).1
  obtain ⟨Dx, hDx, -⟩ := (hO X A P' V hV).2
  have := isAlgebraic_ratFunc_towerField P'.toPre0
  have hu : Dx (j P.x) ≠ 0 := fun h0 => one_ne_zero (hDx.symm.trans (derivation_eq_zero_of_transcendental_eq_zero AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂.trdeg_eq_one_of_isAlgebraic_ratFunc Dx (fun h =>
    RatFunc.transcendental_X ((isAlgebraic_algHom_iff (j.comp (IsScalarTower.toAlgHom (Qb p) (RatFunc (Qb p)) P.KK))
      (RingHom.injective _)).1 h)) h0 _))
  have key : ∀ w g, P.IsSplitFormOfHom V w g → P'.IsSplitFormOfHom V w (j g * Dx (j P.x)) := by
    rintro w g ⟨h, c, R, o1, o2, H⟩
    have H1 : LogFormPullbackAt p (j P.x) P'.a (P'.D ⊓ V : Subgroup X.F) c R ![1] ![j g] := by
      intro n G io q L x0 F hL D h1 h2 h3 h4 h5
      obtain ⟨T, hT, h5⟩ := h5
      obtain ⟨g1, g2⟩ := H n G (io.comp (j : P.KK →+* P'.KK)) q L x0 F hL D
        (fun s => (congrArg io (j.commutes s)).trans (h1 s)) h2 h3 h4
        ⟨T, hT, fun σ hσ => ⟨⟨hD.ge trivial, (h5 σ hσ).1.2⟩, fun z => ((h5 σ hσ).2 _).trans (congrArg io (ha _ z).symm)⟩⟩
      exact ⟨g1, fun k => by rw [g2 k]; simp⟩
    have H2 := AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerConjugation.om_logFormPullbackAt_cxT (closedSurfaceTowers_Pnt p) P'.toPre0 _ Dx hDx hu _ _ _ _ _ H1
    rw [show (fun i => (![j g] : Fin 1 → P'.KK) i * Dx (j P.x)) = ![j g * Dx (j P.x)] from
      funext fun i => by fin_cases i; rfl] at H2
    exact ⟨h, c, R, o1, o2, H2⟩
  rw [Pre0.SplitFormRatioField, adjoin_map]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, key w g hg⟩, _, ⟨w', hw', key w' g' hg'⟩, by rw [map_div₀, mul_div_mul_right _ _ hu]⟩
  · rintro ⟨f, ⟨w, hw, hf⟩, f', ⟨w', hw', hf'⟩, rfl⟩
    obtain ⟨g, hg⟩ := exists_form_of_character hG hO P hV hw
    obtain ⟨g', hg'⟩ := exists_form_of_character hG hO P hV hw'
    refine ⟨_, ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩, ?_⟩
    rw [om_unique hG hO P' hV hw hf (key w g hg), om_unique hG hO P' hV hw' hf' (key w' g' hg'), map_div₀,
      mul_div_mul_right _ _ hu]

open AbsoluteGrothendieck.TowerFormsPoints (HyperplanePointSet orbitCountBound_holds₅)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms (div_mem_adjoin_ratios proportional_sum towerLevel_gV)
theorem sysDeg_add_two_le_two_mul (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (Ω : Type) [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (n m : ℕ) (g : Fin n → M) (θ : Fin n → Ω) (f : Fin m → M)
    (Y : Finset (Fin n → Ω)) (hθ : AlgebraicIndependent k θ) (hm : 2 ≤ m) (hf : LinearIndependent k f)
    (hs : Submodule.span k (Set.range f) = Submodule.span k (Set.range g))
    (hadj : IntermediateField.adjoin k {z : M | ∃ i j : Fin m, z = f i / f j} = ⊤) (hY : Y.card + 2 ≤ 2 * m)
    (hz : ∀ φ ∈ HyperplanePointSet k g θ, ∃ y ∈ Y, ∃ la : Ω, ∀ j, φ (g j) = la * y j) :
    FunctionFieldAdelesRiemannRoch.sysDeg k f + 2 ≤ 2 * m := by
  classical
  obtain ⟨hfin, hcard, -⟩ := orbitCountBound_holds₅ k M Ω n m g θ f hθ hf (by omega) hs
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  choose! r r1 la r2 using hz
  have hc : ∀ i, ∃ c : Fin n → k, ∑ j, algebraMap k M (c j) * g j = f i := fun i => by
    have a1 : f i ∈ Submodule.span k (Set.range g) := hs ▸ Submodule.subset_span ⟨i, rfl⟩
    simpa only [Algebra.smul_def] using (Submodule.mem_span_range_iff_exists_fun k).mp a1
  choose c hc using hc
  have hla : ∀ φ ∈ HyperplanePointSet k g θ, la φ ≠ 0 := fun φ hφ h0 => by
    refine hf.ne_zero ⟨0, by omega⟩ ?_
    rw [← hc]
    refine Finset.sum_eq_zero fun j _ => ?_
    have a1 := r2 φ hφ j
    rw [h0, zero_mul, map_eq_zero] at a1
    rw [a1, mul_zero]
  have hinj : Set.InjOn r (hfin.toFinset : Set (M →ₐ[k] Ω)) := fun φ hφ φ' hφ' e => by
    have hφ := hfin.mem_toFinset.mp hφ
    have hφ' := hfin.mem_toFinset.mp hφ'
    have a1 : ∀ i, φ (f i) = la φ / la φ' * φ' (f i) := fun i => by
      have a2 := proportional_sum g g φ φ' _ _ _ (r2 φ hφ) (e ▸ r2 φ' hφ') (c i)
      rw [hc] at a2
      rw [div_mul_eq_mul_div, eq_div_iff (hla φ' hφ'), mul_comm, a2]
    let S : IntermediateField k M :=
      (RingHom.eqLocusField (φ : M →+* Ω) (φ' : M →+* Ω)).toIntermediateField
        fun s => (φ.commutes s).trans (φ'.commutes s).symm
    have hS : ⊤ ≤ S := by
      rw [← hadj]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z ⟨i, j, rfl⟩
      change φ (f i / f j) = φ' (f i / f j)
      rw [map_div₀, map_div₀, a1, a1, mul_div_mul_left _ _ (div_ne_zero (hla φ hφ) (hla φ' hφ'))]
    exact AlgHom.ext fun a => hS (IntermediateField.mem_top (x := a))
  have hsub : hfin.toFinset.image r ⊆ Y := fun y hy => by
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hy
    exact r1 φ (hfin.mem_toFinset.mp hφ)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_of_injOn hinj
  omega

theorem genus_le_of_few_hyperplane_points {k K Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {n m n0 : ℕ} (g : Fin n → K) (θ : Fin n → Ω) (f : Fin m → K) (Y : Finset (Fin n → Ω)) (E : IntermediateField k K)
    [Algebra.IsAlgebraic E K] (hθ : AlgebraicIndependent k θ) (hm : 2 ≤ m) (hf : LinearIndependent k f)
    (hs : Submodule.span k (Set.range f) = Submodule.span k (Set.range g))
    (hE : E = adjoin k {z : K | ∃ i j : Fin m, z = f i / f j}) (hY : Y.card + 2 ≤ 2 * m) (hG : IsFunctionFieldOfGenus k E n0)
    (hz : ∀ φ : K →ₐ[k] Ω, ∑ j, θ j * φ (g j) = 0 → ∃ y ∈ Y, ∃ la : Ω, ∀ j, φ (g j) = la * y j) : n0 ≤ m := by
  let i0 : Fin m := ⟨0, by omega⟩
  have h0 := hf.ne_zero i0
  have hm' : ∀ u ∈ Submodule.span k (Set.range f), u / f i0 ∈ E := fun u hu =>
    hE ▸ div_mem_adjoin_ratios f i0 h0 hu (Submodule.subset_span ⟨i0, rfl⟩)
  let F : Fin m → E := fun i => ⟨_, hm' (f i) (Submodule.subset_span ⟨i, rfl⟩)⟩
  let G : Fin n → E := fun j => ⟨_, hm' (g j) (hs ▸ Submodule.subset_span ⟨j, rfl⟩)⟩
  let L : E →ₗ[k] K := (LinearMap.mulRight k (f i0)).comp E.val.toLinearMap
  have hL : Function.Injective L := fun a b e => Subtype.ext (mul_right_cancel₀ h0 e)
  have e1 : L ∘ F = f := funext fun i => div_mul_cancel₀ _ h0
  have e2 : L ∘ G = g := funext fun i => div_mul_cancel₀ _ h0
  have hF : LinearIndependent k F := LinearIndependent.of_comp L (e1.symm ▸ hf)
  have hS : Submodule.span k (Set.range F) = Submodule.span k (Set.range G) := Submodule.map_injective_of_injective hL (by
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp, e1, e2, hs])
  have hadj : adjoin k {z : E | ∃ i j : Fin m, z = F i / F j} = ⊤ := by
    have a1 : adjoin k {z : K | ∃ i j : Fin m, z = f i / f j} ≤ (adjoin k {z : E | ∃ i j : Fin m, z = F i / F j}).map E.val := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, j, rfl⟩
      exact ⟨F i / F j, subset_adjoin _ _ ⟨i, j, rfl⟩, div_div_div_cancel_right₀ h0 _ _⟩
    refine top_le_iff.1 fun z _ => ?_
    obtain ⟨z', h1, h2⟩ := a1 (hE.le z.2)
    obtain rfl : z' = z := Subtype.ext h2
    exact h1
  refine clf_holds₂ k E n0 m F hG hm hF hadj ?_
  obtain ⟨i1, i2, i3, -⟩ := hG
  refine sysDeg_add_two_le_two_mul k E Ω n m G θ F Y hθ hm hF hS hadj hY fun φ hφ => ?_
  obtain ⟨io, hio⟩ : ∃ io : K →ₐ[k] Ω, ∀ z : E, io z = φ z := by
    let _ : Algebra E Ω := (φ : E →+* Ω).toAlgebra
    let j : K →ₐ[E] Ω := IsAlgClosed.lift
    exact ⟨⟨j, fun s => (j.commutes (algebraMap k E s)).trans (φ.commutes s)⟩, fun z => j.commutes z⟩
  have h3 : ∀ j, φ (G j) = io (g j) / io (f i0) := fun j => by rw [← hio, ← map_div₀]
  have h4 : io (f i0) ≠ 0 := (map_ne_zero io).2 h0
  obtain ⟨y, hy, la, h5⟩ := hz io (by
    have h6 : ∑ j, θ j * φ (G j) = 0 := hφ
    simp only [h3, ← mul_div_assoc, ← Finset.sum_div] at h6
    exact (div_eq_zero_iff.1 h6).resolve_right h4)
  exact ⟨y, hy, la / io (f i0), fun j => by rw [h3, h5]; ring⟩

theorem cnt_of (hO : DifferentialOfCharacter p) (hI : FormMapInjective p) : FormDimensionCount p := by
  intro X A T V hP hD hV hN
  have hG := closedSurfaceTowers_Gal p
  obtain ⟨m, w, Ω, _, _, _, _, θ, Y, hS, hθ, hY, hz⟩ := hP V hV hN
  have := (hG X A T.toPre0 V hV).1
  have hm := towerLevel_gV hV
  obtain ⟨u, hu, hui⟩ := closedSurfaceTowers_Dim p X A V hV
  choose f hf using fun i => exists_form_of_character hG hO T hV (hu.1 i)
  choose g hg using fun j => exists_form_of_character hG hO T hV (hS.1 j)
  have hfi : LinearIndependent (Qb p) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Algebra.smul_def] at hc
    obtain ⟨a2, a3⟩ := om_sum₂ hG hO T hV (hu.1 ⟨0, by omega⟩) hu.1 hf c Finset.univ
    rw [hc] at a3
    exact congrFun (hui c fun v hv => hI X A T V hV _ a2 a3 v ⟨hD.ge trivial, hv⟩)
  have hsp : ∀ {n : ℕ} {w' : Fin n → X.F → ℂ_[p]} {g' : Fin n → T.KK}, Spn A V w' →
      (∀ j, T.IsSplitFormOfHom V (w' j) (g' j)) → ∀ z ∈ T.Frm V, z ∈ Submodule.span (Qb p) (Set.range g') := by
    rintro n w' g' h1 h2 z ⟨v, hv, hz⟩
    obtain ⟨c, hc⟩ := h1.2 v hv
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c, ?_⟩
    simp only [Algebra.smul_def]
    exact (om_eq_sum_of_spanning hG hO T hV h1.1 h2 hv hz hc).symm
  have hs : Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact hsp hS hg _ ⟨_, hu.1 i, hf i⟩
    · rintro _ ⟨j, rfl⟩
      exact hsp hu hf _ ⟨_, hS.1 j, hg j⟩
  let i0 : Fin (gV X V) := ⟨0, by omega⟩
  let i1 : Fin (gV X V) := ⟨1, by omega⟩
  have h0 := hfi.ne_zero i0
  have hE : T.SplitFormRatioField V = adjoin (Qb p) {z | ∃ i j, z = f i / f j} := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ ?_)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact div_mem_adjoin_ratios f i0 h0 (hsp hu hf _ ha) (hsp hu hf _ hb)
    · rintro _ ⟨i, j, rfl⟩
      exact ⟨_, ⟨_, hu.1 i, hf i⟩, _, ⟨_, hu.1 j, hf j⟩, rfl⟩
  have hy : f i1 / f i0 ∈ T.SplitFormRatioField V := hE.ge (subset_adjoin _ _ ⟨i1, i0, rfl⟩)
  have hc : ∀ c, algebraMap (Qb p) T.KK c ≠ f i1 / f i0 := fun c e => by
    have h1 : (1 : Qb p) • f i1 = c • f i0 := by rw [one_smul, Algebra.smul_def, e, div_mul_cancel₀ _ h0]
    have h2 := hfi.eq_of_smul_apply_eq_smul_apply 1 c i1 i0 one_ne_zero h1
    exact one_ne_zero (congrArg Fin.val h2)
  have ht : Transcendental (Qb p) (f i1 / f i0) := fun h => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    exact hc c e
  have := isAlgebraic_ratFunc_towerField T.toPre0
  have : Algebra.IsAlgebraic (T.SplitFormRatioField V) T.KK := ⟨isAlgebraic_of_trdeg_one_of_transcendental_mem AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂.trdeg_eq_one_of_isAlgebraic_ratFunc _ ht hy⟩
  let j : T.SplitFormRatioField V →ₐ[Qb p] T.M V := ⟨(T.SplitFormRatioField V).val.toRingHom.codRestrict (T.M V) fun z => mem_M_of_mem_KY hG hO T hV z z.2, fun _ => rfl⟩
  obtain ⟨n, -, hn, -⟩ := (gn_holds₂ (Qb p) (T.M V) (T.SplitFormRatioField V) _ ⟨_, inferInstance, inferInstance, rfl⟩).2 j fun e => by
    obtain ⟨c, e1⟩ := IntermediateField.mem_bot.1 (e.le ⟨⟨_, hy⟩, rfl⟩)
    exact hc c (congrArg Subtype.val e1)
  refine ⟨n, genus_le_of_few_hyperplane_points g θ f Y _ hθ hm hfi hs hE hY hn fun φ h => hz T g φ hg (fun e => h0 ?_) h, hn⟩
  have a1 : f i0 ∈ Submodule.span (Qb p) (Set.range g) := hs ▸ Submodule.subset_span ⟨_, rfl⟩
  refine (Submodule.span_eq_bot.2 ?_).le a1
  rintro _ ⟨j, rfl⟩
  exact congrFun e j
end ProPGrothendieck
