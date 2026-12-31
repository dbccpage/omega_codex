import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.FormPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses


section

namespace AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem extendedAction_eq_act_of_mem_geomGroup_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (h : d ∈ T.D) (z : T.KK) : T.a d z = T.act ⟨CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d, h⟩ z := by
  have h' : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d ∈ T.E := h
  simp only [Pre0AtEveryPrime.a, dif_pos h']

theorem act_algebraMap_of_right_eq_one_atEveryPrime (T : Pre0AtEveryPrime A) (e : T.E) (he : (e : CrossedProductGroupAtEveryPrime A).right = 1) (s : Qb p) :
    T.act e (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [T.semi, he]
  rfl

theorem exists_place_fixedField_below_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (O : Place (Qb p) T.KK) : ∃ b : Place (Qb p) (T.M V), O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨t, ht, ht0, ht1, -⟩ := ((hg X A T V hV).2.2.2.2.2.1 O).1
  refine ⟨⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => ?_, fun h => ?_⟩, rfl⟩
  · exact O.2.1 c
  · have h1 : (⟨t, ht⟩⁻¹ : T.M V) ∈ O.1.comap (algebraMap (T.M V) T.KK) := h ▸ trivial
    rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₅ O.1 t).mp ht1 with h2 | h2
    · exact ht0 h2
    · exact h2 h1

theorem exists_embeddings_tendsto_place_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (hl : LimitProperties) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (O : Place (Qb p) T.KK) {n : ℕ} (G : GaussField₂ p n) (𝒰 : Ultrafilter ℕ) (φ : ℕ → (T.M V →+* G.CC))
    (hφ : ∀ N s, φ N (algebraMap (Qb p) (T.M V) s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hb : ∀ a : T.M V, O.1.valuation (a : T.KK) < 1 ↔ Tendsto (fun N => ‖φ N a‖) 𝒰 (𝓝 0)) :
    ∃ io : ℕ → (T.KK →+* G.CC), (∀ N, IsEmbeddingOverPadicClosure₃AtEveryPrime T G (io N) ∧ ∀ a : T.M V, io N a = φ N a) ∧
      ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) 𝒰 (𝓝 0) := by
  obtain ⟨-, hG, -, -, -, hpar, hmv, -⟩ := hg X A T V hV
  have hext : ∀ N, ∃ j : T.KK →+* G.CC, ∀ a : T.M V, j a = φ N a := by
    intro N
    letI : Algebra (T.M V) G.CC := (φ N).toAlgebra
    let j : T.KK →ₐ[T.M V] G.CC := IsAlgClosed.lift
    exact ⟨j, fun a => j.commutes a⟩
  choose j hj using hext
  have hjK : ∀ N s, j N (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s) := fun N s => by
    rw [← hφ N s, ← hj]
    rfl
  obtain ⟨O', hO'⟩ := hl T.KK G.CC j 𝒰
  have hval : ∀ a ∈ T.M V, O.1.valuation a < 1 ↔ O'.valuation a < 1 := fun a ha => by
    rw [(hO' a).2]
    have := hb ⟨a, ha⟩
    simp only [← hj] at this
    exact this
  obtain ⟨t, ht, ht0, ht1, -⟩ := (hpar O).1
  let O2 : Place (Qb p) T.KK := ⟨O', fun c => (hO' _).1.mpr ⟨‖G.io (algebraMap (Qb p) ℂ_[p] c)‖,
    Eventually.of_forall fun N => by rw [hjK]⟩, fun h => by
      rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₅ O' t).mp ((hval t ht).mp ht1) with h2 | h2
      · exact ht0 h2
      · exact h2 (h ▸ trivial)⟩
  obtain ⟨d, hdV, hdD, hd⟩ := (hmv O O2).mp fun a ha =>
    mem_iff_map_mem_of_valuation_inv_lt_one_iff O.1 O' (RingHom.id _) a (hval _ ((T.M V).inv_mem ha))
  refine ⟨fun N => (j N).comp (T.act ⟨CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d, hdD⟩ : T.KK ≃+* T.KK).toRingHom, fun N => ⟨fun s => ?_,
    fun a => ?_⟩, fun a => ?_⟩
  · change j N (T.act _ _) = _
    rw [act_algebraMap_of_right_eq_one_atEveryPrime T _ rfl, hjK]
  · change j N (T.act _ _) = _
    rw [← extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T hdD, a.2 d ⟨hdD, hdV⟩, hj]
  · change _ ↔ Tendsto (fun N => ‖j N (T.act _ a)‖) _ _
    rw [← (hO' _).2]
    refine valuation_lt_one_iff_map_of_inv_mem_iff O.1 O' (T.act ⟨CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl d, hdD⟩ : T.KK ≃+* T.KK).toRingHom a ?_
    rw [hd, extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T hdD]
    rfl

theorem exists_limit_element_fixing_place_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK)
    {CC : Type} [NormedField CC] (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* CC))
    (hio : ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) 𝒰 (𝓝 0)) (σ : CC → CC) (hσ : ∀ a, ‖σ a‖ = ‖a‖)
    (u : A.G1) (e : ℕ → T.E) (he : ∀ᶠ N in (𝒰 : Filter ℕ), (e N : CrossedProductGroupAtEveryPrime A).left ∈ V ∧ (e N : CrossedProductGroupAtEveryPrime A).right = u ∧
      ∀ a, σ (io N a) = io N (T.act (e N) a)) :
    ∃ e0 : T.E, (e0 : CrossedProductGroupAtEveryPrime A).left ∈ V ∧ (e0 : CrossedProductGroupAtEveryPrime A).right = u ∧
      Tendsto (fun N => (e N : CrossedProductGroupAtEveryPrime A).left) 𝒰 (𝓝 (e0 : CrossedProductGroupAtEveryPrime A).left) ∧ ∀ a, a ∈ O.1 ↔ T.act e0 a ∈ O.1 := by
  obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds' (𝒰.map fun N => (e N : CrossedProductGroupAtEveryPrime A).left) Filter.univ_mem
  have hc' : Tendsto (fun N => (e N : CrossedProductGroupAtEveryPrime A).left) 𝒰 (𝓝 c) := hc
  obtain ⟨N0, -, hN0, -⟩ := he.exists
  have hform : ∀ N, (e N : CrossedProductGroupAtEveryPrime A).right = u → (e N : CrossedProductGroupAtEveryPrime A) =
      CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((e N : CrossedProductGroupAtEveryPrime A).left * ((e N0 : CrossedProductGroupAtEveryPrime A).left)⁻¹) * (e N0 : CrossedProductGroupAtEveryPrime A) := fun N h => by
    ext
    · simp
    · simp [h, hN0]
  have hD : ∀ N, (e N : CrossedProductGroupAtEveryPrime A).right = u → (e N : CrossedProductGroupAtEveryPrime A).left * ((e N0 : CrossedProductGroupAtEveryPrime A).left)⁻¹ ∈ T.D := fun N h => by
    have h1 : (CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((e N : CrossedProductGroupAtEveryPrime A).left * ((e N0 : CrossedProductGroupAtEveryPrime A).left)⁻¹) : CrossedProductGroupAtEveryPrime A) = (e N : CrossedProductGroupAtEveryPrime A) * (e N0 : CrossedProductGroupAtEveryPrime A)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]; exact (hform N h).symm
    change CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl _ ∈ T.E
    rw [h1]
    exact T.E.mul_mem (e N).2 (T.E.inv_mem (e N0).2)
  have hd : c * ((e N0 : CrossedProductGroupAtEveryPrime A).left)⁻¹ ∈ T.D :=
    T.D_closed.mem_of_tendsto (hc'.mul_const _) (he.mono fun N h => hD N h.2.1)
  let e0 : T.E := ⟨CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (c * ((e N0 : CrossedProductGroupAtEveryPrime A).left)⁻¹), hd⟩ * e N0
  have hl : (e0 : CrossedProductGroupAtEveryPrime A).left = c := by simp [e0]
  have hr : (e0 : CrossedProductGroupAtEveryPrime A).right = u := by simp [e0, hN0]
  have hact : ∀ a, ∀ᶠ N in (𝒰 : Filter ℕ), T.act (e N) a = T.act e0 a := fun a => by
    obtain ⟨W, U, hW, -, hfix⟩ := T.cont (T.act e0 a)
    have h1 : Tendsto (fun N => (e N : CrossedProductGroupAtEveryPrime A).left * c⁻¹) 𝒰 (𝓝 (c * c⁻¹)) := hc'.mul_const _
    rw [mul_inv_cancel] at h1
    filter_upwards [he, h1.eventually (hW.mem_nhds W.one_mem)] with N h2 h3
    have h4 := hfix (e N * e0⁻¹) (by
      have : ((e N * e0⁻¹ : T.E) : CrossedProductGroupAtEveryPrime A).left = (e N : CrossedProductGroupAtEveryPrime A).left * c⁻¹ := by
        have h5 : (e N : CrossedProductGroupAtEveryPrime A) = CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((e N : CrossedProductGroupAtEveryPrime A).left * c⁻¹) * (e0 : CrossedProductGroupAtEveryPrime A) :=
          CrossedProductTowers.CrossedProductGroupAtEveryPrime.ext (by simp [hl]) (by simp [h2.2.1, hr])
        change ((e N : CrossedProductGroupAtEveryPrime A) * (e0 : CrossedProductGroupAtEveryPrime A)⁻¹).left = _
        rw [mul_inv_eq_of_eq_mul h5]; rfl
      rw [this]; exact h3) (by
      have : ((e N * e0⁻¹ : T.E) : CrossedProductGroupAtEveryPrime A).right = 1 := by simp [h2.2.1, hr]
      rw [this]; exact U.one_mem)
    rw [← h4, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel_right]
  refine ⟨e0, ?_, hr, hl ▸ hc', fun a => ?_⟩
  · rw [hl]
    exact (V.isClosed_of_isOpen hV).mem_of_tendsto hc' (he.mono fun N h => h.1)
  · refine mem_iff_map_mem_of_valuation_inv_lt_one_iff O.1 O.1 (T.act e0 : T.KK ≃+* T.KK).toRingHom a ?_
    rw [hio, hio]
    refine tendsto_congr' ?_
    filter_upwards [he, hact a⁻¹] with N h1 h2
    change _ = ‖io N (T.act e0 a⁻¹)‖
    rw [← h2, ← h1.2.2, hσ]

end

end AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weight_one_descends_to_capping_atEveryPrime {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime Y} {U : Subgroup X.F} {y0 : X.F} {π : X.F → Y.F}
    (hc : CapAtEveryPrime A A' U y0 π) (w : X.F → ℂ_[p]) (hw : w ∈ WeightOneHoms₃AtEveryPrime A U) (hy : w y0 = 0) :
    ∃ w' : Y.F → ℂ_[p], w' ∈ WeightOneHoms₃AtEveryPrime A' (⊤ : Subgroup Y.F) ∧ ∀ u ∈ U, w u = w' (π u) := by
  obtain ⟨hU, hy0, hπc, hπm, hon, hker, -, -, hG, heq⟩ := hc
  obtain ⟨hwc, hwa, U0, hU0, hwg⟩ := hw
  have hUc : IsClosed (U : Set X.F) := U.isClosed_of_isOpen hU
  let Z : Subgroup X.F :=
    { carrier := U ∩ w ⁻¹' {0}
      one_mem' := ⟨U.one_mem, CU.additiveOn_apply_one₂ hwa⟩
      mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by
        change w (a * b) = 0
        rw [hwa a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
        change w a⁻¹ = 0
        rw [CU.additiveOn_apply_inv hwa ha.1, ha.2, neg_zero]⟩ }
  have hZ : (Subgroup.closure {z | ∃ f ∈ U, z = f * y0 * f⁻¹}).topologicalClosure ≤ Z := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_)
      (hwc.preimage_isClosed_of_isClosed hUc isClosed_singleton)
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨U.mul_mem (U.mul_mem hf hy0) (U.inv_mem hf), ?_⟩
    change w (f * y0 * f⁻¹) = 0
    rw [hwa _ (U.mul_mem hf hy0) _ (U.inv_mem hf), hwa _ hf _ hy0, CU.additiveOn_apply_inv hwa hf, hy]
    ring
  have hwd : ∀ u ∈ U, ∀ u' ∈ U, π u = π u' → w u = w u' := fun u hu u' hu' h => by
    have h1 : π (u⁻¹ * u') = 1 := by
      have h2 := hπm u hu _ (U.mul_mem (U.inv_mem hu) hu')
      rw [mul_inv_cancel_left, h] at h2
      exact left_eq_mul.mp h2
    have h3 : w (u⁻¹ * u') = 0 := (hZ ((hker _ (U.mul_mem (U.inv_mem hu) hu')).mp h1)).2
    rw [hwa _ (U.inv_mem hu) _ hu', CU.additiveOn_apply_inv hwa hu] at h3
    linear_combination -h3
  choose s hs hs' using hon
  have hw' : ∀ u ∈ U, w u = w (s (π u)) := fun u hu => hwd u hu _ (hs _) (hs' _).symm
  refine ⟨fun γ => w (s γ), ⟨Continuous.continuousOn ?_, fun a _ b _ => ?_, U0, hU0, fun u hu γ _ => ⟨trivial, ?_⟩⟩, hw'⟩
  · refine continuous_iff_isClosed.mpr fun C hC => ?_
    have h1 : (fun γ => w (s γ)) ⁻¹' C = π '' (U ∩ w ⁻¹' C) := by
      ext γ
      constructor
      · exact fun h => ⟨s γ, ⟨hs γ, h⟩, hs' γ⟩
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
        change w (s (π u)) ∈ C
        rwa [← hw' u h1]
    rw [h1]
    exact ((hwc.preimage_isClosed_of_isClosed hUc hC).isCompact.image_of_continuousOn
      (hπc.mono Set.inter_subset_left)).isClosed
  · change w (s (a * b)) = w (s a) + w (s b)
    rw [← hwa _ (hs a) _ (hs b)]
    exact hwd _ (hs _) _ (U.mul_mem (hs a) (hs b)) (by rw [hπm _ (hs a) _ (hs b), hs', hs', hs'])
  · obtain ⟨h1, h2⟩ := heq ⟨u, hG u.2⟩ u rfl (s γ) (hs γ)
    change w (s (A'.ρ1 u γ)) = _
    rw [hwd _ (hs _) _ h1 (by rw [h2, hs', hs'])]
    exact (hwg ⟨u, hG u.2⟩ hu _ (hs γ)).2

end

end AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem weight_one_congr_atEveryPrime {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃AtEveryPrime A V) (h : ∀ v ∈ V, w v = w' v) :
    w' ∈ WeightOneHoms₃AtEveryPrime A V := by
  obtain ⟨h1, h2, U, hU, h3⟩ := hw
  refine ⟨h1.congr fun v hv => (h v hv).symm, fun v hv v' hv' => ?_, U, hU, fun u hu v hv => ⟨(h3 u hu v hv).1, ?_⟩⟩
  · rw [← h v hv, ← h v' hv', ← h _ (V.mul_mem hv hv'), h2 v hv v' hv']
  · rw [← h v hv, ← h _ (h3 u hu v hv).1, (h3 u hu v hv).2]

theorem isDifferential_congr_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} {g : T.KK} (hw : T.IsFormOfHom₃ V w g)
    (h : ∀ v ∈ V, w v = w' v) : T.IsFormOfHom₃ V w' g := by
  obtain ⟨n, c, P, h1, h2, h3⟩ := hw
  exact ⟨n, c, P, h1, fun v hv => (h v hv).symm.trans (h2 v hv), h3⟩

section
variable (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV

theorem isDifferential_unique_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃AtEveryPrime A V) {g g' : T.KK} (h : T.IsFormOfHom₃ V w g) (h' : T.IsFormOfHom₃ V w g') : g = g' := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.unique h h'

theorem exists_isDifferential_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃AtEveryPrime A V) : ∃ g, T.IsFormOfHom₃ V w g := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.exists

theorem mem_fixedField_of_isDifferential_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃AtEveryPrime A V) {g : T.KK} (h : T.IsFormOfHom₃ V w g) : g ∈ T.M V := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨g0, h0, -⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  exact h0 ▸ g0.2

theorem isDifferential_restrict_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃AtEveryPrime A V) {g : T.KK} (h : T.IsFormOfHom₃ V w g) {V' : Subgroup X.F}
    (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) : w ∈ WeightOneHoms₃AtEveryPrime A V' ∧ T.IsFormOfHom₃ V' w g := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.1 V' hV' hle

theorem isDifferential_add_smul_atEveryPrime {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃AtEveryPrime A V) (hw' : w' ∈ WeightOneHoms₃AtEveryPrime A V) {g g' : T.KK} (h : T.IsFormOfHom₃ V w g)
    (h' : T.IsFormOfHom₃ V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHoms₃AtEveryPrime A V ∧
      T.IsFormOfHom₃ V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem isDifferential_smul_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃AtEveryPrime A V) {g : T.KK} (h : T.IsFormOfHom₃ V w g) (s : Qb p) :
    (fun v => algebraMap (Qb p) ℂ_[p] s * w v) ∈ WeightOneHoms₃AtEveryPrime A V ∧
      T.IsFormOfHom₃ V (fun v => algebraMap (Qb p) ℂ_[p] s * w v) (algebraMap (Qb p) T.KK s * g) := by
  obtain ⟨h1, h2⟩ := isDifferential_add_smul_atEveryPrime hg ho T hV hw hw h h (s - 1)
  have e : ∀ v ∈ V, w v + algebraMap (Qb p) ℂ_[p] (s - 1) * w v = algebraMap (Qb p) ℂ_[p] s * w v := fun v _ => by
    rw [map_sub, map_one]; ring
  have e2 : g + algebraMap (Qb p) T.KK (s - 1) * g = algebraMap (Qb p) T.KK s * g := by rw [map_sub, map_one]; ring
  exact ⟨weight_one_congr_atEveryPrime h1 e, e2 ▸ isDifferential_congr_atEveryPrime _ h2 e⟩

theorem isDifferential_sum_atEveryPrime {n : ℕ} {w : Fin (n + 1) → X.F → ℂ_[p]} {g : Fin (n + 1) → T.KK} (hw : ∀ j, w j ∈ WeightOneHoms₃AtEveryPrime A V)
    (h : ∀ j, T.IsFormOfHom₃ V (w j) (g j)) (a : Fin (n + 1) → Qb p) (S : Finset (Fin (n + 1))) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ WeightOneHoms₃AtEveryPrime A V ∧
      T.IsFormOfHom₃ V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isDifferential_smul_atEveryPrime hg ho T hV (hw 0) (h 0) 0
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := isDifferential_add_smul_atEveryPrime hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨weight_one_congr_atEveryPrime h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      isDifferential_congr_atEveryPrime _ h2 fun v _ => add_comm _ _⟩

theorem differential_value_at_generator_atEveryPrime [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₃AtEveryPrime A V) {g : T.M V}
    (h : T.IsFormOfHom₃ V w g) {b : Place (Qb p) (T.M V)} {O : Place (Qb p) T.KK} {ν : X.F}
    (hb : O.1.comap (algebraMap (T.M V) T.KK) = b.1) (hν : T.Gen V O ν) {t : T.M V} (ht : IsUnif b t) :
    algebraMap (Qb p) ℂ_[p] (placeResidue b g) = w ν ∧ (w ν = 0 ↔ g / dx (Qb p) (T.M V) t ∈ b.1) ∧
      g / dx (Qb p) (T.M V) t * t ∈ b.1 := by
  obtain ⟨g0, h0, h1⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  obtain rfl : g0 = g := Subtype.ext h0
  obtain ⟨h2, h3⟩ := h1 b O ν hb hν
  have hdx := dx_ne_zero_of_uniformiser b ht
  have hle : b.1.valuation t ≤ 1 := ht.2.1.le
  have hpos : 0 < b.1.valuation t := (Valuation.pos_iff _).mpr ht.1
  by_cases hz : g0 = 0
  · subst hz
    refine ⟨h3, ⟨fun _ => by simp, fun h4 => ?_⟩, by simp⟩
    rw [← h3, dlog_resF_eq_zero_of_isRegularAt b ⟨t, ht, hdx, h4⟩, map_zero]
  obtain ⟨h4, h5⟩ := h2.resolve_left hz
  have o1 := ((FunctionFieldAdelesRiemannRoch.w63_Ord (Qb p) (T.M V)).1 b t g0 ht hz).2
  have o2 := ((FunctionFieldAdelesRiemannRoch.w63_Ord (Qb p) (T.M V)).1 b t _ ht (div_ne_zero hz hdx)).1
  rw [← o1] at o2
  refine ⟨h3, ⟨fun h6 => ?_, fun h6 => ?_⟩, ?_⟩
  · rw [← b.1.valuation_le_one_iff, o2]
    exact zpow_le_one₀ hpos hle (h5 h6)
  · rw [← h3, dlog_resF_eq_zero_of_isRegularAt b ⟨t, ht, hdx, h6⟩, map_zero]
  · rw [← b.1.valuation_le_one_iff, map_mul, o2, ← zpow_add_one₀ hpos.ne']
    exact zpow_le_one₀ hpos hle (by omega)

end

end

end AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem algebraic_point_scale_atEveryPrime (z : PtAtEveryPrime M) (J : Set (Fin (M.d + 1))) (N : ℕ) (h : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A) : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime (z.scale J N)) A := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨U, hU, fun u hu v hv => ⟨(h u hu v hv).1, fun j => ?_⟩⟩
  rw [form_scale₂_atEveryPrime, form_scale₂_atEveryPrime, (h u hu v hv).2, smul_sc]
  ring

theorem generators_mono_inertia_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {B : Finset T.KK} {U U' : Subgroup (padicInertiaSubgroup p)}
    (h : GensAtEveryPrime T V B U) (h' : IsOpen (U' : Set (padicInertiaSubgroup p))) (hle : U' ≤ U) : GensAtEveryPrime T V B U' :=
  ⟨h', h.2.1, h.2.2.1, fun u hu => h.2.2.2 u (hle hu)⟩

theorem point_differentials_scale_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M)
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHoms₃AtEveryPrime A M.V) {g : Fin (M.d + 1) → T.KK} (h : OmZAtEveryPrime T.toPre0AtEveryPrime z g)
    (J : Set (Fin (M.d + 1))) (N : ℕ) :
    OmZAtEveryPrime T.toPre0AtEveryPrime (z.scale J N) fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l := fun l =>
  isDifferential_congr_atEveryPrime _ (isDifferential_smul_atEveryPrime hg ho T M.ex.1 (hw l) (h l) (scaledLatticeFactor p J N l)).2 fun v _ => (form_scale₂_atEveryPrime z J N l _).symm

end

end AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_level_separating_by_modPowerKernel_atEveryPrime (h : InAtEveryPrime p) (hper : PerfectnessStatementAtEveryPrime p) (Y : CtxAtEveryPrime p) (A' : ArithAtEveryPrime Y) (h2 : 2 ≤ Y.n) :
    ∃ (M : ModAtEveryPrime Y) (z : PtAtEveryPrime M), M.IsFull ∧ z.Level ∧ (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A' ∧ ∀ γ, γ ∉ M.V → ∃ (M0 : ModAtEveryPrime Y) (k : ℕ)
      (W : Subgroup Y.F), M0.IsFull ∧ 1 ≤ k ∧ M0.IsModPowerKernel k W ∧ M.V ≤ W ∧ γ ∈ M0.V ∧ γ ∉ W := by
  let Q : (M : ModAtEveryPrime Y) → PtAtEveryPrime M → Prop := fun M z => DeepAtEveryPrime p M ∧ (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A' ∧ ∀ γ, γ ∉ M.V → ∃ (M0 : ModAtEveryPrime Y) (k : ℕ)
      (W : Subgroup Y.F), M0.IsFull ∧ 1 ≤ k ∧ M0.IsModPowerKernel k W ∧ M.V ≤ W ∧ γ ∈ M0.V ∧ γ ∉ W
  obtain ⟨M0, hM0, hf0⟩ := (h.ex.2.2.2 Y).1 ⊤ isOpen_univ
  obtain ⟨z0, hz0⟩ := ((h.ex.2.2.2 Y).2.2 M0).2.2.1 A' hf0
  obtain ⟨M1, z1, s1, hk1, hf1, hz1, -⟩ := h.stepEx Y A' M0 z0 hz0 1
  have hQ1 : Q M1 z1 := ⟨⟨hf1, hper Y A' M1 h2 hf1, M0, 1, hf0, le_rfl, hk1 ▸ s1.hV⟩, hz1, fun γ hγ =>
    ⟨M0, 1, M1.V, hf0, le_rfl, hk1 ▸ s1.hV, le_rfl, hM0 ▸ trivial, hγ⟩⟩
  obtain ⟨M, z, hQ, hl⟩ := h.nc Y Q (fun M z hQ => ⟨hQ.1, (eventually_ge_atTop 1).mono fun k hk => by
    obtain ⟨M', z', s, hk', hf', hz', hs⟩ := h.stepEx Y A' M z hQ.2.1 k
    refine ⟨M', z', s, hk', hf', hs hQ.1.1, Eventually.of_forall fun N => ⟨⟨hf', hper Y A' M' h2 hf', M, k, hQ.1.1, hk,
      hk' ▸ s.hV⟩, algebraic_point_scale_atEveryPrime z' _ N hz', fun γ hγ => ?_⟩⟩
    by_cases hγ' : γ ∈ M.V
    · exact ⟨M, k, M'.V, hQ.1.1, hk, hk' ▸ s.hV, le_rfl, hγ', hγ⟩
    · obtain ⟨M2, k2, W, a1, a2, a3, a4, a5, a6⟩ := hQ.2.2 γ hγ'
      exact ⟨M2, k2, W, a1, a2, a3, fun v hv => a4 ((s.hV v).mp hv).1, a5, a6⟩⟩) M1 z1 hQ1
  exact ⟨M, z, hQ.1.1, hl, hQ.2.1, hQ.2.2⟩

theorem multiplicity_eq_zero_of_gaussField_atEveryPrime (h : InAtEveryPrime p) {Y : CtxAtEveryPrime p} {M : ModAtEveryPrime Y} (z : PtAtEveryPrime M) (hl : z.Level) (a : Fin (M.d + 1) → ℂ_[p]) :
    z.m (∑ j, z.G.θ j * z.G.io (a j)) = 0 := by
  by_contra hne
  refine hl _ (Nat.pos_of_ne_zero hne) ?_
  have hsub : ∀ c ∈ (z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ, c ∈ z.G.FF := fun c hc => by
    change c ∈ (z.G.FF : Set z.G.CC)
    rw [z.G.FF_eq]
    exact subset_closure (Subfield.subset_closure hc)
  have hFF : ∑ j, z.G.θ j * z.G.io (a j) ∈ z.G.FF := sum_mem fun j _ =>
    mul_mem (hsub _ (Or.inr ⟨j, rfl⟩)) (hsub _ (Or.inl ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)))
  obtain ⟨e, he, h4⟩ := (h.cl Y M z).2.1
  have hb0 : z.β 0 = 0 := by simp [GaussPoint₂AtEveryPrime.β, form]
  have hP : z.P (∑ j, z.G.θ j * z.G.io (a j)) = fun _ => 0 := funext fun σ => by
    have h1 := Classical.epsilon_spec (p := fun b => z.β b = σ.1 (∑ j, z.G.θ j * z.G.io (a j)) -
      ∑ j, z.G.θ j * z.G.io (a j)) ⟨0, by rw [σ.2.2 _ hFF, sub_self, hb0]⟩
    have h5 := h4 (z.P (∑ j, z.G.θ j * z.G.io (a j)) σ)
    have h6 : z.β (z.P (∑ j, z.G.θ j * z.G.io (a j)) σ) = 0 := h1.trans (by rw [σ.2.2 _ hFF, sub_self])
    rw [h6, norm_zero] at h5
    by_contra h7
    exact absurd h5 (not_le.mpr (mul_pos he (norm_pos_iff.mpr h7)))
  have hev : ∀ Q : z.G.De → Prop, (∀ σ, Q σ) → z.G.HoldsOnOpenGaussSubgroup Q := fun Q hQ => ⟨∅, fun s hs => by simp at hs, fun σ _ => hQ σ⟩
  have h0 : z.G.IsEtaFormOf (fun _ => (0 : M.B)) 0 := ⟨0, hev _ fun σ => by simp⟩
  rw [GaussPoint₂AtEveryPrime.eta, hP]
  exact (h.hy _ _ z.G).1 _ _ _ (Classical.epsilon_spec ⟨_, h0⟩) h0

end

end AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X}

theorem form_eq_sum_point_differentials_atEveryPrime (h : InAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hf : M.IsFull) (hz : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A)
    {g' : Fin (M.d + 1) → T.KK} (hg' : OmZAtEveryPrime T.toPre0AtEveryPrime z g') {g : T.KK} (hg : g ∈ T.Frm M.V) :
    ∃ a : Fin (M.d + 1) → Qb p, g = ∑ j, algebraMap (Qb p) T.KK (a j) * g' j := by
  obtain ⟨w, hw, h1⟩ := hg
  obtain ⟨a, ha⟩ := (hsp X A M z hz).2 w hw (Or.inl hf)
  exact ⟨a, isDifferential_unique_atEveryPrime h.gal h.om T M.ex.1 hw h1 (isDifferential_congr_atEveryPrime _
    (isDifferential_sum_atEveryPrime h.gal h.om T M.ex.1 (hsp X A M z hz).1 hg' a Finset.univ).2 fun v hv => (ha v hv).symm)⟩

theorem form_eta_mul_theta_eq_pullback_derivation_atEveryPrime (h : InAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hz : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A)
    {g : Fin (M.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC} {q : G.De → X.F}
    (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (hx : io T.x ∈ L)
    (j : Fin (M.d + 1)) (k : Fin n) :
    G.frm (z.c j) (fun i => G.hy (fun δ => M.ab (q δ)) i k) * G.θ k = io (g j) * D k (io T.x) := by
  haveI := (h.gal X A T.toPre0AtEveryPrime M.V M.ex.1).1
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  have h1 := ((((h.om X A T M.V M.ex.1).1 _ ((hsp X A M z hz).1 j)).2 _ (hg j)).1 _ (z.c j) M.ab hP.2.2.1
    (fun _ _ => rfl) n G io q L x0 F hL D hq.1 hq.2.1 hx hD hq.2.2.2).2 k
  simpa using h1

end

end AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

end
