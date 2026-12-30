import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₅ {K : Type} [Field K] (O : ValuationSubring K) (a : K) : O.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ O := by
  rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]

theorem mem_iff_eq_zero_or_not_valuation_inv_lt_one {K : Type} [Field K] (O : ValuationSubring K) (a : K) : a ∈ O ↔ a = 0 ∨ ¬ O.valuation a⁻¹ < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₅, inv_inv, inv_eq_zero]
  by_cases h : a = 0
  · simp [h]
  · simp [h]

theorem mem_iff_map_mem_of_valuation_inv_lt_one_iff {K K' : Type} [Field K] [Field K'] (O : ValuationSubring K) (O' : ValuationSubring K')
    (f : K →+* K') (a : K) (h : O.valuation a⁻¹ < 1 ↔ O'.valuation (f a⁻¹) < 1) : a ∈ O ↔ f a ∈ O' := by
  rw [mem_iff_eq_zero_or_not_valuation_inv_lt_one, mem_iff_eq_zero_or_not_valuation_inv_lt_one O', h, map_inv₀, map_eq_zero]

theorem valuation_lt_one_iff_map_of_inv_mem_iff {K K' : Type} [Field K] [Field K'] (O : ValuationSubring K) (O' : ValuationSubring K')
    (f : K →+* K') (a : K) (h : a⁻¹ ∈ O ↔ f a⁻¹ ∈ O') : O.valuation a < 1 ↔ O'.valuation (f a) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₅, valuation_lt_one_iff_eq_zero_or_inv_notMem₅ O', h, map_inv₀, map_eq_zero]

variable {X : Ctx p} {A : Arith X}

theorem geometricAction_eq_act_inl (T : Pre0 A) {d : X.F} (h : d ∈ T.D) (z : T.KK) : T.a d z = T.act ⟨SemidirectProduct.inl d, h⟩ z := by
  have h' : SemidirectProduct.inl d ∈ T.E := h
  simp only [Pre0.a, dif_pos h']

theorem act_algebraMap_of_right_eq_one₂ (T : Pre0 A) (e : T.E) (he : (e : ArithSemidirectProduct₂ A).right = 1) (s : Qb p) :
    T.act e (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [T.semi, he]
  rfl

theorem exists_place_below₃ (hg : CrossedProductTowers.GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (O : Place (Qb p) T.KK) : ∃ b : Place (Qb p) (T.M V), O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨t, ht, ht0, ht1, -⟩ := ((hg X A T V hV).2.2.2.2.2.1 O).1
  refine ⟨⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => ?_, fun h => ?_⟩, rfl⟩
  · exact O.2.1 c
  · have h1 : (⟨t, ht⟩⁻¹ : T.M V) ∈ O.1.comap (algebraMap (T.M V) T.KK) := h ▸ trivial
    rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₅ O.1 t).mp ht1 with h2 | h2
    · exact ht0 h2
    · exact h2 h1

theorem exists_embeddings_tendsto_place₂ (hg : CrossedProductTowers.GaloisTheoryStatement p) (hl : LimitProperties) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (O : Place (Qb p) T.KK) {n : ℕ} (G : GaussField₂ p n) (𝒰 : Ultrafilter ℕ) (φ : ℕ → (T.M V →+* G.CC))
    (hφ : ∀ N s, φ N (algebraMap (Qb p) (T.M V) s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hb : ∀ a : T.M V, O.1.valuation (a : T.KK) < 1 ↔ Tendsto (fun N => ‖φ N a‖) 𝒰 (𝓝 0)) :
    ∃ io : ℕ → (T.KK →+* G.CC), (∀ N, IsEmbeddingOverAlgClosure₃ T G (io N) ∧ ∀ a : T.M V, io N a = φ N a) ∧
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
  refine ⟨fun N => (j N).comp (T.act ⟨SemidirectProduct.inl d, hdD⟩ : T.KK ≃+* T.KK).toRingHom, fun N => ⟨fun s => ?_,
    fun a => ?_⟩, fun a => ?_⟩
  · change j N (T.act _ _) = _
    rw [act_algebraMap_of_right_eq_one₂ T _ rfl, hjK]
  · change j N (T.act _ _) = _
    rw [← geometricAction_eq_act_inl T hdD, a.2 d ⟨hdD, hdV⟩, hj]
  · change _ ↔ Tendsto (fun N => ‖j N (T.act _ a)‖) _ _
    rw [← (hO' _).2]
    refine valuation_lt_one_iff_map_of_inv_mem_iff O.1 O' (T.act ⟨SemidirectProduct.inl d, hdD⟩ : T.KK ≃+* T.KK).toRingHom a ?_
    rw [hd, geometricAction_eq_act_inl T hdD]
    rfl

theorem exists_limit_element_preserving_place (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK)
    {CC : Type} [NormedField CC] (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* CC))
    (hio : ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) 𝒰 (𝓝 0)) (σ : CC → CC) (hσ : ∀ a, ‖σ a‖ = ‖a‖)
    (u : A.G1) (e : ℕ → T.E) (he : ∀ᶠ N in (𝒰 : Filter ℕ), (e N : ArithSemidirectProduct₂ A).left ∈ V ∧ (e N : ArithSemidirectProduct₂ A).right = u ∧
      ∀ a, σ (io N a) = io N (T.act (e N) a)) :
    ∃ e0 : T.E, (e0 : ArithSemidirectProduct₂ A).left ∈ V ∧ (e0 : ArithSemidirectProduct₂ A).right = u ∧
      Tendsto (fun N => (e N : ArithSemidirectProduct₂ A).left) 𝒰 (𝓝 (e0 : ArithSemidirectProduct₂ A).left) ∧ ∀ a, a ∈ O.1 ↔ T.act e0 a ∈ O.1 := by
  obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds' (𝒰.map fun N => (e N : ArithSemidirectProduct₂ A).left) Filter.univ_mem
  have hc' : Tendsto (fun N => (e N : ArithSemidirectProduct₂ A).left) 𝒰 (𝓝 c) := hc
  obtain ⟨N0, -, hN0, -⟩ := he.exists
  have hform : ∀ N, (e N : ArithSemidirectProduct₂ A).right = u → (e N : ArithSemidirectProduct₂ A) =
      SemidirectProduct.inl ((e N : ArithSemidirectProduct₂ A).left * ((e N0 : ArithSemidirectProduct₂ A).left)⁻¹) * (e N0 : ArithSemidirectProduct₂ A) := fun N h => by
    ext
    · simp
    · simp [h, hN0]
  have hD : ∀ N, (e N : ArithSemidirectProduct₂ A).right = u → (e N : ArithSemidirectProduct₂ A).left * ((e N0 : ArithSemidirectProduct₂ A).left)⁻¹ ∈ T.D := fun N h => by
    have h1 : (SemidirectProduct.inl ((e N : ArithSemidirectProduct₂ A).left * ((e N0 : ArithSemidirectProduct₂ A).left)⁻¹) : ArithSemidirectProduct₂ A) = (e N : ArithSemidirectProduct₂ A) * (e N0 : ArithSemidirectProduct₂ A)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]; exact (hform N h).symm
    change SemidirectProduct.inl _ ∈ T.E
    rw [h1]
    exact T.E.mul_mem (e N).2 (T.E.inv_mem (e N0).2)
  have hd : c * ((e N0 : ArithSemidirectProduct₂ A).left)⁻¹ ∈ T.D :=
    T.D_closed.mem_of_tendsto (hc'.mul_const _) (he.mono fun N h => hD N h.2.1)
  let e0 : T.E := ⟨SemidirectProduct.inl (c * ((e N0 : ArithSemidirectProduct₂ A).left)⁻¹), hd⟩ * e N0
  have hl : (e0 : ArithSemidirectProduct₂ A).left = c := by simp [e0]
  have hr : (e0 : ArithSemidirectProduct₂ A).right = u := by simp [e0, hN0]
  have hact : ∀ a, ∀ᶠ N in (𝒰 : Filter ℕ), T.act (e N) a = T.act e0 a := fun a => by
    obtain ⟨W, U, hW, -, hfix⟩ := T.cont (T.act e0 a)
    have h1 : Tendsto (fun N => (e N : ArithSemidirectProduct₂ A).left * c⁻¹) 𝒰 (𝓝 (c * c⁻¹)) := hc'.mul_const _
    rw [mul_inv_cancel] at h1
    filter_upwards [he, h1.eventually (hW.mem_nhds W.one_mem)] with N h2 h3
    have h4 := hfix (e N * e0⁻¹) (by
      have : ((e N * e0⁻¹ : T.E) : ArithSemidirectProduct₂ A).left = (e N : ArithSemidirectProduct₂ A).left * c⁻¹ := by
        simp [h2.2.1, hr, hl]
      rw [this]; exact h3) (by
      have : ((e N * e0⁻¹ : T.E) : ArithSemidirectProduct₂ A).right = 1 := by simp [h2.2.1, hr]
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
end AbsoluteGrothendieck.TowerFormsPoints.KY
