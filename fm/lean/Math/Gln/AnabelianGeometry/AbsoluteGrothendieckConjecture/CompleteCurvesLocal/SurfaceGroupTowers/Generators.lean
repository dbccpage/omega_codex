import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Forms

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {X : Base p} {A : Arith X}
def IsEmbeddingOverConstants (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) : Prop :=
  ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)

def IsPt (T : Pre0 A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  IsEmbeddingOverConstants T G io ∧ io T.x ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io T.x) ∧
    G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ a, σ.1 (io a) = io (T.a (q σ) a)

end
variable (p)
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}
section
variable {X : Base p} {A : Arith X}
def Gens (T : Pre0 A) (V : Subgroup X.F) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ (∀ b ∈ B, b ∈ T.M V) ∧
  (∀ a ∈ T.M V, a ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK)) ∧
  ∀ u ∈ U, ∃ e : T.E, (e : ArithSemidirectProduct A).left ∈ V ∧ (((e : ArithSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
    ∀ b ∈ B, T.act e b = b

def Two (T : Pre0 A) (N : Subgroup X.F) : Prop :=
  ∃ g ∈ T.Frm N, ∃ g' ∈ T.Frm N, LinearIndependent (Qb p) ![g, g']

end
variable (p)
def PadicPowers : Prop := ∀ (X : Base p) (y ν : X.F), (ν ∈ Cyc y ↔ ∃ h, IsPadicPower₃ p y h ν) ∧ (IsPadicPower₃ p y 0 ν → ν = 1) ∧
    ∀ (h : ℤ_[p]) (V : Subgroup X.F) (w : X.F → ℂ_[p]), IsPadicPower₃ p y h ν → IsOpen (V : Set X.F) → ContinuousOn w V →
      (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ e : ℕ, y ^ e ∈ V → ν ∈ V →
      (e : ℂ_[p]) * w ν = GaussFieldAbelConverse.zc p h * w (y ^ e)

def GeneratorsOpenStabiliser : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre0 A) (V : Subgroup X.F) (B0 : Finset T.KK),
    IsOpen (V : Set X.F) → (∀ b ∈ B0, b ∈ T.M V) → ∃ B U, B0 ⊆ B ∧ Gens T V B U


end
end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem deckAction_def_of_mem (T : Pre0 A) {d : X.F} (h : d ∈ T.D) (z : T.KK) : T.a d z = T.act ⟨SemidirectProduct.inl d, h⟩ z := by
  have h' : SemidirectProduct.inl d ∈ T.E := h
  simp only [Pre0.a, dif_pos h']

theorem act_algebraMap_const_of_right_eq_one (T : Pre0 A) (e : T.E) (he : (e : ArithSemidirectProduct A).right = 1) (s : Qb p) :
    T.act e (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [T.semi, he]
  rfl

theorem exists_place_below_fixedField (hg : CrossedProductTowers.GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (O : Place (Qb p) T.KK) : ∃ b : Place (Qb p) (T.M V), O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨t, ht, ht0, ht1, -⟩ := ((hg X A T V hV).2.2.2.2.2.1 O).1
  refine ⟨⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => ?_, fun h => ?_⟩, rfl⟩
  · exact O.2.1 c
  · have h1 : (⟨t, ht⟩⁻¹ : T.M V) ∈ O.1.comap (algebraMap (T.M V) T.KK) := h ▸ trivial
    rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₅ O.1 t).mp ht1 with h2 | h2
    · exact ht0 h2
    · exact h2 h1

theorem exists_points_tendsto_place (hg : CrossedProductTowers.GaloisTheoryStatement p) (hl : LimitProperties) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (O : Place (Qb p) T.KK) {n : ℕ} (G : GaussField₂ p n) (𝒰 : Ultrafilter ℕ) (φ : ℕ → (T.M V →+* G.CC))
    (hφ : ∀ N s, φ N (algebraMap (Qb p) (T.M V) s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hb : ∀ a : T.M V, O.1.valuation (a : T.KK) < 1 ↔ Tendsto (fun N => ‖φ N a‖) 𝒰 (𝓝 0)) :
    ∃ io : ℕ → (T.KK →+* G.CC), (∀ N, IsEmbeddingOverConstants T G (io N) ∧ ∀ a : T.M V, io N a = φ N a) ∧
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
    rw [act_algebraMap_const_of_right_eq_one T _ rfl, hjK]
  · change j N (T.act _ _) = _
    rw [← deckAction_def_of_mem T hdD, a.2 d ⟨hdD, hdV⟩, hj]
  · change _ ↔ Tendsto (fun N => ‖j N (T.act _ a)‖) _ _
    rw [← (hO' _).2]
    refine valuation_lt_one_iff_map_of_inv_mem_iff O.1 O' (T.act ⟨SemidirectProduct.inl d, hdD⟩ : T.KK ≃+* T.KK).toRingHom a ?_
    rw [hd, deckAction_def_of_mem T hdD]
    rfl

theorem exists_limit_element_stabilizing_place (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK)
    {CC : Type} [NormedField CC] (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* CC))
    (hio : ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) 𝒰 (𝓝 0)) (σ : CC → CC) (hσ : ∀ a, ‖σ a‖ = ‖a‖)
    (u : A.G1) (e : ℕ → T.E) (he : ∀ᶠ N in (𝒰 : Filter ℕ), (e N : ArithSemidirectProduct A).left ∈ V ∧ (e N : ArithSemidirectProduct A).right = u ∧
      ∀ a, σ (io N a) = io N (T.act (e N) a)) :
    ∃ e0 : T.E, (e0 : ArithSemidirectProduct A).left ∈ V ∧ (e0 : ArithSemidirectProduct A).right = u ∧
      Tendsto (fun N => (e N : ArithSemidirectProduct A).left) 𝒰 (𝓝 (e0 : ArithSemidirectProduct A).left) ∧ ∀ a, a ∈ O.1 ↔ T.act e0 a ∈ O.1 := by
  obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds' (𝒰.map fun N => (e N : ArithSemidirectProduct A).left) Filter.univ_mem
  have hc' : Tendsto (fun N => (e N : ArithSemidirectProduct A).left) 𝒰 (𝓝 c) := hc
  obtain ⟨N0, -, hN0, -⟩ := he.exists
  have hform : ∀ N, (e N : ArithSemidirectProduct A).right = u → (e N : ArithSemidirectProduct A) =
      SemidirectProduct.inl ((e N : ArithSemidirectProduct A).left * ((e N0 : ArithSemidirectProduct A).left)⁻¹) * (e N0 : ArithSemidirectProduct A) := fun N h => by
    ext
    · simp
    · simp [h, hN0]
  have hD : ∀ N, (e N : ArithSemidirectProduct A).right = u → (e N : ArithSemidirectProduct A).left * ((e N0 : ArithSemidirectProduct A).left)⁻¹ ∈ T.D := fun N h => by
    have h1 : (SemidirectProduct.inl ((e N : ArithSemidirectProduct A).left * ((e N0 : ArithSemidirectProduct A).left)⁻¹) : ArithSemidirectProduct A) = (e N : ArithSemidirectProduct A) * (e N0 : ArithSemidirectProduct A)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]; exact (hform N h).symm
    change SemidirectProduct.inl _ ∈ T.E
    rw [h1]
    exact T.E.mul_mem (e N).2 (T.E.inv_mem (e N0).2)
  have hd : c * ((e N0 : ArithSemidirectProduct A).left)⁻¹ ∈ T.D :=
    T.D_closed.mem_of_tendsto (hc'.mul_const _) (he.mono fun N h => hD N h.2.1)
  let e0 : T.E := ⟨SemidirectProduct.inl (c * ((e N0 : ArithSemidirectProduct A).left)⁻¹), hd⟩ * e N0
  have hl : (e0 : ArithSemidirectProduct A).left = c := by simp [e0]
  have hr : (e0 : ArithSemidirectProduct A).right = u := by simp [e0, hN0]
  have hact : ∀ a, ∀ᶠ N in (𝒰 : Filter ℕ), T.act (e N) a = T.act e0 a := fun a => by
    obtain ⟨W, U, hW, -, hfix⟩ := T.cont (T.act e0 a)
    have h1 : Tendsto (fun N => (e N : ArithSemidirectProduct A).left * c⁻¹) 𝒰 (𝓝 (c * c⁻¹)) := hc'.mul_const _
    rw [mul_inv_cancel] at h1
    filter_upwards [he, h1.eventually (hW.mem_nhds W.one_mem)] with N h2 h3
    have h4 := hfix (e N * e0⁻¹) (by
      have : ((e N * e0⁻¹ : T.E) : ArithSemidirectProduct A).left = (e N : ArithSemidirectProduct A).left * c⁻¹ := by
        simp [h2.2.1, hr, hl]
      rw [this]; exact h3) (by
      have : ((e N * e0⁻¹ : T.E) : ArithSemidirectProduct A).right = 1 := by simp [h2.2.1, hr]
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
end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem moves_mul₂ (T : Pre0 A) {d d' : X.F} {O O' O'' : Place (Qb p) T.KK} (h : T.MapsTowerPlaceTo d O O') (h' : T.MapsTowerPlaceTo d' O' O'') :
    T.MapsTowerPlaceTo (d' * d) O O'' := by
  refine ⟨T.D.mul_mem h'.1 h.1, fun z => ?_⟩
  rw [h.2, h'.2, deckAction_def_of_mem T h.1, deckAction_def_of_mem T h'.1, deckAction_def_of_mem T (T.D.mul_mem h'.1 h.1), ← RingAut.mul_apply, ← map_mul]
  have : (⟨SemidirectProduct.inl d', h'.1⟩ * ⟨SemidirectProduct.inl d, h.1⟩ : T.E) =
    ⟨SemidirectProduct.inl (d' * d), T.D.mul_mem h'.1 h.1⟩ := Subtype.ext (map_mul _ _ _).symm
  rw [this]

theorem moves_one₂ (T : Pre0 A) (O : Place (Qb p) T.KK) : T.MapsTowerPlaceTo 1 O O := by
  refine ⟨T.D.one_mem, fun z => ?_⟩
  have : (⟨SemidirectProduct.inl 1, T.D.one_mem⟩ : T.E) = 1 := Subtype.ext (map_one _)
  rw [deckAction_def_of_mem T T.D.one_mem, this, map_one]
  rfl

theorem moves_inv₃ (T : Pre0 A) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.MapsTowerPlaceTo d O O') : T.MapsTowerPlaceTo d⁻¹ O' O := by
  refine ⟨T.D.inv_mem h.1, fun z => ?_⟩
  rw [h.2, deckAction_def_of_mem T h.1, deckAction_def_of_mem T (T.D.inv_mem h.1), ← RingAut.mul_apply, ← map_mul]
  have : (⟨SemidirectProduct.inl d, h.1⟩ * ⟨SemidirectProduct.inl d⁻¹, T.D.inv_mem h.1⟩ : T.E) = 1 :=
    Subtype.ext (by change SemidirectProduct.inl d * SemidirectProduct.inl d⁻¹ = 1; rw [← map_mul]; simp)
  rw [this, map_one]
  rfl

theorem moves_pow₂ (T : Pre0 A) {d : X.F} {O : Place (Qb p) T.KK} (h : T.MapsTowerPlaceTo d O O) (k : ℕ) : T.MapsTowerPlaceTo (d ^ k) O O := by
  induction k with
  | zero => rw [pow_zero]; exact moves_one₂ T O
  | succ k ih => rw [pow_succ]; exact moves_mul₂ T h ih

theorem exists_moves_to (T : Pre0 A) {d : X.F} (h : d ∈ T.D) (O : Place (Qb p) T.KK) : ∃ O', T.MapsTowerPlaceTo d O' O := by
  refine ⟨⟨O.1.comap (T.act ⟨SemidirectProduct.inl d, h⟩ : T.KK ≃+* T.KK).toRingHom, fun c => ?_, fun h1 => ?_⟩,
    h, fun z => ?_⟩
  · change T.act _ _ ∈ O.1
    rw [act_algebraMap_const_of_right_eq_one T _ rfl]
    exact O.2.1 c
  · refine O.2.2 (eq_top_iff.mpr fun z _ => ?_)
    obtain ⟨w, rfl⟩ := (T.act ⟨SemidirectProduct.inl d, h⟩ : T.KK ≃+* T.KK).surjective z
    have : w ∈ O.1.comap (T.act ⟨SemidirectProduct.inl d, h⟩ : T.KK ≃+* T.KK).toRingHom := by
      rw [h1]; trivial
    exact this
  · rw [deckAction_def_of_mem T h]
    rfl

theorem moves_conj_of_stabilizes (T : Pre0 A) {ν : X.F} {O : Place (Qb p) T.KK} (h : T.MapsTowerPlaceTo ν O O) (e : T.E)
    (he : ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1) :
    T.MapsTowerPlaceTo ((e : ArithSemidirectProduct A).left * A.ρ1 (e : ArithSemidirectProduct A).right ν * ((e : ArithSemidirectProduct A).left)⁻¹) O O := by
  have h1 : (SemidirectProduct.inl ((e : ArithSemidirectProduct A).left * A.ρ1 (e : ArithSemidirectProduct A).right ν * ((e : ArithSemidirectProduct A).left)⁻¹) : ArithSemidirectProduct A) =
      (e : ArithSemidirectProduct A) * SemidirectProduct.inl ν * (e : ArithSemidirectProduct A)⁻¹ := by
    ext
    · simp
    · simp
  have h2 : (e : ArithSemidirectProduct A).left * A.ρ1 (e : ArithSemidirectProduct A).right ν * ((e : ArithSemidirectProduct A).left)⁻¹ ∈ T.D := by
    change SemidirectProduct.inl _ ∈ T.E
    rw [h1]
    exact T.E.mul_mem (T.E.mul_mem e.2 h.1) (T.E.inv_mem e.2)
  refine ⟨h2, fun z => ?_⟩
  have h3 : (⟨_, h2⟩ : T.E) = e * ⟨SemidirectProduct.inl ν, h.1⟩ * e⁻¹ := Subtype.ext h1
  rw [deckAction_def_of_mem T h2, h3, map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, ← he, ← deckAction_def_of_mem T h.1, ← h.2,
    he (T.act e⁻¹ z), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem exists_pos_pow_mem_of_isOpen {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (d : X.F) : ∃ k : ℕ, 0 < k ∧ d ^ k ∈ V := by
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, h0, -, hk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := V)) d
  exact ⟨k, h0, hk⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem mem_weightOneHoms_congr {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) (h : ∀ v ∈ V, w v = w' v) :
    w' ∈ SurfaceWeightOneHoms A V := by
  obtain ⟨h1, h2, U, hU, h3⟩ := hw
  refine ⟨h1.congr fun v hv => (h v hv).symm, fun v hv v' hv' => ?_, U, hU, fun u hu v hv => ⟨(h3 u hu v hv).1, ?_⟩⟩
  · rw [← h v hv, ← h v' hv', ← h _ (V.mul_mem hv hv'), h2 v hv v' hv']
  · rw [← h v hv, ← h _ (h3 u hu v hv).1, (h3 u hu v hv).2]

theorem isForm_congr (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} {g : T.KK} (hw : T.IsDifferentialFormOf V w g)
    (h : ∀ v ∈ V, w v = w' v) : T.IsDifferentialFormOf V w' g := by
  obtain ⟨n, c, P, h1, h2, h3⟩ := hw
  exact ⟨n, c, P, h1, fun v hv => (h v hv).symm.trans (h2 v hv), h3⟩

section
variable (hg : CrossedProductTowers.GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV
theorem isForm_unique {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {g g' : T.KK} (h : T.IsDifferentialFormOf V w g) (h' : T.IsDifferentialFormOf V w g') : g = g' := by
  haveI := (hg X A T.toPre0 V hV).1
  exact ((ho X A T V hV).1 w hw).1.unique h h'

theorem exists_isForm₂ {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) : ∃ g, T.IsDifferentialFormOf V w g := by
  haveI := (hg X A T.toPre0 V hV).1
  exact ((ho X A T V hV).1 w hw).1.exists

theorem mem_fixedField_of_isForm {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {g : T.KK} (h : T.IsDifferentialFormOf V w g) : g ∈ T.M V := by
  haveI := (hg X A T.toPre0 V hV).1
  obtain ⟨g0, h0, -⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  exact h0 ▸ g0.2

theorem isForm_of_le {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {g : T.KK} (h : T.IsDifferentialFormOf V w g) {V' : Subgroup X.F}
    (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) : w ∈ SurfaceWeightOneHoms A V' ∧ T.IsDifferentialFormOf V' w g := by
  haveI := (hg X A T.toPre0 V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.1 V' hV' hle

theorem isForm_add_mul {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) (hw' : w' ∈ SurfaceWeightOneHoms A V) {g g' : T.KK} (h : T.IsDifferentialFormOf V w g)
    (h' : T.IsDifferentialFormOf V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SurfaceWeightOneHoms A V ∧
      T.IsDifferentialFormOf V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  haveI := (hg X A T.toPre0 V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem isForm_const_mul₂ {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {g : T.KK} (h : T.IsDifferentialFormOf V w g) (s : Qb p) :
    (fun v => algebraMap (Qb p) ℂ_[p] s * w v) ∈ SurfaceWeightOneHoms A V ∧
      T.IsDifferentialFormOf V (fun v => algebraMap (Qb p) ℂ_[p] s * w v) (algebraMap (Qb p) T.KK s * g) := by
  obtain ⟨h1, h2⟩ := isForm_add_mul hg ho T hV hw hw h h (s - 1)
  have e : ∀ v ∈ V, w v + algebraMap (Qb p) ℂ_[p] (s - 1) * w v = algebraMap (Qb p) ℂ_[p] s * w v := fun v _ => by
    rw [map_sub, map_one]; ring
  have e2 : g + algebraMap (Qb p) T.KK (s - 1) * g = algebraMap (Qb p) T.KK s * g := by rw [map_sub, map_one]; ring
  exact ⟨mem_weightOneHoms_congr h1 e, e2 ▸ isForm_congr _ h2 e⟩

theorem isForm_sum₂ {n : ℕ} {w : Fin (n + 1) → X.F → ℂ_[p]} {g : Fin (n + 1) → T.KK} (hw : ∀ j, w j ∈ SurfaceWeightOneHoms A V)
    (h : ∀ j, T.IsDifferentialFormOf V (w j) (g j)) (a : Fin (n + 1) → Qb p) (S : Finset (Fin (n + 1))) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ SurfaceWeightOneHoms A V ∧
      T.IsDifferentialFormOf V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isForm_const_mul₂ hg ho T hV (hw 0) (h 0) 0
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := isForm_add_mul hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨mem_weightOneHoms_congr h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      isForm_congr _ h2 fun v _ => add_comm _ _⟩

theorem value_at_generator_eq_zero_iff_regular [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {g : T.M V}
    (h : T.IsDifferentialFormOf V w g) {b : Place (Qb p) (T.M V)} {O : Place (Qb p) T.KK} {ν : X.F}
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

theorem exists_form_ne_zero_vanishing_at_generator {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) (hVN : V ≤ N) (h2 : Two T.toPre0 N)
    {O : Place (Qb p) T.KK} {ν : X.F} (hν : T.Gen V O ν) :
    ∃ w ∈ SurfaceWeightOneHoms A N, ∃ g, T.IsDifferentialFormOf N w g ∧ g ≠ 0 ∧ w ν = 0 := by
  haveI := (hg X A T.toPre0 V hV).1
  obtain ⟨g, ⟨w, hw, h⟩, g', ⟨w', hw', h'⟩, hi⟩ := h2
  obtain ⟨b, hb⟩ := exists_place_below_fixedField hg T.toPre0 hV O
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  obtain ⟨a1, a2⟩ := isForm_of_le hg ho T hN hw h hV hVN
  obtain ⟨a1', a2'⟩ := isForm_of_le hg ho T hN hw' h' hV hVN
  have r1 := (value_at_generator_eq_zero_iff_regular hg ho T hV a1 (g := ⟨g, mem_fixedField_of_isForm hg ho T hV a1 a2⟩) a2 hb hν ht).1
  have r2 := (value_at_generator_eq_zero_iff_regular hg ho T hV a1' (g := ⟨g', mem_fixedField_of_isForm hg ho T hV a1' a2'⟩) a2' hb hν ht).1
  generalize placeResidue b (⟨g, mem_fixedField_of_isForm hg ho T hV a1 a2⟩ : T.M V) = r at r1
  generalize placeResidue b (⟨g', mem_fixedField_of_isForm hg ho T hV a1' a2'⟩ : T.M V) = r' at r2
  rw [LinearIndependent.pair_iff] at hi
  by_cases hr : r' = 0
  · refine ⟨w', hw', g', h', fun h0 => ?_, by rw [← r2, hr, map_zero]⟩
    exact one_ne_zero (hi 0 1 (by simp [h0])).2
  · obtain ⟨b1, b2⟩ := isForm_add_mul hg ho T hN hw hw' h h' (-(r / r'))
    refine ⟨_, b1, _, b2, fun h0 => ?_, ?_⟩
    · exact one_ne_zero (hi 1 (-(r / r')) (by rw [one_smul, Algebra.smul_def]; exact h0)).1
    · change w ν + _ * w' ν = 0
      rw [← r1, ← r2, ← map_mul, ← map_add, neg_mul, div_mul_cancel₀ _ hr, add_neg_cancel, map_zero]

end
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
noncomputable section
theorem pt_Gens (p : ℕ) [Fact p.Prime] (h : CrossedProductTowers.GaloisTheoryStatement p) : GeneratorsOpenStabiliser p := by
  classical
  intro X A T V B0 hV hB0
  have := (h X A T V hV).1
  let bs := Module.finBasis (RatFunc (Qb p)) (T.M V)
  let B : Finset T.KK := B0 ∪ Finset.univ.image (fun i => ((bs i : T.M V) : T.KK)) ∪ {T.x}
  have hbB : ∀ i, ((bs i : T.M V) : T.KK) ∈ B := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hxB : T.x ∈ B := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hBM : ∀ b ∈ B, b ∈ T.M V := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hB0 b hb
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
        exact (bs i).2
    · rw [Finset.mem_singleton.mp hb]
      exact (T.M V).algebraMap_mem RatFunc.X
  choose N U hN hU hact using T.cont
  obtain ⟨WN, hWN, hWNs⟩ := pt_finOpen B N (fun b _ => hN b)
  obtain ⟨WU, hWU, hWUs⟩ := pt_finOpen B U (fun b _ => hU b)
  obtain ⟨U1, hU1, hU1e⟩ := T.img (V ⊓ WN) (by rw [Subgroup.coe_inf]; exact hV.inter hWN)
  refine ⟨B, (U1 ⊓ WU).comap (padicInertiaSubgroup p).subtype, ?_, ?_, hBM, ?_, ?_⟩
  · intro b hb
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
  · rw [Subgroup.coe_comap, Subgroup.coe_inf]
    exact (hU1.inter hWU).preimage continuous_subtype_val
  · intro a ha
    have hr : ∀ r : RatFunc (Qb p),
        algebraMap (RatFunc (Qb p)) T.KK r ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK) := by
      intro r
      refine IntermediateField.adjoin.mono (Qb p) _ _ ?_ (pt_rat r)
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, Finset.mem_coe]
      exact hxB
    have key := congrArg (fun y : T.M V => (y : T.KK)) (bs.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, Algebra.smul_def] at key
    rw [← key]
    refine IntermediateField.sum_mem _ (fun i _ => IntermediateField.mul_mem _ (hr _) ?_)
    exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (hbB i))
  · intro u hu
    have hu' : (u : padicAbsGaloisGroup p) ∈ U1 ⊓ WU := hu
    obtain ⟨e, he1, he2⟩ := hU1e _ hu'.1
    refine ⟨e, he1.1, he2, fun b hb => hact b e (hWNs b hb he1.2) ?_⟩
    rw [he2]
    exact hWUs b hb hu'.2

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.PT
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem towerForms_subset_of_le (hg : CrossedProductTowers.GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : Pre A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.Frm V ⊆ T.Frm N := by
  rintro g ⟨w, hw, h⟩
  exact ⟨w, (isForm_of_le hg ho T hV hw h hN hle).1, (isForm_of_le hg ho T hV hw h hN hle).2⟩

theorem ratioFieldPoints_le_of_le (hg : CrossedProductTowers.GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : Pre A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.KY V ≤ T.KY N := by
  refine IntermediateField.adjoin.mono _ _ _ ?_
  rintro z ⟨g, hg1, g', hg2, rfl⟩
  exact ⟨g, towerForms_subset_of_le hg ho T hV hN hle hg1, g', towerForms_subset_of_le hg ho T hV hN hle hg2, rfl⟩

theorem coordinate_ne_algebraMap_const (T : Pre0 A) (s : Qb p) : T.x ≠ algebraMap (Qb p) T.KK s := by
  intro h
  rw [Pre0.x, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK] at h
  have h2 := (algebraMap (RatFunc (Qb p)) T.KK).injective h
  have h3 := congrArg RatFunc.intDegree h2
  rw [RatFunc.intDegree_X, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at h3
  exact one_ne_zero h3

theorem ratioFieldPoints_eq_bot_of_not_two_forms (T : Pre0 A) {N : Subgroup X.F} (hn : ¬ Two T N) : T.KY N = ⊥ := by
  refine le_bot_iff.mp (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro z ⟨g, hg1, g', hg2, rfl⟩
  by_cases h0 : g' = 0
  · rw [h0, div_zero]; exact (⊥ : IntermediateField (Qb p) T.KK).zero_mem
  · have hd : ¬ LinearIndependent (Qb p) ![g, g'] := fun hi => hn ⟨g, hg1, g', hg2, hi⟩
    rw [LinearIndependent.pair_iff] at hd
    push Not at hd
    obtain ⟨s, t, hst, hne⟩ := hd
    have hs : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul, zero_add] at hst
      exact hne hs0 ((smul_eq_zero.mp hst).resolve_right h0)
    have hg : g = algebraMap (Qb p) T.KK (-(t / s)) * g' := by
      have : s • g = -(t • g') := eq_neg_of_add_eq_zero_left hst
      rw [Algebra.smul_def, Algebra.smul_def] at this
      have hs' : algebraMap (Qb p) T.KK s ≠ 0 := (map_ne_zero _).mpr hs
      rw [map_neg, map_div₀, neg_mul, div_mul_eq_mul_div, ← neg_div, ← this, mul_div_cancel_left₀ _ hs']
    rw [hg, mul_div_assoc, div_self h0, mul_one]
    exact IntermediateField.algebraMap_mem _ _

theorem exists_open_forall_le_two_forms (hg : CrossedProductTowers.GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) :
    ∃ V0 : Subgroup X.F, IsOpen (V0 : Set X.F) ∧
      ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → N ≤ V0 → Two T.toPre0 N := by
  obtain ⟨V0, hV0, hx⟩ := hT T.x
  refine ⟨V0, hV0, fun N hN hle => ?_⟩
  by_contra hn
  have h1 := ratioFieldPoints_le_of_le hg ho T hV0 hN hle hx
  rw [ratioFieldPoints_eq_bot_of_not_two_forms T.toPre0 hn, IntermediateField.mem_bot] at h1
  obtain ⟨s, hs⟩ := h1
  exact coordinate_ne_algebraMap_const T.toPre0 s hs.symm

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.S8
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem point_aeval_eq_eval (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (hio : IsEmbeddingOverConstants T G io) {m : ℕ}
    (g : Fin m → T.KK) (f : MvPolynomial (Fin m) (Qb p)) :
    io (MvPolynomial.aeval g f) =
      MvPolynomial.eval₂ (G.io.comp (algebraMap (Qb p) ℂ_[p])) (fun j => io (g j)) f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext fun s => hio s

theorem same_curve_of_proportional (T T' : Pre0 A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (io' : T'.KK →+* G.CC) (hio : IsEmbeddingOverConstants T G io) (hio' : IsEmbeddingOverConstants T' G io') (α β : G.CC) (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ SurfaceWeightOneHoms A V → T.IsDifferentialFormOf V w g → T'.IsDifferentialFormOf V w g' →
      io g * α = io' g' * β) : T.SameRatioCurve T' V := by
  intro m w g g' hj k f hf
  have key : α ^ k * io (MvPolynomial.aeval g f) = β ^ k * io' (MvPolynomial.aeval g' f) := by
    rw [point_aeval_eq_eval T G io hio, point_aeval_eq_eval T' G io' hio', ← eval2_const_mul_of_isHomogeneous _ hf, ← eval2_const_mul_of_isHomogeneous _ hf]
    congr 1
    funext j
    rw [mul_comm α, mul_comm β]
    exact h _ _ _ (hj j).1 (hj j).2.1 (hj j).2.2
  constructor
  · intro h0
    rw [h0, map_zero, mul_zero] at key
    exact (map_eq_zero io').mp ((mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hβ))
  · intro h0
    rw [h0, map_zero, mul_zero] at key
    exact (map_eq_zero io).mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hα))

theorem point_eq_on_ratioFieldPoints_of_proportional (T : Pre0 A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io io' : T.KK →+* G.CC)
    (hio : IsEmbeddingOverConstants T G io) (hio' : IsEmbeddingOverConstants T G io') (α β : G.CC) (hα : α ≠ 0)
    (h : ∀ g ∈ T.Frm V, io g * α = io' g * β) (h0 : ∃ g ∈ T.Frm V, g ≠ 0) :
    ∀ a ∈ T.KY V, io a = io' a := by
  obtain ⟨g0, hg0, hne⟩ := h0
  have hβ : β ≠ 0 := by
    intro hb
    have := h g0 hg0
    rw [hb, mul_zero] at this
    exact hne ((map_eq_zero io).mp ((mul_eq_zero.mp this).resolve_right hα))
  have key : ∀ g ∈ T.Frm V, io g = io' g * (β / α) := fun g hg => by
    rw [← mul_div_assoc, eq_div_iff hα, h g hg]
  let S : IntermediateField (Qb p) T.KK :=
    (RingHom.eqLocusField io io').toIntermediateField fun s => (hio s).trans (hio' s).symm
  have hS : T.KY V ≤ S := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z ⟨g, hg, g', hg', rfl⟩
    change io (g / g') = io' (g / g')
    rw [map_div₀, map_div₀, key g hg, key g' hg', mul_div_mul_right _ _ (div_ne_zero hβ hα)]
  intro a ha
  exact hS ha

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.S8
end

theorem AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.closedSurfaceTowers_Gens (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.GeneratorsOpenStabiliser p :=
  AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.PT.pt_Gens p (AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.closedSurfaceTowers_Gal p)
