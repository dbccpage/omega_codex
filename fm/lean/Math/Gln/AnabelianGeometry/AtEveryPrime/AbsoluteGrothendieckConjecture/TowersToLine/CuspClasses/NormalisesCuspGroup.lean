import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem movesPlace_mul₂_atEveryPrime (T : Pre0AtEveryPrime A) {d d' : X.F} {O O' O'' : Place (Qb p) T.KK} (h : T.MapsPlaceTo₃ d O O') (h' : T.MapsPlaceTo₃ d' O' O'') :
    T.MapsPlaceTo₃ (d' * d) O O'' := by
  refine ⟨T.D.mul_mem h'.1 h.1, fun z => ?_⟩
  rw [h.2, h'.2, geometricAction_eq_act_inl_atEveryPrime T h.1, geometricAction_eq_act_inl_atEveryPrime T h'.1, geometricAction_eq_act_inl_atEveryPrime T (T.D.mul_mem h'.1 h.1), ← RingAut.mul_apply, ← map_mul]
  have : (⟨SemidirectProduct.inl d', h'.1⟩ * ⟨SemidirectProduct.inl d, h.1⟩ : T.E) =
    ⟨SemidirectProduct.inl (d' * d), T.D.mul_mem h'.1 h.1⟩ := Subtype.ext (map_mul _ _ _).symm
  rw [this]

theorem movesPlace_one_atEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) : T.MapsPlaceTo₃ 1 O O := by
  refine ⟨T.D.one_mem, fun z => ?_⟩
  have : (⟨SemidirectProduct.inl 1, T.D.one_mem⟩ : T.E) = 1 := Subtype.ext (map_one _)
  rw [geometricAction_eq_act_inl_atEveryPrime T T.D.one_mem, this, map_one]
  rfl

theorem movesPlace_inv₂_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.MapsPlaceTo₃ d O O') : T.MapsPlaceTo₃ d⁻¹ O' O := by
  refine ⟨T.D.inv_mem h.1, fun z => ?_⟩
  rw [h.2, geometricAction_eq_act_inl_atEveryPrime T h.1, geometricAction_eq_act_inl_atEveryPrime T (T.D.inv_mem h.1), ← RingAut.mul_apply, ← map_mul]
  have : (⟨SemidirectProduct.inl d, h.1⟩ * ⟨SemidirectProduct.inl d⁻¹, T.D.inv_mem h.1⟩ : T.E) = 1 :=
    Subtype.ext (by change SemidirectProduct.inl d * SemidirectProduct.inl d⁻¹ = 1; rw [← map_mul]; simp)
  rw [this, map_one]
  rfl

theorem movesPlace_pow_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} {O : Place (Qb p) T.KK} (h : T.MapsPlaceTo₃ d O O) (k : ℕ) : T.MapsPlaceTo₃ (d ^ k) O O := by
  induction k with
  | zero => rw [pow_zero]; exact movesPlace_one_atEveryPrime T O
  | succ k ih => rw [pow_succ]; exact movesPlace_mul₂_atEveryPrime T h ih

theorem exists_movesPlace_to_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (h : d ∈ T.D) (O : Place (Qb p) T.KK) : ∃ O', T.MapsPlaceTo₃ d O' O := by
  refine ⟨⟨O.1.comap (T.act ⟨SemidirectProduct.inl d, h⟩ : T.KK ≃+* T.KK).toRingHom, fun c => ?_, fun h1 => ?_⟩,
    h, fun z => ?_⟩
  · change T.act _ _ ∈ O.1
    rw [act_algebraMap_of_right_eq_one₂_atEveryPrime T _ rfl]
    exact O.2.1 c
  · refine O.2.2 (eq_top_iff.mpr fun z _ => ?_)
    obtain ⟨w, rfl⟩ := (T.act ⟨SemidirectProduct.inl d, h⟩ : T.KK ≃+* T.KK).surjective z
    have : w ∈ O.1.comap (T.act ⟨SemidirectProduct.inl d, h⟩ : T.KK ≃+* T.KK).toRingHom := by
      rw [h1]; trivial
    exact this
  · rw [geometricAction_eq_act_inl_atEveryPrime T h]
    rfl

theorem movesPlace_twisted_conj_atEveryPrime (T : Pre0AtEveryPrime A) {ν : X.F} {O : Place (Qb p) T.KK} (h : T.MapsPlaceTo₃ ν O O) (e : T.E)
    (he : ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1) :
    T.MapsPlaceTo₃ ((e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν * ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹) O O := by
  have h1 : (SemidirectProduct.inl ((e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν * ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹) : ArithSemidirectProduct₂AtEveryPrime A) =
      (e : ArithSemidirectProduct₂AtEveryPrime A) * SemidirectProduct.inl ν * (e : ArithSemidirectProduct₂AtEveryPrime A)⁻¹ := by
    ext
    · simp
    · simp
  have h2 : (e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν * ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹ ∈ T.D := by
    change SemidirectProduct.inl _ ∈ T.E
    rw [h1]
    exact T.E.mul_mem (T.E.mul_mem e.2 h.1) (T.E.inv_mem e.2)
  refine ⟨h2, fun z => ?_⟩
  have h3 : (⟨_, h2⟩ : T.E) = e * ⟨SemidirectProduct.inl ν, h.1⟩ * e⁻¹ := Subtype.ext h1
  rw [geometricAction_eq_act_inl_atEveryPrime T h2, h3, map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, ← he, ← geometricAction_eq_act_inl_atEveryPrime T h.1, ← h.2,
    he (T.act e⁻¹ z), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem mem_cuspGroup_of_fixes_place_atEveryPrime (hc : CentraliserPropertiesAtEveryPrime p) (T : PreAtEveryPrime A) {O : Place (Qb p) T.KK} {c : Fin X.n} {t d : X.F} (hd : d ≠ 1)
    (hm : T.MapsPlaceTo₃ d O O) (hI : d ∈ Cyc (t * X.x c * t⁻¹)) {d' : X.F} (hm' : T.MapsPlaceTo₃ d' O O) :
    d' ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c', t', h⟩ := T.cusp O
  have h1 := h ⟨_, hm.1⟩ rfl fun z => by rw [hm.2, geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime hm.1]
  have h2 := h ⟨_, hm'.1⟩ rfl fun z => by rw [hm'.2, geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime hm'.1]
  exact (hc X c t d hI hd).2.1 _ h1 h2

theorem exists_pow_mem_of_isOpen₄_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (d : X.F) : ∃ k : ℕ, 0 < k ∧ d ^ k ∈ V := by
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, h0, -, hk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := V)) d
  exact ⟨k, h0, hk⟩

theorem exists_canonical_generator_at_branch_place_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (hc : CentraliserPropertiesAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {O : Place (Qb p) T.KK} {c : Fin X.n} {t d : X.F} (hd : d ≠ 1) (hm : T.MapsPlaceTo₃ d O O)
    (hI : d ∈ Cyc (t * X.x c * t⁻¹)) :
    ∃ ν, T.Gen V O ν ∧ ν ≠ 1 ∧ ν ∈ V ∧ T.MapsPlaceTo₃ ν O O ∧ ν ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨ν, hν, -⟩ := ((hg X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
  obtain ⟨k, h0, hk⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime hV d
  have h1 := (hν.1 ν).mp (self_cyc ν)
  refine ⟨ν, hν, fun h => ?_, h1.1, h1.2, mem_cuspGroup_of_fixes_place_atEveryPrime hc T hd hm hI h1.2⟩
  have h2 := (hν.1 _).mpr ⟨hk, movesPlace_pow_atEveryPrime _ hm k⟩
  have h3 : Cyc (1 : X.F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
  rw [h] at h2
  exact (hc X c t d hI hd).1 k h0 (h3 h2)

theorem normalises_cuspGroup_of_preserves_place_atEveryPrime (hc : CentraliserPropertiesAtEveryPrime p) (T : PreAtEveryPrime A) {O : Place (Qb p) T.KK} {c : Fin X.n} {t v ν y : X.F}
    {U V : Subgroup X.F} (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hVU : V ≤ U) (hyV : y ∈ V) (hv : v ∈ V)
    (hν : ν ≠ 1) (hνV : ν ∈ V) (hm : T.MapsPlaceTo₃ ν O O) (hI : ν ∈ Cyc (v * t * X.x c * (v * t)⁻¹)) (e : T.E)
    (he : ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1) (heV : (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ V)
    (hk : ∀ w ∈ V, A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right w ∈ V) :
    (v⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right v) * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right y *
      (v⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right v)⁻¹ ∈ Cyc y := by
  set f := v⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right v with hf
  have hfV : f ∈ V := V.mul_mem (V.mul_mem (V.inv_mem hv) heV) (hk v hv)
  have hvt : v * t * X.x c * (v * t)⁻¹ = v * (t * X.x c * t⁻¹) * v⁻¹ := by group
  have h1 := mem_cuspGroup_of_fixes_place_atEveryPrime hc T hν hm hI (movesPlace_twisted_conj_atEveryPrime T.toPre0AtEveryPrime hm e he)
  rw [hvt, cyc_conj_iff] at h1 hI
  have h2 : v⁻¹ * ν * v ∈ Cyc y := by
    rw [hy]
    exact ⟨hI, hVU (V.mul_mem (V.mul_mem (V.inv_mem hv) hνV) hv)⟩
  have h3 := conj_mem_cyc_conj_of_mem₄ f (map_mem_cyc_map₂ (A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right).toMonoidHom
    (A.cont.comp (Continuous.prodMk_right _)) h2)
  have h4 : f * (A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right).toMonoidHom (v⁻¹ * ν * v) * f⁻¹ =
      v⁻¹ * ((e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν * ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹) * v := by
    simp only [hf, MulEquiv.coe_toMonoidHom, map_mul, map_inv]
    group
  rw [h4] at h3
  have h5 : v⁻¹ * ((e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν * ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹) * v ≠ 1 := by
    intro h
    apply hν
    apply (A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right).injective
    rw [map_one]
    have h6 : A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν = ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹ * v *
      (v⁻¹ * ((e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν * ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹) * v) * v⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A).left := by group
    rw [h6, h]
    group
  rw [hy]
  exact ⟨(hc X c t _ h1 h5).2.1 _ h3 (self_cyc _), hVU (V.mul_mem (V.mul_mem hfV (hk y hyV)) (V.inv_mem hfV))⟩

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
