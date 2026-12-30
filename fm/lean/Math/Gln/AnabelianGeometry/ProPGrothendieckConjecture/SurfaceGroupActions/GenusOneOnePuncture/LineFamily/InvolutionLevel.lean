import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q]
def characterKerModPow (l : ContinuousPadicCharacter p Q) (n : ℕ) : OpenSubgroup Q where
  carrier := {q | ‖(l.1 q).toAdd‖ ≤ (p : ℝ) ^ (-n : ℤ)}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    show ‖(l.1 (a * b)).toAdd‖ ≤ _
    rw [map_mul, toAdd_mul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  inv_mem' := fun {a} ha => by
    show ‖(l.1 a⁻¹).toAdd‖ ≤ _
    rwa [map_inv, toAdd_inv, norm_neg]
  isOpen' := by
    have := (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-n : ℤ)) (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))).preimage
      (continuous_toAdd.comp l.2)
    convert this using 1
    ext q
    simp
theorem mem_characterKerModPow_iff (l : ContinuousPadicCharacter p Q) (n : ℕ) (q) : q ∈ characterKerModPow l n ↔ (p : ℤ_[p]) ^ n ∣ (l.1 q).toAdd :=
  (PadicInt.norm_le_pow_iff_mem_span_pow _ n).trans Ideal.mem_span_singleton
theorem mem_characterKerModPow_of_eq_one {l : ContinuousPadicCharacter p Q} {n : ℕ} {q} (h : l.1 q = 1) : q ∈ characterKerModPow l n := (mem_characterKerModPow_iff l n q).2 (by rw [h]; exact dvd_zero _)
variable [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q)
theorem level_ord_eq_one (N : Subgroup Q) (hN : IsOpen (N : Set Q)) (hn : N.Normal) (hT : ∀ (O : Place k T.KK) d, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d ∈ N) (V' : Place k (fx k T.af N))
    (V : Place k (fx k T.af ⊤)) (t : fx k T.af ⊤) (h : V'.1.comap (inclusion (tower_fixedField_top_le T N) : _ →+* fx k T.af N) = V.1)
    (ht : IsUnif V t) : FunctionFieldAdelesRiemannRoch.ord V' (inclusion (tower_fixedField_top_le T N) t) = 1 := by
  obtain ⟨g, hg⟩ := T.curveCondition
  let _ : Algebra (fx k T.af ⊤) (fx k T.af N) := (inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af ⊤) (fx k T.af N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx k T.af ⊤) (fx k T.af N) := (tower_finrank_level_eq_index T N hN).1
  have hd : Module.finrank (fx k T.af ⊤) (fx k T.af N) = N.index := (tower_finrank_level_eq_index T N hN).2
  obtain ⟨m, _, _, _, -⟩ := exists_genus_of_finite_extension (L := fx k T.af N) hg
  obtain ⟨_, _, _, -⟩ := hg
  obtain ⟨h1, h2, h3⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k (fx k T.af ⊤) (fx k T.af N)).2 V t ht
  have hc := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.index_le_ncard_places_over ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (fx k T.af ⊤).val (fx k T.af N).val (inclusion (tower_fixedField_top_le T N)) T.lin (base_level_is_fixed_field T) N N hN
    (level_is_fixed_field_of_subgroup T N) (fun _ => rfl) hn le_rfl V (fun O _ f hf => hT O f hf) h1
  rw [finsum_mem_eq_finite_toFinset_sum _ h1] at h3
  exact ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.eq_one_of_sum_eq_of_le_card h1.toFinset _ _ (fun a ha => h2 a (h1.mem_toFinset.1 ha)) h3
    (by rw [hd, ← Set.ncard_eq_toFinset_card _ h1]; exact hc) V' (h1.mem_toFinset.2 h)
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_level_deg_eq_index_mul_relfinrank {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) (N : OpenSubgroup Q) (hn : N.toSubgroup.Normal) (hT : ∀ (O : Place k T.KK) d, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d ∈ N) :
    ∃ (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK), i.fieldRange = fx k T.af N ∧ i M.x = x ∧ M.deg = N.toSubgroup.index * relfinrank k⟮x⟯ (fx k T.af ⊤) ∧ (∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.e P ≤ relfinrank k⟮x⟯ (fx k T.af ⊤)) ∧ ∀ B, IsUnramifiedOutside₄ x B → M.IsEtaleOutside B := by
  let A := fx k T.af ⊤
  let B := fx k T.af N.toSubgroup
  let x0 : A := ⟨x, hx⟩
  have ht0 : Transcendental k x0 := fun ha => ht (ha.algHom A.val)
  have hf : FiniteDimensional k⟮x0⟯ A := by
    obtain ⟨_, _, _, _, -⟩ := T.curveCondition
    exact (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k A _ ht0).1
  let φ := RatFunc.algEquivOfTranscendental x0 ht0
  let iA : Algebra (RatFunc k) A := ((algebraMap k⟮x0⟯ A).comp φ.toRingEquiv.toRingHom).toAlgebra
  have lA : IsScalarTower k (RatFunc k) A := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = algebraMap k⟮x0⟯ A (φ _)
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
  have hA : Module.finrank (RatFunc k) A = Module.finrank k⟮x0⟯ A :=
    Algebra.finrank_eq_of_equiv_equiv φ.toRingEquiv (RingEquiv.refl A) (RingHom.ext fun _ => rfl)
  have jA : FiniteDimensional (RatFunc k) A := Module.finite_of_finrank_pos (hA ▸ Module.finrank_pos)
  have hX : algebraMap (RatFunc k) A RatFunc.X = x0 := by
    change ((φ RatFunc.X : k⟮x0⟯) : A) = x0
    rw [RatFunc.algEquivOfTranscendental_apply]
    simp
  have hR : relfinrank k⟮x⟯ A = Module.finrank k⟮x0⟯ A := by
    rw [← relfinrank_top_right, ← relfinrank_map_map _ _ A.val, adjoin_map, Set.image_singleton,
      ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  let _ : Algebra A B := (inclusion (tower_fixedField_top_le T N.toSubgroup)).toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional A B := (tower_finrank_level_eq_index T _ N.isOpen).1
  have hd : Module.finrank A B = N.toSubgroup.index := (tower_finrank_level_eq_index T _ N.isOpen).2
  let iB : Algebra (RatFunc k) B := ((algebraMap A B).comp (algebraMap (RatFunc k) A)).toAlgebra
  have : IsScalarTower (RatFunc k) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have jB : FiniteDimensional (RatFunc k) B := Module.Finite.trans A B
  have lB : IsScalarTower k (RatFunc k) B := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) A B, ← IsScalarTower.algebraMap_apply k (RatFunc k) A,
      ← IsScalarTower.algebraMap_apply]
  let M : CoordinatisedFunctionField k := { F := B }
  have hMx : M.x = algebraMap A B x0 := by rw [← hX]; rfl
  have hMc : ∀ c, M.x - M.κ c = algebraMap A B (x0 - algebraMap k A c) := fun c => by rw [hMx]; rfl
  have ho : ∀ P : Place k B, ∃ V : Place k A, ∀ f, FunctionFieldAdelesRiemannRoch.ord P (algebraMap A B f) = FunctionFieldAdelesRiemannRoch.ord V f := fun P => by
    obtain ⟨V, hV⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k A B).1 P
    obtain ⟨t, hu⟩ := exists_isUnif_thm V
    refine ⟨V, fun f => ?_⟩
    rw [FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul hV hu, show FunctionFieldAdelesRiemannRoch.ord P (algebraMap A B t) = 1 from level_ord_eq_one T _ N.isOpen hn hT P V t hV hu, one_mul]
  refine ⟨M, B.val, fieldRange_val B, by rw [hMx]; rfl, ?_, fun P => ?_, fun S hS P hP => ?_⟩
  · change Module.finrank (RatFunc k) B = _ * relfinrank k⟮x⟯ A
    rw [hR, ← hA, ← hd, mul_comm, Module.finrank_mul_finrank]
  · change _ ≤ ((relfinrank k⟮x⟯ A : ℕ) : ℤ)
    obtain ⟨V, hV⟩ := ho P
    rw [hR]
    unfold CoordinatisedFunctionField.e
    split_ifs
    · rw [hMc]
      exact (hV _).trans_le (ord_sub_algebraMap_le_finrank_adjoin ht0 V _)
    · rw [hMx]
      exact (congrArg Neg.neg (hV _)).trans_le (neg_ord_le_finrank_adjoin ht0 V)
  · obtain ⟨O, hO⟩ := (level_places_extend_and_restrict T _ N.isOpen).1 P
    have h1 := NodalCurveReduction.valuation_sub_ev_lt_one P hP.1
    have h2 : B.val (M.x - M.κ (CoordinatisedFunctionField.ev P M.x)) = x - algebraMap k T.KK (CoordinatisedFunctionField.ev P M.x) := by rw [hMc]; rfl
    have h3 := hS.2 O _ hP.2 (h2 ▸ (valuation_map_lt_one_iff_of_comap_eq₂ _ hO _).2 h1)
    unfold CoordinatisedFunctionField.e
    rw [if_pos hP.1]
    refine FunctionFieldAdelesRiemannRoch.ord_unif P ⟨NodalCurveReduction.x_sub_const_ne_zero _, h1, fun z hz => (valuation_map_le_iff_of_comap_eq _ hO _ _).1 ?_⟩
    exact (h3 _ ((valuation_map_lt_one_iff_of_comap_eq₂ _ hO _).2 hz)).trans_eq (congrArg _ h2.symm)
variable [T2Space Q]
theorem exists_punctured_level_over_line_index_two (hp : p ≠ 2) (pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {x ι κ} (x1 : x ∈ fx k T.af ⊤) (ov : T.LiesOverWithActionFixing id ι κ {x}) (hy : ∃ y ∈ fx k T.af ⊤, ι y ≠ y)
    (N : OpenSubgroup Q) (hn : N.toSubgroup.Normal) (hκ : ∀ d, κ d ∈ N → d ∈ N) (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK) (hi : i.fieldRange = fx k T.af N)
    (hx : i M.x = x) (hd : M.deg = N.toSubgroup.index * 2) : IsGalois (RatFunc k) M.F ∧ ∃ (φ : Q →* (M.F ≃ₐ[RatFunc k] M.F)) (s : M.F ≃ₐ[RatFunc k] M.F),
      (∀ d z, i (φ d z) = T.af d (i z)) ∧ (∀ z, i (s z) = ι (i z)) ∧ φ.ker = N ∧ s ∉ φ.range ∧ φ.range.index = 2 ∧ ∀ g ∈ φ.range, g * g = 1 → g = 1 := by
  obtain ⟨⟨o1, o2, o3⟩, y, y1, y2⟩ := And.intro ov hy
  have inj : Function.Injective i := i.toRingHom.injective
  choose f hf using fun d => exists_algEquiv_restrict_of_preserves_fieldRange M i (T.af d) (T.lin.1 d) (hx ▸ (tower_mem_fixedField_top_iff T _).1 x1 d) fun z hz => by
    rw [hi, tower_mem_fixedField_iff] at hz ⊢
    intro n h
    have := congrArg (T.af d) (hz _ (hn.conj_mem' n h d))
    rwa [← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul] at this
  obtain ⟨s, hs⟩ := exists_algEquiv_restrict_of_preserves_fieldRange M i ι o1 (hx ▸ o3 _ (Finset.mem_singleton_self _)) fun z hz => by
    rw [hi, tower_mem_fixedField_iff] at hz ⊢
    intro n h
    obtain ⟨n, rfl⟩ := κ.surjective n
    rw [← o2, hz n (hκ n h)]
  let φ : Q →* (M.F ≃ₐ[RatFunc k] M.F) := MonoidHom.mk' f fun a b => AlgEquiv.ext fun z => inj (by
    rw [AlgEquiv.mul_apply, hf, hf, hf, map_mul]; rfl)
  have hφ : ∀ d z, i (φ d z) = T.af d (i z) := hf
  have hk : φ.ker = N := by
    ext d
    refine ⟨fun h => ?_, fun h => AlgEquiv.ext fun z => inj ?_⟩
    · obtain ⟨n, n1, n2⟩ := ((towerGaloisCorrespondence_holds k _ T).2.1 N N.isOpen).2.2 (T.af d) fun z hz => by
        obtain ⟨z, rfl⟩ : z ∈ i.fieldRange := hi ▸ hz
        exact (hφ d z).symm.trans (by rw [MonoidHom.mem_ker.1 h]; rfl)
      exact T.inj n2 ▸ n1
    · exact (hφ d z).trans ((tower_mem_fixedField_iff T _ _).1 (hi ▸ ⟨z, rfl⟩) d h)
  have ns : s ∉ φ.range := by
    rintro ⟨d, rfl⟩
    obtain ⟨z, rfl⟩ : y ∈ i.fieldRange := hi ▸ tower_fixedField_top_le T _ y1
    exact y2 ((hs z).symm.trans ((hφ d z).trans ((tower_mem_fixedField_top_iff T _).1 y1 d)))
  have c1 : Nat.card φ.range = N.toSubgroup.index := by rw [← hk, Subgroup.index_ker]
  have c2 := φ.range.card_mul_index
  have c3 : Nat.card (M.F ≃ₐ[RatFunc k] M.F) ≤ M.deg := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have c4 : φ.range.index ≠ 1 := fun h => ns (Subgroup.index_eq_one.1 h ▸ Subgroup.mem_top s)
  have c5 : φ.range.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have c6 : 0 < Nat.card φ.range := Nat.card_pos
  have c7 : φ.range.index = 2 := by
    rw [← c2, hd, ← c1] at c3
    have := Nat.le_of_mul_le_mul_left c3 c6
    omega
  refine ⟨IsGalois.of_card_aut_eq_finrank _ _ (by rw [← c2, c7, c1, ← hd]; rfl), φ, s, hφ, hs, hk, ns, c7, fun g hg h => ?_⟩
  obtain ⟨e, he⟩ := pro N
  have h1 := Subgroup.orderOf_dvd_natCard _ hg
  have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq, h])
  rw [c1, he] at h1
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left e ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)) h1 h2)
end ProPGrothendieck.SurfaceActionWeightCriterion
