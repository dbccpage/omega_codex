import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsAtPoint.TwoFormsOfWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointTransitivity

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
theorem exists_isMaximal_iff_exists_point {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k Ω] [Algebra K Ω] {d : ℕ} {t : Fin d → Ω} {R : Subalgebra K Ω} (hA : ∀ z, z ∈ CoordinateIntegralClosure k t ↔ z ∈ integralClosure R Ω)
    (hm : ∀ m : Ideal (integralClosure R Ω), m.IsMaximal ↔ ∃ x : RationalPoints₂ k t, ∀ y a, y.1 = a.1 → (y ∈ m ↔ x a = 0)) (P : Ideal (integralClosure R Ω) → Prop) (T : RationalPoints₂ k t → Prop)
    (H : ∀ I y, (∀ v a, v.1 = a.1 → (v ∈ I ↔ y a = 0)) → (P I ↔ T y)) : (∃ I, I.IsMaximal ∧ P I) ↔ ∃ y, T y := by
  refine ⟨fun ⟨I, h, w⟩ => ((hm I).1 h).imp fun y hy => (H I y hy).1 w, ?_⟩
  rintro ⟨y, w⟩
  let f : integralClosure R Ω →+* CoordinateIntegralClosure k t := (algebraMap _ Ω).codRestrict _ fun z => (hA _).2 z.2
  have hy : ∀ v a, v.1 = a.1 → (v ∈ (RingHom.ker y).comap f ↔ y a = 0) := fun v a h => by
    rw [show a = f v from Subtype.ext h.symm, Ideal.mem_comap, RingHom.mem_ker]
  exact ⟨_, (hm _).2 ⟨y, hy⟩, (H _ y hy).2 w⟩
theorem markedNormalForm_of_doubleExists_of_doubleOfExtension (db : DoubleExists) (cn : DoubleOfMapProperties) (da : DoubleOfExtension) : MarkedNormalForm := by
  intro p _ K _ _ _ hp Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g n a b x j π u hF hR hs hpro hj hi hπ ho hk hu hx
  subst hF hR
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨c⟩ : Nonempty (Qb p →ₐ[ℚ_[p]] Ω) := ⟨IsAlgClosed.lift⟩
  let _ : Algebra (Qb p) Ω := c.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun x => (c.commutes x).symm
  have : IsScalarTower ℚ_[p] (IntermediateField.adjoin K (A : Set Ω)) Ω := .of_algebraMap_eq fun _ => rfl
  have hc : ∀ x : ℚ_[p], algebraMap K Ω (algebraMap _ _ x) = algebraMap (Qb p) Ω (algebraMap _ _ x) := fun x => (c.commutes x).symm
  obtain ⟨r, cr, hr⟩ := exists_continuous_restriction_to_constants p (IntermediateField.adjoin K (A : Set Ω)) Ω
  obtain ⟨d, t, ht, tb, hA, hm⟩ := m_no ℚ_[p] K (Qb p) Ω A hc
  obtain ⟨S, hS⟩ := fieldRange_adjoin_eq_subfield_closure (k₀ := ℚ_[p]) A (Set.range t) (Set.range_subset_iff.2 ht)
  have pp : ProP p Q := fun N h _ => hpro ⟨N, h⟩
  obtain ⟨Y, i, i', ρ, τ, o, hd, h1⟩ := db p Q g n a b x hp pp hs
  let M : MarkedGroupWithDouble p :=
    { Q := Q, g := g, n := n, a := a, b := b, x := x, u := u, Y := Y, i := i, i' := i', r := ρ, t := τ, o := o, pro := pp, mk' := hs
      lop := fun c => ⟨(hx c).1, (hx c).2.1⟩, dbl := hd, one := h1 }
  have ch := cyclotomicCharacter_eq_padicCyclotomicChar π (fun e => r (π e)) fun e => hr (π e)
  have by' : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (padicCyclotomicChar (r (π e))) τ := fun e => by
    choose q hq using fun c => (hx c).2.2 e
    refine ⟨q, ?_, fun c => hi ((hκ _ _).trans ((hq c).trans (by rw [ch]))) ⟩
    rw [(hj.isClosedEmbedding hi).isInducing.continuous_iff, show j ∘ κ e = fun q => e * j q * e⁻¹ from funext (hκ e)]
    fun_prop
  obtain ⟨E', _, _, _, _, _, _, j', κ', π', m, ov, c1, c2, c3, c4, c5, c6⟩ := da p M E _ j κ π _ hj hi hπ hk hκ by'
  have pm : ∀ e, π' (m e) = π e := DFunLike.congr_fun c5
  have hq : ∀ q, π' (j' q) = 1 := fun q => c4.ge ⟨q, rfl⟩
  let Z : Ac Y := { E := E', j := j', κ := κ', pr := r.comp π', con := ⟨c1, c2, cr.comp c3⟩,
                    inn := fun e q => ⟨c6 e q, by rw [MonoidHom.comp_apply, hq, map_one]⟩ }
  choose De hD using exists_subgroup_mem_iff_mv_self hA π' (r.comp π') (IntermediateField.algebra_adjoin_le_adjoin K _)
  let W : HigherBaseExtension Z :=
    { Ω := Ω, F := IntermediateField.adjoin K (A : Set Ω), d := d, t := t, S := S, π := π', De := De, tb := tb
      con := ⟨c3, fun s => (ho s).elim fun e h => ⟨m e, (pm e).trans h⟩, c4⟩
      gen := by rw [hS]; simp only [hc]
      pr := fun e => hr (π' e)
      de := hD
      unr := fun y z he h0 => by
        obtain ⟨w, e, rfl⟩ := ov.2.2.2.2.2.2.1 z
        have e1 : π' (j' w * m e) = π e := by rw [map_mul, hq, pm, one_mul]
        have e2 : r (π e) = 1 := (congrArg r e1).symm.trans h0
        obtain ⟨q, h2⟩ := exists_eq_conj_of_mv_self hA π (r.comp π) j κ hi hk hκ hm hu y e (by
          have := (hD y _).1 he
          rwa [MonoidHom.comp_apply, e1] at this) e2
        have h3 := ov.2.2.2.2.2.1 e
        obtain ⟨τ', h4⟩ := by' e
        simp only [e2, h2, map_one] at h3 h4
        have h5 := (((cn p M).2 _ _).1 τ' h4).1.unique h3 ((cn p M).1 q)
        refine ⟨w * i q, ?_⟩
        show κ' _ = _
        rw [map_mul, h5, map_mul]
        congr 1
        exact MulEquiv.ext fun v => c2 ((c6 _ _).trans (by simp)) }
  have e9 : ∀ e, Z.pr (m e) = r (π e) := fun e => congrArg r (pm e)
  have e0 : Z.pr ∘ m = fun e => r (π e) := funext e9
  have H := exists_isMaximal_iff_exists_point hA hm (fun I => HasHodgeTateWeightsZeroOne p j π I) (fun y => HasWeightsZeroOneAlong p (κ ·) (Z.pr ∘ m) (m ⁻¹' W.De y)) fun I y h => by
    rw [e0]
    refine Wq_iff_Wg π _ hc (fun e => hr (π e)) j _ hi hκ I _ fun e => ((hD y (m e)).trans ?_).trans (kq_iff_mv_self hA h (π e) (r (π e)) (hr (π e))).symm
    rw [MonoidHom.comp_apply, pm]; rfl
  refine ⟨‹_›, M, Z, W, E, _, _, ‹_›, ‹_›, ‹_›, j, κ, m, ?_, H, Iff.rfl, ?_, ?_⟩
  · rwa [show (fun e => padicCyclotomicChar (Z.pr (m e))) = fun e => padicCyclotomicChar (r (π e)) from funext fun e => by rw [e9 e]]
  · refine iff_of_eq (congrArg _ (Set.ext fun k => exists_congr fun e => and_congr ?_ ?_))
    · exact (mem_geometric_galois_iff_restrict_eq_one π _ hc (fun e => hr (π e)) e).trans (iff_of_eq (congrArg (· = 1) (e9 e).symm))
    · exact ⟨fun h => funext fun v => hi ((hκ e v).trans (h v).symm), fun h v => (congrArg j (congrFun h v)).symm.trans (hκ e v)⟩
  · exact iff_of_eq (congrArg _ c5.symm)
end ProPGrothendieck.MarkedSurfaceGroups
