import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa DiscTree₂ IsTreeOfFinset MapsPlace MapsVertex MapsDirection)
open scoped Classical
theorem exists_quotient_action_on_level {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Y.Q) (N : Subgroup Y.Q) [hN : N.Normal]
    (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK) (hm : ∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N, T.af c w = w) (hx : i M.x ∈ fx k T.af ⊤) :
    ∃ ρ : Y.Q ⧸ N →* (M.F ≃ₐ[RatFunc k] M.F), ∀ (d : Y.Q) f, i (ρ d f) = T.af d (i f) := by
  have hj : Function.Injective i := i.toRingHom.injective
  have h0 : ∀ d, ∃ γ : M.F ≃ₐ[RatFunc k] M.F, ∀ f, i (γ f) = T.af d (i f) := fun d => by
    have h1 : ∀ f, ∃ g, i g = T.af d (i f) := fun f => (hm _).2 fun c hc => by
      have := (hm _).1 ⟨f, rfl⟩ _ (hN.conj_mem' c hc d)
      rw [← RingAut.mul_apply, ← map_mul, show c * d = d * (d⁻¹ * c * d) by group, map_mul, RingAut.mul_apply, this]
    choose g hg using h1
    have h2 : ∀ u, T.af d (i (algebraMap (RatFunc k) M.F u)) = i (algebraMap (RatFunc k) M.F u) := fun u => by
      have h3 : ∀ q : k[X], T.af d (i (algebraMap (RatFunc k) M.F (algebraMap _ _ q))) = i (algebraMap (RatFunc k) M.F (algebraMap _ _ q)) := fun q => by
        induction q using Polynomial.induction_on with
        | C a => rw [RatFunc.algebraMap_C, NodalCurveReduction.algebraMap_ratFunc_C_eq_const₂, i.commutes, T.lin.1]
        | add q q' h h' => simp only [map_add, h, h']
        | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, map_mul, h, RatFunc.algebraMap_X]; exact congrArg _ ((tower_mem_fixedField_top_iff T _).1 hx d)
      rw [← u.num_div_denom]
      simp only [map_div₀, h3]
    let γ : M.F →ₐ[RatFunc k] M.F :=
      { toFun := g, map_one' := hj (by simp [hg]), map_zero' := hj (by simp [hg]), map_mul' := fun a b => hj (by simp [hg]), map_add' := fun a b => hj (by simp [hg])
        commutes' := fun u => hj (by rw [hg, h2]) }
    exact ⟨AlgEquiv.ofBijective γ (Algebra.IsAlgebraic.algHom_bijective γ), hg⟩
  choose g hg using h0
  let φ : Y.Q →* (M.F ≃ₐ[RatFunc k] M.F) := MonoidHom.mk' g fun a b => AlgEquiv.ext fun f => hj (by
    rw [AlgEquiv.mul_apply, hg, hg, hg, map_mul, RingAut.mul_apply])
  refine ⟨QuotientGroup.lift N φ fun c hc => AlgEquiv.ext fun f => hj ?_, fun d f => hg d f⟩
  exact (hg c f).trans ((hm _).1 ⟨f, rfl⟩ c hc)
theorem fixedGaussPointExists_of_levelFixedVertex : G0 → SurfaceActionWeightCriterion.TowerLevelFields → SurfaceActionWeightCriterion.GaussPointExtension → LevelFixedVertex → SurfaceGroupQuotientExists → TowerLevelUnramified → TowerLevelDirections → FixedGaussPointExists := by
  intro ⟨_, g0, _⟩ lv gx on1 gq unr dir p _ Y k _ _ _ T hF k₀ _ _ _ O π x hπ hx 𝒯 B hT hE hfr
  obtain ⟨⟨N, hD, hgen⟩, -⟩ := gq p Y
  obtain ⟨M, i, hi, rfl, hg, -, -, hEt⟩ := lv p Y k T hF x hx hE.1 N.toOpenSubgroup
  obtain ⟨Φ⟩ := g0 k k₀ O π hπ M 𝒯.I 𝒯.c 𝒯.ρ fun j => (hT.ne j).1
  have hm : ∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N.toSubgroup, T.af c w = w := fun w => (hi ▸ tower_mem_fixedField_iff T N.toSubgroup w :)
  have hj : Function.Injective i := i.toRingHom.injective
  obtain ⟨ρ, hρ⟩ := exists_quotient_action_on_level T N.toSubgroup M i hm hx
  obtain ⟨d1, d2⟩ := dir p Y k T hF k₀ O π _ hπ hx 𝒯 B hT hE N.toOpenSubgroup M i Φ hi rfl
  have hr : (2 * FunctionFieldAdelesRiemannRoch.gen k M.F - 2 : ℤ) = N.toSubgroup.index * (2 * Y.g - 2) := by
    have h0 := hD.2.2.2.2.1
    have h1 : 1 ≤ Y.g := by
      by_contra h
      have h2 : Y.g = 0 := by omega
      rw [h2] at h0
      have : (0 : ℤ) ≤ N.toSubgroup.index := Int.natCast_nonneg _
      push_cast at h0
      omega
    rw [hg]
    push_cast [Nat.cast_sub h1]
    ring
  obtain ⟨v, hv, hgv⟩ := on1 k k₀ O π hπ 𝒯 B M Φ hT (hEt B hE) p _ ρ (hr ▸ hD) (fun γ P h => by
      obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective γ
      exact (QuotientGroup.eq_one_iff d).2 ((unr p Y k T hF N.toOpenSubgroup M i hi P).2 d _ (hρ d) h)) fun γ δ h => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨R, W, h1, h2, h3⟩ := d1 δ
    obtain ⟨n, hn, e⟩ := (d2 _ R W h1 h2).2.2 (W.comap (T.af d : T.KK →+* T.KK)) fun f => by
      change T.af d (i f) ∈ W ↔ _
      rw [← hρ, (h3 _).2, (h3 _).2]
      exact and_congr_left' (h.1.2 f) |>.trans (and_congr_right fun hf => h.2 f hf)
    have := hfr _ R W (d * n) h1 h2 fun z => by rw [map_mul, RingAut.mul_apply]; exact e z
    exact (QuotientGroup.eq_one_iff d).2 (eq_inv_of_mul_eq_one_left this ▸ N.toSubgroup.inv_mem hn)
  have := NodalCurveReduction.infinite_places₂ (M := Φ.F v)
  obtain ⟨R, W, h1, -, h3⟩ := d1 ⟨v, Classical.arbitrary _⟩
  have h4 : ∀ f, (i : M.F →+* T.KK) f ∈ R ↔ f ∈ Φ.R v := fun f => (h3 f).1
  have cj : ∀ R' : ValuationSubring T.KK, (∀ f, i f ∈ R' ↔ f ∈ Φ.R v) → ∃ n ∈ N.toSubgroup, ∀ z, T.af n z ∈ R' ↔ z ∈ R := fun R' h =>
    ((gx p Y k T hF k₀ O π _ hπ (div_mem (sub_mem hx (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _))).2 R h1).2.2.2 N.toOpenSubgroup R' fun z hz => by
      obtain ⟨f, rfl⟩ := (hm z).2 ((tower_mem_fixedField_iff T _ z).1 hz)
      exact (h f).trans (h4 f).symm
  let D : Subgroup Y.Q :=
    { carrier := {d | PreservesValuationSubring₃ (T.af d) R}
      one_mem' := fun z => by rw [map_one]; rfl
      mul_mem' := fun {a b} ha hb z => by rw [map_mul, RingAut.mul_apply]; exact (ha _).trans (hb z)
      inv_mem' := fun {a} ha z => by rw [← ha, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl }
  have hD' : D = ⊤ := by
    refine hgen D ?_ (eq_top_iff.2 fun d _ => ?_)
    · change IsClosed {d | ∀ z, T.af d z ∈ R ↔ z ∈ R}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun z => ⟨isLocallyConstant_orbit_map₂ T.lin.2 z {w | w ∈ R ↔ z ∈ R}ᶜ⟩
    · obtain ⟨n, hn, e⟩ := cj (R.comap (T.af d : T.KK →+* T.KK)) fun f => by
        change T.af d (i f) ∈ R ↔ _
        rw [← hρ]
        exact (h4 _).trans (((hv v).2 rfl d).2 f)
      rw [show d = d * n * n⁻¹ by group]
      exact Subgroup.mul_mem_sup (fun z => by rw [map_mul, RingAut.mul_apply]; exact e z) (inv_mem hn)
  refine ⟨Φ.i v, R, h1, fun R' h' => ⟨fun hk => ?_, ?_⟩, ?_⟩
  · obtain ⟨w, ⟨hw, hw'⟩, -⟩ := Φ.all (Φ.i v) (R'.comap (i : M.F →+* T.KK))
      ((gs_map_iff (e := (i : M.F →+* T.KK)) (V := R') (fun _ => Iff.rfl) i.commutes O _).1 (by simpa [LiesOverDiscGaussPoint] using h'))
    obtain rfl := (hv w).1 fun γ => by
      obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective γ
      refine ⟨rfl, fun f => ?_⟩
      rw [hw']
      change i (ρ d f) ∈ R' ↔ i f ∈ R'
      rw [hρ]; exact hk d _
    obtain ⟨n, -, e⟩ := cj R' fun f => by rw [hw']; rfl
    exact SetLike.ext fun z => (hk n z).symm.trans (e z)
  · rintro rfl d
    exact (hD'.ge (Subgroup.mem_top d) : d ∈ D)
  · choose g hg' using fun z : fx k T.af N.toSubgroup => (hm z).2 ((tower_mem_fixedField_iff T _ z).1 z.2)
    have h5 : ∀ z, z ∈ R.comap (algebraMap (fx k T.af N.toSubgroup) T.KK) ↔ g z ∈ Φ.R v := fun z => by
      rw [← h4, RingHom.coe_coe, hg']; rfl
    refine ⟨N, Φ.F v, fun z => Φ.r v (g z), ⟨fun a ha b hb => ?_, fun a ha b hb => ?_, fun a ha => ?_, fun y => ?_⟩, fun a ha => ?_, hgv.trans hg⟩
    · rw [← (Φ.rs v).add _ ((h5 a).1 ha) _ ((h5 b).1 hb)]
      exact congrArg _ (hj (by simp [hg']))
    · rw [← (Φ.rs v).mul _ ((h5 a).1 ha) _ ((h5 b).1 hb)]
      exact congrArg _ (hj (by simp [hg']))
    · rw [(Φ.rs v).ker _ ((h5 a).1 ha), ← valuation_map_lt_one_iff_of_mem_iff₂ h4, RingHom.coe_coe, hg']
      exact valuation_map_lt_one_iff_of_mem_iff₂ (e := algebraMap (fx k T.af N.toSubgroup) T.KK) (V := R) (fun _ => Iff.rfl) a
    · obtain ⟨f, hf, rfl⟩ := (Φ.rs v).sur y
      have e : g ⟨i f, (tower_mem_fixedField_iff T _ _).2 ((hm _).1 ⟨f, rfl⟩)⟩ = f := hj (hg' _)
      exact ⟨_, (h5 _).2 (e.symm ▸ hf), congrArg _ e⟩
    · rw [← Φ.cs v a ha]
      exact congrArg _ (hj ((hg' _).trans (i.commutes a).symm))
end ProPGrothendieck.CurveFamilyReduction
