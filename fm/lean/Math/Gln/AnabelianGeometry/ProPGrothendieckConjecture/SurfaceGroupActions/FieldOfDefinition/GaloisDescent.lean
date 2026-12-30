import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Conclusion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.RestrictedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointTransitivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFalseCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
theorem sub_mem_ideal_of_map_eq {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K Ω] [Algebra k Ω] {F : IntermediateField K Ω} {R : Subalgebra K Ω} (l : ∀ z ∈ R, z ∈ F) {d : ℕ} {t : Fin d → Ω}
    (n3 : ∀ z, z ∈ CoordinateIntegralClosure k t ↔ z ∈ integralClosure R Ω) {m : Ideal (integralClosure R Ω)} {x : RationalPoints₂ k t} (hx : ∀ (y : integralClosure R Ω) (a : CoordinateIntegralClosure k t), y.1 = a.1 → (y ∈ m ↔ x a = 0))
    (e u : Ω ≃ₐ[F] Ω) (σ : k → k) (e1 : ∀ y z : integralClosure R Ω, z.1 = e y → (z ∈ m ↔ y ∈ m)) (e2 : ∀ a, e (algebraMap k Ω a) = algebraMap k Ω (σ a)) (s3 : MovesPointTo₃ u σ x x)
    (y z : integralClosure R Ω) (hz : e z = u y) : z - y ∈ m := by
  have it : ∀ (v : Ω ≃ₐ[F] Ω) (y : integralClosure R Ω), v y ∈ integralClosure R Ω := fun v y =>
    IsIntegral.map (R := R) { (v : Ω →+* Ω) with commutes' := fun c => v.commutes ⟨c, l c c.2⟩ : Ω →ₐ[R] Ω } y.2
  let y' : CoordinateIntegralClosure k t := ⟨y, (n3 _).2 y.2⟩
  let w : CoordinateIntegralClosure k t := ⟨_, (n3 _).2 (it u y)⟩
  let c : integralClosure R Ω := ⟨_, (n3 _).1 (algebraMap _ (CoordinateIntegralClosure k t) (x y')).2⟩
  have a1 : y - c ∈ m := (hx _ (y' - algebraMap _ _ (x y')) rfl).2 (by simp)
  have a2 : z - c ∈ m := (e1 _ ⟨_, it e (z - c)⟩ rfl).1 ((hx _ (w - algebraMap _ _ (σ (x y'))) (by
    show e (z.1 - algebraMap k Ω (x y')) = u y - algebraMap k Ω (σ (x y'))
    rw [map_sub, hz, e2])).2 (by simp [s3 y' w rfl]))
  simpa using sub_mem a2 a1
theorem galois_exists_adjoin_algEquiv_eq_of_fixed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : Set Ω) (s : RingAut Ω) (k0 : ∀ c, s (algebraMap K Ω c) = algebraMap K Ω c) (h : ∀ z ∈ A, s z = z) :
    ∃ v : Ω ≃ₐ[adjoin K A] Ω, ∀ z, v z = s z :=
  ⟨{ s with commutes' := fun z => (adjoin_le_iff (T := (RingHom.eqLocusField s.toRingHom (.id Ω)).toIntermediateField k0)).2 h z.2 }, fun _ => rfl⟩
theorem xf_of_fl_tc : (∀ d, GoodReductionAtPoint d) → CurveFromTower → SurfaceActionLimitTower.SubPadicCurveFibres := by
  rintro fl tc p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π rfl rfl hs hpro hj hi hπ ho hk hu gc m hm
  have sf := oneFibre_SF_holds
  classical
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := hK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have hF : IsSubPadic p (adjoin K (A : Set Ω)) := sf p K _ hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
  have hΩ := (emb p Ω _ hF).1
  obtain ⟨η⟩ := (emb p (algebraicClosure K Ω) K hK).1
  obtain ⟨d, t, -, tb, n3, n4⟩ := m_no K K (algebraicClosure K Ω) Ω A fun _ => rfl
  obtain ⟨x, hx⟩ := (n4 m).1 hm
  obtain ⟨T, hT, h0⟩ := oneFibre_G2_holds p Y Ω _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ gc
  obtain ⟨Φ, f1, -, f3⟩ := SurfaceActionLimitTower.C.allTowerAction_holds p Ω Q (tp a) (tp b) _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ T hT h0
  obtain ⟨B, gB, -⟩ := liftsDifferByInner_holds p Ω Y.Q (tp Y.a) (tp Y.b) T
  obtain ⟨U, hU⟩ := exists_openSubgroup_mem_iff_fixes_finite Φ f3 B.finite_toSet
  obtain ⟨C, hC⟩ := exists_finset_fixing_mem_of_mem_nhds_one₂ ((SurfaceGroupOuterActions.C.isOpenMap_of_surjective_continuous ho hπ _ U.isOpen).mem_nhds ⟨1, U.one_mem, map_one _⟩)
  obtain ⟨L, fL, Ω', i1, i2, i3, M, θ, h, c1, c2, c3, c4, c5⟩ := tc p Y K _ _ ⟨η⟩ (fl d _ Ω t tb p Y x (fun σ k => ∃ e, (∀ y z : integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧
    (∀ y, (σ y : Ω) = π e y) ∧ k = κ e) ⟨1, fun y z e => by rw [show z = y from Subtype.ext (by simpa using e)], by simp, by simp⟩ ⟨T, B, C ∪ A, hT, gB, by
      rintro s _ ⟨σ, ⟨e, e1, e2, rfl⟩, s1, -, s3⟩ s4
      have k0 : ∀ c, s (algebraMap K Ω c) = algebraMap K Ω c := fun c => ((s1 (algebraMap K _ c)).trans (e2 _)).trans ((π e).commutes (algebraMap K _ c))
      obtain ⟨v, us⟩ := galois_exists_adjoin_algEquiv_eq_of_fixed (A : Set Ω) s k0 fun w n => s4 w (Finset.mem_union_right _ n)
      obtain ⟨u, um, rfl⟩ := hC v fun z n => (us z).trans (s4 z (Finset.mem_union_left _ n))
      obtain ⟨e', h3, h4⟩ := hu m hm (π (e⁻¹ * u)) fun y z hz => sub_mem_ideal_of_map_eq (fun c n => algebra_adjoin_le_adjoin _ _ n) n3 hx (π e) (π u) σ e1 (fun a => (e2 a).symm)
        (fun a b n => s3 a b (n.trans (us _))) y z (by rw [hz, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left])
      obtain ⟨q, hq⟩ := hk.le (show e'⁻¹ * (e⁻¹ * u) ∈ π.ker by simp [h3])
      have k1 : κ e = κ u * MulAut.conj q⁻¹ := MulEquiv.ext fun v => hi (by
        have : u = e * e' * j q := by rw [hq]; group
        have h5 : e' * j v * e'⁻¹ = j v := by rw [h4, mul_inv_cancel_right]
        rw [MulAut.mul_apply, hκ, hκ, this, ← h5]
        simp [mul_assoc])
      have := lift_over_comp_mul (T := T) (B := B) ⟨(f1 u).1, (f1 u).2.1, (hU u).1 um⟩ (lift_over_id_conj q⁻¹ fun z n => gB ▸ subset_adjoin _ _ n)
      exact ⟨_, fun c => (this.1 c).trans (congrArg _ (us c)), by rw [k1]; exact this.2.1, this.2.2⟩⟩)
  refine ⟨L, fL, Ω', i1, i2, i3, M, θ, h, c1, c2, c3, c4, fun s σ c l ⟨e, e1, e2, e3⟩ => c5 s σ c l ⟨κ e, funext fun q => hi (by rw [e3, hκ]), e, e1, e2, rfl⟩⟩
end ProPGrothendieck.OpenSubgroupCriterionFalseCase
