import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex Topology
open scoped Classical ComplexOrder ContDiff Pointwise
open ArtinGalois.Z
noncomputable section
namespace ArtinGaloisProofs.StabilizerFiniteness
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem stab_mem {g : GL (Fin N) K} {a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} :
    iK K N g • a = a ↔ a.out⁻¹ * iK K N g * a.out ∈ X.U := by
  conv_lhs => rw [← QuotientGroup.out_eq' a, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq, smul_eq_mul]
  rw [mul_assoc]

theorem free {g : GL (Fin N) K} {x : X.H} (hx : x ∈ X.cone) {a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} (hxg : X.act g x = x)
    (ha : iK K N g • a = a) : g = 1 := by
  let S : Subgroup (GL (Fin N) K) :=
    { carrier := {g | X.act g x = x ∧ iK K N g • a = a}
      mul_mem' := by
        rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨by rw [act_mul, h3, h1], by rw [map_mul, mul_smul, h4, h2]⟩
      one_mem' := ⟨act_one X x, by rw [map_one, one_smul]⟩
      inv_mem' := by
        rintro g ⟨h1, h2⟩
        exact ⟨by conv_lhs => rw [← h1, ← act_mul, inv_mul_cancel, act_one],
          by rw [map_inv, inv_smul_eq_iff, h2]⟩ }
  have hfin : (S : Set (GL (Fin N) K)).Finite :=
    (stab_finite X (isCompact_singleton (x := x)) (by simpa using hx) a.out).subset
      fun h hh => ⟨(stab_mem X).1 hh.2, x, rfl, hh.1⟩
  haveI : Finite S := hfin.to_subtype
  have hg : IsOfFinOrder (⟨g, hxg, ha⟩ : S) := isOfFinOrder_of_finite _
  exact X.neat g a.out ((stab_mem X).1 ha) (MonoidHom.isOfFinOrder S.subtype hg)

theorem local_disjoint {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∃ V : Set X.H, IsOpen V ∧ x ∈ V ∧ V ⊆ X.cone ∧
      ∀ g : GL (Fin N) K, iK K N g • a = a → ∀ y ∈ V, X.act g y ∈ V → g = 1 := by
  obtain ⟨C, hC, hxC, hCc⟩ := exists_compact_subset (cone_open X) hx
  have hF := stab_finite X hC hCc a.out
  have hV (g : GL (Fin N) K) : ∀ᶠ V in (𝓝 x).smallSets, iK K N g • a = a → g ≠ 1 →
      ∀ y ∈ V, X.act g y ∉ V := by
    by_cases h : iK K N g • a = a ∧ g ≠ 1
    · obtain ⟨U1, U2, o1, o2, m1, m2, d⟩ := t2_separation fun e => h.2 (free X hx e h.1)
      refine eventually_smallSets.2 ⟨U2 ∩ X.act g ⁻¹' U1, inter_mem (o2.mem_nhds m2)
        ((o1.preimage (act_cont X g)).mem_nhds m1), fun V hVs _ _ y hy hgy => ?_⟩
      exact Set.disjoint_left.1 d (hVs hy).2 (hVs hgy).1
    · exact Eventually.of_forall fun V h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨W, hW, hWp⟩ := eventually_smallSets.1 ((hF.eventually_all).2 fun g _ => hV g)
  obtain ⟨V, hVW, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hW (isOpen_interior.mem_nhds hxC))
  have hVC : V ⊆ C := fun y hy => interior_subset (hVW hy).2
  refine ⟨V, hVo, hxV, hVC.trans hCc, fun g hga y hy hgy => by_contra fun h1 => ?_⟩
  exact hWp V (fun z hz => (hVW hz).1) g ⟨(stab_mem X).1 hga, y, hVC hy, hVC hgy⟩ hga h1 y hy hgy

def mv (g : GL (Fin N) K) (z : X.Z) : X.Z := (X.act g z.1, iK K N g • z.2)

theorem mv_mul (g h : GL (Fin N) K) (z : X.Z) : mv X (g * h) z = mv X g (mv X h z) :=
  Prod.ext (act_mul X g h z.1) (by rw [mv, mv, mv, map_mul, mul_smul])

theorem mv_meas (g : GL (Fin N) K) : Measurable (mv X g) :=
  ((act_cont X g).measurable.comp measurable_fst).prodMk (measurable_from_top.comp measurable_snd)

theorem countable_ga_quotient : Countable (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) (FiniteAdeles₈ K)) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → FiniteAdeles₈ K))
  haveI : SecondCountableTopology (FiniteAdelicGeneralLinear₂ K N) := AutomorphicRepresentationsGL.secondCountable_units₂
  haveI : DiscreteTopology (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := QuotientGroup.discreteTopology X.opn
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

theorem exists_FD : ∃ D, X.IsStrictFundamentalDomain D := by
  haveI := countable_ga_quotient X
  haveI : Countable (GL (Fin N) K) := AutomorphicRepresentationsGL.glCount
  choose! V hVo hxV hVc hVd using fun (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (x : X.H) (hx : x ∈ X.cone) => local_disjoint X hx a
  have hcov (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ T : Set X.cone, T.Countable ∧
      (⋃ x ∈ T, V a x.1) = ⋃ x : X.cone, V a x.1 := by
    obtain ⟨T, hT, e⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : X.cone => V a x.1) fun x => hVo a x.1 x.2
    exact ⟨T, hT, e⟩
  choose T hT eT using hcov
  haveI (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Countable (T a) := (hT a).to_subtype
  let ι := Σ a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, T a
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let W : ι → Set X.Z := fun i => V i.1 i.2.1.1 ×ˢ {i.1}
  have Wm (i : ι) : MeasurableSet (W i) := (hVo i.1 i.2.1.1 i.2.1.2).measurableSet.prod MeasurableSpace.measurableSet_top
  have Wd (i : ι) (g : GL (Fin N) K) (z : X.Z) (hz : z ∈ W i) (hg : mv X g z ∈ W i) : g = 1 := by
    obtain ⟨h1, h2⟩ := hz
    obtain ⟨h3, h4⟩ := hg
    have h2' : z.2 = i.1 := h2
    have h4' : iK K N g • z.2 = i.1 := h4
    exact hVd i.1 i.2.1.1 i.2.1.2 g (by rw [h2'] at h4'; exact h4') z.1 h1 h3
  refine ⟨⋃ i, W i \ ⋃ j ∈ {j | e j < e i}, ⋃ g, mv X g ⁻¹' W j, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun i => (Wm i).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ =>
      MeasurableSet.iUnion fun g => mv_meas X g (Wm j))
  · intro z hz
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion.1 hz
    exact hVc i.1 i.2.1.1 i.2.1.2 hi.1
  intro z hz
  have hex : ∃ n, ∃ (i : ι) (g : GL (Fin N) K), e i = n ∧ mv X g z ∈ W i := by
    have h : z.1 ∈ ⋃ x ∈ T z.2, V z.2 x.1 := by
      rw [eT]; exact Set.mem_iUnion.2 ⟨⟨z.1, hz⟩, hxV _ _ hz⟩
    obtain ⟨x, hxT, hx⟩ := Set.mem_iUnion₂.1 h
    exact ⟨_, ⟨z.2, x, hxT⟩, 1, rfl, by simpa [mv, act_one, W] using hx⟩
  obtain ⟨i, g, hi, hg⟩ := Nat.find_spec hex
  refine ⟨g, Set.mem_iUnion.2 ⟨i, hg, fun h => ?_⟩, fun h hh => ?_⟩
  · obtain ⟨j, hj, h'⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h'
    exact Nat.find_min hex (hi ▸ hj) ⟨j, k * g, rfl, by rw [mv_mul]; exact hk⟩
  · obtain ⟨j, hj, hjn⟩ := Set.mem_iUnion.1 hh
    rcases lt_trichotomy (e j) (e i) with hlt | heq | hgt
    · exact absurd ⟨j, h, rfl, hj⟩ (Nat.find_min hex (hi ▸ hlt))
    · obtain rfl := he heq
      have h1 : mv X (h * g⁻¹) (mv X g z) ∈ W j := by rw [← mv_mul, inv_mul_cancel_right]; exact hj
      exact eq_of_mul_inv_eq_one (Wd j _ _ hg h1)
    · refine absurd (Set.mem_iUnion₂.2 ⟨i, hgt, Set.mem_iUnion.2 ⟨g * h⁻¹, ?_⟩⟩) hjn
      show mv X (g * h⁻¹) (mv X h z) ∈ W i
      rw [← mv_mul, inv_mul_cancel_right]
      exact hg

variable (c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U)

theorem coset_finite {A : Set (FiniteAdelicGeneralLinear₂ K N)} (hA : IsCompact A) :
    ((QuotientGroup.mk : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N ⧸ X.U) '' A).Finite := by
  haveI : DiscreteTopology (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := QuotientGroup.discreteTopology X.opn
  exact (hA.image continuous_quotient_mk').finite_of_discrete

theorem dilationSet_finite : {g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U | DoubleCoset.mk X.U X.U g.out = c}.Finite := by
  refine (coset_finite X (X.cptU.image (f := fun u : FiniteAdelicGeneralLinear₂ K N => u * c.out) (continuous_id.mul continuous_const))).subset ?_
  intro g hg
  have h : DoubleCoset.mk X.U X.U c.out = DoubleCoset.mk X.U X.U g.out :=
    (CompatibilityTheory.DoubleCoset.out_eq' X.U X.U c).trans (Eq.symm hg)
  obtain ⟨u, hu, v, hv, e⟩ := (CompatibilityTheory.DoubleCoset.eq X.U X.U _ _).1 h
  refine ⟨u * c.out, ⟨u, hu, rfl⟩, ?_⟩
  conv_rhs => rw [← QuotientGroup.out_eq' g, e]
  exact (QuotientGroup.mk_mul_of_mem _ hv).symm

theorem extDeriv_fin_sum {ι' : Type} {n : ℕ} (s : Finset ι') (b : ι' → ℂ)
    (f : ι' → X.H → X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)) (x : X.H)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    extDeriv (fun y => ∑ i ∈ s, b i • f i y) x = ∑ i ∈ s, b i • extDeriv (f i) x := by
  have h (i) (hi : i ∈ s) := DifferentiableAt.fun_const_smul (R := ℂ) (𝕜 := ℝ) (E := X.H)
    (F := X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)) (hf i hi) (b i)
  have e (i) (hi : i ∈ s) := fderiv_fun_const_smul (R := ℂ) (𝕜 := ℝ) (E := X.H)
    (F := X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)) (hf i hi) (b i)
  rw [extDeriv, fderiv_fun_sum h, Finset.sum_congr rfl e]
  ext v : 1
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum,
    smul_comm (_ : ℂ) (_ : ℤ)]
  exact Finset.sum_comm

theorem conv_closed (φ : Setup.Test (K := K) (N := N)) {n : ℕ} (η : X.ValuedDifferentialForm n) (hφ : X.IsTest φ)
    (hη : X.Closed false η) : X.Closed false (X.conv φ c η) := by
  have hS := dilationSet_finite X c
  let S := hS.toFinset
  have hc (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) : X.conv φ c η x a = ∑ g ∈ S, φ g.out.val • η x (a * g.out) :=
    finsum_mem_eq_finite_toFinset_sum _ hS
  refine { smooth := ?_, eqv := ?_, lev := ?_, scale := ?_, basic := ?_, closed := ?_, cpt := ?_ }
  · intro a
    exact (ContDiffOn.sum fun g (_ : g ∈ S) => ContDiffOn.const_smul (R := ℂ) (𝕜 := ℝ) (E := X.H)
        (F := X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)) (φ g.out.val) (hη.smooth (a * g.out))).congr
      fun x _ => hc x a
  · intro g x hx a v
    simp only [hc, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, Matrix.mulVec_sum,
      Matrix.mulVec_smul, mul_assoc, hη.eqv g x hx]
  · intro u hu x hx a
    rw [hc, hc]
    refine Finset.sum_equiv (MulAction.toPerm (u : FiniteAdelicGeneralLinear₂ K N)) (fun g => ?_) fun g _ => ?_
    · simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, MulAction.toPerm_apply]
      refine Eq.congr ?_ rfl
      obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul X.U (u * g.out)
      rw [show u • g = QuotientGroup.mk (u * g.out) by
        conv_lhs => rw [← QuotientGroup.out_eq' g, MulAction.Quotient.smul_mk, smul_eq_mul], hw]
      exact (CompatibilityTheory.DoubleCoset.eq X.U X.U _ _).2 ⟨u, hu, w.1, w.2, rfl⟩
    · obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul X.U (u * g.out)
      rw [MulAction.toPerm_apply, show u • g = QuotientGroup.mk (u * g.out) by
        conv_lhs => rw [← QuotientGroup.out_eq' g, MulAction.Quotient.smul_mk, smul_eq_mul], hw]
      rw [← mul_assoc a, ← mul_assoc a, hη.lev w.1 w.2 x hx, Units.val_mul, (hφ.2.2 w.1 w.2 _).1,
        Units.val_mul, (hφ.2.2 u hu _).2]
  · intro r hr x hx a v
    simp only [hc, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, hη.scale r hr x hx]
  · intro x hx a v i hv
    simp [hc, hη.basic x hx _ v i hv]
  · intro a x hx
    rw [show (fun y => X.conv φ c η y a) = fun y => ∑ g ∈ S, φ g.out.val • η y (a * g.out) from funext fun y => hc y a]
    rw [extDeriv_fin_sum X S _ _ x fun g _ =>
      ((hη.smooth _).differentiableOn (by simp)).differentiableAt ((cone_open X).mem_nhds hx)]
    exact Finset.sum_eq_zero fun g _ => by rw [hη.closed _ x hx, smul_zero]
  · obtain ⟨C, A, hC, hCc, hA⟩ := hη.cpt
    have hB : IsCompact ((A : Set (FiniteAdelicGeneralLinear₂ K N)) * (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) *
        ((fun g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => g.out⁻¹) '' (S : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)))) :=
      (A.finite_toSet.isCompact.mul X.cptU).mul (S.finite_toSet.image _).isCompact
    have hB' := (coset_finite X hB).image Quotient.out
    refine ⟨C, hB'.toFinset, hC, hCc, fun x hx a ha => ?_⟩
    rw [hc] at ha
    obtain ⟨g, hg, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨γ, r, hr, x₀, hx₀, a₀, ha₀, u, hu, ex, ea⟩ := hA x hx (a * g.out) fun h => hne (by rw [h]; ext v; simp)
    let b : FiniteAdelicGeneralLinear₂ K N := a₀ * u * g.out⁻¹
    have hb : b ∈ (A : Set (FiniteAdelicGeneralLinear₂ K N)) * (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) *
        ((fun g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => g.out⁻¹) '' (S : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) :=
      Set.mul_mem_mul (Set.mul_mem_mul ha₀ hu) ⟨g, hg, rfl⟩
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul X.U b
    refine ⟨γ, r, hr, x₀, hx₀, (QuotientGroup.mk b : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out,
      hB'.mem_toFinset.2 ⟨_, ⟨b, hb, rfl⟩, rfl⟩, (w.1)⁻¹, X.U.inv_mem w.2, ex, ?_⟩
    rw [hw, mul_assoc, mul_inv_cancel_right, eq_mul_inv_of_mul_eq ea]
    simp only [b, mul_assoc]

end ArtinGaloisProofs.StabilizerFiniteness

theorem ArtinGalois.Z.s0_holds : ArtinGalois.Z.S0 := by
  unfold ArtinGalois.Z.S0
  intro K _ _ N X
  exact ⟨ArtinGaloisProofs.StabilizerFiniteness.exists_FD X, fun φ c n η h1 h2 => ArtinGaloisProofs.StabilizerFiniteness.conv_closed X c φ η h1 h2⟩
