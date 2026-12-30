import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.WeightOneOccurs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SurfaceGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.MarkedExtensionOfPuncturedCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.CompleteCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphBijection.CorrespondingFlag

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MeasureValuedCocycles Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
theorem eventually_exists_preimage_mem_nhds {A E X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [Group X] [TopologicalSpace X] (a : A →* E) (b : A →* X) (ca : Continuous a) (cb : Continuous b) (h : ∀ᶠ e in 𝓝 (1 : E), ∃ z, a z = e) {U : Set X} (hU : U ∈ 𝓝 1) :
    ∀ᶠ e in 𝓝 (1 : E), ∃ z, b z ∈ U ∧ a z = e :=
  map_one a ▸ (wd_open a ca (a.range.isOpen_of_mem_nhds h)).image_mem_nhds (cb.continuousAt.preimage_mem_nhds (by rwa [map_one]))
variable {p : ℕ} [Fact p.Prime] {Q X : Type} [Group Q] [TopologicalSpace Q] [Pf Q] {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q) {Γ : Subgroup (padicAbsGaloisGroup p)}
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] (π : X →* Γ) (φ : Q ≃* π.ker)
theorem om_comp_eq_cyclotomicChar_mul (hp : p ≠ 2) (h3 : 3 ≤ 2 * g + n) (oΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (πc : Continuous π) (πs : Function.Surjective π) (h1 : Continuous φ) (h2 : Continuous φ.symm)
    (cv : CrossedProductExtension.IsCurveE p π.ker.subtype π (fun i => φ (S.c i (ofAdd 1))) g) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (fun i => φ (S.c i (ofAdd 1))) ∧
    ∀ (x : X) (k : MulAut Q), Continuous k → (∀ q, (φ (k q) : X) = x * φ q * x⁻¹) → (∀ i, IsConj (S.c i (ofAdd (padicCyclotomicChar (π x).1 : ℤ_[p]ˣ))) (k (S.c i (ofAdd 1)))) ∧
      ∀ l m : Q →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) → (∀ i t, m (S.c i t) = 1) → S.om (l ∘ k) (m ∘ k) = (padicCyclotomicChar (π x).1 : ℤ_[p]ˣ) * S.om l m := by
  rcases n with _ | n
  · have r0 : ∀ {G : Type} [Group G] (a b : Fin g → G) (c : Fin 0 → G), CuspidalExtension.rel a b c = rel a b := fun a b c => by simp [CuspidalExtension.rel, rel]
    have sf : IsProPSurfaceGroup p S.a S.b := ⟨by omega, (r0 ..).symm.trans S.one, fun P _ _ hP α β o => by
      obtain ⟨t, ⟨t1, t2, t3, -⟩, t4⟩ := S.univ P hP α β Fin.elim0 ((r0 ..).trans o)
      exact ⟨t, ⟨t1, funext t2, funext t3⟩, fun s ⟨s1, s2, s3⟩ => t4 s ⟨s1, congrFun s2, congrFun s3, fun i => i.elim0⟩⟩⟩
    have d1 : ProP p π.ker := MarkedGraphOfGroups.proP_of_continuous_mulEquiv₂ h1 fun N h _ => S.pro ⟨N, h⟩
    have d2 := isProPSurfaceGroup_surfaceSystem_top (sf_comp_mulEquiv φ h1 h2 sf)
    have e : (fun i => φ (S.c i (ofAdd 1))) = NodalSurfaceGroup.nl _ := Subsingleton.elim _ _
    rw [e] at cv ⊢
    obtain ⟨a, b, c⟩ := (CharacterOnH2FromWeights.completeCurveLocalTheorem_holds p hp _ _ π _ _ _ oΓ πc πs d1 d2).2 cv
    refine ⟨a, c, fun x k ck hk => ⟨fun i => i.elim0, fun l m _ _ => ?_⟩⟩
    have H : NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp S.a) (tp S.b) k _ := actsOnSecondHomologyBy_of_mulEquiv φ.symm h2 (fun _ => by simp) (fun _ => by simp) (fun y => by
      obtain ⟨u, rfl⟩ := φ.surjective y
      rw [eq_comm, φ.symm_apply_eq, φ.symm_apply_apply]
      exact Subtype.ext (hk u).symm) (CharacterOnH2FromWeights.globalChiOnH2FromWeights_holds p hp _ _ _ _ _ _ ⟨oΓ, πc, πs, d1, d2, a⟩ b c x)
    have z : ∀ l : Q →ₜ* Multiplicative ℤ_[p], IsHom p ⊤ fun u => toAdd (l u) := fun l => ⟨Continuous.continuousOn (by fun_prop), fun u _ v _ => by simp⟩
    exact H _ _ (z l) (z m)
  · obtain ⟨-, -, mk, a, c⟩ := SmoothCurveNoNode.curveGroupIsMarkedExtension_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p) hp _ _ π _ _ _ oΓ πc πs (by omega) h3 cv
    refine ⟨a, c, fun x k ck hk => ?_⟩
    have b : ∀ i, IsConj (S.c i (ofAdd (padicCyclotomicChar (π x).1 : ℤ_[p]ˣ))) (k (S.c i (ofAdd 1))) := fun i => by
      obtain ⟨u, cu, u1, hu⟩ := mk i
      obtain ⟨t, ht⟩ := hu x
      rw [continuous_hom_padicInt_ext_one u (φ.toMonoidHom.comp (S.c i).toMonoidHom) cu (h1.comp (S.c i).continuous) u1] at ht
      refine isConj_iff.2 ⟨φ.symm t, φ.injective (Subtype.ext ?_)⟩
      rw [hk, ht, map_mul, map_mul, map_inv, φ.apply_symm_apply]
      rfl
    refine ⟨b, fun l m hl hm => ?_⟩
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · simp [CuspidalExtension.ProPSurfaceGroup.om]
    obtain ⟨u, hu⟩ := CuspidalExtension.surfaceGroups_EO_holds p g _ _ Q Q S S ⟨k.toMonoidHom, ck⟩
    obtain ⟨u1, -, u2⟩ := hu fun i => CuspidalExtension.mem_closure_normalClosure_of_isConj_cusp S (b i)
    rw [← u2 _ (.refl _) n.succ_pos g0 b fun i hi => absurd ⟨i, rfl⟩ hi]
    exact u1 l m hl hm
theorem not_finiteOrbit_of_same_germ (hp : p ≠ 2) (h3 : 3 ≤ 2 * g + n) (oΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (πc : Continuous π) (πs : Function.Surjective π) (h1 : Continuous φ) (h2 : Continuous φ.symm)
    (cv : CrossedProductExtension.IsCurveE p π.ker.subtype π (fun i => φ (S.c i (ofAdd 1))) g) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (κ : E →* MulAut Q) (r : E →* padicAbsGaloisGroup p) (ck : Continuous fun z : E × Q => κ z.1 z.2) (rc : Continuous r) (ro : IsOpen (r.range : Set (padicAbsGaloisGroup p)))
    (g1 : ∀ e, r e ∈ Γ → ∃ x, (π x).1 = r e ∧ ∀ q, (φ (κ e q) : X) = x * φ q * x⁻¹) (g2 : ∀ x, (π x).1 ∈ r.range → ∃ e, (π x).1 = r e ∧ ∀ q, (φ (κ e q) : X) = x * φ q * x⁻¹) :
    HasWeightsZeroOneAlong p (κ ·) r Set.univ ∧ W1 p κ r Set.univ ∧ ∀ y, MaxCyc y → (y ∉ Cusp fun i => S.c i (ofAdd 1)) → ¬ HasFiniteOrbitUnder κ Set.univ y := by
  classical
  obtain ⟨we, ns, ex⟩ := om_comp_eq_cyclotomicChar_mul S π φ hp h3 oΓ πc πs h1 h2 cv
  let A : Subgroup (E × X) :=
    { carrier := {z | (π z.2).1 = r z.1 ∧ ∀ q, (φ (κ z.1 q) : X) = z.2 * φ q * z.2⁻¹}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun q => by simp [ha.2, hb.2, mul_assoc]⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], fun q => by
        have := ha.2 ((κ a.1)⁻¹ q)
        rw [MulAut.apply_inv_self] at this
        simp [this, mul_assoc]⟩ }
  have cA : IsClosed (A : Set (E × X)) := by
    show IsClosed {z : E × X | (π z.2).1 = r z.1 ∧ ∀ q, (φ (κ z.1 q) : X) = z.2 * φ q * z.2⁻¹}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun q => isClosed_eq (continuous_subtype_val.comp (h1.comp (ck.comp (continuous_fst.prodMk continuous_const)))) (by fun_prop))
  have : CompactSpace A := isCompact_iff_compactSpace.1 cA.isCompact
  let a := (MonoidHom.fst E X).comp A.subtype
  let b := (MonoidHom.snd E X).comp A.subtype
  have ca : Continuous a := continuous_subtype_val.fst
  have cb : Continuous b := continuous_subtype_val.snd
  have G1 := fun U => eventually_exists_preimage_mem_nhds a b ca cb (mem_of_superset ((oΓ.preimage rc).mem_nhds (by simp)) fun e m => let ⟨x, o⟩ := g1 e m; ⟨⟨(e, x), o⟩, rfl⟩) (U := U)
  have G2 := fun U => eventually_exists_preimage_mem_nhds b a cb ca (mem_of_superset ((ro.preimage (continuous_subtype_val.comp πc)).mem_nhds ⟨1, by simp⟩) fun x m => let ⟨e, o⟩ := g2 x m; ⟨⟨(e, x), o⟩, rfl⟩) (U := U)
  have c1 : ∀ e, Continuous (κ e) := fun e => ck.comp (.prodMk_right e)
  have w : HasWeightsZeroOneAlong p (κ ·) r Set.univ := fun O f cf => by
    let V : Subgroup π.ker := O.toSubgroup.comap φ.symm.toMonoidHom
    let t : O → V := fun u => ⟨φ u, show φ.symm (φ u) ∈ O by simp⟩
    have e : LinearMap.funLeft ℂ_[p] ℂ_[p] t (fun v => (f ⟨φ.symm v, v.2⟩).toAdd) = fun u => (f u).toAdd := funext fun v => congrArg (fun u => (f u).toAdd) (Subtype.ext (φ.symm_apply_apply v))
    rw [← e]
    refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤ Submodule.comap _ _) (we V (O.isOpen.preimage h2) _ ⟨cf.comp ((h2.comp continuous_subtype_val).subtype_mk _), fun u v => by
      rw [← toAdd_mul, ← map_mul]; exact congrArg (fun u => (f u).toAdd) (Subtype.ext (map_mul φ.symm u.1 v.1))⟩))
    rintro ψ ⟨⟨c, d⟩, k, U, hk, oU, H⟩
    obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, m ≤ 1 ∧ (m : ℤ) = k := by
      rcases hk with rfl | rfl
      exacts [⟨0, zero_le_one, rfl⟩, ⟨1, le_rfl, rfl⟩]
    refine Submodule.subset_span ⟨c.comp ((h1.comp continuous_subtype_val).subtype_mk _), fun u v => (congrArg ψ (Subtype.ext (map_mul φ u.1 v.1))).trans (d (t u) (t v)), m, hm,
      (G1 U (oU.mem_nhds U.one_mem)).mono ?_⟩
    rintro _ ⟨z, m, rfl⟩ - u v o
    obtain ⟨hy, s⟩ := H _ m (t u) (φ v) (o ▸ z.2.2 u)
    rw [zpow_natCast, show (π (b z)).1 = _ from z.2.1] at s
    exact s
  refine ⟨w, weightOne_of_weights_of_cyclotomic_form S hp h3 κ r rc ro ((G1 _ univ_mem).mono ?_) w, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    rw [← show (π (b z)).1 = r (a z) from z.2.1]
    exact ex _ _ (c1 _) z.2.2
  rintro y hy nc ⟨U, hU⟩
  obtain ⟨T, sT, oT, uT⟩ := mem_nhds_iff.1 (G2 _ (U.isOpen.mem_nhds U.one_mem))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oT uT
  have k : ∀ x ∈ N.toSubgroup, ConjCyc (φ y) (MulAut.conjNormal x (φ y)) := fun x m => by
    obtain ⟨z, o, rfl⟩ := sT (hN m)
    obtain ⟨q, hq⟩ := hU _ o trivial
    have a3 := cyc_le_cyc_of_mem₄ hq
    rw [show MulAut.conjNormal (b z) (φ y) = φ (κ (a z) y) from Subtype.ext (z.2.2 y).symm]
    exact conjCyc_map_mulEquiv φ h1 ⟨q, le_antisymm a3 ((maxCyc_map_mulEquiv _ (c1 _) (by simpa using c1 (a z)⁻¹) hy).2 _ a3)⟩
  have : Finite (X ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have := Fintype.ofFinite (X ⧸ N.toSubgroup)
  refine ns (φ y) (maxCyc_map_mulEquiv φ h1 h2 hy) (fun ⟨i, t, m⟩ => nc ⟨i, φ.symm t, by simpa using map_mem_cyc_map₄ φ.symm h2 m⟩)
    ⟨Finset.univ.image fun w : X ⧸ N.toSubgroup => MulAut.conjNormal w.out (φ y), fun γ c' e => ?_⟩
  obtain rfl : c' = MulAut.conjNormal γ (φ y) := Subtype.ext e
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup γ
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (γ : X ⧸ N.toSubgroup)), ?_⟩
  rw [hu, map_mul]
  exact conjCyc_of_conjCyc_of_conjCyc (conjCyc_map_mulEquiv (MulAut.conjNormal γ) (continuous_induced_rng.2 (show Continuous fun x : π.ker => γ * x * γ⁻¹ by fun_prop)) (k u u.2)) (conjCyc_refl _)
end ProPGrothendieck.MarkedSurfaceGroups
