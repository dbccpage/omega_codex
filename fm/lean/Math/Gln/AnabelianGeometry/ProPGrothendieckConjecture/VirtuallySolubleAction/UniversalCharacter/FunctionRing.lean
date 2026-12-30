import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FiniteMapPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.PowerSeriesRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR IsLocalRing TensorProduct MvPowerSeries Filter
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
instance krC : CompactSpace (krL p n) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
instance krT : FirstCountableTopology (krL p n) := inferInstanceAs (FirstCountableTopology (_ → ℤ_[p]))
theorem isPowerSeriesPoint_iff_continuous {e : krL p n →+* ℂ_[p]} : krG e ↔ Continuous e := by
  refine ⟨fun g => ?_, fun c a => ⟨?_, fun u => tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map (φ := e) c ?_)⟩⟩
  · obtain ⟨S, s⟩ := IsNoetherian.noetherian (maximalIdeal (krL p n))
    obtain ⟨m, m1, m2⟩ := (S.finite_toSet.insert 0).exists_maximalFor (fun a => ‖e a‖) _ (Set.insert_nonempty _ _)
    have r1 : ‖e m‖ < 1 := (g m).2 (m1.elim (· ▸ not_isUnit_zero) fun o => s.le (Submodule.subset_span o))
    have ad : ∀ {a b r}, ‖e a‖ ≤ r → ‖e b‖ ≤ r → ‖e (a + b)‖ ≤ r := fun u v => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
    have b1 : ∀ a ∈ maximalIdeal (krL p n), ‖e a‖ ≤ ‖e m‖ := fun a o => by
      induction s.ge o using Submodule.span_induction with
      | mem a w => exact (le_total _ _).elim id (m2 (.inr w))
      | zero => simp
      | add a b u v w z => exact ad (w (s.le u)) (z (s.le v))
      | smul a b u w => rw [smul_eq_mul, map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (g a).1).trans (w (s.le u))
    have b : ∀ k, ∀ a ∈ maximalIdeal (krL p n) ^ k, ‖e a‖ ≤ ‖e m‖ ^ k := fun k => by
      induction k with
      | zero => exact fun a _ => by simpa using (g a).1
      | succ k ih => exact fun a o => Submodule.mul_induction_on (C := fun a => ‖e a‖ ≤ ‖e m‖ ^ (k + 1)) ((pow_succ (maximalIdeal (krL p n)) k).le o) (fun u v w z => by
          rw [map_mul, norm_mul, pow_succ]; exact mul_le_mul (ih u v) (b1 w z) (norm_nonneg _) (by positivity)) fun _ _ => ad
    refine continuous_of_continuousAt_zero e (Metric.tendsto_nhds.2 fun ε o => ?_)
    obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one o r1
    exact mem_of_superset ((isOpen_maximalIdeal_pow _ k).mem_nhds (zero_mem _)) fun a w => by simpa using (b k a w).trans_lt l
  · obtain ⟨m, -, b⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
    by_contra! o
    have : ‖e (a * m)‖ ≤ ‖e m‖ := b trivial
    rw [map_mul, norm_mul] at this
    exact this.not_gt (lt_mul_of_one_lt_left ((one_pos.trans o).trans_le (b trivial)) o)
  · have := isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
    exact LinearTopology.isTopologicallyNilpotent_of_constantCoeff (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.mem_nonunits.1 (mt isUnit_iff_constantCoeff.2 u)))
theorem exists_ringHom_tmul_extension {e : krL p n →+* ℂ_[p]} (c : Continuous e) : ∃ φ : krB p n →+* ℂ_[p], ∀ f a, φ (f ⊗ₜ a) = e f * algebraMap _ _ a := by
  let _ := (zC p).toAlgebra
  exact ⟨(Algebra.TensorProduct.lift (S := ℤ_[p]) ⟨e, fun a => PadicInt.denseRange_natCast.induction_on a (isClosed_eq (c.comp WithPiTopology.continuous_C) SurfaceActionWeightCriterion.continuous_zC) (by simp)⟩
    ⟨algebraMap (PadicAlgCl p) _, fun a => (IsScalarTower.algebraMap_apply ℚ_[p] _ _ a.1).symm⟩ fun _ _ => .all _ _).toRingHom, fun _ _ => rfl⟩
theorem exists_point_ker_eq_bot (n : ℕ) : ∃ φ : krB p n →+* ℂ_[p], isTensorPoint φ ∧ RingHom.ker φ = ⊥ := by
  obtain ⟨e, c, i⟩ := exists_continuous_injective_ringHom (p := p) (I := Fin n)
  obtain ⟨φ, h⟩ := exists_ringHom_tmul_extension c
  refine ⟨φ, ⟨by simp [h], by convert isPowerSeriesPoint_iff_continuous.2 c; ext1; simp [h]⟩, by_contra fun o => ?_⟩
  obtain ⟨f, a, m⟩ := exists_tmul_mem_ideal_residue_ne_zero o
  exact a (by rw [show f = 0 from i (by simpa [h] using m), map_zero])
theorem boundedRingNoetherianFactorial_holds : BoundedRingNoetherianFactorial := by
  rintro p _ V _ _ _ ⟨_, _, pp, n, x, χ, cχ, hx, dn⟩
  classical
  obtain ⟨_, uf, gp⟩ := isNoetherianRing_ufm_prime_eq_ker_isTensorPoint (exists_point_ker_eq_bot (p := p)) n
  choose e ce he using fun Ψ : ContinuousCharacterPoint p V => exists_continuous_eval_X_eq (zC p) SurfaceActionWeightCriterion.continuous_zC (fun z => (SenTheoryCharts.norm_zC₂ z).trans_le z.norm_le_one) (fun i => Ψ.1 (x i) - 1) fun i => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_lt (Ψ.2.sub continuous_const).norm (continuous_const (y := (1 : ℝ)))) (show ‖Ψ.1 1 - 1‖ < 1 by simp)
    obtain ⟨k, o⟩ := pp _ N.isOpen N.isNormal'
    have := N.isNormal'
    exact HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := k) (map_pow Ψ.1 _ _ ▸ hN (o ▸ N.toSubgroup.pow_index_mem (x i)))
  have eχ : ∀ Ψ y, e Ψ (χ y) = Ψ.1 y := fun Ψ => congrFun (((ce Ψ).comp cχ).ext_on dn Ψ.2 ((Subgroup.closure_le (((e Ψ).toMonoidHom.comp χ).eqLocus Ψ.1)).2 (Set.range_subset_iff.2 fun i => show e Ψ (χ _) = _ by simp [hx, he])))
  choose φ hφ using fun Ψ => exists_ringHom_tmul_extension (ce Ψ)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : krB p n →+* ContinuousCharacterPoint p V → ℂ_[p], ∀ b Ψ, Θ b Ψ = φ Ψ b := ⟨RingHom.pi φ, fun _ _ => rfl⟩
  have pt : ∀ ψ, isTensorPoint ψ → ∃ Ψ, φ Ψ = ψ := fun ψ g => by
    have c := isPowerSeriesPoint_iff_continuous.1 g.2
    refine ⟨⟨(ψ.comp Algebra.TensorProduct.includeLeftRingHom).toMonoidHom.comp χ, c.comp cχ⟩, RingHom.ext fun t => ?_⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b s t => simp only [map_add, s, t]
    | tmul a b => rw [hφ, continuous_eval_mvPowerSeries_ext (ce _) c fun i => by simp [he, hx, add_tmul, ← Algebra.TensorProduct.one_def], ← g.1]; simp [← map_mul]
  have lim : ∀ (T : Type) [Fintype T] (c : T → PadicAlgCl p) (F : ℕ → T → krL p n) (g : ContinuousCharacterPoint p V → ℂ_[p]), (∀ Ψ, Tendsto (fun k => ∑ t, e Ψ (F k t) * algebraMap _ _ (c t)) atTop (nhds (g Ψ))) → g ∈ Θ.range := fun T _ c F g h => by
    obtain ⟨f, -, s, s1, s2⟩ := isCompact_univ.tendsto_subseq (x := F) fun _ => trivial
    refine ⟨∑ t, f t ⊗ₜ c t, funext fun Ψ => tendsto_nhds_unique ?_ ((h Ψ).comp s1.tendsto_atTop)⟩
    have := ce Ψ
    simpa [hΘ, hφ, Function.comp_def] using ((show Continuous fun f : T → krL p n => ∑ t, e Ψ (f t) * algebraMap _ _ (c t) by fun_prop).tendsto f).comp s2
  have sp : ∀ {U : Type} [Group U] [TopologicalSpace U] (ω : ContinuousCharacterPoint p V → Pt p U), (∀ (g : Pt p U → ℂ_[p]) (a : ℕ → U →₀ ℤ), (∀ ψ : Pt p U, Continuous ψ → Tendsto (fun n => (a n).sum fun y c => c * ψ y) atTop (nhds (g ψ))) → g ∘ ω ∈ Θ.range) →
      ∀ g ∈ BoundedCharacterFunctions p U, g ∘ ω ∈ Θ.range := fun ω h g m => by
    induction m using Submodule.span_induction with
    | mem g m => exact m.elim (h g)
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul c _ _ a => convert mul_mem (Θ.mem_range_self (1 ⊗ₜ c)) a using 1; funext Ψ; simp [hΘ, hφ, Algebra.smul_def]
  have ap : ∀ f, f ∈ closure (Submodule.span ℤ (Set.range χ) : Set (krL p n)) := tt_ind isClosed_closure
    (fun a => PadicInt.denseRange_natCast.induction_on a (isClosed_closure.preimage WithPiTopology.continuous_C) fun k => subset_closure (by simpa using nsmul_mem (Submodule.subset_span (R := ℤ) (Set.mem_range_self (f := χ) 1)) k))
    (fun _ _ => (Submodule.span ℤ (Set.range χ)).topologicalClosure.add_mem) fun f i m => map_mem_closure (f := (· * X i)) (continuous_mul_const (X i)) m fun g o =>
      (Submodule.span_le (p := Submodule.comap (LinearMap.mulRight ℤ (X i)) (Submodule.span ℤ (Set.range χ)))).2 (by
        rintro _ ⟨y, rfl⟩
        simpa [hx, mul_add] using sub_mem (Submodule.subset_span (R := ℤ) (Set.mem_range_self (f := χ) (y * x i))) (Submodule.subset_span ⟨y, rfl⟩)) o
  have up : ∀ b, ∃ g ∈ BoundedCharacterFunctions p V, g ∘ Subtype.val = Θ b := fun b => by
    induction b using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _, Θ.map_zero.symm⟩
    | add a b s t => exact let ⟨_, s, s'⟩ := s; let ⟨_, t, t'⟩ := t; ⟨_, add_mem s t, by rw [map_add, ← s', ← t']; rfl⟩
    | tmul f c =>
      obtain ⟨s, s1, s2⟩ := mem_closure_iff_seq_limit.1 (ap f)
      choose a ha using fun k => Finsupp.mem_span_range_iff_exists_finsupp.1 (s1 k)
      let g : Pt p V → ℂ_[p] := fun ψ => if h : Continuous ψ then e ⟨ψ, h⟩ f else 0
      refine ⟨c • g, (BoundedCharacterFunctions p V).smul_mem c (Submodule.subset_span (Exists.intro a fun ψ h => ?_)), funext fun Ψ => by simp [g, hΘ, hφ, Ψ.2, Algebra.smul_def, mul_comm]⟩
      simpa [g, h, ← ha, Function.comp_def, Finsupp.sum, eχ] using ((ce ⟨ψ, h⟩).tendsto f).comp s2
  have key : ∀ g, g ∈ BoundedCharacterFunctions p V ↔ g ∘ Subtype.val ∈ Θ.range := fun g => ⟨sp _ (fun g a h => lim Unit 1 (fun k _ => (a k).sum fun y c => c • χ y) _ fun Ψ => by simpa [Finsupp.sum, eχ] using h _ Ψ.2) g, fun ⟨b, o⟩ => by
    obtain ⟨g', m, w⟩ := up b
    rw [← sub_add_cancel g g']
    exact add_mem (Submodule.subset_span ⟨0, fun ψ h => by simp [show g ψ = g' ψ from congrFun (w.trans o).symm ⟨ψ, h⟩]⟩) m⟩
  have br : ∀ f, f ∈ Br p V ↔ f ∈ Θ.range := fun f => ⟨fun m => by
    induction m using Algebra.adjoin_induction with
    | mem _ m => exact let ⟨g, a, b⟩ := m; b ▸ (key g).1 a
    | algebraMap c => exact ⟨1 ⊗ₜ c, funext fun Ψ => by simp [hΘ, hφ]⟩
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b, fun ⟨b, o⟩ => let ⟨g, m, w⟩ := up b; Algebra.subset_adjoin ⟨g, m, (w.trans o).symm⟩⟩
  let E : krB p n ≃+* Br p V := .ofBijective (Θ.codRestrict _ fun b => (br _).2 ⟨b, rfl⟩) ⟨(injective_iff_map_eq_zero _).2 fun b o => by
    obtain ⟨ψ, g, k⟩ := exists_point_ker_eq_bot (p := p) n
    obtain ⟨Ψ, rfl⟩ := pt ψ g
    exact k.le ((hΘ b Ψ).symm.trans (congrFun (congrArg Subtype.val o) Ψ)), fun f => ((br _).1 f.2).imp fun _ => Subtype.ext⟩
  have dm := E.symm.toMulEquiv.isDomain _
  replace uf := E.toMulEquiv.uniqueFactorizationMonoid uf
  replace gp : ∀ P : Ideal (Br p V), P.IsPrime → ∃ Ψ, RingHom.ker (vl Ψ) = P := fun P q => by
    obtain ⟨ψ, g, k⟩ := gp (P.comap E) inferInstance
    obtain ⟨Ψ, rfl⟩ := pt ψ g
    exact ⟨Ψ, Ideal.ext (E.surjective.forall.2 fun b => (hΘ b Ψ).congr_left.trans (SetLike.ext_iff.1 k b))⟩
  have k4 := fun g => (key g).trans (br _).symm
  choose L l1 l2 using fun f : Br p V => show ∃ g ∈ BoundedCharacterFunctions p V, ∀ Ψ, g Ψ.1 = vl Ψ f from let ⟨b, o⟩ := (br _).1 f.2; (up b).imp fun _ w => ⟨w.1, congrFun (w.2.trans o)⟩
  refine ⟨isNoetherianRing_of_ringEquiv _ E, ⟨dm, uf⟩, gp, k4, fun S => ⟨?_, ?_⟩, fun U _ _ _ j ω ζ z cj hω g m => (key _).2 (sp (ω ∘ Subtype.val) (fun g a h => ?_) g m)⟩
  · rintro ⟨⟨g, m, rfl⟩, ⟨ψ, n1, n2⟩, ⟨t, -, ⟨θ, -, t1, t2⟩, t3⟩, pr⟩
    let I : Ideal (Br p V) := ⨅ Ψ : {Ψ : ContinuousCharacterPoint p V // g Ψ.1 = 0}, RingHom.ker (vl Ψ.1)
    have mi : ∀ f, f ∈ I ↔ ∀ ψ ∈ {ψ : Pt p V | Continuous ψ ∧ g ψ = 0}, L f ψ = 0 := fun f => Ideal.mem_iInf.trans ⟨fun o ψ w => (l2 f ⟨ψ, w.1⟩).trans (o ⟨⟨ψ, w.1⟩, w.2⟩), fun o Ψ => (l2 f _).symm.trans (o _ ⟨Ψ.1.2, Ψ.2⟩)⟩
    have q : I.IsPrime := ⟨fun o => one_ne_zero ((map_one _).symm.trans (Ideal.mem_iInf.1 (o.ge (Submodule.mem_top (x := 1))) ⟨⟨ψ, n1⟩, n2⟩)), fun {a b} o => by
      rw [mi, mi]
      exact pr _ (l1 a) _ (l1 b) fun ψ w => by rw [l2 a ⟨ψ, w.1⟩, l2 b ⟨ψ, w.1⟩, ← map_mul]; exact Ideal.mem_iInf.1 o ⟨⟨ψ, w.1⟩, w.2⟩⟩
    obtain ⟨F, f1, f2⟩ := UniqueFactorizationMonoid.exists_prime_factors (⟨_, (k4 g).1 m⟩ : Br p V) fun o => t3 θ trivial t1 t2 ⟨t1, congrFun (congrArg Subtype.val o) ⟨θ, t1⟩⟩
    obtain ⟨π, a, b⟩ := (q.multiset_prod_mem_iff_exists_mem F).1 (Ideal.mem_of_dvd _ f2.symm.dvd (Ideal.mem_iInf.2 fun Ψ => Ψ.2))
    refine ⟨π, f1 π a, Set.ext fun ψ => ⟨fun w => ⟨⟨ψ, w.1⟩, Ideal.mem_iInf.1 b ⟨⟨ψ, w.1⟩, w.2⟩, rfl⟩, ?_⟩⟩
    rintro ⟨Ψ, w, rfl⟩
    exact ⟨Ψ.2, Ideal.mem_of_dvd (RingHom.ker (vl Ψ)) ((Multiset.dvd_prod a).trans f2.dvd) w⟩
  · rintro ⟨f, q, rfl⟩
    obtain ⟨Ψ, k⟩ := gp _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
    obtain ⟨θ, t⟩ := not_forall.1 fun o : ∀ θ, vl θ f = 0 => q.ne_zero (Subtype.ext (funext o))
    have w := k.ge (Ideal.mem_span_singleton_self f)
    have v : ∀ a ∈ BoundedCharacterFunctions p V, a Ψ.1 = 0 → ∀ ψ ∈ Subtype.val '' {Ψ | vl Ψ f = 0}, a ψ = 0 := by
      rintro a m o _ ⟨Φ, u, rfl⟩
      exact Ideal.mem_of_dvd (RingHom.ker (vl Φ)) (Ideal.mem_span_singleton.1 (k.le (show (⟨_, (k4 a).1 m⟩ : Br p V) ∈ _ from o))) u
    refine ⟨⟨_, l1 f, Set.ext fun ψ => ⟨?_, fun o => ⟨⟨ψ, o.1⟩, (l2 f _).symm.trans o.2, rfl⟩⟩⟩, ⟨_, Ψ, w, rfl⟩, ⟨_, l1 f, ⟨_, trivial, θ.2, l2 f θ ▸ t⟩, ?_⟩,
      fun a m b m' o => (mul_eq_zero.1 (o _ ⟨Ψ, w, rfl⟩)).imp (v a m) (v b m')⟩
    · rintro ⟨Φ, u, rfl⟩
      exact ⟨Φ.2, (l2 f Φ).trans u⟩
    · rintro _ - - o ⟨Φ, u, rfl⟩
      exact o ((l2 f Φ).trans u)
  have fi := IsLocallyConstant.range_finite z
  have := fi.fintype
  choose c hc using fun t : Set.range ζ => show ∃ c : PadicAlgCl p, algebraMap _ _ c = t.1 by
    obtain ⟨_, y, rfl⟩ := t
    obtain ⟨k, k0, o⟩ := isOfFinOrder_iff_pow_eq_one.1 ((finite_powers (a := ζ.toHomUnits y)).1 (Set.Finite.of_finite_image (f := Units.val) (fi.subset (by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨y ^ k, by simp⟩)) Units.val_injective.injOn))
    have : IsIntegral (PadicAlgCl p) (ζ y) := .of_pow k0 ((show ζ y ^ k = 1 by simpa using congrArg Units.val o) ▸ isIntegral_one)
    exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible this))
  refine lim _ c (fun k t => (a k).sum fun y b => if ⟨ζ y, y, rfl⟩ = t then b • χ (j y) else 0) _ fun Ψ => ?_
  refine (h (ω Ψ.1) (((Ψ.2.comp cj).mul (IsLocallyConstant.continuous z)).congr fun y => (hω _ y).symm)).congr fun k => ?_
  simp only [Finsupp.sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite (e Ψ), hc, eχ, hω, mul_assoc]
end ProPGrothendieck.VirtuallySolubleAction
