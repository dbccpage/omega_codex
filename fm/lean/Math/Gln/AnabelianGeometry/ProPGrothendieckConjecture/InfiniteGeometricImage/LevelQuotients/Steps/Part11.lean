import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.BaseWeightsMain

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
section
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
theorem isOfFinOrder_of_bw {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (inf : MultiplierFiniteOnGeometricGroup) {A B : Type} [Group A] [TopologicalSpace A] [Pf A] [Group B] [TopologicalSpace B] [Pf B] {K : A →* MulAut Y.Q} {J : Y.Q →* A} {ν : A →ₜ* B} {η : A →* ℤ_[p]ˣ}
    (KJ : ∀ q, K (J q) = MulAut.conj q) (cJ : Continuous J) (c1 : Continuous fun z : A × Y.Q => K z.1 z.2) (n1 : Function.Surjective ν) (n2 : ν.toMonoidHom.ker = J.range) (cη : Continuous η)
    (e3 : ∀ u v, MapActsOnSecondHomologyBy p Y.a Y.b (K u) v ↔ η u = v) (Γ : Subgroup B) (a : A) (bw : IsWeightedBase p Γ (ν a)) :
    ∀ u, ν u ∈ Γ → IsOfFinOrder (η u) := by
  obtain ⟨B', _, _, _, W, t, ax, z, rfl, le⟩ := bw
  have : Pf (A × B') := {}
  let E : Subgroup (A × B') := (ν.toMonoidHom.comp (.fst _ _)).eqLocus (t.toMonoidHom.comp (.snd _ _))
  have : Pf E := profinite_of_isClosed_subgroup E (isClosed_eq (ν.continuous.comp continuous_fst) (t.continuous.comp continuous_snd))
  let π : E →ₜ* B' := ⟨(MonoidHom.snd _ _).comp E.subtype, continuous_snd.comp continuous_subtype_val⟩
  have nJ : ∀ q, ν (J q) = 1 := fun q => n2.ge ⟨q, rfl⟩
  obtain ⟨i1, i2⟩ := inf p Y E (MarkedExtensions₂.B.pb W π) ((J.prod 1).codRestrict E fun q => (nJ q).trans (map_one t).symm) (K.comp ((MonoidHom.fst _ _).comp E.subtype))
    (MarkedExtensions₂.B.weightDataPullback_holds p B' W Y.odd ax E π z fun b => (n1 (t b)).elim fun u h => ⟨⟨(u, b), h⟩, rfl⟩) ((cJ.prodMk continuous_const).subtype_mk _)
    (SetLike.ext fun e => ⟨fun m => by
      obtain ⟨q, h⟩ := n2.le (show ν e.1.1 = 1 from e.2.trans ((congrArg t m).trans (map_one t)))
      exact ⟨q, Subtype.ext (Prod.ext h m.symm)⟩, by rintro ⟨q, rfl⟩; rfl⟩) KJ (c1.comp (f := fun z : E × Y.Q => (z.1.1.1, z.2)) (by fun_prop))
  have f : ∀ u, ν u ∈ W.G.map t.toMonoidHom → IsOfFinOrder (η u) := fun u ⟨b, m, h⟩ => i1 ⟨(u, b), h.symm⟩ m _ ((e3 u _).2 rfl)
  exact f
end
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.MeasureValuedCocycles
theorem at_of_dt_inf_re (dt : LargeEigenvaluesLargeMultiplier) (inf : MultiplierFiniteOnGeometricGroup) (re : WeightedBaseAllDimensions) : ForallTranscendenceBasisSetting fun r _ _ f _ _ => r → f := by
  rintro p _ k _ _ _ T hp ck tb Ω Q E _ _ _ F _ A₀ R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ⟨S₀, ar⟩
  have : T2Space Q := .of_injective_continuous ij hj
  have := isGalois_of_isAlgClosed_of_charZero (adjoin k (A₀ : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  have cκ := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj ij hκ
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  obtain ⟨A, B, _, _, _, _, _, _, K, J, ν, η, U, ki, lift, KJ, cJ, c1, n1, n2, cη, e3, oU, u1, u2, into⟩ := exists_aut_outer_multiplier_open_proP Y dt
  obtain ⟨r, rfl⟩ : ∃ r : E →* A, K.comp r = κ := by
    choose r h using fun e => lift (κ e) (cκ.comp (Continuous.prodMk_right e))
    exact ⟨.mk' r fun u v => ki (by rw [map_mul, h, h, h, map_mul]), MonoidHom.ext h⟩
  replace hκ : ∀ e y, j (K (r e) y) = e * j y * e⁻¹ := hκ
  have cr : Continuous r := into E r fun x => cκ.comp (Continuous.prodMk_left x)
  obtain ⟨σ, hσ⟩ : ∃ σ : (Ω ≃ₐ[adjoin k (A₀ : Set Ω)] Ω) →* B, ∀ e, σ (π e) = ν (r e) :=
    ⟨π.liftOfSurjective ho ⟨ν.toMonoidHom.comp r, hk.le.trans (by
      rintro _ ⟨q, rfl⟩
      exact n2.ge ⟨q, ki (MulEquiv.ext fun y => ij (by rw [hκ, KJ]; simp))⟩)⟩, fun e => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ e⟩
  have cσ : Continuous σ := (hπ.isClosedMap.isQuotientMap hπ ho).continuous_iff.2 ((ν.continuous.comp cr).congr fun e => (hσ e).symm)
  have oH := (ν.toMonoidHom.isOpenMap_of_sigmaCompact n1 ν.continuous _ oU).preimage cσ
  obtain ⟨C, AC, hC, ic⟩ := exists_integral_element_cutting_open_subgroup A₀ ((U.map ν.toMonoidHom).comap σ) oH
  have le : adjoin k (A₀ : Set Ω) ≤ adjoin k (C : Set Ω) := adjoin.mono _ _ _ AC
  have := hs_alg le
  have := isGalois_of_isAlgClosed_of_charZero (adjoin k (C : Set Ω))
  obtain ⟨τ, t1, t2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := adjoin k (A₀ : Set Ω)) (.id (Ω ≃ₐ[adjoin k (C : Set Ω)] Ω)) continuous_id fun s x => s.commutes ⟨x, le x.2⟩
  replace t2 : ∀ s x, τ s x = s x := fun s => DFunLike.congr_fun (t2 s)
  let ρ : _ →ₜ* B := ⟨σ.comp τ, cσ.comp t1⟩
  have m1 : ∀ e, r e ∈ U → ν (r e) ∈ ρ.toMonoidHom.range := fun e m =>
    ⟨.ofRingEquiv (f := (π e).toRingEquiv) fun x => (hC _).1 ⟨_, m, (hσ e).symm⟩ x x.2, (congrArg σ (AlgEquiv.ext fun x => t2 _ x)).trans (hσ e)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin k (A₀ : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin k (C : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra fun x => (ic x).symm
  have : CompactSpace ρ.toMonoidHom.range := isCompact_iff_compactSpace.1 (isCompact_range ρ.continuous)
  have key : ∀ S : Finset Ω, ∃ s : Ω ≃+* Ω, (∀ z ∈ S, s z = z) ∧ (∀ z ∈ T, s (algebraMap k Ω z) = algebraMap k Ω z) ∧ ∀ c, ConjugatesActionBy j π s (K c) →
      (∀ u, ν u ∈ ρ.toMonoidHom.range → IsOfFinOrder (η u)) := fun S => by
    obtain ⟨s, s1, s2, s3⟩ := re k Ω B _ C ρ ck rfl (fun m hm s h => by
      obtain ⟨e, o, c⟩ := hu (m.comap φ) (Ideal.comap_isMaximal_of_equiv φ) (τ s) fun y z o => by
        rw [Ideal.mem_comap, map_sub]
        exact h _ _ (by rw [hφ, hφ, o, t2])
      have k1 : r e = 1 := ki (MulEquiv.ext fun q => ij (by rw [hκ, c, mul_inv_cancel_right, map_one]; rfl))
      exact (congrArg σ o.symm).trans ((hσ e).trans (by rw [k1, map_one]))) p T S trivial tb (index_eq_pow_of_tendsto_pow_one (by
      rintro ⟨_, s, rfl⟩
      obtain ⟨u, m, h⟩ := (hC (τ s)).2 fun x o => (t2 s x).trans (s.commutes ⟨x, o⟩)
      refine tendsto_subtype_rng.2 ?_
      have := (ν.continuous.tendsto' _ _ (map_one ν)).comp (u2 u m)
      exact this.congr fun n => (map_pow ν _ _).trans (congrArg (· ^ _) h)))
    refine ⟨s, s1, s2, fun c nk => isOfFinOrder_of_bw Y inf KJ cJ c1 n1 n2 cη e3 _ c (s3 _ fun x y h => ?_)⟩
    · obtain ⟨e, o⟩ := ho (τ x)
      obtain ⟨e', v, w⟩ := nk.2 e
      have o' : π e' = τ y := AlgEquiv.ext (s.surjective.forall.2 fun z => by rw [v, o, t2, t2, h])
      change σ (τ y) * _ = _ * σ (τ x)
      rw [← o, ← o', hσ, hσ, ← map_mul, ← map_mul]
      exact congrArg ν (ki (MulEquiv.ext fun q => ij (by rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hκ, w q _ (hκ e q)])))
  refine fun e u ⟨d, o, h⟩ => ?_
  · obtain rfl : ⇑(K (r e)) = d := funext fun y => ij ((hκ e y).trans (o y).symm)
    obtain rfl := (e3 _ _).1 h
    obtain ⟨s, s1, s2, s3⟩ := key S₀
    obtain ⟨c, nk⟩ := ar s s1 s2
    obtain ⟨c, rfl⟩ := lift c nk.1
    have := U.quotient_finite_of_isOpen oU
    obtain ⟨n, n0, -, t⟩ := U.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite (r e)
    have := s3 c nk _ (m1 (e ^ n) (by rwa [map_pow]))
    rw [map_pow, map_pow] at this
    exact this.of_pow n0.ne'
end ProPGrothendieck.IR.SingleIrreducibleLayer
