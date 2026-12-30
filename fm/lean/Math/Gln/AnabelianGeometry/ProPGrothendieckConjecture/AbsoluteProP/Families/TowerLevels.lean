import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField)
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
theorem g2_one (M : CoordinatisedFunctionField K) {Γ : Type} [Group Γ] (r : Γ →* RingAut M.F) (c : ∀ γ a, r γ (M.κ a) = M.κ a) (x : ∀ γ, r γ M.x = M.x) (n : Nat.card Γ = M.deg) (P : M.FunctionFieldPlace) (m : M.x ∈ P.1)
    (h : ∀ γ, PreservesValuationSubring₃ (r γ) P.1 → γ = 1) : CoordinatisedFunctionField.e P = 1 := by
  obtain ⟨e1, e2⟩ := NodalCurveReduction.functionAndNormValues_holds K M
  obtain ⟨f, s, -⟩ := e2 (some (CoordinatisedFunctionField.ev P M.x))
  let q (γ : Γ) : {Q : M.FunctionFieldPlace | CoordinatisedFunctionField.xp Q = some (CoordinatisedFunctionField.ev P M.x)} := ⟨⟨P.1.comap (r γ : M.F →+* M.F), fun a => show r γ (M.κ a) ∈ P.1 from (c γ a).symm ▸ P.2.1 a,
    fun e => P.2.2 (eq_top_iff.2 fun z _ => by simpa using (e.ge (ValuationSubring.mem_top ((r γ).symm z)) : r γ _ ∈ P.1))⟩, (NodalCurveReduction.xp_eq_some_iff_mem_and_ev_eq _ _).2 ((NodalCurveReduction.valuation_sub_const_lt_one_iff_ev _ _ _).1
      ((valuation_map_lt_one_iff_of_mem_iff₂ (e := (r γ : M.F →+* M.F)) (V := P.1) (fun _ => Iff.rfl) _).1 (by rw [RingHom.coe_coe, map_sub, x, c]; exact NodalCurveReduction.valuation_sub_ev_lt_one P m)))⟩
  have := f.to_subtype
  have l := Nat.card_le_card_of_injective q fun γ γ' e => mul_inv_eq_one.1 (h _ fun z => by
    have : r γ (r γ'⁻¹ z) ∈ P.1 ↔ r γ' (r γ'⁻¹ z) ∈ P.1 := SetLike.ext_iff.1 (congrArg (·.1.1) e) _
    rwa [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one] at this)
  rw [n, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ f] at l
  replace s := (finsum_mem_eq_finite_toFinset_sum _ f).symm.trans s
  have k : ∀ Q ∈ f.toFinset, 1 ≤ CoordinatisedFunctionField.e Q := fun Q _ => (e1 Q).2.1
  exact ((Finset.sum_eq_sum_iff_of_le k).1 (le_antisymm (Finset.sum_le_sum k) (by rw [s]; simpa using l)) P (f.mem_toFinset.2 ((NodalCurveReduction.xp_eq_some_iff_mem_and_ev_eq _ _).2 ⟨m, rfl⟩))).symm
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra K Ω] {t : Ω} {B : Finset K}
omit [CharZero K] in
theorem g2_in {V : ValuationSubring Ω} (v : V ≠ ⊤) (c : ∀ a, algebraMap K Ω a ∈ V) {a : K} (ha : a ∉ B) (l : V.valuation (t - algebraMap K Ω a) < 1) (s : Ω ≃ₐ[K⟮t⟯] Ω)
    (h : ∀ z ∈ V, V.valuation (s z - z) < 1) : s ∈ PuncturedLineProPKernel p t (pb B) := by
  have k : ∀ z, IsAlgebraic K z → ∃ a, algebraMap K Ω a = z := fun z a => minpoly.mem_range_of_degree_eq_one K z (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible a.isIntegral))
  refine ⟨⟨s, fun z => ?_⟩, Subgroup.mem_sInf.2 fun U u => u.2.2.2 V ⟨v, fun z b => ?_⟩ (not_not.2 ((valuation_map_eq_one_iff (e := algebraMap K⟮t⟯ Ω) (V := V) (fun _ => Iff.rfl) _).1 ?_)) _ h, rfl⟩
  · obtain ⟨b, e⟩ := k z.1 z.2
    change s z.1 = z.1
    rw [← e]
    exact s.commutes (algebraMap K K⟮t⟯ b)
  · obtain ⟨b, rfl⟩ := k z b
    exact c _
  · rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, pb, map_prod, map_prod]
    refine Finset.prod_eq_one fun b m => ?_
    have o : V.valuation (algebraMap K Ω (a - b)) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 (c _)) (not_lt.1 fun n => (valuation_lt_one_iff_eq_zero_or_inv_notMem₂.1 n).elim
      (fun e => ha (sub_eq_zero.1 ((_root_.map_eq_zero _).1 e) ▸ m)) fun e => e (map_inv₀ (algebraMap K Ω) _ ▸ c _))
    rw [map_sub, aeval_X, aeval_C, ← sub_add_sub_cancel t (algebraMap K Ω a), ← map_sub, V.valuation.map_add_eq_of_lt_right (o ▸ l), o]
theorem g2_lev [IsAlgClosed Ω] (ht : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ Ω] (n : (PuncturedLineProPKernel p t (pb B)).Normal) {z : Ω} (hz : z ∈ ProPTowerField p t (pb B)) : ∃ (M : CoordinatisedFunctionField K) (i : M.F →ₐ[K] Ω), i M.x = t ∧ (∃ f, i f = z) ∧
    (∀ f, i f ∈ ProPTowerField p t (pb B)) ∧ M.IsEtaleOutside B ∧ ∀ s : Ω ≃ₐ[K⟮t⟯] Ω, ∃ γ : M.F ≃ₐ[RatFunc K] M.F, ∀ f, i (γ f) = s (i f) := by
  have : IsAlgClosure K⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois K⟮t⟯ Ω := {}
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K⟮t⟯) z)
  have := IsGalois.of_fixedField_normal_subgroup (PuncturedLineProPKernel p t (pb B))
  obtain ⟨E, _, _, zE, hE⟩ : ∃ E : IntermediateField K⟮t⟯ Ω, FiniteDimensional K⟮t⟯ E ∧ Normal K⟮t⟯ E ∧ z ∈ E ∧ E ≤ fixedField (PuncturedLineProPKernel p t (pb B)) :=
    ⟨normalClosure K⟮t⟯ K⟮t⟯⟮z⟯ Ω, inferInstance, inferInstance, le_normalClosure _ (mem_adjoin_simple_self _ z), normalClosure_le_iff_of_normal.2 (adjoin_simple_le_iff.2 ((mem_fixedField_iff _ _).2 hz))⟩
  have : IsGalois K⟮t⟯ E := {}
  let φ := RatFunc.algEquivOfTranscendental t ht
  let iA : Algebra (RatFunc K) E := ((algebraMap K⟮t⟯ E).comp φ.toRingEquiv.toRingHom).toAlgebra
  have lA : IsScalarTower K (RatFunc K) E := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = algebraMap K⟮t⟯ E (φ _)
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
  have hA : Module.finrank (RatFunc K) E = Module.finrank K⟮t⟯ E := Algebra.finrank_eq_of_equiv_equiv φ.toRingEquiv (RingEquiv.refl E) (RingHom.ext fun _ => rfl)
  have jA : FiniteDimensional (RatFunc K) E := Module.finite_of_finrank_pos (hA ▸ Module.finrank_pos)
  let M : CoordinatisedFunctionField K := { F := E }
  have hX : E.val M.x = t := by
    change ((φ RatFunc.X : K⟮t⟯) : Ω) = t
    rw [RatFunc.algEquivOfTranscendental_apply]
    simp
  refine ⟨M, E.val.restrictScalars K, hX, ⟨⟨z, zE⟩, rfl⟩, fun f => (mem_fixedField_iff _ _).1 (hE f.2), fun P hP => ?_,
    fun s => ⟨AlgEquiv.ofRingEquiv (f := (s.restrictNormal E).toRingEquiv) fun u => (s.restrictNormal E).commutes (φ u), s.restrictNormal_commutes E⟩⟩
  refine g2_one M (MulSemiringAction.toRingAut (E ≃ₐ[K⟮t⟯] E) E) (fun γ a => γ.commutes (algebraMap K K⟮t⟯ a)) (fun γ => γ.commutes (φ _)) ((IsGalois.card_aut_eq_finrank _ _).trans hA.symm) P hP.1 fun γ k => ?_
  obtain ⟨V, hV⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (algebraMap E Ω) P.1
  obtain ⟨s, s1, s2⟩ := SenTheoryCharts.exists_inertia_lift V E (γ.liftNormal Ω) fun y a b => by
    have l := NodalCurveReduction.valuation_sub_ev_lt_one P ((hV ⟨y, a⟩).1 b)
    have := (valuation_map_lt_one_iff_of_mem_iff₂ hV _).2 (P.1.valuation.map_sub_lt ((valuation_map_lt_one_iff_of_kp k).2 l) l)
    rw [map_sub (MulSemiringAction.toRingAut (E ≃ₐ[K⟮t⟯] E) E γ), show MulSemiringAction.toRingAut (E ≃ₐ[K⟮t⟯] E) E γ (M.κ _) = M.κ _ from γ.commutes (algebraMap K K⟮t⟯ _), sub_sub_sub_cancel_right] at this
    exact (congrArg (fun w => V.valuation (w - y)) (γ.liftNormal_commutes Ω ⟨y, a⟩)).trans_lt this
  have := g2_in (K := K) (p := p) (t := t) (B := B) (V := V) (fun e => P.2.2 (eq_top_iff.2 fun w _ => (hV w).1 (e ▸ trivial))) (fun a => (hV _).2 (P.2.1 a)) hP.2
    ((congrArg (fun w => V.valuation (w - _)) hX.symm).trans_lt ((valuation_map_lt_one_iff_of_mem_iff₂ hV _).2 (NodalCurveReduction.valuation_sub_ev_lt_one P hP.1))) s s1
  exact AlgEquiv.ext fun y => Subtype.ext ((γ.liftNormal_commutes Ω y).symm.trans ((s2 y y.2).symm.trans ((mem_fixedField_iff _ _).1 (hE y.2) s this)))
theorem g2_of (pg : NormalClosedSubgroupCover) : G2 := by
  intro p _ K Ω _ _ _ _ _ t B p2 e ht al _ _ k _ _ _ _ _ _ _ _ _ _ _ _ O π _ _ _ hπ hB bi _ R hR
  have lv := fun z => g2_lev (z := z) ht (pg p K Ω t B p2 e ht al (pb B) (monic_prod_X_sub_C _ _).ne_zero).1
  have pt (M : CoordinatisedFunctionField K) (i : M.F →ₐ[K] Ω) (x : i M.x = t) (Φ : NodalCurveReduction.Fa O π M (fun _ : Unit => 0) fun _ => 1) (R') (h : LiesOverGaussPoint O t R') : ∃ v, Φ.R v = R'.comap i :=
    (Φ.all () (R'.comap i) ((ga_zero_one_iff_gs O M _).2 ((gs_map_iff (e := (i : M.F →+* Ω)) (fun _ => Iff.rfl) i.commutes O M.x).1 (x ▸ h :)))).exists.imp fun _ h => h.2
  refine ⟨fun R' h z m => ?_, fun s h z m => ?_⟩ <;> obtain ⟨M, i, x, ⟨f, rfl⟩, a, b, c⟩ := lv z m <;>
    obtain ⟨Φ⟩ := NodalCurveReduction.gaussFamilyFirstStatement_holds K k O π hπ M Unit (fun _ => 0) (fun _ => 1) (fun _ => one_ne_zero) <;> obtain ⟨v, hv⟩ := pt M i x Φ R hR
  · have := (openImage_v_one_holds K k O π hπ M B Φ hB bi.injOn b).1
    obtain ⟨v', e'⟩ := pt M i x Φ R' h
    exact SetLike.ext_iff.1 (hv.symm.trans (Subsingleton.elim v' v ▸ e')) f
  · obtain ⟨γ, g⟩ := c s
    rw [← g, (openImage_v_zero_holds K k O π hπ M Unit _ _ Φ (fun _ => one_ne_zero) v).1 γ fun f hf => by
      rw [hv] at hf ⊢
      refine (valuation_map_lt_one_iff_of_mem_iff₂ (e := (i : M.F →+* Ω)) (V := R) (fun _ => Iff.rfl) _).1 ?_
      rw [RingHom.coe_coe, map_sub, g]
      exact h _ (a f) hf]
    rfl
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
