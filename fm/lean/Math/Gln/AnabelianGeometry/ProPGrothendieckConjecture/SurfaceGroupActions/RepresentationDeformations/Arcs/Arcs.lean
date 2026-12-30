import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.PowerSeriesLift

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix IsLocalRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n]
theorem mem_padicComplexInt_iff_norm_le_one₄ {x : ℂ_[p]} : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]; exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p])).symm
theorem mem_maximalIdeal_padicComplexInt_iff {x : 𝓞_ℂ_[p]} : x ∈ maximalIdeal 𝓞_ℂ_[p] ↔ ‖(x : ℂ_[p])‖ < 1 := by
  rw [PadicComplex.norm_eq_norm, ValuationSubring.valuation_lt_one_iff]
  exact ((PadicComplex.valued p).v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm.trans (Valued.toNormedField.norm_lt_one_iff (L := ℂ_[p])).symm
theorem vl_rep_generators_apply (ρ : X.Q →* Matrix n n (PS p σ)) (i) : vl (ρ.toHomUnits ∘ X.a) (ρ.toHomUnits ∘ X.b) i = ρ (X.z i) := by rcases i with i | i <;> rfl
theorem rel_rep_generators_eq_one (ρ : X.Q →* Matrix n n (PS p σ)) : rel (ρ.toHomUnits ∘ X.a) (ρ.toHomUnits ∘ X.b) = 1 := by rw [← ProSigmaSurfaceGroups.map_surfaceRel, X.sf.2.1, map_one]
theorem integralResiduallyTrivial_ext_generators (rp : FamiliesDerivationsFromGenerators) [Finite σ] {ρ ρ' : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) (f' : IsIntegralResiduallyTrivial ρ') (h : ∀ i, ρ' (X.z i) = ρ (X.z i)) : ρ' = ρ :=
  (rp.1 p X σ n _ _ (rel_rep_generators_eq_one ρ) fun i k l I => by rw [show (Sum.elim _ _ i : GL n _).1 = _ from vl_rep_generators_apply ρ i]; exact (f k l I).2 _).unique
    ⟨f', fun i => (h i).trans (vl_rep_generators_apply ρ i).symm⟩ ⟨f, fun i => (vl_rep_generators_apply ρ i).symm⟩
theorem surjective_commutatorSumAddSingle_residue {g : ℕ} (a : Fin g → Matrix n n 𝓞_ℂ_[p]) (o : n) (h : ∀ Z : Matrix n n ℂ_[p], (∀ k l, ‖Z k l‖ ≤ 1) →
    (∀ i k l, ‖(Z * 𝓞_ℂ_[p].subtype.mapMatrix (a i) - 𝓞_ℂ_[p].subtype.mapMatrix (a i) * Z) k l‖ < 1) → ∃ s : ℂ_[p], ∀ k l, ‖Z k l - scalar n s k l‖ < 1) :
    Function.Surjective (commutatorSumAddSingle (fun i => (residue 𝓞_ℂ_[p]).mapMatrix (a i)) o) := surjective_commutatorSumAddSingle_of_field _ o fun W c w => by
  choose Z hZ using fun k l => residue_surjective (W k l)
  obtain rfl : W = (residue 𝓞_ℂ_[p]).mapMatrix (of Z) := by funext k l; exact (hZ k l).symm
  obtain ⟨s, hs⟩ := h (𝓞_ℂ_[p].subtype.mapMatrix (of Z)) (fun k l => mem_padicComplexInt_iff_norm_le_one₄.1 (Z k l).2) fun i k l => by
    have := c i
    rw [← map_mul, ← map_mul, ← map_sub] at this ⊢
    exact mem_maximalIdeal_padicComplexInt_iff.1 ((residue_eq_zero_iff _).1 (congrFun (congrFun this k) l))
  have u : ∀ x y : ℂ_[p], ‖x - y‖ < 1 → ‖y‖ < 1 → ‖x‖ < 1 := fun x y a b => by
    rw [← sub_add_cancel x y]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
  have s1 : ‖s‖ < 1 := u _ _ (by rw [norm_sub_rev]; simpa using hs o o) (mem_maximalIdeal_padicComplexInt_iff.1 ((residue_eq_zero_iff (Z o o)).1 w))
  ext k l
  refine (residue_eq_zero_iff _).2 (mem_maximalIdeal_padicComplexInt_iff.2 (u _ _ (hs k l) ?_))
  rcases eq_or_ne k l with rfl | e
  · simpa using s1
  · simp [e]
theorem eval_monomial_eq_mul_prod_pow {t : σ → ℂ_[p]} {φ : MvPowerSeries σ 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]} (h : ∀ f, HasSum (fun I : σ →₀ ℕ => (f I : ℂ_[p]) * I.prod fun i m => t i ^ m) (φ f)) (J : σ →₀ ℕ) (x : 𝓞_ℂ_[p]) :
    (φ (.monomial J x) : ℂ_[p]) = x * J.prod fun i m => t i ^ m := by
  rw [(h _).unique (hasSum_single J fun I e => by rw [show MvPowerSeries.monomial J x I = 0 from MvPowerSeries.coeff_monomial_ne e x]; simp),
    show MvPowerSeries.monomial J x J = x from MvPowerSeries.coeff_monomial_same J x]
theorem ar (rp : FamiliesDerivationsFromGenerators) (co : GoodPointsDenseInCone) (ld : FamilyLeadingTerms) (ek : PowerSeriesEvaluationSubalgebra) (lk : LinearisedRelationProperties) (hr : RelationHenselLemma) : RankAtLeastThreeRepresentation := by
  rintro p _ X n _ _ ρ i c3 f ⟨u', Y', u0, u1, hY, un⟩
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨o⟩ := id this
  let ι := 𝓞_ℂ_[p].subtype
  lift u' to 𝓞_ℂ_[p] using mem_padicComplexInt_iff_norm_le_one₄.2 u1.le with u
  obtain ⟨Y, rfl⟩ : ∃ Y : X.I → Matrix n n 𝓞_ℂ_[p], Y' = ι.mapMatrix ∘ Y := ⟨fun i => of fun k l => ⟨Y' i k l, mem_padicComplexInt_iff_norm_le_one₄.2 (hY i k l).1⟩, rfl⟩
  have u2 : u ≠ 0 := fun e => u0 (by simp [e])
  have um := mem_maximalIdeal_padicComplexInt_iff.2 u1
  have sr := surjective_commutatorSumAddSingle_residue (Y ∘ .inl) o un
  have su := surjective_commutatorSumAddSingle_of_residue _ o sr
  obtain ⟨a, b, hab⟩ := exists_gl_vl_eq_one_add_smul Y u um
  let j : 𝓞_ℂ_[p] →+* PS p Empty := MvPowerSeries.C.comp ι
  have ji : Function.Injective j := MvPowerSeries.C_injective.comp Subtype.val_injective
  have j0 : ∀ (M : Matrix n n 𝓞_ℂ_[p]) k l, j.mapMatrix M k l 0 = (M k l : ℂ_[p]) := fun M k l => MvPowerSeries.coeff_zero_C (σ := Empty) (M k l : ℂ_[p])
  have hρ : ∀ m, ρ (X.z m) = j.mapMatrix (vl a b m) := fun m => by
    rw [hab, Pi.add_apply, Pi.one_apply, map_add, map_one, ← sub_eq_iff_eq_add']
    funext k l I
    obtain rfl : I = 0 := Subsingleton.elim _ _
    exact (hY m k l).2.trans (j0 (u • Y m) k l).symm
  have r : rel a b = 1 := by
    have := ProSigmaSurfaceGroups.map_surfaceRel (GeneralLinearGroup.map j) a b
    rw [show GeneralLinearGroup.map j ∘ a = ρ.toHomUnits ∘ X.a from funext fun m => Units.ext (hρ (.inl m)).symm,
      show GeneralLinearGroup.map j ∘ b = ρ.toHomUnits ∘ X.b from funext fun m => Units.ext (hρ (.inr m)).symm, rel_rep_generators_eq_one] at this
    exact Units.ext (Matrix.map_injective ji ((congrArg Units.val this).trans (map_one j.mapMatrix).symm))
  refine ⟨fun Z z => scalar_of_commute_of_surjective_commutatorSum j _ o su Z fun m => ?_, ?_⟩
  · have := z (X.z (.inl m))
    rw [hρ, hab, Pi.add_apply, Pi.one_apply, Pi.smul_apply, map_add, map_one, mapMatrix_smul_eq_map_smul, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ ((map_ne_zero_iff j ji).2 u2) this
  obtain ⟨ξ, ξ0, hξ⟩ := exists_mu_add_smul_eq_zero_of_surjective lk u2 hab r su
  obtain ⟨Z', cg, hZ⟩ := co p X n i (ι.mapMatrix ∘ (Y + u • ξ)) c3 ⟨by rw [mu_mapMatrix_comp, hξ, map_zero], fun Z z => scalar_of_commute_of_surjective_commutatorSum ι _ o su Z fun m => by simpa [ξ0] using z m⟩ _ (norm_pos_iff.2 u0)
  obtain ⟨V, hV⟩ : ∃ V : X.I → Matrix n n 𝓞_ℂ_[p], Z' = ι.mapMatrix ∘ (Y + u • ξ + u • V) := by
    refine ⟨fun m => of fun k l => ⟨(Z' m k l - (ι.mapMatrix ∘ (Y + u • ξ)) m k l) / u, mem_padicComplexInt_iff_norm_le_one₄.2 (by rw [norm_div]; exact div_le_one_of_le₀ (hZ m k l) (norm_nonneg _))⟩, ?_⟩
    funext m k l
    exact sub_eq_iff_eq_add'.1 (mul_div_cancel₀ _ u0).symm
  clear hZ
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y + u • ξ + u • V := ⟨_, rfl⟩
  rw [← hZ] at hV
  subst hV
  obtain ⟨_, _, -, e⟩ := ek.1 p Unit
  obtain ⟨-, φ, hφ⟩ := e (fun _ => u) fun _ => u1
  obtain ⟨a', b', M, r', h1, h2, h3⟩ := exists_powerSeries_lift_of_vl Z (Y := -(ξ + V)) lk hr u2 um (by rw [hab, hZ]; congr 2; module) r (o := o) (surjective_commutatorSumAddSingle_of_residue _ o (by
      convert sr using 4 with m
      simp only [hZ, Function.comp_apply, Pi.add_apply, Pi.smul_apply, map_add, mapMatrix_smul_eq_map_smul, (residue_eq_zero_iff _).2 um, zero_smul, add_zero]))
    (Matrix.map_injective (f := ι) Subtype.val_injective (((mu_mapMatrix_comp Z Z ι).symm.trans cg.1.1).trans (map_zero ι.mapMatrix).symm)) φ
    (Subtype.ext (by simpa [MvPowerSeries.X] using eval_monomial_eq_mul_prod_pow (fun f => (hφ f).1) (.single () 1) 1)) (fun x => Subtype.ext (by simpa using eval_monomial_eq_mul_prod_pow (fun f => (hφ f).1) 0 x))
    fun g g0 => mem_maximalIdeal_padicComplexInt_iff.2 (by simpa [g0] using (hφ g).2)
  let κ : MvPowerSeries Unit 𝓞_ℂ_[p] →+* PS p Unit := MvPowerSeries.map ι
  have v : ∀ m, (Sum.elim (GeneralLinearGroup.map κ ∘ a') (GeneralLinearGroup.map κ ∘ b') m).1 = κ.mapMatrix (vl a' b' m) := congrFun (vl_map_comp κ)
  have v1 : ∀ m k l, (κ.mapMatrix (vl a' b' m) - 1) k l = .X () * κ (M m k l) := fun m k l => by
    rw [h1, Pi.add_apply, Pi.one_apply, Pi.smul_apply, map_add, map_one, mapMatrix_smul_eq_map_smul, add_sub_cancel_left, MvPowerSeries.map_X]; rfl
  have v0 : ∀ m k l, (κ.mapMatrix (vl a' b' m) - 1) k l 0 = 0 := fun m k l => by rw [v1]; exact MvPowerSeries.coeff_zero_X_mul _ _
  obtain ⟨α, ⟨fa, hα⟩, -⟩ := rp.1 p X Unit n (GeneralLinearGroup.map κ ∘ a') (GeneralLinearGroup.map κ ∘ b') (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, r', map_one]) fun m k l I => by
    rw [v, v0, norm_zero]
    exact ⟨mem_padicComplexInt_iff_norm_le_one₄.1 (vl a' b' m k l I).2, one_pos⟩
  simp only [v] at hα
  have e0 : ∀ q, q ∈ ((MvPowerSeries.constantCoeff.mapMatrix : _ →+* Matrix n n ℂ_[p]).toMonoidHom.comp α).ker ↔ ∀ k l, (α q - 1) k l 0 = 0 := fun q => by
    change (MvPowerSeries.constantCoeff.mapMatrix : _ →+* Matrix n n ℂ_[p]) (α q) = 1 ↔ _
    rw [← sub_eq_zero, ← map_one (MvPowerSeries.constantCoeff.mapMatrix : Matrix n n (PS p Unit) →+* Matrix n n ℂ_[p]), ← map_sub]
    exact Matrix.ext_iff.symm
  have a0 : ∀ q k l, (α q - 1) k l 0 = 0 := fun q => (e0 q).1 (mem_of_isClosed_of_generators_mem₄ _ (by
    convert isClosed_iInter fun k => isClosed_iInter fun l => isClosed_eq ((fa k l 0).1.sub (continuous_const (y := (1 : Matrix n n (PS p Unit)) k l 0))) (continuous_const (y := 0))
    ext q
    simp only [SetLike.mem_coe, e0, Set.mem_iInter]
    rfl) (fun m => (e0 _).2 (by rw [hα]; exact v0 m)) q)
  obtain ⟨ρ', at', f'⟩ := ek.2 p X Unit n α fa (fun _ => u) fun _ => u1
  refine ⟨α, fun _ => u, fa, a0, ld p X n α i fa a0 ?_, integralResiduallyTrivial_ext_generators rp f f' (fun m => ?_) ▸ at'⟩
  · convert cg using 1
    funext m k l
    have := congrArg (MvPowerSeries.coeff (.single () 1 + 0)) (v1 m k l)
    rw [MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul, add_zero, ← hα, Matrix.sub_apply, map_sub, one_apply, apply_ite (MvPowerSeries.coeff _),
      MvPowerSeries.coeff_one, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), map_zero, ite_self, sub_zero] at this
    rw [← h2]
    exact this
  · funext k l I
    obtain rfl : I = 0 := Subsingleton.elim _ _
    have := at'.2 (X.z m) k l
    rw [hα] at this
    rw [hρ, ← h3, j0]
    exact this.unique (hφ (vl a' b' m k l)).1
end ProPGrothendieck.SurfaceGroupOuterActions.B
