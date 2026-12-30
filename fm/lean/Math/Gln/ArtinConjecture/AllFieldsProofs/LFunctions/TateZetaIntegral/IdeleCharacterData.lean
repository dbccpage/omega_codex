import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.Purity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K]

theorem norm_eq_localAbs (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (x : (w.adicCompletion K)ˣ) : ‖(x : w.adicCompletion K)‖ = la w x := by
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _
    ((Valuation.ne_zero_iff (Valued.v : Valuation (w.adicCompletion K) (WithZero (Multiplicative ℤ)))).mpr x.ne_zero)]
  push_cast
  rfl

theorem finite_nonunit (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : {w : ArtinAllFieldsProofs.Z.FinitePlaceType K | Valued.v (y.val w) ≠ 1}.Finite := by
  have h : ∀ᶠ w : ArtinAllFieldsProofs.Z.FinitePlaceType K in cofinite, y.val w ∈ w.adicCompletionIntegers K ∧ (y⁻¹).val w ∈ w.adicCompletionIntegers K :=
    y.val.2.and (y⁻¹).val.2
  refine (Filter.eventually_cofinite.1 h).subset fun w hw hi => hw (le_antisymm hi.1 ?_)
  have e : y.val w * (y⁻¹).val w = 1 := congrArg Units.val (show loc w y * loc w y⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (y.val w) * Valued.v ((y⁻¹).val w) := by rw [← map_mul, e, map_one]
    _ ≤ Valued.v (y.val w) := mul_le_of_le_one_right' hi.2

def finiteIdeleNorm : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ℝ where
  toFun y := ∏ᶠ w, la w (loc w y)
  map_one' := by simp
  map_mul' y z := by
    have hf : ∀ a : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ, (Function.mulSupport fun w => la w (loc w a)).Finite := fun a =>
      (finite_nonunit a).subset fun w hw hv => hw (localAbs_eq_one_of_unit hv)
    rw [← finprod_mul_distrib (hf y) (hf z)]
    simp only [map_mul]

theorem finiteIdeleNorm_def (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : finiteIdeleNorm y = ∏ᶠ w, la w (loc w y) := rfl

theorem finiteIdeleNorm_pos (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : 0 < finiteIdeleNorm y := finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun _ => localAbs_pos _

theorem finiteIdeleNorm_localIdele₂ (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (x : (w.adicCompletion K)ˣ) : finiteIdeleNorm (localIdeleHom₂ w x) = la w x := by
  rw [finiteIdeleNorm_def, finprod_eq_single _ w fun v hv => by rw [localComponent_localIdele_of_ne hv, map_one], localComponent_localIdele_self]

theorem finiteIdeleNorm_eq_one_of_unit {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ} (h : ∀ w, Valued.v (y.val w) = 1) : finiteIdeleNorm y = 1 :=
  finprod_eq_one_of_forall_eq_one fun w => localAbs_eq_one_of_unit (h w)

theorem finiteIdeleNorm_principalIdele (l : Kˣ) : finiteIdeleNorm (ArtinAllFieldsProofs.Z.X.principalIdele K l) = (|(Algebra.norm ℚ (l : K) : ℚ)| : ℝ)⁻¹ := by
  rw [finiteIdeleNorm_def, ← Rat.cast_abs]
  refine Eq.trans ?_ ((FinitePlace.prod_eq_inv_abs_norm l.ne_zero).trans (by push_cast; rfl))
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finprod_congr fun w => ?_
  rw [← norm_eq_localAbs, FinitePlace.equivHeightOneSpectrum_symm_apply]
  rfl

def IdelesWithComponentsIn (V : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (w.adicCompletion K)ˣ) : Subgroup (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ := ⨅ w, (V w).comap (loc w)

theorem mem_idelesWithComponentsIn {V : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (w.adicCompletion K)ˣ} {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ} : y ∈ IdelesWithComponentsIn V ↔ ∀ w, loc w y ∈ V w := by
  simp [IdelesWithComponentsIn, Subgroup.mem_iInf]

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} {χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ}

variable (ι χ k) in
structure Dat (V : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (w.adicCompletion K)ˣ) : Prop where
  alg : ArtinAllFieldsProofs.Z.IsAlg ι χ k
  cont : ArtinAllFieldsProofs.Z.Cont χ
  fin : S.Finite
  ind : ∀ σ w, Induces ι σ w → w ∈ S
  isOpen : ∀ w, IsOpen (V w : Set (w.adicCompletion K)ˣ)
  unit : ∀ w, ∀ u ∈ V w, Valued.v (u : w.adicCompletion K) = 1
  out : ∀ w, w ∉ S → ∀ u : (w.adicCompletion K)ˣ, Valued.v (u : w.adicCompletion K) = 1 → u ∈ V w
  cl : ∀ y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ, ∃ N : ℕ, 0 < N ∧ ∃ l : Kˣ, ∃ u ∈ IdelesWithComponentsIn V, y ^ N = ArtinAllFieldsProofs.Z.X.principalIdele K l * u

variable {V : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (w.adicCompletion K)ˣ}

theorem Dat.range (D : Dat ι χ k V) (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : smH ι χ k y ∈ ι.range := by
  obtain ⟨N, hN, l, u, hu, e⟩ := D.cl y
  obtain ⟨M, hM, h⟩ := units_pow ι χ k D.alg D.cont D.fin D.ind (y := u) fun w => (congrArg Valued.v (loc_val u).symm).trans (D.unit w _ (mem_idelesWithComponentsIn.1 hu w))
  refine mem_range_of_pow ι (Nat.mul_pos hN hM) ?_
  have h2 : smH ι χ k y ^ (N * M) = ι (∏ σ, σ (l : K) ^ (-k σ)) ^ M := by
    calc smH ι χ k y ^ (N * M) = (smH ι χ k (y ^ N)) ^ M := by rw [pow_mul, map_pow]
      _ = (smH ι χ k (ArtinAllFieldsProofs.Z.X.principalIdele K l) * smH ι χ k u) ^ M := congrArg (· ^ M) ((congrArg (smH ι χ k) e).trans (map_mul _ _ _))
      _ = _ := by rw [mul_pow, h, mul_one, smoothPartHom_principalIdele]
  rw [h2]
  exact ⟨_, map_pow ι _ M⟩

def Dat.C (D : Dat ι χ k V) : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ℂ where
  toFun y := ArtinAllFieldsProofs.Z.inv ι (smH ι χ k y)
  map_one' := by rw [map_one, ← map_one ι, inv_apply]
  map_mul' y z := ι.injective (by rw [map_mul ι, inv_spec ι (D.range _), inv_spec ι (D.range _), inv_spec ι (D.range _), map_mul])

theorem Dat.ι_C (D : Dat ι χ k V) (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : ι (D.C y) = smH ι χ k y := inv_spec ι (D.range y)

theorem Dat.C_def (D : Dat ι χ k V) (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : D.C y = ArtinAllFieldsProofs.Z.inv ι (ArtinAllFieldsProofs.Z.sm ι χ k y) := rfl

theorem Dat.C_alg (D : Dat ι χ k V) (l : Kˣ) : D.C (ArtinAllFieldsProofs.Z.X.principalIdele K l) = ∏ σ, σ (l : K) ^ (-k σ) :=
  ι.injective (by rw [D.ι_C, smoothPartHom_principalIdele])

def Dat.cW (D : Dat ι χ k V) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : (w.adicCompletion K)ˣ →* ℂˣ := D.C.toHomUnits.comp (localIdeleHom₂ w)

theorem Dat.localComponent_coe_eq (D : Dat ι χ k V) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (x : (w.adicCompletion K)ˣ) : (D.cW w x : ℂ) = D.C (localIdeleHom₂ w x) := rfl

theorem Dat.isLocallyConstant_localComponent (D : Dat ι χ k V) {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (hw : (p : 𝓞 K) ∈ w.asIdeal) : IsLocallyConstant (D.cW w) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hm : ContinuousAt (fun z : (w.adicCompletion K)ˣ => x⁻¹ * z) x := (continuous_const_mul _).continuousAt
  have := hm.preimage_mem_nhds ((isOpen_ker_smoothPartHom_comp_localIdele ι χ k D.alg hw).mem_nhds (by simp))
  filter_upwards [this] with z hz
  have h1 : D.cW w (x⁻¹ * z) = 1 := Units.ext (ι.injective (by
    rw [D.localComponent_coe_eq, D.ι_C, Units.val_one, map_one]
    exact hz))
  rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at h1

theorem Dat.localComponent_eq_one_of_notMem (D : Dat ι χ k V) {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (hw : w ∉ S) {x : (w.adicCompletion K)ˣ}
    (hx : Valued.v (x : w.adicCompletion K) = 1) : D.cW w x = 1 := Units.ext (ι.injective (by
  rw [D.localComponent_coe_eq, D.ι_C, Units.val_one, map_one]
  refine smoothPartHom_eq_one_of_unit_outside ι χ k D.ind fun v => ?_
  rcases eq_or_ne v w with rfl | h
  · exact ⟨fun hv => absurd hv hw, fun _ => by rw [localIdele_val_self]; exact hx⟩
  · exact ⟨fun _ => localIdele_val_of_ne h x, fun _ => by rw [localIdele_val_of_ne h, map_one]⟩))

theorem Dat.not_p (D : Dat ι χ k V) {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (hw : w ∉ S) : (p : 𝓞 K) ∉ w.asIdeal := fun h =>
  let ⟨σ, hσ⟩ := (exists_induces ι w).2 h
  hw (D.ind σ w hσ)

theorem Dat.C_prod (D : Dat ι χ k V) (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : D.C y = ∏ᶠ w, (D.cW w (loc w y) : ℂ) := by
  let T := (D.fin.union (finite_nonunit y)).toFinset
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw => by
    by_contra h
    simp only [T, Set.Finite.coe_toFinset, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hw (show (D.cW w (loc w y) : ℂ) = 1 by rw [D.localComponent_eq_one_of_notMem h.1 (x := loc w y) h.2, Units.val_one])]
  simp only [D.localComponent_coe_eq, ← map_prod]
  let y' : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ := y * (∏ w ∈ T, localIdeleHom₂ w (loc w y))⁻¹
  have e : y = y' * ∏ w ∈ T, localIdeleHom₂ w (loc w y) := by simp [y']
  conv_lhs => rw [e, map_mul]
  suffices h : D.C y' = 1 by rw [h, one_mul]
  refine ι.injective ?_
  rw [D.ι_C, map_one]
  refine smoothPartHom_eq_one_of_unit_outside ι χ k D.ind fun v => ?_
  rw [← loc_val]
  simp only [y', map_mul, map_inv, map_prod]
  by_cases hv : v ∈ T
  · rw [Finset.prod_eq_single v (fun b _ hb => localComponent_localIdele_of_ne hb.symm _) (fun h => absurd hv h), localComponent_localIdele_self, mul_inv_cancel,
      Units.val_one, map_one]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [Finset.prod_eq_one fun b hb => localComponent_localIdele_of_ne (fun e => hv (by rw [e]; exact hb)) _, inv_one, mul_one]
    simp only [T, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hv
    exact ⟨fun h => absurd h hv.1, fun _ => hv.2⟩

theorem Dat.norm_C (D : Dat ι χ k V) : ∃ r : ℝ, ∀ y, ‖D.C y‖ = finiteIdeleNorm y ^ r := by
  have h1 : ∀ {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ}, (∀ w, Valued.v (y.val w) = 1) → ‖D.C y‖ = 1 := fun {y} hy => by
    obtain ⟨N, hN, h⟩ := units_pow ι χ k D.alg D.cont D.fin D.ind hy
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 ?_
    rw [← norm_pow, show D.C y ^ N = 1 from ι.injective (by rw [map_pow, D.ι_C, h, map_one]), norm_one]
  obtain ⟨r, hr⟩ := purity k fun γ => by
    have hv : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Valued.v ((ArtinAllFieldsProofs.Z.X.principalIdele K (Units.map (algebraMap (𝓞 K) K).toMonoidHom γ)).val w) = 1 := fun w => by
      show Valued.v (algebraMap K (w.adicCompletion K) (algebraMap (𝓞 K) K γ)) = 1
      rw [ArtinSoluble.Z.K.Ad.v_alg]
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).2 fun h =>
        w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h γ.isUnit)
    have := h1 hv
    rw [D.C_alg, norm_prod] at this
    rw [← inv_inj, inv_one, ← this, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun σ _ => by rw [norm_zpow, zpow_neg]; rfl
  refine ⟨r, fun y => ?_⟩
  obtain ⟨N, hN, l, u, hu, e⟩ := D.cl y
  have hv : ∀ w, Valued.v (u.val w) = 1 := fun w => (congrArg Valued.v (loc_val u).symm).trans (D.unit w _ (mem_idelesWithComponentsIn.1 hu w))
  refine (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (finiteIdeleNorm_pos y).le r) hN.ne').1 ?_
  have hl : ‖∏ σ : K →+* ℂ, σ (l : K) ^ (-k σ)‖ = ((|(Algebra.norm ℚ (l : K) : ℚ)| : ℝ)⁻¹) ^ r := by
    rw [norm_prod, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _), ← hr]
    exact Finset.prod_congr rfl fun σ _ => norm_zpow _ _
  have hC : ‖D.C y‖ ^ N = ((|(Algebra.norm ℚ (l : K) : ℚ)| : ℝ)⁻¹) ^ r := by
    calc ‖D.C y‖ ^ N = ‖D.C (y ^ N)‖ := by rw [map_pow, norm_pow]
      _ = ‖D.C (ArtinAllFieldsProofs.Z.X.principalIdele K l) * D.C u‖ := congrArg norm ((congrArg D.C e).trans (map_mul _ _ _))
      _ = _ := by rw [norm_mul, h1 hv, mul_one, D.C_alg, hl]
  have hab : finiteIdeleNorm y ^ N = (|(Algebra.norm ℚ (l : K) : ℚ)| : ℝ)⁻¹ := by
    calc finiteIdeleNorm y ^ N = finiteIdeleNorm (y ^ N) := (map_pow _ _ _).symm
      _ = finiteIdeleNorm (ArtinAllFieldsProofs.Z.X.principalIdele K l) * finiteIdeleNorm u := (congrArg finiteIdeleNorm e).trans (map_mul _ _ _)
      _ = _ := by rw [finiteIdeleNorm_eq_one_of_unit hv, mul_one, finiteIdeleNorm_principalIdele]
  show ‖D.C y‖ ^ N = (finiteIdeleNorm y ^ r) ^ N
  rw [hC, ← hab, ← Real.rpow_natCast (finiteIdeleNorm y ^ r), ← Real.rpow_mul (finiteIdeleNorm_pos y).le, mul_comm r,
    Real.rpow_mul (finiteIdeleNorm_pos y).le, Real.rpow_natCast]

theorem Dat.smoothPartAt_eq_localCharacter (D : Dat ι χ k V) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (x : (w.adicCompletion K)ˣ) :
    ArtinAllFieldsProofs.Z.smoothCharacterAt ι S χ k w (x : w.adicCompletion K) = (D.cW w x : ℂ) := by
  refine (Classical.epsilon_spec (p := fun a => ∀ y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ, y.val w = (x : w.adicCompletion K) →
    (∀ w', w' ≠ w → y.val w' = 1) → ArtinAllFieldsProofs.Z.inv ι (ArtinAllFieldsProofs.Z.sm ι χ k y) = a) ⟨(D.cW w x : ℂ), fun y h h' => ?_⟩
    (localIdeleHom₂ w x) (localIdele_val_self x) (fun v hv => localIdele_val_of_ne hv x)).symm
  rw [D.localComponent_coe_eq, loc_ext (y := y) (z := localIdeleHom₂ w x) fun v => Units.ext ?_, D.C_def]
  rcases eq_or_ne v w with rfl | hv
  · rw [loc_val, localComponent_localIdele_self, h]
  · rw [loc_val, localComponent_localIdele_of_ne hv, h' v hv, Units.val_one]

theorem Dat.frob_eq (D : Dat ι χ k V) {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (hw : w ∉ S) {ϖ : (w.adicCompletion K)ˣ} (hϖ : lv w ϖ = -1) :
    ArtinAllFieldsProofs.Z.inv ι (ArtinAllFieldsProofs.Z.frob S χ w) = (D.cW w ϖ : ℂ) := by
  have hchi : ∀ y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ, ArtinAllFieldsProofs.Z.IsUnif K w y → (χ (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) = ι (D.cW w ϖ : ℂ) := fun y hy => by
    rw [← eq_chi ι χ k fun v hv => hy.2 v fun e => D.not_p hw (by rw [← e]; exact hv), ← D.ι_C]
    congr 1
    have e : y = localIdeleHom₂ w (loc w y) := loc_ext fun v => by
      rcases eq_or_ne v w with rfl | hv
      · rw [localComponent_localIdele_self]
      · rw [localComponent_localIdele_of_ne hv]; exact Units.ext (hy.2 v hv)
    rw [e, ← D.localComponent_coe_eq]
    congr 1
    have hu : Valued.v ((ϖ⁻¹ * loc w y : (w.adicCompletion K)ˣ) : w.adicCompletion K) = 1 := by
      rw [Units.val_mul, map_mul, loc_val, hy.1, Units.val_inv_eq_inv_val, map_inv₀, v_eq, hϖ,
        inv_mul_cancel₀ WithZero.coe_ne_zero]
    have := D.localComponent_eq_one_of_notMem hw hu
    rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
  have hy0 : ArtinAllFieldsProofs.Z.IsUnif K w (localIdeleHom₂ w ϖ) := ⟨by rw [localIdele_val_self, v_eq, hϖ], fun v hv => localIdele_val_of_ne hv ϖ⟩
  rw [show ArtinAllFieldsProofs.Z.frob S χ w = ι (D.cW w ϖ : ℂ) from
    ((Classical.epsilon_spec (p := fun a => ∀ y, ArtinAllFieldsProofs.Z.IsUnif K w y → (χ (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) = a)
      ⟨_, hchi⟩) _ hy0).symm.trans (hchi _ hy0), inv_apply]

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
