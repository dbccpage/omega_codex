import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.SemisimpleRanks
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.FlatnessAndPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Dimension.KrullDimensionTranscendenceDegree
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DimensionTheory.KrullHeightDimensionFormula
section

open Polynomial Matrix Finset IsLocalRing

namespace TameTaylorWilesSystems.TameRingJordanTypes
theorem spec : Spec := by
  intro a q F _ _ V μ Φ σ w hw hq hσ hΦσ hχ j
  obtain ⟨s, hs⟩ := TameTaylorWilesSystems.Tc.rel Φ σ q hΦσ
  have hpow : ∀ n, ((σ - 1) ^ n).map (algebraMap V F) = ((σ - 1).map (algebraMap V F)) ^ n :=
    fun n => map_pow (algebraMap V F).mapMatrix (σ - 1) n
  rw [hpow, TameTaylorWilesSystems.Tc.r_eq]
  refine TameTaylorWilesSystems.Tc.core (Φ.map (algebraMap V F)) ((σ - 1).map (algebraMap V F)) (q : F)
    (s.map (algebraMap V F)) ?_ ?_ (fun i => ((TameTaylorWilesSystems.Tc.cls V Φ w i).map fun z => X - C z).prod) ?_ ?_
    (fun i => #{x | μ.blk x = i}) ?_ j
  · rw [← hpow, hσ]
    exact Matrix.map_zero _ (map_zero _)
  · have : (Φ * (σ - 1)).map (algebraMap V F) =
        (aeval (σ - 1) (C (q : V) * X + X ^ 2 * s) * Φ).map (algebraMap V F) := by rw [hs]
    rw [Matrix.map_mul, Matrix.map_mul, Sh.aeval_map] at this
    rw [this]
    congr 2
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  · intro k i i' hii'
    have := TameTaylorWilesSystems.Tc.cop V Φ w hw (q : V) hq k i i' hii'
    simpa using this
  · rw [TameTaylorWilesSystems.Tc.prod_cls V Φ w μ.blk hw hχ, Matrix.aeval_self_charpoly]
  · exact TameTaylorWilesSystems.Tc.rank_cls V Φ w μ.blk hw hχ
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Polynomial Matrix IsLocalRing

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {a : ℕ}

theorem spec_core {R : Type} [CommRing R] (q : ℕ) (μ : Sh a) (Φ σ : Matrix (Fin a) (Fin a) R)
    (D 𝔵 : Ideal R) [D.IsPrime] [𝔵.IsPrime] (hD : D ≤ 𝔵) (hrel : Φ * σ = σ ^ q * Φ)
    (hq : (q : R) - 1 ∈ 𝔵) (hnil : ∀ i j, ((σ - 1) ^ a) i j ∈ D)
    (hw : ∀ i j, i ≠ j → Φ (μ.top i) (μ.top i) - Φ (μ.top j) (μ.top j) ∉ 𝔵)
    (hc : ∀ n, (Φ.charpoly - ∏ x, (X - C (Φ (μ.top (μ.blk x)) (μ.top (μ.blk x))))).coeff n ∈ 𝔵)
    {K : Type} [Field K] (φ : R →+* K) (hφ : D ≤ RingHom.ker φ) (j : ℕ) :
    (((σ - 1) ^ j).map φ).rank ≤ μ.r j := by
  let F := AlgebraicClosure (FractionRing (R ⧸ D))
  let g : R →+* F := (algebraMap (FractionRing (R ⧸ D)) F).comp
    ((algebraMap (R ⧸ D) (FractionRing (R ⧸ D))).comp (Ideal.Quotient.mk D))
  have hker : ∀ r, g r = 0 ↔ r ∈ D := fun r => by
    simp only [g, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (algebraMap (FractionRing (R ⧸ D)) F).injective,
      map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ D) (FractionRing (R ⧸ D))),
      Ideal.Quotient.eq_zero_iff_mem]
  let L := Localization.AtPrime 𝔵
  have hg : ∀ y : 𝔵.primeCompl, IsUnit (g y) := fun y =>
    (isUnit_iff_ne_zero).2 fun e => y.2 (hD ((hker _).1 e))
  let f : L →+* F := IsLocalization.lift (M := 𝔵.primeCompl) hg
  have hf : ∀ r, f (algebraMap R L r) = g r := fun r => IsLocalization.lift_eq hg r
  obtain ⟨V, h, hloc⟩ := exists_factor_valuationRing f
  let f' : L →+* V := f.codRestrict V.toSubring h
  let ι : R →+* V := f'.comp (algebraMap R L)
  have hι : ∀ r, algebraMap V F (ι r) = g r := fun r => hf r
  have hιm : ∀ r ∈ 𝔵, ι r ∈ maximalIdeal V := fun r hr => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hloc.map_nonunit _ hu
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L 𝔵 r).2 hr |> fun e => e this
  have hιu : ∀ r, r ∉ 𝔵 → IsUnit (ι r) := fun r hr =>
    (IsLocalization.map_units L (⟨r, hr⟩ : 𝔵.primeCompl)).map f'
  have hmap : ∀ n, ((σ.map ι - 1) ^ n) = ((σ - 1) ^ n).map ι := fun n => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow, map_sub, map_one]
  have key := spec a q F V μ (Φ.map ι) (σ.map ι) (fun i => ι (Φ (μ.top i) (μ.top i)))
    (fun i j hij => by rw [← map_sub]; exact hιu _ (hw i j hij))
    (by
      have := hιm _ hq
      rwa [map_sub, map_natCast, map_one] at this)
    (by
      rw [hmap]
      ext i k
      rw [Matrix.map_apply, Matrix.zero_apply]
      have : algebraMap V F (ι (((σ - 1) ^ a) i k)) = 0 := by rw [hι, hker]; exact hnil i k
      exact congrArg _ ((map_eq_zero_iff _ (IsFractionRing.injective V F)).1 this))
    (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_pow, ← map_mul, ← map_mul, hrel])
    (by
      let ρ : R →+* ResidueField V := (residue V).comp ι
      have h0 : (Φ.charpoly - ∏ x, (X - C (Φ (μ.top (μ.blk x)) (μ.top (μ.blk x))))).map ρ = 0 := by
        ext n
        rw [coeff_map, coeff_zero]
        exact (residue_eq_zero_iff _).2 (hιm _ (hc n))
      rw [Polynomial.map_sub, Polynomial.map_prod, sub_eq_zero] at h0
      rw [Matrix.map_map]
      show (Φ.map ρ).charpoly = _
      rw [Matrix.charpoly_map, h0]
      refine Finset.prod_congr rfl fun x _ => ?_
      simp [ρ])
    j
  rw [hmap, Matrix.map_map, show (⇑(algebraMap V F) ∘ ⇑ι) = g from funext hι] at key
  exact (rank_mono g φ (fun r hr => hφ ((hker r).1 hr)) _).trans key
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

theorem mem_maximal_of_toLiftingRing_mem (hU : IsUniversalTameLiftingPair q z R Φ σ) {p : TameRelationRing q z a} (h : phi hU p ∈ maximalIdeal R.R) : p ∈ mA q z a := by
  have h1 : phi hU (p - algebraMap _ _ (triv p)) ∈ maximalIdeal R.R :=
    (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun v => toLiftingRing_variable_mem_maximalIdeal hU v)))
      (Ideal.mem_map_of_mem (phi hU) (dec p))
  rw [map_sub, AlgHom.commutes] at h1
  have h2 := sub_mem h h1
  rw [sub_sub_cancel, alg_mem] at h2
  exact mem_lam.2 h2
theorem m_eq (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) :
    maximalIdeal R.R = (mA q z a).map (phi hU) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 fun p hp => toLiftingRing_mem_maximalIdeal hU hp)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal R.R).fg_of_isNoetherianRing
    (le_of_eq (jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) fun r hr => ?_
  obtain ⟨p, hp⟩ := dens hU fd 1 r
  rw [Ideal.smul_eq_mul, ← sq]
  have hp' : phi hU p ∈ maximalIdeal R.R := by
    simpa using sub_mem hr (Ideal.pow_le_self two_ne_zero hp)
  exact Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem _ (mem_maximal_of_toLiftingRing_mem hU hp'), _, hp, by ring⟩

theorem hid : mA q z a ≤ (mA q z a).comap (AlgHom.id (OE E) (TameRelationRing q z a)) := fun _ h => h
set_option backward.isDefEq.respectTransparency false in
theorem adicCompletion_evalAlg_eq_mk {k : ℕ} (x : AdicCompletion (mA q z a) (TameRelationRing q z a)) (p : TameRelationRing q z a)
    (h : AdicCompletion.eval (mA q z a) (TameRelationRing q z a) k x = Submodule.Quotient.mk p) :
    AdicCompletion.evalₐ (mA q z a) k x = Ideal.Quotient.mk _ p := by
  rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (by simp), h]; rfl
noncomputable def toC (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) :
    R.R →ₐ[OE E] AdicCompletion (mA q z a) (TameRelationRing q z a) :=
  AdicCompletion.liftAlgHom (mA q z a) (qm hU fd (mA q z a) (AlgHom.id _ _) hid)
    (factor_comp_qm hU fd _ _ _)
theorem toCompletion_toLiftingRing (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (p) :
    toC hU fd (phi hU p) = AdicCompletion.of _ _ p :=
  AdicCompletion.ext_evalₐ fun n => by
    rw [toC, AdicCompletion.evalₐ_liftAlgHom (hf := factor_comp_qm hU fd _ _ hid), qm_phi_eq_mk,
      AdicCompletion.evalₐ_of]; rfl
noncomputable def ofCm (hU : IsUniversalTameLiftingPair q z R Φ σ) (n : ℕ) :
    AdicCompletion (mA q z a) (TameRelationRing q z a) →ₐ[OE E] R.R ⧸ maximalIdeal R.R ^ n :=
  (Ideal.quotientMapₐ _ (phi hU) (Ideal.le_comap_pow _ n |>.trans' (Ideal.pow_right_mono
      (fun _ hp => toLiftingRing_mem_maximalIdeal hU hp) n))).comp ((AdicCompletion.evalₐ (mA q z a) n).restrictScalars (OE E))
theorem factor_comp_ofCm (hU : IsUniversalTameLiftingPair q z R Φ σ) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (ofCm hU n) = ofCm hU m := by
  ext x
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (mA q z a) (TameRelationRing q z a) n x)
  have e : AdicCompletion.evalₐ (mA q z a) m x = Ideal.Quotient.mk _ p := adicCompletion_evalAlg_eq_mk x p (by
    rw [AdicCompletion.eval_apply, ← AdicCompletion.transitionMap_comp_eval_apply _ _ h,
      ← AdicCompletion.eval_apply, ← hp]; rfl)
  simp only [ofCm, AlgHom.comp_apply, AlgHom.restrictScalars_apply, e, adicCompletion_evalAlg_eq_mk x p hp.symm]; rfl
noncomputable def ofC (hU : IsUniversalTameLiftingPair q z R Φ σ) : AdicCompletion (mA q z a) (TameRelationRing q z a) →ₐ[OE E] R.R :=
  have := R.complete
  IsAdicComplete.liftAlgHom (maximalIdeal R.R) (ofCm hU) (factor_comp_ofCm hU)
theorem ofCompletion_of (hU : IsUniversalTameLiftingPair q z R Φ σ) (p : TameRelationRing q z a) :
    ofC hU (AdicCompletion.of _ _ p) = phi hU p := by
  have := R.complete
  refine haus_eq (I := maximalIdeal R.R) fun n => Ideal.Quotient.eq.1 ?_
  rw [ofC, IsAdicComplete.mk_liftAlgHom (hf := factor_comp_ofCm hU), ofCm, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, AdicCompletion.evalₐ_of]; rfl
theorem ofCompletion_comp_toCompletion (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) :
    (ofC hU).comp (toC hU fd) = AlgHom.id (OE E) R.R := by
  obtain ⟨h1, h2⟩ := phi_spec hU
  have e : ((ofC hU).comp (toC hU fd)).comp (phi hU) = phi hU :=
    AlgHom.ext fun p => by rw [AlgHom.comp_apply, AlgHom.comp_apply, toCompletion_toLiftingRing, ofCompletion_of]
  refine (hU.2 R Φ σ hU.1).unique ⟨?_, ?_⟩ ⟨Matrix.map_id' _, Matrix.map_id' _⟩
  · calc Φ.map ((ofC hU).comp (toC hU fd)) = ((aΦ q z a).map (phi hU)).map ((ofC hU).comp (toC hU fd)) :=
          congrArg (fun M => M.map ((ofC hU).comp (toC hU fd))) h1.symm
      _ = (aΦ q z a).map (((ofC hU).comp (toC hU fd)).comp (phi hU)) := Matrix.map_map
      _ = Φ := by rw [e, h1]
  · calc σ.map ((ofC hU).comp (toC hU fd)) = ((aσ q z a).map (phi hU)).map ((ofC hU).comp (toC hU fd)) :=
          congrArg (fun M => M.map ((ofC hU).comp (toC hU fd))) h2.symm
      _ = (aσ q z a).map (((ofC hU).comp (toC hU fd)).comp (phi hU)) := Matrix.map_map
      _ = σ := by rw [e, h2]
theorem flat (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) :
    letI := (phi hU).toRingHom.toAlgebra; Module.Flat (TameRelationRing q z a) R.R := by
  letI := (phi hU).toRingHom.toAlgebra
  have := noethO fd
  let i : R.R →ₗ[TameRelationRing q z a] AdicCompletion (mA q z a) (TameRelationRing q z a) :=
    { toFun := toC hU fd
      map_add' := map_add _
      map_smul' := fun p r => by
        rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
        erw [toCompletion_toLiftingRing]; rfl }
  let r : AdicCompletion (mA q z a) (TameRelationRing q z a) →ₗ[TameRelationRing q z a] R.R :=
    { toFun := ofC hU
      map_add' := map_add _
      map_smul' := fun p x => by
        rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def, AdicCompletion.algebraMap_apply]
        erw [ofCompletion_of]; rfl }
  exact Module.Flat.of_retract i r (LinearMap.ext fun x => AlgHom.congr_fun (ofCompletion_comp_toCompletion hU fd) x)
theorem pt_uniq (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) {x x' : R.R →ₐ[OE E] Ql l}
    (h : x.comp (phi hU) = x'.comp (phi hU)) : x = x' := by
  obtain ⟨c, hc1, hc0, hc⟩ := pt_pow R x
  obtain ⟨c', hc1', hc0', hc'⟩ := pt_pow R x'
  ext r
  have key : ∀ n : ℕ, ‖x r - x' r‖ ≤ max c c' ^ (n + 1) := fun n => by
    obtain ⟨p, hp⟩ := dens hU fd n r
    have e : x r - x' r = x (r - phi hU p) - x' (r - phi hU p) := by
      rw [map_sub, map_sub, ← AlgHom.comp_apply x, ← AlgHom.comp_apply x', h]; ring
    rw [e]
    have hu : ∀ u v : Ql l, ‖u - v‖ ≤ max ‖u‖ ‖v‖ := fun u v => by
      simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u (-v)
    refine (hu _ _).trans (max_le ?_ ?_)
    · exact (hc _ _ hp).trans (pow_le_pow_left₀ hc0 (le_max_left _ _) _)
    · exact (hc' _ _ hp).trans (pow_le_pow_left₀ hc0' (le_max_right _ _) _)
  have ht : Filter.Tendsto (fun n : ℕ => max c c' ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left hc0) (max_lt hc1 hc1')).comp
      (Filter.tendsto_add_atTop_nat 1)
  have := ge_of_tendsto' ht key
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {a : ℕ}

theorem cpow {T : Type} [CommRing T] {g M : Matrix (Fin a) (Fin a) T} (hg : IsUnit g.det) (n : ℕ) :
    (g * M * g⁻¹) ^ n = g * M ^ n * g⁻¹ := by
  induction n with
  | zero => simp [mul_nonsing_inv _ hg]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g⁻¹ g, nonsing_inv_mul _ hg, Matrix.one_mul]
theorem conj_eq {T : Type} [CommRing T] {σ g M : Matrix (Fin a) (Fin a) T} (hg : IsUnit g.det)
    (h : σ * g = g * M) : σ = g * M * g⁻¹ := by
  rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ hg, Matrix.mul_one]

variable (μ : Sh a) (Λ : Type) [CommRing Λ]
abbrev ConjugationVariables : Type := Fin a × Fin a ⊕ μ.ζ
noncomputable def gP : Matrix (Fin a) (Fin a) (MvPolynomial (ConjugationVariables μ) Λ) :=
  of fun i j => MvPolynomial.X (Sum.inl (i, j))
abbrev SL : Type := Localization.Away (gP μ Λ).det
noncomputable def gS : Matrix (Fin a) (Fin a) (SL μ Λ) := (gP μ Λ).map (algebraMap _ _)
noncomputable def sS : μ.ζ → SL μ Λ := fun p => algebraMap (MvPolynomial (ConjugationVariables μ) Λ) (SL μ Λ) (MvPolynomial.X (Sum.inr p))
theorem isUnit_det_gS : IsUnit (gS μ Λ).det := by
  rw [gS, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _
variable {μ Λ}
noncomputable def fσ (μ : Sh a) (c : ℕ → Λ) : Matrix (Fin a) (Fin a) (SL μ Λ) :=
  gS μ Λ * μ.M (algebraMap Λ (SL μ Λ) ∘ c) * (gS μ Λ)⁻¹
noncomputable def fΦ (μ : Sh a) (c : ℕ → Λ) (Φ₀ : Matrix (Fin a) (Fin a) Λ) : Matrix (Fin a) (Fin a) (SL μ Λ) :=
  gS μ Λ * Φ₀.map (algebraMap Λ (SL μ Λ)) * μ.ρ (algebraMap Λ (SL μ Λ) ∘ c) (sS μ Λ) * (gS μ Λ)⁻¹
theorem f_rel (μ : Sh a) {q : ℕ} (c : ℕ → Λ) (Φ₀ : Matrix (Fin a) (Fin a) Λ) (h : Φ₀ * μ.M c = μ.M c ^ q * Φ₀) :
    fΦ μ c Φ₀ * fσ μ c = fσ μ c ^ q * fΦ μ c Φ₀ := by
  have hd := isUnit_det_gS μ Λ
  have h' := congrArg (algebraMap Λ (SL μ Λ)).mapMatrix h
  simp only [map_mul, map_pow, RingHom.mapMatrix_apply, Sh.M_map] at h'
  simp only [fσ, fΦ]
  rw [cpow hd]
  have hc := μ.ρ_comm (algebraMap Λ (SL μ Λ) ∘ c) (sS μ Λ)
  calc _ = gS μ Λ * (Φ₀.map (algebraMap Λ (SL μ Λ)) * (μ.ρ (algebraMap Λ (SL μ Λ) ∘ c) (sS μ Λ) *
        ((gS μ Λ)⁻¹ * gS μ Λ) * μ.M (algebraMap Λ (SL μ Λ) ∘ c))) * (gS μ Λ)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = gS μ Λ * (Φ₀.map (algebraMap Λ (SL μ Λ)) * μ.M (algebraMap Λ (SL μ Λ) ∘ c)) *
        μ.ρ (algebraMap Λ (SL μ Λ) ∘ c) (sS μ Λ) * (gS μ Λ)⁻¹ := by
          rw [nonsing_inv_mul _ hd, Matrix.mul_one, ← hc]; simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [h']
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (gS μ Λ)⁻¹ (gS μ Λ), nonsing_inv_mul _ hd, Matrix.one_mul]
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ]

noncomputable def psi (q : ℕ) (z : OE E) (μ : Sh a) (c : ℕ → Λ) (Φ₀ : Matrix (Fin a) (Fin a) Λ)
    (h : Φ₀ * μ.M c = μ.M c ^ q * Φ₀) : TameRelationRing q z a →ₐ[OE E] SL μ Λ :=
  (A_lift (fΦ μ c Φ₀) (fσ μ c) (f_rel μ c Φ₀ h)).choose
theorem psi_spec (μ : Sh a) (c : ℕ → Λ) (Φ₀ : Matrix (Fin a) (Fin a) Λ)
    (h : Φ₀ * μ.M c = μ.M c ^ q * Φ₀) :
    (aΦ q z a).map (psi q z μ c Φ₀ h) = fΦ μ c Φ₀ ∧ (aσ q z a).map (psi q z μ c Φ₀ h) = fσ μ c :=
  (A_lift (fΦ μ c Φ₀) (fσ μ c) (f_rel μ c Φ₀ h)).choose_spec

theorem psi_fac (μ : Sh a) (c : ℕ → Λ) (Φ₀ : Matrix (Fin a) (Fin a) Λ)
    (h : Φ₀ * μ.M c = μ.M c ^ q * Φ₀) {T : Type} [CommRing T] [Algebra (OE E) T] (τ : Λ →+* T)
    (hτ : ∀ o : OE E, τ (algebraMap _ Λ o) = algebraMap _ T o) (hc : ∀ j, τ (c j) = 1)
    (hΦ₀ : IsUnit (Φ₀.map τ).det) (ev : TameRelationRing q z a →ₐ[OE E] T) (g₀ : Matrix (Fin a) (Fin a) T)
    (hg : IsUnit g₀.det) (hσ : (aσ q z a).map ev * g₀ = g₀ * μ.M (fun _ => 1)) :
    ∃ κ : SL μ Λ →ₐ[OE E] T, κ.comp (psi q z μ c Φ₀ h) = ev := by
  set Φ' := (aΦ q z a).map ev
  set σ' := (aσ q z a).map ev
  have hτc : τ ∘ c = fun _ => 1 := funext hc
  have hr : Φ' * σ' = σ' ^ q * Φ' := by
    have := congrArg (ev : TameRelationRing q z a →+* T).mapMatrix (A_rel (q := q) (z := z) (a := a))
    simpa only [map_mul, map_pow, RingHom.mapMatrix_apply, AlgHom.coe_toRingHom] using this
  have h0 : Φ₀.map τ * μ.M (fun _ => (1 : T)) = μ.M (fun _ => 1) ^ q * Φ₀.map τ := by
    have := congrArg τ.mapMatrix h
    simpa only [map_mul, map_pow, RingHom.mapMatrix_apply, Sh.M_map, hτc] using this
  set Y := (Φ₀.map τ)⁻¹ * (g₀⁻¹ * Φ' * g₀) with hYd
  have hs : σ' = g₀ * μ.M (fun _ => 1) * g₀⁻¹ := conj_eq hg hσ
  have hX : (g₀⁻¹ * Φ' * g₀) * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * (g₀⁻¹ * Φ' * g₀) := by
    have e1 : g₀⁻¹ * σ' * g₀ = μ.M (fun _ => 1) := by
      rw [hs]; simp only [Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.mul_one]
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.one_mul]
    have e2 : g₀⁻¹ * σ' ^ q * g₀ = μ.M (fun _ => 1) ^ q := by
      rw [hs, cpow hg]; simp only [Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.mul_one]
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.one_mul]
    rw [← e2, ← e1]
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ hg, mul_nonsing_inv_cancel_left _ _ hg]
    rw [← Matrix.mul_assoc Φ' σ', hr, Matrix.mul_assoc]
  have hY : μ.J T 1 * Y = Y * μ.J T 1 := by
    have hΦY : Φ₀.map τ * Y = g₀⁻¹ * Φ' * g₀ := by rw [hYd, mul_nonsing_inv_cancel_left _ _ hΦ₀]
    have e : Φ₀.map τ * (Y * μ.M (fun _ => 1)) = Φ₀.map τ * (μ.M (fun _ => 1) * Y) :=
      calc _ = (Φ₀.map τ * Y) * μ.M (fun _ => 1) := (Matrix.mul_assoc _ _ _).symm
        _ = μ.M (fun _ => 1) ^ q * (Φ₀.map τ * Y) := by rw [hΦY, hX]
        _ = (Φ₀.map τ * μ.M (fun _ => 1)) * Y := by rw [h0, Matrix.mul_assoc]
        _ = _ := Matrix.mul_assoc _ _ _
    have e' := congrArg (fun M => (Φ₀.map τ)⁻¹ * M) e
    simp only [nonsing_inv_mul_cancel_left _ _ hΦ₀] at e'
    rw [Sh.M_one, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul] at e'
    exact (add_left_cancel e').symm
  have hYρ := μ.eq_ρ hY
  set v : ConjugationVariables μ → T := Sum.elim (fun ij => g₀ ij.1 ij.2) (fun p => Y p.1.1 (μ.top p.1.2))
  let κ₀ : MvPolynomial (ConjugationVariables μ) Λ →+* T := MvPolynomial.eval₂Hom τ v
  have hκ₀ : (gP μ Λ).map κ₀ = g₀ := by ext i j; simp [gP, κ₀, v]
  have hdet : IsUnit (κ₀ (gP μ Λ).det) := by rw [RingHom.map_det, RingHom.mapMatrix_apply, hκ₀]; exact hg
  let κ₁ : SL μ Λ →+* T := IsLocalization.Away.lift (gP μ Λ).det hdet
  have h1 : ∀ x, κ₁ (algebraMap _ _ x) = κ₀ x := fun x => IsLocalization.lift_eq _ x
  have hΛ : ∀ x : Λ, κ₁ (algebraMap Λ (SL μ Λ) x) = τ x := fun x => by
    rw [IsScalarTower.algebraMap_apply Λ (MvPolynomial (ConjugationVariables μ) Λ) (SL μ Λ), h1]
    simp [κ₀]
  have hcomm : ∀ o : OE E, κ₁ (algebraMap (OE E) (SL μ Λ) o) = algebraMap (OE E) T o := fun o => by
    rw [IsScalarTower.algebraMap_apply (OE E) Λ (SL μ Λ)]
    exact (hΛ _).trans (hτ o)
  let κ : SL μ Λ →ₐ[OE E] T := { κ₁ with commutes' := hcomm }
  have hκ : ∀ x, κ x = κ₁ x := fun _ => rfl
  have hg' : (gS μ Λ).map κ = g₀ := by
    ext i j; simp only [map_apply, gS, hκ, h1, ← hκ₀]
  have hgi : ((gS μ Λ)⁻¹).map κ = g₀⁻¹ := by
    have e := congrArg κ.toRingHom.mapMatrix (nonsing_inv_mul _ (isUnit_det_gS μ Λ))
    rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at e
    exact (Matrix.inv_eq_left_inv (by simpa [hg'] using e)).symm
  have hcc : (κ ∘ algebraMap Λ (SL μ Λ) ∘ c) = fun _ => 1 := funext fun j => by
    simp only [Function.comp, hκ, hΛ, hc]
  have hs' : κ ∘ sS μ Λ = fun p => Y p.1.1 (μ.top p.1.2) := funext fun p => by
    simp only [Function.comp, sS, hκ, h1]; simp [κ₀, v]
  have hΦm : (Φ₀.map (algebraMap Λ (SL μ Λ))).map κ = Φ₀.map τ := by
    rw [Matrix.map_map]; congr 1; funext x; exact hΛ x
  obtain ⟨p1, p2⟩ := psi_spec (q := q) (z := z) μ c Φ₀ h
  refine ⟨κ, A_ext ?_ ?_⟩
  · rw [AlgHom.coe_comp, ← Matrix.map_map, p1]
    simp only [fΦ, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, map_mul]
    have hρ : (μ.ρ (algebraMap Λ (SL μ Λ) ∘ c) (sS μ Λ)).map κ = Y := by
      have e := μ.ρ_map (κ : SL μ Λ →+* T) (algebraMap Λ (SL μ Λ) ∘ c) (sS μ Λ)
      simp only [RingHom.coe_coe] at e
      rw [e]
      rw [show (⇑κ ∘ (⇑(algebraMap Λ (SL μ Λ)) ∘ c)) = fun _ => 1 from hcc, hs']
      exact hYρ.symm
    simp only [RingHom.mapMatrix_apply, AlgHom.coe_toRingHom, hg', hgi, hΦm, hρ]
    show _ = Φ'
    rw [hYd]
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ hΦ₀, mul_nonsing_inv_cancel_left _ _ hg, mul_nonsing_inv _ hg,
      Matrix.mul_one]
  · rw [AlgHom.coe_comp, ← Matrix.map_map, p2]
    show _ = σ'
    rw [hs]
    simp only [fσ, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, map_mul]
    simp only [RingHom.mapMatrix_apply, AlgHom.coe_toRingHom, hg', hgi]
    have e := μ.M_map (κ : SL μ Λ →+* T) (algebraMap Λ (SL μ Λ) ∘ c)
    simp only [RingHom.coe_coe] at e
    rw [e]
    rw [show ⇑κ ∘ algebraMap Λ (SL μ Λ) ∘ c = fun _ => 1 from hcc]
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}

theorem char_pow {T : Type} [Ring T] (hl : (l : T) = 0) {N : T} (hN : N ^ a = 0) (ha : a < l)
    (hq : q ≡ 1 [MOD l]) : (1 + N) ^ q = 1 + N := by
  have hp : (Fact.out : l.Prime) = (Fact.out : l.Prime) := rfl
  have h1 : (1 + N) ^ l = 1 := by
    rw [(Commute.one_left N).add_pow_prime_eq Fact.out, hl, zero_mul, zero_mul, zero_mul, add_zero, one_pow,
      show N ^ l = 0 by rw [← Nat.sub_add_cancel ha.le, pow_add, hN, mul_zero], add_zero]
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      have := Nat.ModEq.symm hq
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (Fact.out : l.Prime).one_lt] at this
      exact absurd this one_ne_zero
    · exact h
  obtain ⟨m, hm⟩ : l ∣ q - 1 := (Nat.modEq_iff_dvd' hq1).1 hq.symm
  rw [show q = 1 + l * m by omega, pow_add, pow_one, pow_mul, h1, one_pow, mul_one]

abbrev kO (E : Cf l) : Type := OE E ⧸ maximalIdeal (OE E)
noncomputable instance : Field (kO E) := Ideal.Quotient.field _
variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R}

theorem matrixVariable_false (i j : Fin a) : xv (q := q) (z := z) (false, i, j) =
    (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)) i j := by
  by_cases hij : i = j <;> simp [xv, aΦ, vB, Matrix.add_apply, mkC, scalar_apply, diagonal_apply, hij]
theorem matrixVariable_true (i j : Fin a) : xv (q := q) (z := z) (true, i, j) = (aσ q z a - 1) i j := by
  by_cases hij : i = j <;> simp [xv, aσ, genericMatrixSecond, Matrix.add_apply, one_apply, hij]

section
variable {η : Ideal (TameRelationRing q z a)} [η.IsPrime]
  (hlm : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap (OE E) (TameRelationRing q z a) o ∈ η)
include hlm
noncomputable def kB : kO E →+* TameRelationRing q z a ⧸ η :=
  Ideal.Quotient.lift _ (algebraMap (OE E) (TameRelationRing q z a ⧸ η)) fun o ho =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hlm o (mem_lam.1 ho))
theorem gen (b : TameRelationRing q z a ⧸ η) : letI := (kB hlm).toAlgebra;
    b ∈ Algebra.adjoin (kO E) (Set.range fun v => Ideal.Quotient.mk η (xv v)) := by
  letI := (kB hlm).toAlgebra
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
  induction P using MvPolynomial.induction_on with
  | C o => exact Subalgebra.algebraMap_mem _ (Ideal.Quotient.mk _ o)
  | add p p' h h' => simpa only [map_add] using add_mem h h'
  | mul_X p v h =>
    rw [map_mul, map_mul]
    exact mul_mem h (Algebra.subset_adjoin ⟨v, rfl⟩)
theorem fin_type : letI := (kB hlm).toAlgebra; Algebra.FiniteType (kO E) (TameRelationRing q z a ⧸ η) := by
  classical
  letI := (kB hlm).toAlgebra
  exact ⟨⟨(Finset.univ.image fun v => Ideal.Quotient.mk η (xv v)), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
      exact fun b _ => gen hlm b⟩⟩
end
theorem comm_pt {K : Type} [CommRing K] (j : TameRelationRing q z a →+* K) (hl : (l : K) = 0)
    (hN : ((aσ q z a - 1).map j) ^ a = 0) (ha : a < l) (hq : q ≡ 1 [MOD l]) :
    (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j * (aσ q z a - 1).map j =
      (aσ q z a - 1).map j * (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j := by
  have hrel := congrArg j.mapMatrix (A_rel (q := q) (z := z) (a := a))
  rw [map_mul, map_mul, map_pow, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hrel
  set S := (scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j
  set B := (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j
  set N := (aσ q z a - 1).map j
  have hN' : N = (aσ q z a).map j - 1 := by
    simp only [N]; rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply]
  have hB' : B = (aΦ q z a).map j - S := by
    simp only [S, B]; rw [← RingHom.mapMatrix_apply, map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  have hσ : (aσ q z a).map j = 1 + N := by rw [hN']; abel
  have hΦ : (aΦ q z a).map j = S + B := by rw [hB']; abel
  have hS' : S = scalar (Fin a) (j (algebraMap (OE E) _ z)) := by
    ext i k; by_cases h : i = k <;> simp [S, scalar_apply, diagonal_apply, h]
  have hS : S * N = N * S := by
    rw [hS']; exact (scalar_commute _ (fun r' => Commute.all _ _) N).eq
  have hl' : (l : Matrix (Fin a) (Fin a) K) = 0 := by
    rw [← map_natCast (algebraMap K (Matrix (Fin a) (Fin a) K)), hl, map_zero]
  rw [hσ, char_pow hl' hN ha hq, hΦ] at hrel
  have key : B * N - N * B = (S + B) * (1 + N) - (1 + N) * (S + B) - (S * N - N * S) := by noncomm_ring
  rw [hrel, sub_self, hS, sub_self, sub_zero] at key
  exact sub_eq_zero.1 key
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}

theorem dimB {η : Ideal (TameRelationRing q z a)} [η.IsPrime]
    (hlm : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap (OE E) (TameRelationRing q z a) o ∈ η)
    (hN : ∀ i j, ((aσ q z a - 1) ^ a) i j ∈ η) (ha : a < l) (hq : q ≡ 1 [MOD l]) :
    ringKrullDim (TameRelationRing q z a ⧸ η) ≤ (a ^ 2 : ℕ) := by
  classical
  letI := (kB hlm).toAlgebra
  haveI := fin_type hlm
  let K := FractionRing (TameRelationRing q z a ⧸ η)
  letI : Algebra (kO E) K := ((algebraMap (TameRelationRing q z a ⧸ η) K).comp (kB hlm)).toAlgebra
  let j' : TameRelationRing q z a →+* K := (algebraMap (TameRelationRing q z a ⧸ η) K).comp (Ideal.Quotient.mk η)
  have hj : ∀ p ∈ η, j' p = 0 := fun p hp => by
    simp [j', Ideal.Quotient.eq_zero_iff_mem.2 hp]
  have hl : (l : K) = 0 := by
    have := hj _ (hlm l (by simpa using norm_natCast_coefficientRing_lt_one (E := E)))
    rwa [map_natCast, map_natCast] at this
  have hNa : ((aσ q z a - 1).map j') ^ a = 0 := by
    ext i k
    rw [← Matrix.map_pow]
    exact hj _ (hN i k)
  have hc := comm_pt j' hl hNa ha hq
  have ht := trUp a (kO E) K _ _ hc hNa
  let jB : (TameRelationRing q z a ⧸ η) →ₐ[kO E] K := { algebraMap (TameRelationRing q z a ⧸ η) K with commutes' := fun _ => rfl }
  set Bm : Matrix (Fin a) (Fin a) K := (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j'
    with hBm
  set Nm : Matrix (Fin a) (Fin a) K := (aσ q z a - 1).map j' with hNm
  set Ad := Algebra.adjoin (kO E) (Set.range (fun p : Fin a × Fin a => Bm p.1 p.2) ∪
    Set.range (fun p : Fin a × Fin a => Nm p.1 p.2))
  have hmem : ∀ b, jB b ∈ Ad := fun b => by
    have h1 := gen hlm b
    have h2 : (Algebra.adjoin (kO E) (Set.range fun v => Ideal.Quotient.mk η (xv v))).map jB ≤ Ad := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨_, ⟨⟨b, i, k⟩, rfl⟩, rfl⟩
      cases b
      · refine Or.inl ⟨(i, k), ?_⟩
        show (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j' i k =
          jB (Ideal.Quotient.mk η (xv (false, i, k)))
        rw [matrixVariable_false]; rfl
      · refine Or.inr ⟨(i, k), ?_⟩
        show (aσ q z a - 1).map j' i k = jB (Ideal.Quotient.mk η (xv (true, i, k)))
        rw [matrixVariable_true]; rfl
    exact h2 ⟨b, h1, rfl⟩
  let f : (TameRelationRing q z a ⧸ η) →ₐ[kO E] Ad := jB.codRestrict _ hmem
  have hf : Function.Injective f := fun x y e =>
    IsFractionRing.injective (TameRelationRing q z a ⧸ η) K (congrArg Subtype.val e)
  have h3 := (trdeg_le_of_injective f hf).trans ht
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType (kO E)]
  exact_mod_cast (Cardinal.toENat_le_natCast.2 (by exact_mod_cast h3))
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

theorem aσ_phi (hU : IsUniversalTameLiftingPair q z R Φ σ) (k : ℕ) (i j : Fin a) :
    phi hU (((aσ q z a - 1) ^ k) i j) = ((σ - 1) ^ k) i j := by
  rw [← Matrix.map_apply (f := phi hU), ← RingHom.coe_coe (phi hU), ← RingHom.mapMatrix_apply, map_pow,
    map_sub, map_one, RingHom.mapMatrix_apply, RingHom.coe_coe, (phi_spec hU).2]

set_option synthInstance.maxHeartbeats 200000 in
theorem krullDim_le_sq_of_unipotent (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (ha : a < l)
    (hq : q ≡ 1 [MOD l]) (𝔮 : Ideal R.R) [𝔮.IsPrime] (hlm : PolarisedDeformation.lam R ≤ 𝔮)
    (hN : ∀ i j, ((σ - 1) ^ a) i j ∈ 𝔮) : PolarisedDeformation.quotientKrullDim R 𝔮 ≤ (a ^ 2 : ℕ) := by
  have := noethO fd
  set η := 𝔮.comap (phi hU) with hη
  have hlη : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap (OE E) (TameRelationRing q z a) o ∈ η := fun o ho => by
    rw [hη, Ideal.mem_comap, AlgHom.commutes]; exact hlm (PolarisedDeformation.ca1.mem_lam' ho)
  have hNη : ∀ i j, ((aσ q z a - 1) ^ a) i j ∈ η := fun i j => by
    rw [hη, Ideal.mem_comap, aσ_phi]; exact hN i j
  have hB := dimB hlη hNη ha hq
  let B := TameRelationRing q z a ⧸ η
  let S := R.R ⧸ 𝔮
  have : IsLocalRing S := .of_surjective' _ Ideal.Quotient.mk_surjective
  letI : Algebra B S := (Ideal.quotientMap 𝔮 (phi hU : TameRelationRing q z a →+* R.R) le_rfl).toAlgebra
  set P := maximalIdeal S
  set p := P.comap (algebraMap B S)
  haveI : P.LiesOver p := ⟨rfl⟩
  have hP : P = (p.map (algebraMap B S)) := by
    refine le_antisymm ?_ Ideal.map_comap_le
    have e : P = (maximalIdeal R.R).map (Ideal.Quotient.mk 𝔮) :=
      (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
    rw [e, m_eq hU fd, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap]
    have h1 : Ideal.Quotient.mk 𝔮 (phi hU x) = algebraMap B S (Ideal.Quotient.mk η x) := rfl
    rw [h1]
    refine Ideal.mem_map_of_mem _ ?_
    rw [Ideal.mem_comap, ← h1]
    rw [e]
    exact Ideal.mem_map_of_mem _ (toLiftingRing_mem_maximalIdeal hU hx)
  have h2 := Ideal.height_le_height_add_of_liesOver p P
  rw [← hP, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h2
  rw [PolarisedDeformation.quotientKrullDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact (WithBot.coe_le_coe.2 h2).trans ((Ideal.height_le_ringKrullDim_of_isPrime).trans hB)
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a s : ℕ} {R : CompleteNoetherianLocalAlgebra E}

theorem nil_of_J {σ : Matrix (Fin a) (Fin a) R.R} (𝔮 : Ideal R.R) [𝔮.IsPrime] (n : Fin s → ℕ)
    (c : Fin s → OE E) (hc : ∀ j, c j - 1 ∈ maximalIdeal (OE E)) (hn : ∑ j, n j = a)
    (hJ : TypeIdealOfEigenvalues n c R σ ≤ 𝔮) (hlm : PolarisedDeformation.lam R ≤ 𝔮) : ∀ i j, ((σ - 1) ^ a) i j ∈ 𝔮 := by
  set f := Ideal.Quotient.mk 𝔮
  have h1 : ∀ j, f (algebraMap (OE E) R.R (c j)) = 1 := fun j => by
    rw [← sub_eq_zero, ← map_one f, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have := hlm (PolarisedDeformation.ca1.mem_lam' (o := c j - 1) (mem_lam.1 (hc j)))
    simpa using this
  have h2 : (σ.map f).charpoly = (X - 1) ^ a := by
    suffices h : (σ.map f).charpoly = ∏ j, (X - 1) ^ n j by rw [h, Finset.prod_pow_eq_pow_sum, hn]
    rw [Matrix.charpoly_map]
    have : (σ.charpoly - ∏ j, (X - C (algebraMap (OE E) R.R (c j))) ^ n j).map f = 0 := by
      ext i
      rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hJ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
    rw [Polynomial.map_sub, sub_eq_zero] at this
    rw [this, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, h1, map_one]
  have h3 := aeval_self_charpoly (σ.map f)
  rw [h2, map_pow, map_sub, aeval_X, map_one] at h3
  intro i j
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have e : ((σ - 1) ^ a).map f = (σ.map f - 1) ^ a := by
    rw [← RingHom.mapMatrix_apply, map_pow, map_sub, map_one, RingHom.mapMatrix_apply]
  have := congrFun (congrFun (e.trans h3) i) j
  simpa using this

theorem tDim : T.TameRingSpecialFibreDimension := by
  intro l a s q _ E z n R Φ σ hS c hc
  by_contra hne
  rw [not_le] at hne
  set I := TypeIdealOfEigenvalues n c R σ ⊔ PolarisedDeformation.lam R
  have hI : I ≠ ⊤ := fun e => by
    rw [e, PolarisedDeformation.ca1.kd_top_eq_bot] at hne
    exact not_lt_bot hne
  obtain ⟨m, hm⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top hI
  have hm' : a ^ 2 + 1 ≤ m := by
    rw [hm] at hne; exact_mod_cast hne
  obtain ⟨P, hP, hIP, hPd⟩ := PolarisedDeformation.ca1.ex_prime (A := R) (I := I) (n := a ^ 2 + 1)
    (hm ▸ by exact_mod_cast hm')
  have h1 := krullDim_le_sq_of_unipotent hS.univ hS.fd hS.la hS.hq P (le_sup_right.trans hIP)
    (nil_of_J P n c hc hS.hn (le_sup_left.trans hIP) (le_sup_right.trans hIP))
  have := hPd.trans h1
  norm_cast at this
  omega
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}

abbrev Sk (E : Cf l) (μ : Sh a) : Type := SL μ (kO E)
variable (μ : Sh a)
noncomputable def wB (E : Cf l) : Matrix (Fin a) (Fin a) (Sk E μ) :=
  gS μ (kO E) * μ.ρ (fun _ => 1) (sS μ (kO E)) * (gS μ (kO E))⁻¹
noncomputable def wN (E : Cf l) : Matrix (Fin a) (Fin a) (Sk E μ) :=
  gS μ (kO E) * μ.J (Sk E μ) 1 * (gS μ (kO E))⁻¹
theorem wB_mul_wN_comm : wB μ E * wN μ E = wN μ E * wB μ E := by
  have hd := isUnit_det_gS μ (kO E)
  have hc := μ.ρ_comm (fun _ => (1 : Sk E μ)) (sS μ (kO E))
  rw [Sh.M_one, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one] at hc
  have hc' := add_left_cancel hc
  simp only [wB, wN, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gS μ (kO E))⁻¹ (gS μ (kO E)), nonsing_inv_mul _ hd, Matrix.one_mul,
    ← Matrix.mul_assoc (gS μ (kO E))⁻¹ (gS μ (kO E)), nonsing_inv_mul _ hd, Matrix.one_mul,
    ← Matrix.mul_assoc (μ.J _ 1), hc', Matrix.mul_assoc]
theorem wN_pow_eq_zero : wN μ E ^ a = 0 := by
  rw [wN, cpow (isUnit_det_gS μ (kO E)), μ.J_a, Matrix.mul_zero, Matrix.zero_mul]
noncomputable def tΦ (z : OE E) : Matrix (Fin a) (Fin a) (Sk E μ)[X] :=
  scalar (Fin a) (algebraMap (OE E) _ z) + (X : (Sk E μ)[X]) • (wB μ E).map C
noncomputable def tσ (E : Cf l) : Matrix (Fin a) (Fin a) (Sk E μ)[X] := 1 + (X : (Sk E μ)[X]) • (wN μ E).map C
theorem prime_cast_residueField_eq_zero₂ : (l : kO E) = 0 := by
  rw [← map_natCast (algebraMap (OE E) (kO E)), Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_lam.2 (by simpa using norm_natCast_coefficientRing_lt_one (E := E))
theorem t_rel (ha : a < l) (hq : q ≡ 1 [MOD l]) : tΦ μ z * tσ μ E = tσ μ E ^ q * tΦ μ z := by
  have hl : (l : Matrix (Fin a) (Fin a) (Sk E μ)[X]) = 0 := by
    rw [← map_natCast (algebraMap (kO E) (Matrix (Fin a) (Fin a) (Sk E μ)[X])), prime_cast_residueField_eq_zero₂, map_zero]
  have hN : ((X : (Sk E μ)[X]) • (wN μ E).map C) ^ a = 0 := by
    rw [_root_.smul_pow, ← RingHom.mapMatrix_apply, ← map_pow, wN_pow_eq_zero, map_zero, smul_zero]
  rw [tσ, char_pow hl hN ha hq, tΦ]
  have hc : ((X : (Sk E μ)[X]) • (wB μ E).map C) * ((X : (Sk E μ)[X]) • (wN μ E).map C) =
      ((X : (Sk E μ)[X]) • (wN μ E).map C) * ((X : (Sk E μ)[X]) • (wB μ E).map C) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← map_mul, ← map_mul, wB_mul_wN_comm]
  have hs := scalar_commute (n := Fin a) (algebraMap (OE E) (Sk E μ)[X] z) (fun r' => Commute.all _ _)
    ((X : (Sk E μ)[X]) • (wN μ E).map C)
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hc, hs.eq]
  abel
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}

noncomputable def th' (μ : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l]) : TameRelationRing q z a →ₐ[OE E] (Sk E μ)[X] :=
  (A_lift (tΦ μ z) (tσ μ E) (t_rel μ ha hq)).choose
variable (μ : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l])
theorem th'_spec : (aΦ q z a).map (th' μ ha hq) = tΦ μ z ∧ (aσ q z a).map (th' μ ha hq) = tσ μ E :=
  (A_lift (tΦ μ z) (tσ μ E) (t_rel μ ha hq)).choose_spec
noncomputable def wv : Bool × Fin a × Fin a → Sk E μ
  | (false, i, j) => wB μ E i j
  | (true, i, j) => wN μ E i j
theorem theta_matrixVariable (v) : th' μ ha hq (xv (q := q) (z := z) v) = X * C (wv μ v) := by
  obtain ⟨b, i, j⟩ := v
  obtain ⟨h1, h2⟩ := th'_spec μ ha hq (z := z)
  cases b
  · rw [matrixVariable_false, Matrix.sub_apply, map_sub, ← Matrix.map_apply (f := th' μ ha hq), h1]
    have : th' μ ha hq (scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z) i j) =
        scalar (Fin a) (algebraMap (OE E) (Sk E μ)[X] z) i j := by
      by_cases h : i = j <;> simp [scalar_apply, diagonal_apply, h]
    rw [this, tΦ, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]; rfl
  · have e1 : th' μ ha hq ((1 : Matrix (Fin a) (Fin a) (TameRelationRing q z a)) i j) = (1 : Matrix (Fin a) (Fin a) (Sk E μ)[X]) i j := by
      by_cases h : i = j <;> simp [one_apply, h]
    rw [matrixVariable_true, Matrix.sub_apply, map_sub, ← Matrix.map_apply (f := th' μ ha hq), h2, e1, tσ, Matrix.add_apply,
      add_sub_cancel_left, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; rfl
theorem th'_mk (P : MatrixPairPolynomialRing E a) : th' μ ha hq (Ideal.Quotient.mk (rel q z a) P) =
    MvPolynomial.eval₂ (C.comp (algebraMap (OE E) (Sk E μ))) (fun v => X * C (wv μ v)) P := by
  induction P using MvPolynomial.induction_on with
  | C o =>
    rw [mkC, AlgHom.commutes, MvPolynomial.eval₂_C]; rfl
  | add p p' h h' => rw [map_add, map_add, h, h', MvPolynomial.eval₂_add]
  | mul_X p v h =>
    rw [map_mul, map_mul, h, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact congrArg _ (theta_matrixVariable μ ha hq v)
theorem th'_hom {Q : MatrixPairPolynomialRing E a} {d : ℕ} (hQ : Q ∈ MvPolynomial.homogeneousSubmodule _ (OE E) d) :
    th' μ ha hq (Ideal.Quotient.mk (rel q z a) Q) =
      C (MvPolynomial.eval₂ (algebraMap (OE E) (Sk E μ)) (wv μ) Q) * X ^ d := by
  rw [th'_mk, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree = d := by
    have := hQ (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.degree_eq_weight_one]; exact this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, RingHom.comp_apply, map_mul,
    map_prod, map_pow]
  have hd' : ∑ i ∈ m.support, m i = d := by rw [← hd]; rfl
  rw [hd']
  ring
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable (μ : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l])

theorem lo_ker (P : MatrixPairPolynomialRing E a) (n : ℕ)
    (h : ∀ d ≤ n, (th' μ ha hq (Ideal.Quotient.mk (rel q z a) P)).coeff d = 0) (d : ℕ) (hd : d ≤ n) :
    th' μ ha hq (z := z) (Ideal.Quotient.mk (rel q z a) (MvPolynomial.homogeneousComponent d P)) = 0 := by
  classical
  rw [th'_hom μ ha hq (MvPolynomial.homogeneousComponent_mem d P)]
  by_cases hN : d ≤ P.totalDegree
  · have e : th' μ ha hq (z := z) (Ideal.Quotient.mk (rel q z a) P) = ∑ i ∈ Finset.range (P.totalDegree + 1),
        C (MvPolynomial.eval₂ (algebraMap (OE E) (Sk E μ)) (wv μ) (MvPolynomial.homogeneousComponent i P)) * X ^ i := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => th'_hom μ ha hq (MvPolynomial.homogeneousComponent_mem i P)
    have h2 := h d hd
    rw [e, finset_sum_coeff, Finset.sum_eq_single d (fun i _ hi => by rw [coeff_C_mul_X_pow, if_neg (Ne.symm hi)])
      (fun hm => absurd (Finset.mem_range.2 (by omega)) hm), coeff_C_mul_X_pow, if_pos rfl] at h2
    rw [h2, map_zero, zero_mul]
  · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)]; simp
theorem hi_mem (P : MatrixPairPolynomialRing E a) (n : ℕ) : P - ∑ d ∈ Finset.range (n + 1), MvPolynomial.homogeneousComponent d P ∈
    MvPolynomial.idealOfVars _ (OE E) ^ (n + 1) := by
  classical
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  intro x hx
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, Finset.sum_eq_single x.degree
    (fun i _ hi => by rw [MvPolynomial.coeff_homogeneousComponent, if_neg (Ne.symm hi)])
    (fun hm => absurd (Finset.mem_range.2 (by omega)) hm), MvPolynomial.coeff_homogeneousComponent, if_pos rfl,
    sub_self]
theorem split (P : MatrixPairPolynomialRing E a) (n : ℕ)
    (h : ∀ d ≤ n, (th' μ ha hq (Ideal.Quotient.mk (rel q z a) P)).coeff d = 0) :
    ∃ p ∈ RingHom.ker (th' μ ha hq (z := z)), Ideal.Quotient.mk (rel q z a) P - p ∈ mA q z a ^ (n + 1) := by
  refine ⟨Ideal.Quotient.mk _ (∑ d ∈ Finset.range (n + 1), MvPolynomial.homogeneousComponent d P), ?_, ?_⟩
  · rw [RingHom.mem_ker, map_sum, map_sum]
    exact Finset.sum_eq_zero fun d hd => lo_ker μ ha hq P n h d (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))
  · rw [← map_sub]
    have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (rel q z a)) (hi_mem P n)
    rw [Ideal.map_pow, Ideal.map_span] at h1
    refine Ideal.pow_right_mono (le_trans ?_ Vx_le_mA) _ h1
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨v, rfl⟩
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable (μ : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l])

theorem det_gP_kO_ne_zero : (gP μ (kO E)).det ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.eval (fun v : ConjugationVariables μ => match v with
    | .inl (i, j) => if i = j then (1 : kO E) else 0 | .inr _ => 0)) h
  rw [RingHom.map_det, map_zero] at this
  have e : (RingHom.mapMatrix (MvPolynomial.eval (fun v : ConjugationVariables μ => match v with
    | .inl (i, j) => if i = j then (1 : kO E) else 0 | .inr _ => 0))) (gP μ (kO E)) = 1 := by
    ext i j; simp [gP, one_apply]
  rw [e, det_one] at this
  exact one_ne_zero this
instance Sk_dom : IsDomain (Sk E μ) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (det_gP_kO_ne_zero (E := E) μ))
noncomputable def gth : TameRelationRing q z a →ₐ[OE E] PowerSeries (Sk E μ) :=
  ((Polynomial.coeToPowerSeries.algHom (Sk E μ)).restrictScalars (OE E)).comp (th' μ ha hq)
theorem X_dvd_theta_of_mem_maximal {p : TameRelationRing q z a} (hp : p ∈ mA q z a) : (X : (Sk E μ)[X]) ∣ th' μ ha hq p := by
  obtain ⟨o, ho, h⟩ := exists_sub_algebraMap_mem_Vx_of_mem_mA hp
  have h1 : th' μ ha hq (z := z) (algebraMap (OE E) _ o) = 0 := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (OE E) (kO E) (Sk E μ)[X],
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 (mem_lam.2 ho), map_zero]
  have h2 : VariablesIdeal₃ q z a ≤ (Ideal.span {(X : (Sk E μ)[X])}).comap (th' μ ha hq) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun v => by
      rw [SetLike.mem_coe, Ideal.mem_comap, theta_matrixVariable]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have h3 := h2 h
  rw [Ideal.mem_comap, map_sub, h1, sub_zero, Ideal.mem_span_singleton] at h3
  exact h3
theorem mA_le_comap_gth_span_X : mA q z a ≤ (Ideal.span {(PowerSeries.X : PowerSeries (Sk E μ))}).comap (gth μ ha hq) :=
  fun p hp => by
    obtain ⟨c, hc⟩ := X_dvd_theta_of_mem_maximal μ ha hq hp
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, gth, AlgHom.comp_apply, hc, map_mul]
    exact dvd_mul_of_dvd_left (by simp [Polynomial.coeToPowerSeries.algHom_apply]) _
variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (hU : IsUniversalTameLiftingPair q z R Φ σ)
theorem th_ex (fd : FiniteDimensional ℚ_[l] E) : ∃ θ : R.R →ₐ[OE E] PowerSeries (Sk E μ), θ.comp (phi hU) = gth μ ha hq ∧
    ∀ r ∈ maximalIdeal R.R, θ r ∈ Ideal.span {(PowerSeries.X : PowerSeries (Sk E μ))} :=
  lift hU fd _ (gth μ ha hq) (mA_le_comap_gth_span_X μ ha hq)
noncomputable def th (fd : FiniteDimensional ℚ_[l] E) : R.R →ₐ[OE E] PowerSeries (Sk E μ) := (th_ex μ ha hq hU fd).choose
noncomputable def H (fd : FiniteDimensional ℚ_[l] E) : Ideal R.R := RingHom.ker (th μ ha hq hU fd)
instance H_prime (fd : FiniteDimensional ℚ_[l] E) : (H μ ha hq hU fd).IsPrime := RingHom.ker_isPrime _
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (hU : IsUniversalTameLiftingPair q z R Φ σ)

theorem going_down_phi (fd : FiniteDimensional ℚ_[l] E) (P : Ideal (TameRelationRing q z a)) [P.IsPrime] (Q : Ideal R.R) [Q.IsPrime] (h : P ≤ Q.comap (phi hU)) :
    ∃ Q' ≤ Q, Q'.IsPrime ∧ Q'.comap (phi hU) = P := by
  letI := (phi hU).toRingHom.toAlgebra
  have : Module.Flat (TameRelationRing q z a) R.R := flat hU fd
  haveI : Algebra.HasGoingDown (TameRelationRing q z a) R.R := Algebra.HasGoingDown.of_flat
  haveI : (Q.comap (phi hU)).IsPrime := Ideal.comap_isPrime _ _
  haveI : Q.LiesOver (Q.comap (phi hU)) := ⟨rfl⟩
  obtain ⟨Q', h1, h2, h3⟩ := Ideal.exists_ideal_le_liesOver_of_le Q h
  exact ⟨Q', h1, h2, h3.over.symm⟩
theorem comap_map_phi (fd : FiniteDimensional ℚ_[l] E) (P : Ideal (TameRelationRing q z a)) [P.IsPrime] (hP : P ≤ mA q z a) :
    (P.map (phi hU)).comap (phi hU) = P := by
  refine (Ideal.comap_map_eq_self_iff_of_isPrime (f := (phi hU : TameRelationRing q z a →+* R.R)) P).2 ?_
  obtain ⟨Q', -, h2, h3⟩ := going_down_phi hU fd P (maximalIdeal R.R) (fun p hp => toLiftingRing_mem_maximalIdeal hU (hP hp))
  exact ⟨Q', h2, h3⟩
variable (μ : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l])
theorem ker_th'_le : RingHom.ker (th' μ ha hq (z := z)) ≤ mA q z a := fun p hp => by
  have h1 := dec p
  have h2 : VariablesIdeal₃ q z a ≤ (Ideal.span {(X : (Sk E μ)[X])}).comap (th' μ ha hq) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun v => by
      rw [SetLike.mem_coe, Ideal.mem_comap, theta_matrixVariable]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have h3 := h2 h1
  rw [Ideal.mem_comap, map_sub, RingHom.mem_ker.1 hp, zero_sub, Ideal.neg_mem_iff, AlgHom.commutes,
    Ideal.mem_span_singleton, IsScalarTower.algebraMap_apply (OE E) (Sk E μ) (Sk E μ)[X],
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.X_dvd_iff,
    coeff_C_zero, IsScalarTower.algebraMap_apply (OE E) (kO E) (Sk E μ)] at h3
  have h4 : algebraMap (OE E) (kO E) (triv p) = 0 := by
    by_contra hne
    exact hne (by
      have := (injective_iff_map_eq_zero (algebraMap (kO E) (Sk E μ))).1
        (algebraMap (kO E) (Sk E μ)).injective _ h3
      exact this)
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at h4
  exact h4
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E)
variable (μ : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l])

theorem th_phi : (th μ ha hq hU fd).comp (phi hU) = gth μ ha hq := (th_ex μ ha hq hU fd).choose_spec.1
theorem th_max {r : R.R} (hr : r ∈ maximalIdeal R.R) :
    th μ ha hq hU fd r ∈ Ideal.span {(PowerSeries.X : PowerSeries (Sk E μ))} :=
  (th_ex μ ha hq hU fd).choose_spec.2 r hr
theorem H_le : H μ ha hq hU fd ≤ (RingHom.ker (th' μ ha hq (z := z))).map (phi hU) := by
  have := noethO fd
  set I := (RingHom.ker (th' μ ha hq (z := z))).map (phi hU)
  have hI : I ≤ maximalIdeal R.R :=
    Ideal.map_le_iff_le_comap.2 fun p hp => toLiftingRing_mem_maximalIdeal hU (ker_th'_le μ ha hq hp)
  intro r hr
  have key : ∀ n : ℕ, r ∈ I ⊔ maximalIdeal R.R ^ (n + 1) := fun n => by
    obtain ⟨p, hp⟩ := dens hU fd n r
    have h1 : th μ ha hq hU fd (r - phi hU p) ∈ Ideal.span {(PowerSeries.X : PowerSeries (Sk E μ))} ^ (n + 1) := by
      have := Ideal.mem_map_of_mem (th μ ha hq hU fd) hp
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 (th_max hU fd μ ha hq hx)) _ this
    rw [map_sub, RingHom.mem_ker.1 hr, zero_sub, Ideal.neg_mem_iff, ← AlgHom.comp_apply, th_phi,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h1
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨p1, hp1, h2⟩ := split μ ha hq P n fun d hd => by
      have := h1 d (Nat.lt_succ_of_le hd)
      rwa [gth, AlgHom.comp_apply, AlgHom.restrictScalars_apply, coeToPowerSeries.algHom_apply,
        PowerSeries.coeff_map, Polynomial.coeff_coe, Algebra.algebraMap_self, RingHom.id_apply] at this
    have h3 : phi hU (Ideal.Quotient.mk _ P - p1) ∈ maximalIdeal R.R ^ (n + 1) :=
      Ideal.pow_right_mono (J := (maximalIdeal R.R).comap (phi hU)) (fun _ hx => toLiftingRing_mem_maximalIdeal hU hx) _ h2 |>
        Ideal.le_comap_pow _ _
    have e : r = phi hU p1 + (phi hU (Ideal.Quotient.mk _ P - p1) + (r - phi hU (Ideal.Quotient.mk _ P))) := by
      rw [map_sub]; ring
    rw [e]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp1))
      (Ideal.mem_sup_right (add_mem h3 hp))
  have hnt : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hI
  haveI : Nontrivial (R.R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hnt
  haveI : IsLocalRing (R.R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (R.R ⧸ I)) (maximalIdeal.isMaximal _).ne_top
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot, ← hK, Ideal.mem_iInf]
  intro i
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · simp [h0]
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (key n)
  rw [← hxy, map_add, (Ideal.Quotient.eq_zero_iff_mem.2 hx), zero_add,
    ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hy
theorem le_H : (RingHom.ker (th' μ ha hq (z := z))).map (phi hU) ≤ H μ ha hq hU fd :=
  Ideal.map_le_iff_le_comap.2 fun p hp => by
    rw [Ideal.mem_comap, H, RingHom.mem_ker, ← AlgHom.comp_apply, th_phi, gth, AlgHom.comp_apply,
      RingHom.mem_ker.1 hp, map_zero]
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable (μ : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l])

theorem th'_fac {K : Type} [Field K] [Algebra (OE E) K]
    (hlm : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap (OE E) K o = 0) (ev : TameRelationRing q z a →ₐ[OE E] K)
    (g₀ : Matrix (Fin a) (Fin a) K) (hg : IsUnit g₀.det)
    (hσ : (aσ q z a).map ev * g₀ = g₀ * μ.M (fun _ => 1)) :
    RingHom.ker (th' μ ha hq (z := z)) ≤ RingHom.ker ev := by
  let τ : kO E →+* K := Ideal.Quotient.lift _ (algebraMap (OE E) K) fun o ho => hlm o (mem_lam.1 ho)
  have hτ : ∀ o, τ (algebraMap (OE E) (kO E) o) = algebraMap (OE E) K o := fun _ => rfl
  set Φ' := (aΦ q z a).map ev
  set σ' := (aσ q z a).map ev
  have hs : σ' = g₀ * μ.M (fun _ => 1) * g₀⁻¹ := conj_eq hg hσ
  have hl : (l : Matrix (Fin a) (Fin a) K) = 0 := by
    rw [← map_natCast (algebraMap K (Matrix (Fin a) (Fin a) K)), ← map_natCast (algebraMap (OE E) K),
      hlm _ (by simpa using norm_natCast_coefficientRing_lt_one (E := E)), map_zero]
  have hN : (σ' - 1) ^ a = 0 := by
    rw [hs, Sh.M_one, mul_add, add_mul, Matrix.mul_one, mul_nonsing_inv _ hg, add_sub_cancel_left,
      cpow hg, μ.J_a, Matrix.mul_zero, Matrix.zero_mul]
  have hq' : σ' ^ q = σ' := by
    have := char_pow hl hN ha hq
    rwa [add_sub_cancel] at this
  have hr : Φ' * σ' = σ' * Φ' := by
    have := congrArg (ev : TameRelationRing q z a →+* K).mapMatrix (A_rel (q := q) (z := z) (a := a))
    simp only [map_mul, map_pow, RingHom.mapMatrix_apply, AlgHom.coe_toRingHom] at this
    rwa [hq'] at this
  set S := scalar (Fin a) (algebraMap (OE E) K z)
  set Y := g₀⁻¹ * (Φ' - S) * g₀ with hYd
  have hSc : ∀ M : Matrix (Fin a) (Fin a) K, S * M = M * S :=
    fun M => (scalar_commute _ (fun r' => Commute.all _ _) M).eq
  have hYM : Y * μ.M (fun _ => 1) = μ.M (fun _ => 1) * Y := by
    have e : μ.M (fun _ => 1) = g₀⁻¹ * σ' * g₀ := by
      rw [hs]; simp only [Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.mul_one]
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.one_mul]
    rw [e, hYd]
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ hg, mul_nonsing_inv_cancel_left _ _ hg]
    have hc' : (Φ' - S) * σ' = σ' * (Φ' - S) := by rw [Matrix.sub_mul, Matrix.mul_sub, hr, hSc]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc g₀⁻¹ (Φ' - S) σ', hc', ← Matrix.mul_assoc]
  have hY : μ.J K 1 * Y = Y * μ.J K 1 := by
    rw [Sh.M_one, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul] at hYM
    exact (add_left_cancel hYM).symm
  have hYρ := μ.eq_ρ hY
  set v : ConjugationVariables μ → K := Sum.elim (fun ij => g₀ ij.1 ij.2) (fun p => Y p.1.1 (μ.top p.1.2))
  let κ₀ : MvPolynomial (ConjugationVariables μ) (kO E) →+* K := MvPolynomial.eval₂Hom τ v
  have hκ₀ : (gP μ (kO E)).map κ₀ = g₀ := by ext i j; simp [gP, κ₀, v]
  have hdet : IsUnit (κ₀ (gP μ (kO E)).det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hκ₀]; exact hg
  let κ₁ : Sk E μ →+* K := IsLocalization.Away.lift (gP μ (kO E)).det hdet
  have h1 : ∀ x, κ₁ (algebraMap _ _ x) = κ₀ x := fun x => IsLocalization.lift_eq _ x
  have hΛ : ∀ x : kO E, κ₁ (algebraMap (kO E) (Sk E μ) x) = τ x := fun x => by
    rw [IsScalarTower.algebraMap_apply (kO E) (MvPolynomial (ConjugationVariables μ) (kO E)) (Sk E μ), h1]
    simp [κ₀]
  let κ : (Sk E μ)[X] →+* K := Polynomial.eval₂RingHom κ₁ 1
  have hcomm : ∀ o : OE E, κ (algebraMap (OE E) _ o) = algebraMap (OE E) K o := fun o => by
    rw [IsScalarTower.algebraMap_apply (OE E) (Sk E μ) (Sk E μ)[X], Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    show Polynomial.eval₂ κ₁ 1 (C _) = _
    rw [eval₂_C, IsScalarTower.algebraMap_apply (OE E) (kO E) (Sk E μ), hΛ, hτ]
  let κA : (Sk E μ)[X] →ₐ[OE E] K := { κ with commutes' := hcomm }
  have hκX : κA X = 1 := by show Polynomial.eval₂ κ₁ 1 X = 1; rw [eval₂_X]
  have hκC : ∀ x, κA (C x) = κ₁ x := fun x => by show Polynomial.eval₂ κ₁ 1 (C x) = _; rw [eval₂_C]
  have hg' : (gS μ (kO E)).map κ₁ = g₀ := by
    ext i j; simp only [map_apply, gS, h1, ← hκ₀]
  have hgi : ((gS μ (kO E))⁻¹).map κ₁ = g₀⁻¹ := by
    have e := congrArg κ₁.mapMatrix (nonsing_inv_mul _ (isUnit_det_gS μ (kO E)))
    rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hg'] at e
    exact (Matrix.inv_eq_left_inv e).symm
  have hρ : (μ.ρ (fun _ => (1 : Sk E μ)) (sS μ (kO E))).map κ₁ = Y := by
    have e := μ.ρ_map κ₁ (fun _ => (1 : Sk E μ)) (sS μ (kO E))
    rw [e]
    have e2 : (⇑κ₁ ∘ fun _ : ℕ => (1 : Sk E μ)) = fun _ => 1 := funext fun _ => map_one κ₁
    have e3 : ⇑κ₁ ∘ sS μ (kO E) = fun p => Y p.1.1 (μ.top p.1.2) := funext fun p => by
      simp only [Function.comp, sS, h1]; simp [κ₀, v]
    rw [e2, e3]; exact hYρ.symm
  have hJ : (μ.J (Sk E μ) 1).map κ₁ = μ.J K 1 := μ.J_map κ₁ 1
  have hmap : ∀ M : Matrix (Fin a) (Fin a) (Sk E μ), ((X : (Sk E μ)[X]) • M.map C).map κA = M.map κ₁ := by
    intro M; ext i j; simp [hκX, hκC]
  have hS' : (scalar (Fin a) (algebraMap (OE E) (Sk E μ)[X] z)).map κA = S := by
    ext i j
    by_cases h : i = j
    · simp [S, scalar_apply, h]
      rw [hκC, IsScalarTower.algebraMap_apply (OE E) (kO E) (Sk E μ), hΛ, hτ]
    · simp [S, scalar_apply, h]
  obtain ⟨p1, p2⟩ := th'_spec μ ha hq (z := z)
  have key : κA.comp (th' μ ha hq) = ev := by
    refine A_ext ?_ ?_
    · rw [AlgHom.coe_comp, ← Matrix.map_map, p1, tΦ, ← RingHom.coe_coe κA, ← RingHom.mapMatrix_apply,
        map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.coe_coe, hS', hmap, wB,
        ← RingHom.mapMatrix_apply, map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, hg', hgi, hρ, hYd]
      show _ = Φ'
      simp only [Matrix.mul_assoc]
      rw [mul_nonsing_inv_cancel_left _ _ hg, mul_nonsing_inv _ hg, Matrix.mul_one]
      abel
    · rw [AlgHom.coe_comp, ← Matrix.map_map, p2, tσ, ← RingHom.coe_coe κA, ← RingHom.mapMatrix_apply,
        map_add, map_one, RingHom.mapMatrix_apply, RingHom.coe_coe, hmap, wN,
        ← RingHom.mapMatrix_apply, map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, hg', hgi, hJ]
      show _ = σ'
      rw [hs, Sh.M_one, mul_add, add_mul, Matrix.mul_one, mul_nonsing_inv _ hg]
  intro p hp
  rw [RingHom.mem_ker, ← key, AlgHom.comp_apply, RingHom.mem_ker.1 hp, map_zero]
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R}

noncomputable def rq (𝔮 : Ideal R.R) [𝔮.IsPrime] : R.R →ₐ[OE E] FractionRing (R.R ⧸ 𝔮) :=
  (IsScalarTower.toAlgHom (OE E) (R.R ⧸ 𝔮) _).comp (Ideal.Quotient.mkₐ (OE E) 𝔮)
theorem ker_residueMap_eq_prime (𝔮 : Ideal R.R) [𝔮.IsPrime] : RingHom.ker (rq 𝔮) = 𝔮 := by
  ext r
  rw [RingHom.mem_ker, rq, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.1
      ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective (R.R ⧸ 𝔮) (FractionRing (R.R ⧸ 𝔮))) _ h)
  · intro h; rw [Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
variable (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (μ : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l])
theorem lam_H : PolarisedDeformation.lam R ≤ H μ ha hq hU fd := Ideal.span_le.2 fun _ ⟨o, ho, e⟩ => by
  rw [e, SetLike.mem_coe, H, RingHom.mem_ker, AlgHom.commutes,
    IsScalarTower.algebraMap_apply (OE E) (Sk E μ) (PowerSeries (Sk E μ)),
    IsScalarTower.algebraMap_apply (OE E) (kO E) (Sk E μ), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.2 (mem_lam.2 ho), map_zero, map_zero]
theorem nil_H : ∀ i j, ((σ - 1) ^ a) i j ∈ H μ ha hq hU fd := by
  intro i j
  rw [H, RingHom.mem_ker]
  set c : (Sk E μ)[X] →+* PowerSeries (Sk E μ) :=
    ((Polynomial.coeToPowerSeries.algHom (R := Sk E μ) (Sk E μ)).toRingHom)
  have e1 : σ.map (th μ ha hq hU fd) = (tσ μ E).map c :=
    calc σ.map (th μ ha hq hU fd) = ((aσ q z a).map (phi hU)).map (th μ ha hq hU fd) :=
          (congrArg (fun M => M.map (th μ ha hq hU fd)) (phi_spec hU).2).symm
      _ = (aσ q z a).map ((th μ ha hq hU fd).comp (phi hU)) := Matrix.map_map
      _ = (aσ q z a).map (gth μ ha hq) := by rw [th_phi]
      _ = ((aσ q z a).map (th' μ ha hq)).map c := by rw [Matrix.map_map]; rfl
      _ = _ := by rw [(th'_spec μ ha hq).2]
  have e2 : ((σ - 1) ^ a).map (th μ ha hq hU fd) = (((X : (Sk E μ)[X]) • (wN μ E).map C) ^ a).map c := by
    have f1 : ((σ - 1) ^ a).map (th μ ha hq hU fd) = (σ.map (th μ ha hq hU fd) - 1) ^ a := by
      rw [← RingHom.coe_coe (th μ ha hq hU fd), ← RingHom.mapMatrix_apply, map_pow, map_sub, map_one,
        RingHom.mapMatrix_apply]
    have f2 : (tσ μ E).map c - 1 = ((X : (Sk E μ)[X]) • (wN μ E).map C).map c := by
      rw [tσ, ← RingHom.mapMatrix_apply, map_add, map_one, add_sub_cancel_left, RingHom.mapMatrix_apply]
    rw [f1, e1, f2, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  have e3 : ((X : (Sk E μ)[X]) • (wN μ E).map C) ^ a = 0 := by
    rw [_root_.smul_pow, ← RingHom.mapMatrix_apply, ← map_pow, wN_pow_eq_zero, map_zero, smul_zero]
  have := congrFun (congrFun e2 i) j
  rw [e3, Matrix.map_zero _ (map_zero _)] at this
  exact this
theorem q_eq_H (𝔮 : Ideal R.R) [𝔮.IsPrime] (hlm : PolarisedDeformation.lam R ≤ 𝔮) (hty : IsConjugateToJordanModel μ ((σ - 1).map (rq 𝔮)))
    (hd : (a ^ 2 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R 𝔮) : 𝔮 = H μ ha hq hU fd := by
  obtain ⟨g₀, hg, h0⟩ := hty
  have hlK : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap (OE E) (FractionRing (R.R ⧸ 𝔮)) o = 0 := fun o ho => by
    rw [← (rq 𝔮).commutes, ← RingHom.mem_ker, ker_residueMap_eq_prime]; exact hlm (PolarisedDeformation.ca1.mem_lam' ho)
  have hσ : (aσ q z a).map ((rq 𝔮).comp (phi hU)) * g₀ = g₀ * μ.M (fun _ => 1) := by
    have e : σ.map (rq 𝔮) = 1 + (σ - 1).map (rq 𝔮) := by
      rw [← RingHom.coe_coe (rq 𝔮), ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
      abel
    rw [AlgHom.coe_comp, ← Matrix.map_map, (phi_spec hU).2, Sh.M_one, mul_add, Matrix.mul_one, ← h0, e,
      add_mul, Matrix.one_mul]
  have h1 := th'_fac μ ha hq hlK _ g₀ ((isUnit_iff_isUnit_det _).1 hg) hσ
  have h2 : H μ ha hq hU fd ≤ 𝔮 := (H_le hU fd μ ha hq).trans (Ideal.map_le_iff_le_comap.2 fun p hp => by
    rw [Ideal.mem_comap, ← ker_residueMap_eq_prime 𝔮, RingHom.mem_ker, ← AlgHom.comp_apply]; exact h1 hp)
  exact (PolarisedDeformation.ca1.eq_of_le_of_quotientKrullDim (H_prime μ ha hq hU fd) h2
    (krullDim_le_sq_of_unipotent hU fd ha hq _ (lam_H hU fd μ ha hq) (nil_H hU fd μ ha hq)) hd).symm
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {s : ℕ}

def ps (g : Fin s → ℕ) (j : ℕ) : ℕ := ∑ k ∈ univ.filter (fun k : Fin s => (k : ℕ) < j), g k
theorem sum_le_ps (g : Fin s → ℕ) (hg : Antitone g) (K : Finset (Fin s)) : ∑ k ∈ K, g k ≤ ps g K.card := by
  classical
  let e := K.orderEmbOfFin rfl
  have h1 : ∑ k ∈ K, g k = ∑ t : Fin K.card, g (e t) := by
    rw [← Finset.sum_image (f := g) (s := univ) (g := e) (fun x _ y _ h => e.injective h)]
    congr 1; ext k; simp [e, Finset.range_orderEmbOfFin]
  have hle : ∀ n (h : n < K.card), n ≤ e ⟨n, h⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro h
      have h1 := ih (by omega)
      have h2 : e ⟨n, by omega⟩ < e ⟨n + 1, h⟩ := e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self n))
      have : (e ⟨n, by omega⟩ : ℕ) < e ⟨n + 1, h⟩ := h2
      omega
  have hcard : K.card ≤ s := by simpa using K.card_le_univ
  rw [h1, ps]
  calc ∑ t : Fin K.card, g (e t) ≤ ∑ t : Fin K.card, g (Fin.castLE hcard t) :=
        sum_le_sum fun t _ => hg (show Fin.castLE hcard t ≤ e t from hle t.1 t.2)
    _ = _ := by
        rw [← Finset.sum_image (f := g) (s := univ) (g := Fin.castLE hcard)
          (fun x _ y _ h => Fin.castLE_injective hcard h)]
        congr 1; ext k; simp only [mem_image, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun h => ⟨⟨k, h⟩, rfl⟩⟩
theorem card_lt {j : ℕ} (hj : j ≤ s) : #(univ.filter (fun k : Fin s => (k : ℕ) < j)) = j := by
  have e : univ.filter (fun k : Fin s => (k : ℕ) < j) = (univ : Finset (Fin j)).map (Fin.castLEEmb hj) := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨k, h⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.2⟩
  rw [e, card_map, card_univ, Fintype.card_fin]
theorem ps_le (g : Fin s → ℕ) (j : ℕ) : ps g j ≤ ∑ k, g k :=
  sum_le_sum_of_subset (filter_subset _ _)
theorem ps_s (g : Fin s → ℕ) : ps g s = ∑ k, g k := by
  rw [ps, filter_true_of_mem fun k _ => k.2]
theorem ps_succ (g : Fin s → ℕ) {j : ℕ} (hj : j < s) : ps g (j + 1) = ps g j + g ⟨j, hj⟩ := by
  rw [ps, ps]
  have e : univ.filter (fun k : Fin s => (k : ℕ) < j + 1) = insert ⟨j, hj⟩ (univ.filter (fun k : Fin s => (k : ℕ) < j)) := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [e, sum_insert (by simp), add_comm]
theorem sorted_ranks {a : ℕ} (n : Fin s → ℕ) (hsum : ∑ i, n i = a) (rk : ℕ → ℕ)
    (hV : ∀ I : Finset (Fin s), rk I.card ≤ a - ∑ i ∈ I, n i)
    (hE : ∀ j ≤ s, ∃ I : Finset (Fin s), I.card = j ∧ a ≤ rk j + ∑ i ∈ I, n i) :
    ∃ τ : Equiv.Perm (Fin s), Antitone (n ∘ τ) ∧ ∀ j ≤ s, rk j = a - ps (n ∘ τ) j := by
  classical
  let f : Fin s → ℕᵒᵈ := fun i => OrderDual.toDual (n i)
  refine ⟨Tuple.sort f, fun x y h => Tuple.monotone_sort f h, fun j hj => ?_⟩
  set τ := Tuple.sort f
  have hanti : Antitone (n ∘ τ) := fun x y h => Tuple.monotone_sort f h
  obtain ⟨I, hI, h1⟩ := hE j hj
  have h2 : ∑ i ∈ I, n i ≤ ps (n ∘ τ) j := by
    have := sum_le_ps (n ∘ τ) hanti (I.map τ.symm.toEmbedding)
    rw [card_map, hI, sum_map] at this
    simpa using this
  have h3 := hV ((univ.filter (fun k : Fin s => (k : ℕ) < j)).map τ.toEmbedding)
  rw [card_map, card_lt hj, sum_map] at h3
  have h4 : ps (n ∘ τ) j ≤ a := by
    have := ps_le (n ∘ τ) j
    rw [Function.comp_def, Equiv.sum_comp τ n, hsum] at this
    exact this
  simp only [Equiv.coe_toEmbedding] at h3
  change rk j ≤ a - ps (n ∘ τ) j at h3
  omega
theorem lev_cnt {a : ℕ} (ν : Sh a) (g : Fin s → ℕ) (hsum : ∑ i, g i = a)
    (h : ∀ j ≤ s, ν.r j = a - ps g j) : (∀ x, ν.lev x < s) ∧ ∀ j : Fin s, #{x | ν.lev x = j} = g j := by
  refine ⟨fun x => by_contra fun hx => ?_, fun j => ?_⟩
  · have h0 := h s le_rfl
    rw [ps_s, hsum, Nat.sub_self, Sh.r, card_eq_zero] at h0
    have : x ∈ univ.filter fun x => s ≤ ν.lev x := by simp; omega
    rw [h0] at this; simp at this
  · have e1 := ν.r_succ j
    have e2 := h j (by omega)
    have e3 := h (j + 1) (by omega)
    have e4 := ps_succ g j.2
    have e5 : ps g (j + 1) ≤ a := hsum ▸ ps_le g (j + 1)
    simp only [Fin.eta] at e4
    omega
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

namespace TameTaylorWilesSystems.TameRingJordanTypes
def TypePrimeUnique : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (a q : ℕ) (z : OE E) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin a) (Fin a) R.R) (hU : IsUniversalTameLiftingPair q z R Φ σ), FiniteDimensional ℚ_[l] E → a < l →
  q ≡ 1 [MOD l] → IsUnit z → ∀ (ν : Sh a) (𝔮 : Ideal R.R) [𝔮.IsPrime], PolarisedDeformation.lam R ≤ 𝔮 →
  IsConjugateToJordanModel ν ((σ - 1).map (rq 𝔮)) → (a ^ 2 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R 𝔮 →
  ∀ Q₁ Q₂ : Ideal R.R, Q₁.IsPrime → Q₂.IsPrime → Q₁ ≤ 𝔮 → Q₂ ≤ 𝔮 → (l : R.R) ∉ Q₁ → (l : R.R) ∉ Q₂ →
  (∀ j (f g : Fin (ν.r j + 1) → Fin a), (((σ - 1) ^ j).submatrix f g).det ∈ Q₁) →
  (∀ j (f g : Fin (ν.r j + 1) → Fin a), (((σ - 1) ^ j).submatrix f g).det ∈ Q₂) → Q₁ = Q₂
def RegularTypePointsOnContainedPrimes₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (a q s : ℕ) (z : OE E) (n : Fin s → ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin a) (Fin a) R.R) (hS : TameRingHypotheses q z n R Φ σ) (c : Fin s → OE E), IsRegularTameRootsOfUnity q c →
  ∀ (ν : Sh a) (cc : ℕ → OE E), (∀ j, cc j - 1 ∈ maximalIdeal (OE E)) →
  (ν.M cc) ^ q = ν.M cc → tyI n c (ν.M cc) = ⊥ →
  PolarisedDeformation.van R (PolarisedDeformation.V R (TypeIdealOfEigenvalues n c R σ)) ≤ H ν hS.la hS.hq hS.univ hS.fd
def SpecAp : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (a q : ℕ) (z : OE E) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin a) (Fin a) R.R) (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E)
  (ha : a < l) (hq : q ≡ 1 [MOD l]), IsUnit z → ∀ (μ : Sh a) (D : Ideal R.R) [D.IsPrime],
  D ≤ H μ ha hq hU fd → (l : R.R) ∉ D → (∀ i j, ((σ - 1) ^ a) i j ∈ D) →
  ∀ j, (((σ - 1) ^ j).map (rq D)).rank ≤ μ.r j
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing Polynomial

namespace TameTaylorWilesSystems.TameRingJordanTypes

theorem ht_fib {F B C K : Type} [Field F] [CommRing B] [IsDomain B] [Algebra F B]
    [Algebra.FiniteType F B] [CommRing C] [IsNoetherianRing C] [Field K] (ψ : C →+* B) (κ : B →+* K)
    (hm : (RingHom.ker κ).IsMaximal)
    (hB : ∀ b : B, ∃ (e : F) (p : C), e ≠ 0 ∧ b = algebraMap F B e * ψ p) :
    ringKrullDim B ≤ ((RingHom.ker (κ.comp ψ)).height : WithBot ℕ∞) := by
  have := Algebra.FiniteType.isNoetherianRing F B
  set m := RingHom.ker κ with hmd
  let : Algebra C B := ψ.toAlgebra
  set p : Ideal C := RingHom.ker (κ.comp ψ) with hp
  have : p.IsPrime := RingHom.ker_isPrime _
  have : m.IsPrime := hm.isPrime
  have : m.LiesOver p := ⟨by
    ext x
    simp only [hp, hmd, RingHom.mem_ker, RingHom.comp_apply, Ideal.under_def, Ideal.mem_comap]
    rfl⟩
  have hP : m = p.map (algebraMap C B) := by
    refine le_antisymm (fun b hb => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
    · obtain ⟨e, x, he, rfl⟩ := hB b
      have h1 : κ (algebraMap F B e) ≠ 0 := ((IsUnit.mk0 e he).map (algebraMap F B)).map κ |>.ne_zero
      have h2 : κ (ψ x) = 0 := by
        have : κ (algebraMap F B e * ψ x) = 0 := hb
        rw [map_mul] at this
        exact (mul_eq_zero.1 this).resolve_left h1
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (algebraMap C B) (show x ∈ p from h2))
    · exact hx
  have h2 := Ideal.height_le_height_add_of_liesOver p m
  rw [← hP, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h2
  have h3 := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType F m
  have h4 : ringKrullDim (B ⧸ m) = 0 := by
    let := Ideal.Quotient.field m
    exact ringKrullDim_eq_zero_of_field _
  rw [h4, add_zero] at h3
  rw [← h3]
  exact_mod_cast h2

theorem ker_max {F B K : Type} [Field F] [CommRing B] [Algebra F B] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (f : B →ₐ[F] K) : (RingHom.ker f).IsMaximal := by
  have hinj := Ideal.kerLiftAlg_injective f
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have : Algebra.IsAlgebraic F (B ⧸ RingHom.ker f) :=
    Algebra.IsAlgebraic.of_injective (Ideal.kerLiftAlg f) hinj
  exact Ideal.Quotient.maximal_of_isField _ (isField_of_isIntegral_of_isField' (R := F) (Field.toIsField F))

theorem down_ser {A₀ R : Type} [CommRing A₀] [CommRing R] [Algebra A₀ R] [Algebra.HasGoingDown A₀ R]
    (I : Ideal A₀) (𝔭 : Ideal (A₀ ⧸ I)) [𝔭.IsPrime] {n : ℕ} (hn : (n : ℕ∞) ≤ 𝔭.height) (Q' : Ideal R)
    [Q'.IsPrime] (hQ : Q'.comap (algebraMap A₀ R) = 𝔭.comap (Ideal.Quotient.mk I)) :
    ∃ L : LTSeries (PrimeSpectrum R), L.length = n ∧ L.last.asIdeal = Q' ∧
      I ≤ L.head.asIdeal.comap (algebraMap A₀ R) := by
  have hn' : (n : ℕ∞) ≤ Order.height (⟨𝔭, ‹_›⟩ : PrimeSpectrum _) := by
    rw [← PrimeSpectrum.height_eq_orderHeight]; exact hn
  obtain ⟨s, hs, hl⟩ := Order.exists_series_of_le_height (⟨𝔭, ‹_›⟩ : PrimeSpectrum _) hn'
  let s' := s.map (PrimeSpectrum.comap (Ideal.Quotient.mk I))
    (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  have : Q'.LiesOver s'.last.asIdeal := ⟨by
    simp only [s', LTSeries.last_map, hs]
    exact hQ.symm⟩
  obtain ⟨L, h1, h2, h3⟩ := Ideal.exists_ltSeries_of_hasGoingDown s' Q'
  refine ⟨L, h1.trans hl, by rw [h2], ?_⟩
  have h4 : s'.toList[0] = (PrimeSpectrum.comap (algebraMap A₀ R)) L.toList[0] := by
    rw [List.getElem_map_rev (PrimeSpectrum.comap (algebraMap A₀ R)), List.getElem_of_eq h3.symm _]
  rw [RelSeries.toList_getElem_zero_eq_head, RelSeries.toList_getElem_zero_eq_head] at h4
  have h5 : s'.head.asIdeal = L.head.asIdeal.comap (algebraMap A₀ R) := congrArg PrimeSpectrum.asIdeal h4
  rw [← h5]
  intro x hx
  simp only [s', LTSeries.head_map]
  show Ideal.Quotient.mk I x ∈ s.head.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
  exact zero_mem _

variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l}
theorem kd_last_add_length_le_kd_first (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (L : LTSeries (PrimeSpectrum A.R)) :
    PolarisedDeformation.quotientKrullDim A L.last.asIdeal + (L.length : ℕ) ≤ PolarisedDeformation.quotientKrullDim A L.head.asIdeal := by
  induction L using RelSeries.inductionOn with
  | singleton q => simp
  | cons L q lt ih =>
    simp only [RelSeries.last_cons, RelSeries.cons_length, RelSeries.head_cons]
    have h := PolarisedDeformation.ca1.kd_add_one_le_of_prime_lt (A := A) q.2 (show q.asIdeal < L.head.asIdeal from lt)
    refine le_trans ?_ h
    push_cast
    rw [← add_assoc]
    gcongr

variable {a : ℕ}
theorem exPhi0 (μ : Sh a) {q : ℕ} (K : Type) [Field K] (hq : (q : K) ≠ 0) :
    ∃ Φ₀ : Matrix (Fin a) (Fin a) K, IsUnit Φ₀ ∧
      Φ₀ * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * Φ₀ := by
  set J := μ.J K 1 with hJ
  set f : K[X] →ₐ[K] Matrix (Fin a) (Fin a) K := aeval J
  set p : K[X] := (1 + X) ^ q - 1
  have hp0 : p.coeff 0 = 0 := by simp [p, coeff_one_add_X_pow, coeff_one]
  have hp1 : p.divX.coeff 0 = (q : K) := by simp [p, coeff_divX, coeff_one_add_X_pow, coeff_one]
  have e1 : p = X * p.divX := by
    conv_lhs => rw [← X_mul_divX_add p, hp0]
    simp
  have e2 : p.divX = X * p.divX.divX + C (q : K) := by
    conv_lhs => rw [← X_mul_divX_add p.divX, hp1]
  set U := f p.divX with hU
  set W := f p.divX.divX
  have hfJ : f X = J := aeval_X _
  have hN : (1 + J) ^ q - 1 = J * U := by
    have := congrArg f e1
    simpa [p, hfJ, hU, f] using this
  have hcomm : Commute J U := by
    rw [← hfJ]; exact (Commute.all X _).map f
  have hnil : IsNilpotent (J * W) := by
    have hc : Commute J W := by
      rw [← hfJ]; exact (Commute.all X _).map f
    exact hc.isNilpotent_mul_right ⟨a, μ.J_a⟩
  have hUu : IsUnit U := by
    have h1 : U = algebraMap K _ (q : K) + J * W := by
      have := congrArg f e2
      simpa [hU, hfJ, add_comm, W, f] using this
    rw [h1]
    refine hnil.isUnit_add_left_of_commute ((IsUnit.mk0 _ hq).map (algebraMap K _)) ?_
    exact (Algebra.commutes _ _).symm
  have hr : ∀ m, (((1 + J) ^ q - 1) ^ m).rank = μ.r m := fun m => by
    rw [hN, hcomm.mul_pow, rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (hUu.pow m)),
      hJ, μ.J_pow, μ.rank_J]
  obtain ⟨g, hg, h⟩ := conj_jordan_of_rank_pow_eq μ _ hr
  refine ⟨g, hg, ?_⟩
  rw [Sh.M_one]
  have h2 : ((1 + J) ^ q - 1) * g = g * J := h
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h2
  rw [h2, mul_add, mul_one, add_comm]
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing

namespace TameTaylorWilesSystems.TameRingJordanTypes

theorem key_ht {F S L A₀ K : Type} [Field F] [CommRing S] [Field L] [Algebra F S] [Algebra F L]
    [CommRing A₀] [IsNoetherianRing A₀] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (ψ : A₀ →+* S) (ι : S →ₐ[F] L) (hι : Function.Injective ι) (κ : S →ₐ[F] K) (G : Set S)
    (hG : G.Finite) (hψ : ∀ p, ψ p ∈ Algebra.adjoin F G)
    (hB : ∀ b ∈ Algebra.adjoin F G, ∃ (e : F) (p : A₀), e ≠ 0 ∧ b = algebraMap F S e * ψ p)
    (n : ℕ) (ht : (n : Cardinal) ≤ Algebra.trdeg F (Algebra.adjoin F (ι '' G))) :
    ∃ 𝔭 : Ideal (A₀ ⧸ RingHom.ker ψ), 𝔭.IsPrime ∧
      𝔭.comap (Ideal.Quotient.mk _) = RingHom.ker ((κ : S →+* K).comp ψ) ∧ (n : ℕ∞) ≤ 𝔭.height := by
  set T := Algebra.adjoin F G with hT
  have : Algebra.FiniteType F T := (Subalgebra.fg_iff_finiteType _).1 ⟨hG.toFinset, by simp [hT]⟩
  let j : T →ₐ[F] L := ι.comp T.val
  have hj : Function.Injective j := hι.comp Subtype.val_injective
  have : IsDomain T := hj.isDomain (j : T →+* L)
  let ψ' : (A₀ ⧸ RingHom.ker ψ) →+* T := (RingHom.kerLift ψ).codRestrict T (fun x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hψ p)
  have hψ' : ∀ p, ((ψ' (Ideal.Quotient.mk _ p) : T) : S) = ψ p := fun p => rfl
  let κT : T →ₐ[F] K := κ.comp T.val
  have hd := ht_fib (F := F) ψ' (κT : T →+* K) (ker_max κT) (fun b => by
    obtain ⟨e, p, he, h⟩ := hB b.1 b.2
    exact ⟨e, Ideal.Quotient.mk _ p, he, Subtype.ext h⟩)
  refine ⟨RingHom.ker ((κT : T →+* K).comp ψ'), RingHom.ker_isPrime _, ?_, ?_⟩
  · ext x
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply]
    rfl
  · have e1 : T.map ι = Algebra.adjoin F (ι '' G) := AlgHom.map_adjoin ι G
    let e' := (Subalgebra.equivMapOfInjective T ι hι).symm
    let f : Algebra.adjoin F (ι '' G) →ₐ[F] T := (e' : T.map ι →ₐ[F] T).comp (Subalgebra.inclusion e1.ge)
    have hf : Function.Injective f := fun x y e =>
      Subalgebra.inclusion_injective e1.ge (e'.injective e)
    have h1 := ht.trans (trdeg_le_of_injective f hf)
    rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType F] at hd
    have h2 : (n : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg F T) := by
      simpa using Cardinal.toENat.monotone' h1
    exact_mod_cast (WithBot.coe_le_coe.2 h2).trans hd

theorem minor_zero {a : ℕ} {S L : Type} [CommRing S] [Field L] (ι : S →+* L) (hι : Function.Injective ι)
    {μ : Sh a} {N : Matrix (Fin a) (Fin a) S} (h : IsConjugateToJordanModel μ N) (j : ℕ) (f g : Fin (μ.r j + 1) → Fin a) :
    ((N ^ j).submatrix f g).det = 0 := by
  have h1 := (rkLe_iff _).2 ((h.map ι).rank j).le f g
  rw [← Matrix.map_pow, det_map] at h1
  exact hι (by rw [h1, map_zero])

variable {a : ℕ} (μ : Sh a) (F : Type) [Field F]

theorem det_gP_ne_zero_over_F : (gP μ F).det ≠ 0 := fun e => by
  let ev : MvPolynomial (ConjugationVariables μ) F →+* F :=
    MvPolynomial.eval (Sum.elim (fun p => (1 : Matrix (Fin a) (Fin a) F) p.1 p.2) fun _ => 0)
  have h2 : (gP μ F).map ev = 1 := by ext i j; exact MvPolynomial.eval_X _
  have : ev (gP μ F).det = 1 := by rw [ev.map_det]; exact (congrArg det h2).trans det_one
  rw [e, map_zero] at this
  exact zero_ne_one this

def FamilyEntrySet (Φ₀ : Matrix (Fin a) (Fin a) F) : Set (SL μ F) :=
  Set.range (fun p : Fin a × Fin a => fσ μ (fun _ => (1 : F)) p.1 p.2) ∪
    Set.range (fun p : Fin a × Fin a => fΦ μ (fun _ => (1 : F)) Φ₀ p.1 p.2)

theorem famL {q : ℕ} (L : Type) [Field L] [Algebra (MvPolynomial (ConjugationVariables μ) F) L]
    [IsFractionRing (MvPolynomial (ConjugationVariables μ) F) L] (Φ₀ : Matrix (Fin a) (Fin a) F) (h0 : IsUnit Φ₀)
    (hr : Φ₀ * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * Φ₀) :
    letI : Algebra F L := ((algebraMap (MvPolynomial (ConjugationVariables μ) F) L).comp MvPolynomial.C).toAlgebra
    ∃ ι : SL μ F →ₐ[F] L, Function.Injective ι ∧
      ((a ^ 2 : ℕ) : Cardinal) ≤ Algebra.trdeg F (Algebra.adjoin F (ι '' FamilyEntrySet μ F Φ₀)) := by
  let i0 : Algebra F L := ((algebraMap (MvPolynomial (ConjugationVariables μ) F) L).comp MvPolynomial.C).toAlgebra
  set P := MvPolynomial (ConjugationVariables μ) F with hP
  have hu : IsUnit (algebraMap P L (gP μ F).det) :=
    IsUnit.mk0 _ fun e => det_gP_ne_zero_over_F μ F (IsFractionRing.injective P L (by rw [e, map_zero]))
  let ι₀ : SL μ F →+* L := IsLocalization.Away.lift (gP μ F).det hu
  have h1 : ∀ x, ι₀ (algebraMap P _ x) = algebraMap P L x := fun x => IsLocalization.lift_eq _ x
  have hcomm : ∀ e : F, ι₀ (algebraMap F (SL μ F) e) = algebraMap F L e := fun e => h1 (MvPolynomial.C e)
  let ι : SL μ F →ₐ[F] L := { ι₀ with commutes' := hcomm }
  have hinj : Function.Injective ι₀ := by
    refine (IsLocalization.lift_injective_iff _).2 fun x y => ?_
    have hS : Function.Injective (algebraMap P (SL μ F)) := IsLocalization.injective (SL μ F)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (det_gP_ne_zero_over_F μ F))
    rw [hS.eq_iff, (IsFractionRing.injective P L).eq_iff]
  refine ⟨ι, hinj, ?_⟩
  let g : Matrix (Fin a) (Fin a) L := of fun i j => algebraMap P L (MvPolynomial.X (Sum.inl (i, j) : Fin a × Fin a ⊕ μ.ζ))
  let s : μ.ζ → L := fun p => algebraMap P L (MvPolynomial.X (Sum.inr p : Fin a × Fin a ⊕ μ.ζ))
  have hg : (gS μ F).map ι₀ = g := by
    ext i j; exact h1 _
  have hs : ι₀ ∘ sS μ F = s := funext fun p => h1 _
  have hgi : ((gS μ F)⁻¹).map ι₀ = g⁻¹ := by
    have e := congrArg ι₀.mapMatrix (nonsing_inv_mul _ (isUnit_det_gS μ F))
    rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hg] at e
    exact (Matrix.inv_eq_left_inv e).symm
  have hc : (ι₀ ∘ algebraMap F (SL μ F) ∘ fun _ : ℕ => (1 : F)) = fun _ => 1 := funext fun j => by
    simp
  have hσ : (fσ μ (fun _ => (1 : F))).map ι₀ = g * μ.M (fun _ => 1) * g⁻¹ := by
    rw [fσ, Matrix.map_mul, Matrix.map_mul, hg, hgi, μ.M_map, hc]
  have hΦ : (fΦ μ (fun _ => (1 : F)) Φ₀).map ι₀ =
      g * Φ₀.map (algebraMap F L) * μ.ρ (fun _ => 1) s * g⁻¹ := by
    have e : (Φ₀.map (algebraMap F (SL μ F))).map ι₀ = Φ₀.map (algebraMap F L) := by
      rw [Matrix.map_map]; congr 1; funext x; exact hcomm x
    rw [fΦ, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hg, hgi, e, μ.ρ_map, hc, hs]
  have hG : ι '' FamilyEntrySet μ F Φ₀ = Set.range (fun p : Fin a × Fin a => (g * μ.M (fun _ => (1 : L)) * g⁻¹ : Matrix (Fin a) (Fin a) L) p.1 p.2) ∪
      Set.range (fun p : Fin a × Fin a => (g * Φ₀.map (algebraMap F L) * μ.ρ (fun _ => (1 : L)) s * g⁻¹ : Matrix (Fin a) (Fin a) L) p.1 p.2) := by
    rw [FamilyEntrySet, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← hσ, ← hΦ]
    rfl
  rw [hG]
  have t := trLo a q F μ Φ₀ h0 hr L
  exact_mod_cast t
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] (E : Cf l) {q a : ℕ} {z : OE E}
variable (μ : Sh a)

noncomputable def w0 (i : μ.κ) : kO E := ((μ.top i : ℕ) : kO E)
noncomputable def D0 : Matrix (Fin a) (Fin a) (kO E) := diagonal fun x => w0 E μ (μ.blk x)
theorem D0_comm : μ.J (kO E) 1 * D0 E μ = D0 E μ * μ.J (kO E) 1 := by
  ext x y
  rw [D0, mul_diagonal, diagonal_mul]
  simp only [Sh.J]
  split_ifs with h
  · rw [h.1, one_mul, mul_one]
  · simp
noncomputable def v0 : ConjugationVariables μ → kO E :=
  Sum.elim (fun ij => (1 : Matrix (Fin a) (Fin a) (kO E)) ij.1 ij.2) (fun p => D0 E μ p.1.1 (μ.top p.1.2))
noncomputable def k0 : MvPolynomial (ConjugationVariables μ) (kO E) →+* kO E := MvPolynomial.eval₂Hom (RingHom.id _) (v0 E μ)
theorem k0_g : (gP μ (kO E)).map (k0 E μ) = 1 := by ext i j; simp [gP, k0, v0]
theorem k0_det : IsUnit (k0 E μ (gP μ (kO E)).det) := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, k0_g, det_one]; exact isUnit_one
noncomputable def kap : Sk E μ →+* kO E := IsLocalization.Away.lift (gP μ (kO E)).det (k0_det E μ)
theorem kap_alg (x) : kap E μ (algebraMap _ _ x) = k0 E μ x := IsLocalization.lift_eq _ x
theorem kap_k (x : kO E) : kap E μ (algebraMap (kO E) (Sk E μ) x) = x := by
  rw [IsScalarTower.algebraMap_apply (kO E) (MvPolynomial (ConjugationVariables μ) (kO E)) (Sk E μ), kap_alg]
  simp [k0]
theorem kap_g : (gS μ (kO E)).map (kap E μ) = 1 := by
  ext i j
  simp only [map_apply, gS, kap_alg]
  rw [← k0_g E μ]; rfl
theorem kap_gi : ((gS μ (kO E))⁻¹).map (kap E μ) = 1 := by
  have e := congrArg (kap E μ).mapMatrix (nonsing_inv_mul _ (isUnit_det_gS μ (kO E)))
  rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, kap_g, Matrix.mul_one] at e
  exact e
theorem kap_s : kap E μ ∘ sS μ (kO E) = fun p => D0 E μ p.1.1 (μ.top p.1.2) := funext fun p => by
  simp only [Function.comp, sS, kap_alg]; simp [k0, v0]
theorem map_matrix_eq_base : (wB μ E).map (kap E μ) = D0 E μ := by
  have hρ : (μ.ρ (fun _ => 1) (sS μ (kO E))).map (kap E μ) = D0 E μ := by
    rw [μ.ρ_map, kap_s, show (⇑(kap E μ) ∘ fun _ : ℕ => (1 : Sk E μ)) = fun _ => 1 from funext fun _ => map_one _]
    exact (μ.eq_ρ (D0_comm E μ)).symm
  rw [wB, ← RingHom.mapMatrix_apply, map_mul, map_mul]
  simp only [RingHom.mapMatrix_apply, kap_g, kap_gi, hρ, Matrix.one_mul, Matrix.mul_one]
variable {E} {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E)
variable (ha : a < l) (hq : q ≡ 1 [MOD l])
noncomputable def bt : R.R →+* PowerSeries (kO E) :=
  (PowerSeries.map (kap E μ)).comp (th μ ha hq hU fd : R.R →+* PowerSeries (Sk E μ))
theorem ideal_le_ker₂ : H μ ha hq hU fd ≤ RingHom.ker (bt μ hU fd ha hq) := fun r hr => by
  rw [RingHom.mem_ker, bt, RingHom.comp_apply]
  have : th μ ha hq hU fd r = 0 := hr
  simp [this]
theorem bt_Phi_eq_diagonal (i j : Fin a) : bt μ hU fd ha hq (Φ i j) =
    (diagonal fun x => PowerSeries.C (algebraMap (OE E) (kO E) z) +
      PowerSeries.X * PowerSeries.C (w0 E μ (μ.blk x))) i j := by
  have e1 : th μ ha hq hU fd (Φ i j) = ((tΦ μ z i j : (Sk E μ)[X]) : PowerSeries (Sk E μ)) := by
    have h1 : Φ i j = phi hU (aΦ q z a i j) := (congrFun (congrFun (phi_spec hU).1 i) j).symm
    rw [h1, ← AlgHom.comp_apply, th_phi]
    have h2 : th' μ ha hq (aΦ q z a i j) = tΦ μ z i j := congrFun (congrFun (th'_spec μ ha hq).1 i) j
    simp [gth, Polynomial.coeToPowerSeries.algHom_apply, h2]
  have e2 : kap E μ (wB μ E i j) = D0 E μ i j := congrFun (congrFun (map_matrix_eq_base E μ) i) j
  have e3 : tΦ μ z i j = (if i = j then C (algebraMap (OE E) (Sk E μ) z) else 0) + X * C (wB μ E i j) := by
    by_cases h : i = j <;> simp [tΦ, Matrix.add_apply, Matrix.smul_apply, h, Polynomial.algebraMap_apply]
  have e4 : kap E μ (algebraMap (OE E) (Sk E μ) z) = algebraMap (OE E) (kO E) z := by
    rw [IsScalarTower.algebraMap_apply (OE E) (kO E) (Sk E μ), kap_k]
  rw [bt, RingHom.comp_apply]
  show PowerSeries.map (kap E μ) (th μ ha hq hU fd (Φ i j)) = _
  rw [e1, e3]
  by_cases h : i = j
  · subst h
    simp [e2, e4, D0]
    exact mul_comm _ _
  · simp [e2, D0, h]
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
theorem krull_it {R : Type} [CommRing R] [IsNoetherianRing R] (Q₁ Q₂ 𝔮 I : Ideal R) [Q₁.IsPrime]
    [Q₂.IsPrime] [𝔮.IsPrime] (h1 : Q₁ ≤ 𝔮) (h2 : Q₂ ≤ 𝔮) (ϖ s : R) (hϖ : ϖ ∈ 𝔮) (hs : s ∉ 𝔮)
    (hϖ1 : ϖ ∉ Q₁) (hI1 : I ≤ Q₁) (hI2 : I ≤ Q₂)
    (key : ∀ x ∈ 𝔮, s * x ∈ Ideal.span {ϖ} ⊔ I) : Q₁ ≤ Q₂ := by
  intro x hx
  have it : ∀ n : ℕ, ∃ y ∈ Q₁, s ^ n * x - ϖ ^ n * y ∈ I := by
    intro n
    induction n with
    | zero => exact ⟨x, hx, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, hn⟩ := ih
      obtain ⟨u, hu, p, hp, e⟩ := Submodule.mem_sup.1 (key y (h1 hy))
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hu
      have hc : c ∈ Q₁ := by
        have h3 : c * ϖ ∈ Q₁ := by
          have h4 : c * ϖ = s * y - p := by rw [← e]; ring
          rw [h4]; exact sub_mem (Ideal.mul_mem_left _ _ hy) (hI1 hp)
        exact ((inferInstance : Q₁.IsPrime).mem_or_mem h3).resolve_right hϖ1
      refine ⟨c, hc, ?_⟩
      have h5 : s ^ (n + 1) * x - ϖ ^ (n + 1) * c = s * (s ^ n * x - ϖ ^ n * y) + ϖ ^ n * p := by
        linear_combination (-(ϖ ^ n)) * e
      rw [h5]
      exact add_mem (Ideal.mul_mem_left _ _ hn) (Ideal.mul_mem_left _ _ hp)
  let W := R ⧸ Q₂
  let π : R →+* W := Ideal.Quotient.mk Q₂
  let p : Ideal W := 𝔮.map π
  have hp : p.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact h2)
  let B := Localization.AtPrime p
  let ι : W →+* B := algebraMap W B
  have hinj : Function.Injective ι := IsLocalization.injective B p.primeCompl_le_nonZeroDivisors
  have hsu : IsUnit (ι (π s)) := IsLocalization.map_units B
    (⟨π s, fun h => hs ((Ideal.mem_quotient_iff_mem h2).1 h)⟩ : p.primeCompl)
  have hϖm : ι (π ϖ) ∈ maximalIdeal B := by
    have h3 : π ϖ ∈ Ideal.under W (maximalIdeal B) := by
      rw [Localization.AtPrime.under_maximalIdeal]
      exact Ideal.mem_map_of_mem π hϖ
    exact h3
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal B) (maximalIdeal.isMaximal _).ne_top
  have hx0 : ι (π x) = 0 := by
    rw [← Ideal.mem_bot, ← hK, Ideal.mem_iInf]
    intro n
    obtain ⟨y, -, hy⟩ := it n
    have e : π (s ^ n * x - ϖ ^ n * y) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hI2 hy)
    rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow, map_pow] at e
    have e' := congrArg ι e
    rw [map_mul, map_mul, map_pow, map_pow] at e'
    have hu : IsUnit (ι (π s) ^ n) := hsu.pow n
    have e2 : ι (π x) = (hu.unit⁻¹ : Bˣ) * (ι (π ϖ) ^ n * ι (π y)) := by
      rw [← e', ← mul_assoc]
      have : ((hu.unit⁻¹ : Bˣ) : B) * ι (π s) ^ n = 1 := hu.val_inv_mul
      rw [this, one_mul]
    rw [e2]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖm n))
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hinj (by rw [hx0, map_zero]))

variable {a : ℕ}
theorem J_geom (μ : Sh a) (S : Type) [CommRing S] (q : ℕ) : ∃ U : Matrix (Fin a) (Fin a) S,
    μ.M (fun _ => 1) ^ q - 1 = μ.J S 1 * U ∧ Commute (μ.J S 1) U := by
  refine ⟨∑ i ∈ Finset.range q, μ.M (fun _ => (1 : S)) ^ i, ?_, ?_⟩
  · have := mul_geom_sum (μ.M (fun _ => (1 : S))) q
    rw [← this, Sh.M_one, add_sub_cancel_left]
  · refine Commute.sum_right _ _ _ fun i _ => Commute.pow_right ?_ i
    rw [Sh.M_one]
    exact (Commute.one_right _).add_right (Commute.refl _)

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q : ℕ}
theorem exPhiO (μ : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l]) :
    ∃ Φ₀ : Matrix (Fin a) (Fin a) (OE E), IsUnit Φ₀.det ∧
      Φ₀ * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * Φ₀ := by
  let K := FractionRing (OE E)
  let φ : OE E →+* K := algebraMap _ _
  let π : OE E →+* kO E := Ideal.Quotient.mk _
  have hC : IsConjugateToJordanModel μ (μ.M (fun _ => (1 : OE E)) ^ q - 1) := by
    refine conj_jordan_of_rank_le_of_residual φ (IsFractionRing.injective _ _) π Ideal.Quotient.mk_surjective (fun t ht => ?_) μ _
      (fun m => ?_) ?_
    · by_contra h
      exact ht (Ideal.Quotient.eq_zero_iff_mem.2 ((mem_maximalIdeal t).2 h))
    · have e : (μ.M (fun _ => (1 : OE E)) ^ q - 1).map φ = μ.M (fun _ => 1) ^ q - 1 := by
        rw [← RingHom.mapMatrix_apply, map_sub, map_pow, map_one, RingHom.mapMatrix_apply, Sh.M_map]
        congr 3
        funext _; simp
      obtain ⟨U, h1, h2⟩ := J_geom μ K q
      rw [e, h1, h2.mul_pow, ← μ.rank_J K m, ← μ.J_pow (S := K) m]
      exact Matrix.rank_mul_le_left (μ.J K 1 ^ m) (U ^ m)
    · have e : (μ.M (fun _ => (1 : OE E)) ^ q - 1).map π = μ.J _ 1 := by
        rw [← RingHom.mapMatrix_apply, map_sub, map_pow, map_one, RingHom.mapMatrix_apply, Sh.M_map]
        have e1 : (⇑π ∘ fun _ : ℕ => (1 : OE E)) = fun _ => 1 := by funext _; simp
        have hl : (l : Matrix (Fin a) (Fin a) (kO E)) = 0 := by
          rw [← map_natCast (algebraMap (kO E) (Matrix (Fin a) (Fin a) (kO E))), prime_cast_residueField_eq_zero₂, map_zero]
        rw [e1, Sh.M_one, char_pow hl μ.J_a ha hq, add_sub_cancel_left]
      rw [e]; exact jordanMatrix_conj_self μ
  obtain ⟨g, hg, h⟩ := hC
  refine ⟨g, (isUnit_iff_isUnit_det _).1 hg, ?_⟩
  rw [sub_mul, Matrix.one_mul, Sh.M_one] at h
  rw [Sh.M_one, mul_add, Matrix.mul_one, ← h]
  abel
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable (μ : Sh a)

noncomputable def pr (E : Cf l) (μ : Sh a) : MvPolynomial (ConjugationVariables μ) (OE E) →+* MvPolynomial (ConjugationVariables μ) (kO E) :=
  MvPolynomial.map (algebraMap (OE E) (kO E))
theorem map_pr_gP : (gP μ (OE E)).map (pr E μ) = gP μ (kO E) := by ext i j; simp [gP, pr]
theorem reduction_det_genericConjugator : pr E μ (gP μ (OE E)).det = (gP μ (kO E)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_pr_gP]
noncomputable def polynomialReduction (E : Cf l) (μ : Sh a) : MvPolynomial (ConjugationVariables μ) (OE E) →+* Sk E μ :=
  (algebraMap _ (Sk E μ)).comp (pr E μ)
theorem isUnit_polynomialReduction_det : IsUnit (polynomialReduction E μ (gP μ (OE E)).det) := by
  rw [polynomialReduction, RingHom.comp_apply, reduction_det_genericConjugator]; exact IsLocalization.Away.algebraMap_isUnit _
noncomputable def red (E : Cf l) (μ : Sh a) : SL μ (OE E) →+* Sk E μ :=
  IsLocalization.Away.lift (gP μ (OE E)).det (isUnit_polynomialReduction_det μ)
theorem red_alg (x) : red E μ (algebraMap _ _ x) = polynomialReduction E μ x := IsLocalization.lift_eq _ x
theorem red_comm (o : OE E) : red E μ (algebraMap (OE E) _ o) = algebraMap (OE E) (Sk E μ) o := by
  rw [IsScalarTower.algebraMap_apply (OE E) (MvPolynomial (ConjugationVariables μ) (OE E)) (SL μ (OE E)), red_alg, polynomialReduction,
    RingHom.comp_apply, IsScalarTower.algebraMap_apply (OE E) (kO E) (Sk E μ),
    IsScalarTower.algebraMap_apply (kO E) (MvPolynomial (ConjugationVariables μ) (kO E)) (Sk E μ)]
  congr 1
  simp [pr, MvPolynomial.algebraMap_eq]
noncomputable def reductionAlgHom (E : Cf l) (μ : Sh a) : SL μ (OE E) →ₐ[OE E] Sk E μ :=
  { red E μ with commutes' := red_comm μ }
theorem reductionAlgHom_apply (x) : reductionAlgHom E μ x = red E μ x := rfl
theorem conjugator_map_reductionAlgHom : (gS μ (OE E)).map (reductionAlgHom E μ) = gS μ (kO E) := by
  ext i j
  simp only [map_apply, gS, reductionAlgHom_apply, red_alg, polynomialReduction, RingHom.comp_apply]
  simp [gP, pr]
theorem alg_inj : Function.Injective (algebraMap (MvPolynomial (ConjugationVariables μ) (kO E)) (Sk E μ)) :=
  IsLocalization.injective (M := Submonoid.powers (gP μ (kO E)).det) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (det_gP_kO_ne_zero (E := E) μ))
theorem red_ker {ϖ : OE E} (hϖ : maximalIdeal (OE E) = Ideal.span {ϖ}) {y : SL μ (OE E)}
    (hy : red E μ y = 0) : ∃ w, y = algebraMap (OE E) _ ϖ * w := by
  obtain ⟨⟨u, ⟨_, n, rfl⟩⟩, hu⟩ := IsLocalization.surj (Submonoid.powers (gP μ (OE E)).det) y
  simp only at hu
  have h1 := congrArg (red E μ) hu
  rw [map_mul, hy, zero_mul, red_alg, polynomialReduction, RingHom.comp_apply] at h1
  have h2 : pr E μ u = 0 := alg_inj μ (by rw [map_zero]; exact h1.symm)
  have h3 : MvPolynomial.C ϖ ∣ u := (MvPolynomial.C_dvd_iff_map_hom_eq_zero (algebraMap (OE E) (kO E)) ϖ
    (fun r => by
      rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, hϖ, Ideal.mem_span_singleton]) u).2 h2
  obtain ⟨u', rfl⟩ := h3
  have hd : IsUnit (algebraMap _ (SL μ (OE E)) ((gP μ (OE E)).det ^ n)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow n
  refine ⟨algebraMap _ _ u' * (hd.unit⁻¹ : (SL μ (OE E))ˣ), ?_⟩
  have e : algebraMap (OE E) (SL μ (OE E)) ϖ = algebraMap (MvPolynomial (ConjugationVariables μ) (OE E)) _ (MvPolynomial.C ϖ) := by
    rw [IsScalarTower.algebraMap_apply (OE E) (MvPolynomial (ConjugationVariables μ) (OE E)) (SL μ (OE E))]; rfl
  rw [e, ← mul_assoc, ← map_mul, ← hu, mul_assoc]
  have : algebraMap _ (SL μ (OE E)) ((gP μ (OE E)).det ^ n) * ((hd.unit⁻¹ : (SL μ (OE E))ˣ) : SL μ (OE E)) = 1 :=
    hd.mul_val_inv
  rw [this, mul_one]

variable (Φ₀ : Matrix (Fin a) (Fin a) (OE E))
  (h : Φ₀ * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * Φ₀)
theorem psi_g {T : Type} [CommRing T] [Algebra (OE E) T] (f : SL μ (OE E) →ₐ[OE E] T) :
    (aσ q z a).map (f.comp (psi q z μ (fun _ => 1) Φ₀ h)) * (gS μ (OE E)).map f =
      (gS μ (OE E)).map f * μ.M (fun _ => 1) := by
  have e0 : fσ μ (fun _ => (1 : OE E)) * gS μ (OE E) = gS μ (OE E) * μ.M (fun _ => 1) := by
    have e1 : (algebraMap (OE E) (SL μ (OE E)) ∘ fun _ : ℕ => (1 : OE E)) = fun _ => 1 := by
      funext _; simp
    rw [fσ, e1, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_gS μ _), Matrix.mul_one]
  rw [AlgHom.coe_comp, ← Matrix.map_map, (psi_spec (z := z) μ (fun _ => 1) Φ₀ h).2]
  have e2 := congrArg (fun M => M.map f) e0
  simp only [Matrix.map_mul] at e2
  rw [e2]
  have e3 := μ.M_map (f : SL μ (OE E) →+* T) (fun _ => 1)
  simp only [RingHom.coe_coe] at e3
  rw [e3]
  congr 2
  funext _; simp
theorem g_unit {T : Type} [CommRing T] [Algebra (OE E) T] (f : SL μ (OE E) →ₐ[OE E] T) :
    IsUnit ((gS μ (OE E)).map f).det := by
  have e := (isUnit_det_gS μ (OE E)).map (f : SL μ (OE E) →+* T)
  rw [RingHom.map_det] at e
  exact e
theorem psi_red (ha : a < l) (hq : q ≡ 1 [MOD l]) {ϖ : OE E} (hϖ : maximalIdeal (OE E) = Ideal.span {ϖ})
    {f : TameRelationRing q z a} (hf : f ∈ RingHom.ker (th' μ ha hq (z := z))) :
    ∃ w, psi q z μ (fun _ => 1) Φ₀ h f = algebraMap (OE E) _ ϖ * w := by
  let K := FractionRing (Sk E μ)
  let F : SL μ (OE E) →ₐ[OE E] K := (IsScalarTower.toAlgHom (OE E) (Sk E μ) K).comp (reductionAlgHom E μ)
  have hlK : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap (OE E) K o = 0 := fun o ho => by
    rw [IsScalarTower.algebraMap_apply (OE E) (Sk E μ) K,
      IsScalarTower.algebraMap_apply (OE E) (kO E) (Sk E μ), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_lam.2 ho), map_zero, map_zero]
  have h1 := th'_fac μ ha hq hlK (F.comp (psi q z μ (fun _ => 1) Φ₀ h)) _ (g_unit μ F) (psi_g μ Φ₀ h F) hf
  rw [RingHom.mem_ker, AlgHom.comp_apply] at h1
  have h2 : red E μ (psi q z μ (fun _ => 1) Φ₀ h f) = 0 :=
    (IsFractionRing.injective (Sk E μ) K) (by rw [map_zero]; exact h1)
  exact red_ker μ hϖ h2
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
theorem charP_kO {l : ℕ} [Fact l.Prime] (E : Cf l) : CharP (kO E) l :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 (prime_cast_residueField_eq_zero₂ (E := E))
theorem w0_ne {l : ℕ} [Fact l.Prime] (E : Cf l) {a : ℕ} (μ : Sh a) (ha : a < l) {i j : μ.κ} (h : i ≠ j) :
    w0 E μ i - w0 E μ j ≠ 0 := fun e => by
  have := charP_kO E
  have h1 : ((μ.top i : ℕ) : kO E) = ((μ.top j : ℕ) : kO E) := sub_eq_zero.1 e
  have h2 := (CharP.natCast_eq_natCast (kO E) l).1 h1
  have h3 := Nat.ModEq.eq_of_lt_of_lt h2 ((μ.top i).2.trans ha) ((μ.top j).2.trans ha)
  have h4 : μ.top i = μ.top j := Fin.ext h3
  exact h (by rw [← μ.blk_top i, h4, μ.blk_top])
theorem specAp : SpecAp := by
  intro l _ E a q z R Φ σ hU fd ha hq _ μ D _ hDH hl hnil j
  have hprime : (RingHom.ker (bt μ hU fd ha hq)).IsPrime := RingHom.ker_isPrime _
  have hd : Φ.map (bt μ hU fd ha hq) = diagonal fun x => PowerSeries.C (algebraMap (OE E) (kO E) z) +
      PowerSeries.X * PowerSeries.C (w0 E μ (μ.blk x)) := by
    ext1 i k
    exact bt_Phi_eq_diagonal μ hU fd ha hq i k
  have hdd : ∀ x, bt μ hU fd ha hq (Φ x x) = PowerSeries.C (algebraMap (OE E) (kO E) z) +
      PowerSeries.X * PowerSeries.C (w0 E μ (μ.blk x)) := fun x => by
    rw [bt_Phi_eq_diagonal, diagonal_apply_eq]
  refine spec_core q μ Φ σ D (RingHom.ker (bt μ hU fd ha hq)) (hDH.trans (ideal_le_ker₂ μ hU fd ha hq)) hU.1.rel
    ?_ hnil ?_ ?_ (rq D : R.R →+* FractionRing (R.R ⧸ D)) (fun r hr => ?_) j
  · have := charP_kO E
    have hk : (q : kO E) = ((1 : ℕ) : kO E) := (CharP.natCast_eq_natCast (kO E) l).2 hq
    rw [RingHom.mem_ker, map_sub, map_natCast, map_one, sub_eq_zero, ← map_natCast (PowerSeries.C (R := kO E)), hk]
    simp
  · intro i k hik e
    rw [RingHom.mem_ker, map_sub, hdd, hdd, μ.blk_top, μ.blk_top, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub] at e
    exact mul_ne_zero PowerSeries.X_ne_zero ((_root_.map_ne_zero _).2 (w0_ne E μ ha hik)) e
  · intro n
    rw [RingHom.mem_ker, ← coeff_map, Polynomial.map_sub, ← Matrix.charpoly_map, hd, charpoly_diagonal,
      Polynomial.map_prod, sub_eq_zero.2, coeff_zero]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hdd, μ.blk_top]
  · have := (ker_residueMap_eq_prime D).ge hr
    exact this
end TameTaylorWilesSystems.TameRingJordanTypes
end
