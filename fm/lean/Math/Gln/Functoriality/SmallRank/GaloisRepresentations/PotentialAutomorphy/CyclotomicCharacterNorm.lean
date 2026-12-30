import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime]
section
variable {k : Type} [Field k] [NumberField k]
theorem finiteIdeleNorm_principal_mul_norm (u : kˣ) : abF (principalIdele₂ k u).2 * |(Algebra.norm ℚ (u : k) : ℚ)| = 1 := by
  rw [← ideleNorm_principal_eq_one u, ideleNorm_eq_prod, mul_comm, ← InfinitePlace.prod_eq_abs_norm, prod_inf]
  refine congrArg₂ _ (congrArg₂ _ (Finset.prod_congr rfl fun w _ => ?_) (Finset.prod_congr rfl fun w _ => ?_)) rfl
  · rw [InfinitePlace.mult_isReal, pow_one]; exact (abs_realEmbedding_eq_place w u).symm
  · rw [InfinitePlace.mult_isComplex]; exact congrArg (· ^ 2) (norm_complexEmbedding_eq_place w u).symm
theorem finiteIdeleNorm_localIdele (v : HeightOneSpectrum (𝓞 k)) (b) : abF (atF v b).2 = ‖(b : FinitePlaceCompletion v)‖ := by
  rw [R.eq_of_isLocalIdeleAtFinitePlace (localIdele_spec v b) (isConcentratedAt_localIdeleInclusion v b), ← AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, ideleNorm_eq_prod]; simp [localIdeleEmbedding₂]
def nf' (ι : Ql l ≃+* ℂ) : IdeleGroup₄ k →* (Ql l)ˣ := MonoidHom.toHomUnits
  { toFun := fun a => ι.symm (abF a.2 : ℝ)
    map_one' := by
      have := ideleNorm_one₂ (K := k)
      rw [ideleNorm_eq_prod] at this
      simp at this
      simp [this]
    map_mul' := fun a b => by simp [finiteIdelicNorm_mul] }
theorem nf'_val (ι : Ql l ≃+* ℂ) (a : IdeleGroup₄ k) : (nf' ι a : Ql l) = ι.symm (abF a.2 : ℝ) := rfl
theorem lAt_cont (σ : k →+* Ql l) : Continuous (lAt σ) :=
  (Continuous.units_map _ (exists_ellAdicCharacterLocal σ).choose_spec.choose_spec.1).comp (continuous_ideleComponent₄ _)
def mu (ι : Ql l ≃+* ℂ) : IdeleGroup₄ k →* (Ql l)ˣ := (nf' ι * ∏ σ : k →+* Ql l, lAt σ) ^ 2
theorem mu_val (ι : Ql l ≃+* ℂ) (a : IdeleGroup₄ k) :
    (mu ι a : Ql l) = (ι.symm (abF a.2 : ℝ) * ∏ σ : k →+* Ql l, (lAt σ a : Ql l)) ^ 2 := by
  simp [mu, nf'_val]
theorem mu_cont (ι : Ql l ≃+* ℂ) : Continuous (mu (k := k) ι) := continuous_of_continuous_units_val (by
  simp only [mu_val]
  exact ((((isLocallyConstant_finiteIdeleNorm.comp fun r : ℝ => ι.symm r).continuous).comp continuous_snd).mul
    (continuous_finsetProd _ fun σ _ => Units.continuous_val.comp (lAt_cont σ))).pow 2)
theorem mu_principal_eq_one (ι : Ql l ≃+* ℂ) (u : kˣ) : mu ι (WeilDeligneTheory.principalIdele₄ k u) = 1 := Units.ext (by
  have := congrArg (fun r : ℝ => ι.symm ((r ^ 2 : ℝ) : ℂ)) (finiteIdeleNorm_principal_mul_norm u)
  simp only [mul_pow, Rat.cast_abs, sq_abs] at this
  simp only [mu_val, lAt_principal, prod_emb, mul_pow]
  show ι.symm (abF (principalIdele₂ k u).2 : ℝ) ^ 2 * _ = _
  simpa using this)
theorem mu_inf (ι : Ql l ≃+* ℂ) (x) : mu ι ((x, 1) : IdeleGroup₄ k) = 1 := by
  have : nf' ι ((x, 1) : IdeleGroup₄ k) = 1 := Units.ext (congrArg Units.val (map_one (nf' (k := k) ι)))
  simp [mu, lAt_inf, this]
end
theorem continuousLocalEmbedding_restrict_injective (x : Pt) : Function.Injective fun τ : ContinuousLocalEmbedding x l => τ.1.comp (algebraMap x.k x.K) := fun τ τ' h =>
  Subtype.ext (RingHom.ext (dense_ext τ.2 τ'.2 fun a => DFunLike.congr_fun h a))
instance (x : Pt) : Finite (ContinuousLocalEmbedding x l) := .of_injective _ (continuousLocalEmbedding_restrict_injective x)
theorem prod_lAt (x : Pt) (b : x.Kˣ) :
    ∏ σ : x.k →+* Ql l, (lAt σ (atF x.v b) : Ql l) = ∏ᶠ τ : ContinuousLocalEmbedding x l, τ.1 b := by
  have := Fintype.ofFinite (ContinuousLocalEmbedding x l)
  rw [finprod_eq_prod_of_fintype]
  refine (Fintype.prod_of_injective _ (continuousLocalEmbedding_restrict_injective x) _ _ (fun σ h => ?_) fun τ => ?_).symm
  · obtain ⟨w, τ, e⟩ := exists_ellAdicCharacterLocal σ
    rw [e.lAt, (localIdele_spec _ _).ne (by rintro rfl; exact h ⟨⟨τ, e.1⟩, e.2⟩), Units.val_one, map_one]
  · rw [ExtendsEmbeddingToCompletion.lAt (τ := τ.1) ⟨τ.2, rfl⟩, (localIdele_spec _ _).self]
def cyclotomicUnitsHom (H : Subgroup G) (l : ℕ) [Fact l.Prime] : H →* (Ql l)ˣ := toH (isWeilCharacter_integralCyclotomicCharacter (H := H) (l := l))
theorem cyclotomicUnitsHom_val (H : Subgroup G) (g : H) : (cyclotomicUnitsHom H l g : Ql l) = eps l g := coe_integralCyclotomicCharacter g
theorem cyclotomicChar_sq_eq_norm_artin_sq (hc : CFT) (ch : Chebotarev) {k : Fld} [NumberField k] [IsCMField k] (v P hP ho) (w : WW k P)
    (hw : (w : G) ∈ LocalInertiaGroup k P) : eps l w ^ 2 = (∏ σ : k →+* Ql l,
      (lAt σ (atF v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)) : Ql l)) ^ 2 := by
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨θ, c, e⟩ := gal_of_hecke hc (mu (k := k) ι) (mu_cont ι) (mu_principal_eq_one ι) (mu_inf ι)
  have loc : ∀ v P hP ho (w : WW k P) (b : (FinitePlaceCompletion v)ˣ), weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w = b →
      (ext1 θ w : (Ql l)ˣ) = (ι.symm ((SymplecticTransfer.qv v : ℝ) ^ deg k P w : ℝ) *
        ∏ σ : k →+* Ql l, (lAt σ (atF v b) : Ql l)) ^ 2 := fun v P hP ho w b hb => by
    have := loc_rec hc c v P hP ho w
    have h2 := rec_val hc ⟨k, inferInstance, v, P, hP, ho⟩ w
    rw [hb] at this h2
    rw [← this, e, mu_val, finiteIdeleNorm_localIdele, SymplecticTransfer.norm_of_val v h2]
  have h1 : ∀ g : Gal k, (θ g : Ql l) = eps l g ^ 2 := dense_frob ch (Fact.out : l.Prime) (isClosed_eq
    (Units.continuous_val.comp c) ((GaloisComparison.eps_cont l).comp continuous_subtype_val |>.pow 2)) fun P hP hl φ hφ => by
    have hw : (φ : G)⁻¹ ∈ WW k P := inv_mem (mem_weilGroup_of_isFrob hφ)
    have hd : deg k P (φ : G)⁻¹ = -1 := by rw [deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ]
    obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal :=
      ⟨(ptP k inferInstance P hP).v, rfl⟩
    have := loc v P hP ho ⟨_, hw⟩ _ rfl
    have q : GaloisComparison.qq k P = Ideal.absNorm v.asIdeal := (weil.phi ⟨k, inferInstance, v, P, hP, ho⟩).2.2.2
    rw [Finset.prod_eq_one fun σ _ => by rw [embeddingCharacter_localIdele_eq_one_of_not_mem σ (mt (mem_over ho).2 hl), Units.val_one]] at this
    refine ((congrArg Units.val (ext1_coe θ φ⁻¹)).symm.trans this).trans ?_
    show _ = eps l (φ : G)⁻¹ ^ 2
    rw [eps_W hl hw, hd, q]
    simp [SymplecticTransfer.qv]
  have := loc v P hP ho w _ rfl
  rw [ext1_mem _ hw.2, h1, deg_eq_zero_of_mem_localInertiaGroup hw] at this
  simpa using this
theorem near_one (hc : CFT) (ch : Chebotarev) (x : Pt) [IsCMField x.k] {ψ : x.D →* (Ql l)ˣ} (c : Continuous ψ)
    (i : ℕ) {N : Fld} (fN : FiniteDimensional ℚ N)
    (h : ∀ g : x.D, (g : G) ∈ LocalInertiaGroup x.k x.P ⊓ Gal N → (ψ g : Ql l) * eps l g ^ i = 1) :
    ∀ᶠ α : x.Kˣ in 𝓝 1, ∀ w : x.W, weilReciprocityMap x w = α →
      (ψ (weilGroupInclusion x w) : Ql l) = ∏ᶠ τ : ContinuousLocalEmbedding x l, τ.1 α ^ (-(i : ℤ)) := by
  have := Fintype.ofFinite (ContinuousLocalEmbedding x l)
  obtain ⟨lam, c1, e1⟩ := loc_lift hc x c
  let ν : x.Kˣ →* (Ql l)ˣ := lam * (∏ τ : ContinuousLocalEmbedding x l, Units.map τ.1.toMonoidHom) ^ i
  have v : ∀ b, (ν b : Ql l) = lam b * (∏ τ : ContinuousLocalEmbedding x l, τ.1 b) ^ i := fun b => by simp [ν]
  have cν : Continuous ν := continuous_of_continuous_units_val (by
    simp only [v]
    exact (Units.continuous_val.comp c1).mul ((continuous_finsetProd _ fun τ _ =>
      τ.2.comp Units.continuous_val).pow i))
  let J : Subgroup x.D := (LocalInertiaGroup x.k x.P).subgroupOf x.D
  let χ : J →* (Ql l)ˣ := (ψ * cyclotomicUnitsHom x.D l ^ i).comp J.subtype
  have fi : χ.ker.FiniteIndex := by
    have := finiteIndex_gal_of_finiteDimensional N
    have : ((Gal N).comap (x.D.subtype.comp J.subtype)).FiniteIndex :=
      ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero (H := (Gal N).subgroupOf _)⟩
    exact Subgroup.finiteIndex_of_le (H := (Gal N).comap (x.D.subtype.comp J.subtype)) fun g hg =>
      Units.ext (by simpa [χ, cyclotomicUnitsHom_val] using h g ⟨g.2, hg⟩)
  refine (open_ker cν ((isOpen_completionUnits x.v).mem_nhds (one_mem _)) (c := 2 * χ.ker.index)
    (by have := fi.index_ne_zero; positivity) fun b hb => ?_).mono fun α hα w hw => ?_
  swap
  · have := congrArg Units.val hα
    rw [v, ← hw, e1] at this
    rw [finprod_eq_prod_of_fintype, Finset.prod_zpow, _root_.zpow_neg, zpow_natCast, ← hw]
    exact eq_inv_of_mul_eq_one_left this
  · obtain ⟨w, rfl⟩ := rec_surj hc x b
    have hw : (w : G) ∈ LocalInertiaGroup x.k x.P := ((weil.ker x w w.2).1).1 (by
      have := (rec_val hc x w).symm.trans (mem_completionUnits_iff_valued.1 hb)
      rwa [WithZero.exp_eq_one] at this)
    have h2 := congrArg Units.val (χ.ker.pow_index_mem ⟨weilGroupInclusion x w, hw⟩)
    have h3 := (cyclotomicChar_sq_eq_norm_artin_sq (l := l) hc ch x.v x.P x.max x.ov w hw).trans (congrArg (· ^ 2) (prod_lAt x _))
    rw [finprod_eq_prod_of_fintype] at h3
    change _ = (∏ τ : ContinuousLocalEmbedding x l, τ.1 (weilReciprocityMap x w)) ^ 2 at h3
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, pow_mul, v, e1, mul_pow, pow_right_comm, ← h3, pow_right_comm, ← mul_pow,
      pow_right_comm]
    simp only [χ, map_pow, Units.val_pow_eq_pow_val] at h2
    simp [cyclotomicUnitsHom_val] at h2
    exact (congrArg (· ^ 2) h2).trans (one_pow 2)
end AutomorphicRepresentationsGL.LB
