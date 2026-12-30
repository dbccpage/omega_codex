import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.FiniteOrderCharacterForm

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam (Tw IsAlmostSphericalCuspForm Lies)

variable {K : Fld} [NumberField K] {η : Gal K →* ℂˣ}

theorem exists_ideleCharacterOfGalois_pow_eq_one (hη : IsOpen (η.ker : Set (Gal K))) : ∃ m : ℕ, m ≠ 0 ∧ ∀ x, ideleCharacterOfGalois η x ^ m = 1 := by
  haveI : CompactSpace (Gal K) := isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed _).isCompact
  haveI : Finite (Gal K ⧸ η.ker) := Subgroup.quotient_finite_of_isOpen _ hη
  refine ⟨η.ker.index, Subgroup.index_ne_zero_of_finite, fun x => ?_⟩
  obtain ⟨g, e⟩ : ∃ g : Gal K, WeilDeligneTheory.globalArtinMap₂ K (adeleUnitsToIdele x) = WeilDeligneTheory.toAb g := WeilDeligneTheory.F.toAb_surj (WeilDeligneTheory.globalArtinMap₂ K (adeleUnitsToIdele x))
  have h : ideleCharacterOfGalois η x = (η g)⁻¹ := WeilDeligneTheory.F.hecke_spec (eta_cont hη) _ g e
  have hm := Subgroup.pow_index_mem (H := η.ker) g
  rw [MonoidHom.mem_ker, map_pow] at hm
  rw [h, inv_pow, hm, inv_one]

theorem near_one {z : ℂ} {m : ℕ} (hm : m ≠ 0) (h : z ^ m = 1) (hs : ∀ j : ℕ, ‖z ^ j - 1‖ < 1) : z = 1 := by
  by_contra hz
  have h0 : (∑ j ∈ Finset.range m, z ^ j) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 hz)
    rw [geom_sum_mul, h, sub_self]
  have h1 : ∀ j : ℕ, 0 < (z ^ j).re := fun j => by
    have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hs j))).1
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  have h2 : 0 < ∑ j ∈ Finset.range m, (z ^ j).re :=
    Finset.sum_pos (fun j _ => h1 j) ⟨0, by simpa [Nat.pos_iff_ne_zero] using hm⟩
  rw [← Complex.re_sum, h0] at h2
  exact lt_irrefl _ h2

def intAd : (∀ v : RamanujanSelberg.Pl K, v.adicCompletionIntegers K) →* RamanujanSelberg.Ad K where
  toFun x := (1, ⟨fun v => (x v).1, Filter.Eventually.of_forall fun v => (x v).2⟩)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (one_mul _).symm rfl

theorem intAd_cont : Continuous (intAd (K := K)) :=
  continuous_const.prodMk RestrictedProduct.isEmbedding_structureMap.continuous

theorem intUnit_mem {v : RamanujanSelberg.Pl K} (u : (v.adicCompletionIntegers K)ˣ) :
    idv η v (Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom u) =
      ideleCharacterOfGalois η (Units.map intAd (MulEquiv.piUnits.symm
        (Pi.mulSingle (M := fun w : RamanujanSelberg.Pl K => (w.adicCompletionIntegers K)ˣ) v u))) := by
  show ideleCharacterOfGalois η _ = ideleCharacterOfGalois η _
  refine congrArg _ (Units.ext ?_)
  simp only [MonoidHom.comp_apply, GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  refine Prod.ext (add_zero _) ?_
  apply DFunLike.ext
  intro w
  show (1 : w.adicCompletion K) + RestrictedProduct.single
      (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) v _ w = ((Pi.mulSingle (M := fun w : RamanujanSelberg.Pl K => (w.adicCompletionIntegers K)ˣ) v u w : (w.adicCompletionIntegers K)ˣ) :
        w.adicCompletionIntegers K).1
  by_cases hw : w = v
  · subst hw
    rw [RestrictedProduct.single_eq_same, Pi.mulSingle_eq_same]
    simp [Matrix.scalar]
  · rw [RestrictedProduct.single_eq_of_ne _ _ hw, Pi.mulSingle_eq_of_ne hw, add_zero]
    rfl

theorem eventually_localIdeleCharacter_unramified (hη : IsOpen (η.ker : Set (Gal K))) :
    ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = 1 → idv η v u = 1 := by
  obtain ⟨m, hm, hp⟩ := exists_ideleCharacterOfGalois_pow_eq_one hη
  let Ψ : (∀ v : RamanujanSelberg.Pl K, (v.adicCompletionIntegers K)ˣ) →* ℂˣ :=
    ((ideleCharacterOfGalois η).comp (Units.map intAd)).comp MulEquiv.piUnits.symm.toMonoidHom
  have hΨ : Continuous fun x => (Ψ x : ℂ) := by
    refine Units.continuous_val.comp ((ideleChar_continuous_and_trivial hη).1.comp ((Continuous.units_map _ intAd_cont).comp ?_))
    exact Units.continuous_iff.2 ⟨continuous_pi fun v => Units.continuous_val.comp (continuous_apply v),
      continuous_pi fun v => Units.continuous_coe_inv.comp (continuous_apply v)⟩
  have hn : (fun x => (Ψ x : ℂ)) ⁻¹' Metric.ball 1 1 ∈ 𝓝 1 :=
    hΨ.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (1 : ℂ) one_pos)
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨S, hS, t, ht, hsub⟩ := hn
  filter_upwards [hS.compl_mem_cofinite] with v hv u hu
  have h1 : (u : v.adicCompletion K) ∈ v.adicCompletionIntegers K :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu.le
  have h2 : ((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈ v.adicCompletionIntegers K :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one])
  let w : (v.adicCompletionIntegers K)ˣ := ⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (u.mul_inv), Subtype.ext (u.inv_mul)⟩
  have he : idv η v u = Ψ (Pi.mulSingle v w) := by
    rw [show u = Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom w from Units.ext rfl, intUnit_mem]
    rfl
  have hj : ∀ j : ℕ, ‖((Ψ (Pi.mulSingle v w) : ℂ)) ^ j - 1‖ < 1 := fun j => by
    have := hsub (a := Pi.mulSingle v w ^ j) fun i hi => by
      have hne : i ≠ v := fun e => hv (e ▸ hi)
      rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hne, one_pow]
      exact mem_of_mem_nhds (ht i)
    simpa [dist_eq_norm] using this
  rw [he]
  refine Units.ext (near_one hm ?_ hj)
  rw [← Units.val_pow_eq_pow_val]
  exact congrArg Units.val (hp _)

theorem sat_frm {v : RamanujanSelberg.Pl K} (h : ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = 1 → idv η v u = 1)
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) : RamanujanSelberg.Sat v (frm η) {(idv η v ϖ : ℂ)} := by
  have hv : ∀ (t : GL (Fin 1) (v.adicCompletion K)) (g : RamanujanSelberg.G K 1),
      frm η (g * RamanujanSelberg.finitePlaceEmbedding v t) = (idv η v (GeneralLinearGroup.det t) : ℂ) * frm η g := fun t g => by
    simp only [frm, map_mul, Units.val_mul, ideleCharacterOfGalois_det_localEmbedding]; ring
  have hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, frm η (g * RamanujanSelberg.finitePlaceEmbedding v k) = frm η g := fun k hk g => by
    rw [hv, h, Units.val_one, one_mul]
    obtain ⟨k0, rfl⟩ := hk
    refine le_antisymm ?_ ?_
    · rw [ArtinGaloisProofs.e_tw.det_map']
      exact (GeneralLinearGroup.det k0).val.2
    · have h2 : Valued.v (((GeneralLinearGroup.det (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype k0))⁻¹ :
          (v.adicCompletion K)ˣ) : v.adicCompletion K) ≤ 1 := by
        rw [ArtinGaloisProofs.e_tw.det_map', ← map_inv]
        exact ((GeneralLinearGroup.det k0)⁻¹).val.2
      rw [Units.val_inv_eq_inv_val, map_inv₀] at h2
      exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Units.ne_zero _)))).1 h2
  refine ⟨by simp, hK, fun π hπ i hi g => ?_⟩
  rw [ArtinGaloisProofs.e_tw.hecke_one hK, hv]
  interval_cases i
  · have e : GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal (n := 1) 0 π) = 1 := Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal])
    simp [e, Multiset.esymm]
  · rw [ArtinGaloisProofs.e_tw.det_diagonal_embedding]
    have e : idv η v π = idv η v ϖ := by
      have := h (π * ϖ⁻¹) (by
        rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hπ, hϖ]
        exact mul_inv_cancel₀ WithZero.exp_ne_zero)
      rwa [map_mul, map_inv, mul_inv_eq_one] at this
    rw [e]
    simp [Multiset.esymm, Multiset.powersetCard_one]

theorem frob_val {v : RamanujanSelberg.Pl K} {P : Ideal Zb} (h : Lies P v) (f : Gal K) (hf : IsFrob K P f)
    (hη : IsOpen (η.ker : Set (Gal K)))
    (hu : ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = 1 → idv η v u = 1)
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) : idv η v ϖ = η f⁻¹ := by
  obtain ⟨hm, ho⟩ := h
  let w : WeilDeligneTheory.WW K P := ⟨f, WeilDeligneTheory.mem_weilGroup_of_isFrob hf⟩
  have h1 := localIdeleCharacter_reciprocity (η := η) hη hm ho w f rfl
  have hv : Valued.v ((WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hm, ho⟩ w : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      WithZero.exp (1 : ℤ) := by
    refine (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨K, inferInstance, v, P, hm, ho⟩ w).trans ?_
    exact congrArg WithZero.exp (WeilDeligneTheory.deg_frob hf)
  have h2 := hu (ϖ * WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hm, ho⟩ w) (by
    rw [Units.val_mul, map_mul, hϖ, hv, ← WithZero.exp_add]; rfl)
  rw [map_mul, h1, mul_eq_one_iff_eq_inv] at h2
  rw [h2, map_inv]

end ArtinGaloisProofs.F8B_tw
