import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
open UnitarySimilitudeShimura.FromSplitPrimes (completionNorm pk placeBelow_le_placeBelow)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace HilbertGaloisRepresentation.A

theorem unramifiedCM_of_unramified {k : Fld} [NumberField k] [IsCMField k] (h : UnitarySimilitudeShimura.Unr k) : AutomorphicTensorProduct.IsUnramifiedCMField k := by
  refine (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le k).2 fun P hP g hg => ?_
  by_contra hk
  obtain ⟨hI, hF⟩ := Subgroup.mem_inf.1 hg
  let u : HeightOneSpectrum (𝓞 k) := (pk k P hP).v
  have hc : ∀ a : 𝓞 k, IsCMField.ringOfIntegersComplexConj k a - a ∈ u.asIdeal := fun a => by
    have e : algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k a) = g • algebraMap (𝓞 k) Zb a := by
      apply NumberField.RingOfIntegers.ext
      rw [coe_smul, coe_alg, coe_alg, IsCMField.coe_ringOfIntegersComplexConj, AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq k hF hk]
    show algebraMap (𝓞 k) Zb _ ∈ P
    rw [map_sub, e]
    exact CharactersWithLocalConditions.mem_Ine.1 hI _
  have hu : conjPlace k u = u := by
    apply HeightOneSpectrum.ext
    ext x
    show IsCMField.ringOfIntegersComplexConj k x ∈ u.asIdeal ↔ x ∈ u.asIdeal
    rw [show IsCMField.ringOfIntegersComplexConj k x = (IsCMField.ringOfIntegersComplexConj k x - x) + x by ring]
    exact Submodule.add_mem_iff_right _ (hc x)
  obtain ⟨b, hb⟩ := h u hu
  have e : star ((b : k)) - (b : k) = algebraMap (𝓞 k) k (IsCMField.ringOfIntegersComplexConj k b - b) := by
    rw [map_sub, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      IsCMField.coe_ringOfIntegersComplexConj]
    rfl
  rw [e, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff] at hb
  exact hb (hc b)

lemma neg_of_not {δ : Qb} {d : ℕ} (hδ : δ ^ 2 = -(d : Qb)) {g : G} (hg : g ∉ Gal (IntermediateField.adjoin ℚ {δ})) :
    g δ = -δ := by
  have e : (g δ) ^ 2 = δ ^ 2 := by rw [← map_pow, hδ]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · exact absurd (CharactersWithLocalConditions.mem_Gal_adjoin.2 h) hg
  · exact h

theorem dec_of_split {k E₀ : Fld} [NumberField k] [IsCMField k] (hE : ImaginaryQuadratic E₀) (le : E₀ ≤ k) {P : Ideal Zb}
    (hP : P.IsMaximal) (hs : UnitarySimilitudeShimura.SplitE E₀ (k := k) (pk k P hP).v) : Dec P ≤ Gal E₀ := by
  obtain ⟨d, δ, d0, hδ, e⟩ := hE
  obtain ⟨x, hx, hxE, hxc⟩ := hs
  let ψ : k →+* ℂ := Classical.choice inferInstance
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext k ψ
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hck : ∀ y : k, c (y : Qb) = ((IsCMField.complexConj k y : k) : Qb) := fun y => by
    apply φ.injective
    rw [hc, hφ y, hφ, IsCMField.complexEmbedding_complexConj]
  have hcn : c ∉ Gal E₀ := fun hm => by
    have h1 : c δ = δ := CharactersWithLocalConditions.mem_Gal.1 hm δ (e ▸ IntermediateField.mem_adjoin_simple_self ℚ δ)
    have h2 := hc δ
    rw [h1] at h2
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 h2.symm
    have h3 : (φ δ) ^ 2 = -(d : ℂ) := by rw [← map_pow, hδ]; simp
    rw [ht] at h3
    have h4 : (t : ℝ) ^ 2 = -(d : ℝ) := by exact_mod_cast h3
    have : (0 : ℝ) < d := by exact_mod_cast d0
    nlinarith [sq_nonneg t]
  intro g hg
  by_contra hgE
  subst e
  have m : g⁻¹ * c ∈ Gal (IntermediateField.adjoin ℚ {δ}) := CharactersWithLocalConditions.mem_Gal_adjoin.2 (by
    rw [AlgEquiv.mul_apply, neg_of_not hδ hcn, ← neg_of_not hδ hgE]
    exact AlgEquiv.symm_apply_apply g δ)
  have cx : c ((x : k) : Qb) = g ((x : k) : Qb) := by
    have h1 := CharactersWithLocalConditions.mem_Gal.1 m _ hxE
    rw [AlgEquiv.mul_apply] at h1
    calc c ((x : k) : Qb) = g (g⁻¹ (c ((x : k) : Qb))) := (AlgEquiv.apply_symm_apply g _).symm
      _ = g ((x : k) : Qb) := by rw [h1]
  apply hxc
  show algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k x) ∈ P
  have e1 : algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k x) = g • algebraMap (𝓞 k) Zb x := by
    apply NumberField.RingOfIntegers.ext
    rw [coe_smul, coe_alg, coe_alg, IsCMField.coe_ringOfIntegersComplexConj, ← cx, hck]
  rw [e1, ← CharactersWithLocalConditions.mem_Dec.1 hg]
  exact Ideal.smul_mem_pointwise_smul _ _ _ hx

theorem completionNorm_trans {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k''] (h : k ≤ k') (h' : k' ≤ k'')
    {P : Ideal Zb} (hP : P.IsMaximal) (u) : completionNorm (h.trans h') hP u = completionNorm h hP (completionNorm h' hP u) := by
  apply Units.ext
  rw [LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (placeBelow_le_placeBelow (h.trans h') hP), LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (placeBelow_le_placeBelow h hP), LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (placeBelow_le_placeBelow h' hP)]
  exact (WeilDeligneTheory.L.localNorm_trans₂ (placeBelow_le_placeBelow h hP) (placeBelow_le_placeBelow h' hP) _).symm

theorem finrank_maximalRealSubfield (K : Fld) [NumberField K] [IsCMField K] :
    letI := (IntermediateField.inclusion (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K)).toRingHom.toAlgebra; Module.finrank (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) K = 2 := by
  letI := (IntermediateField.inclusion (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K)).toRingHom.toAlgebra
  have : IsScalarTower ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) K := IsScalarTower.of_algebraMap_eq fun q => by simp
  have a := Module.finrank_mul_finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) K
  have b := Module.finrank_mul_finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kR K) K
  rw [show Module.finrank (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kR K) K = 2 from
    Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K] at b
  rw [show Module.finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) = Module.finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kR K) from
    (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.realSubfieldEquivImage K).toLinearEquiv.finrank_eq.symm, ← b] at a
  exact mul_left_cancel₀ Module.finrank_pos.ne' a

theorem mkSt (X : QuaternionJacquetLanglands.ExQ) (K E₀ : Fld) [NumberField K] [IsCMField K] (b : UnitarySimilitudeShimura.Base K E₀) (u : UnitarySimilitudeShimura.Unr K) :
    ∃ d : CMQuaternionData, d.K = K ∧ d.E₀ = E₀ ∧ ∀ (F : Fld) [NumberField F] [IsTotallyReal F], F ≤ K → F ≤ d.F := by
  letI := (IntermediateField.inclusion (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K)).toRingHom.toAlgebra
  obtain ⟨Q⟩ := X (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) K (finrank_maximalRealSubfield K) u
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists K
  exact ⟨CMQuaternionData.mk (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) K E₀ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K) (finrank_maximalRealSubfield K) b u C Q, rfl, rfl, fun F _ _ h => AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal K h⟩

def Ind (n : ℕ) : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (P : Ideal Zb) (hP : P.IsMaximal)
  (H : Subgroup (pk k P hP).Kˣ), UnitarySimilitudeShimura.Base k E₀ → AutomorphicTensorProduct.IsUnramifiedCMField k → Dec P ≤ Gal E₀ → IsOpen (H : Set (pk k P hP).Kˣ) →
  H.index = n → n ≠ 0 → ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (h : k ≤ k'), UnitarySimilitudeShimura.Base k' E₀ ∧
    AutomorphicTensorProduct.IsUnramifiedCMField k' ∧ (∀ g : (pk k P hP).W, weilReciprocityMap (pk k P hP) g ∈ H → (g : G) ∈ Gal k') ∧ ∀ u, completionNorm h hP u ∈ H

theorem ind_step (F : AutomorphicTensorProduct.Fl) (n : ℕ) (IH : ∀ m < n, Ind m) : Ind n := by
  intro k E₀ _ _ P hP H b u hD oH iH hn
  by_cases ht : H = ⊤
  · subst ht
    exact ⟨k, inferInstance, inferInstance, le_rfl, b, u, fun g _ => ((WeilGroupRankOne.weil.le _).2 g.2).2,
      fun _ => Subgroup.mem_top _⟩
  obtain ⟨d, η₁, hd, cη, ne, pw, hle⟩ := UnitarySimilitudeShimura.FromSplitPrimes.exists_eta H oH (iH ▸ hn) ht
  let v : AutomorphicTensorProduct.Pl k := (pk k P hP).v
  have sp : AutomorphicTensorProduct.Split v := by
    obtain ⟨x, h1, -, h2⟩ := UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec b.iq b.le hP hD
    intro e
    rw [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at e
    exact h2 (e ▸ h1)
  let η₀ : ∀ v' : AutomorphicTensorProduct.Pl k, BaseChangeAndInduction.Chr (ptV k v') := Function.update (fun _ => 1) v η₁
  have e0 : η₀ v = η₁ := Function.update_self _ _ _
  obtain ⟨k', nk, ck, t, σ, ξ₁, C, ok, -, loc⟩ := F.a21 k d k {v} η₀ u hd inferInstance
    ⟨le_rfl, fun g hg h' hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ (fun v' hv' => by
      obtain rfl := Finset.mem_singleton.1 hv'
      exact ⟨e0 ▸ cη, e0 ▸ pw, fun _ => ⟨sp, fun h => sp (Finset.mem_singleton.1 h)⟩⟩)
  have PL := F.places k k' d t σ ξ₁ C hd
  have el : ξ₁.loc v = η₁ := (loc v (by simp)).trans e0
  let w : AutomorphicTensorProduct.Pl k' := (pk k' P hP).v
  have ew : AutomorphicTensorProduct.und C.le w = v := UnitarySimilitudeShimura.FromSplitPrimes.und_pk_eq C.le hP
  have rng : (completionNorm C.le hP).range = η₁.ker := by
    ext a
    have key := AutomorphicTensorProduct.mem_ker_iff C hd v w ew a
    rw [el] at key
    exact ⟨fun ⟨b, hb⟩ => key.2 ⟨b, hb.symm⟩, fun hh => by obtain ⟨b, hb⟩ := key.1 hh; exact ⟨b, hb.symm⟩⟩
  obtain ⟨lt, ne0⟩ := UnitarySimilitudeShimura.FromSplitPrimes.index_comap_lt_and_ne_zero H η₁.ker (completionNorm C.le hP) rng hle (fun e => ne (MonoidHom.ext fun a => by
    have : a ∈ η₁.ker := e ▸ Subgroup.mem_top a
    exact this)) (iH ▸ hn)
  obtain ⟨k'', n'', c'', h', b', u', hg', hn'⟩ := IH _ (iH ▸ lt) k' E₀ P hP (H.comap (completionNorm C.le hP))
    ⟨b.iq, b.le.trans C.le, by obtain ⟨m, x, a, c, d⟩ := b.rq; exact ⟨m, x, a, C.le c, d⟩, b.two⟩ ok.1 hD (oH.preimage (LocalCoefficients.BaseChangeRankOne.continuous_nmP (placeBelow_le_placeBelow C.le hP))) rfl ne0
  refine ⟨k'', n'', c'', C.le.trans h', b', u', fun g hm => ?_, fun x => by rw [completionNorm_trans C.le h' hP]; exact hn' x⟩
  have m := UnitarySimilitudeShimura.FromSplitPrimes.mem_of_loc C hP g ((congrArg (fun f : BaseChangeAndInduction.Chr (ptV k v) => f _) el).trans (hle hm))
  have hD' := (WeilGroupRankOne.weil.le _).2 g.2
  let g' : (pk k' P hP).W := ⟨g, (E.memW (placeBelow_le_placeBelow C.le hP)).2 ⟨g.2, hD'.1, m⟩⟩
  have rn : completionNorm C.le hP (weilReciprocityMap (pk k' P hP) g') = weilReciprocityMap (pk k P hP) g := BaseChangeAndInduction.SupportCharacterSeparation.localNorm_reciprocity (placeBelow_le_placeBelow C.le hP) g' g.2
  exact hg' g' (show completionNorm C.le hP _ ∈ H by rw [rn]; exact hm)

theorem ind_all (F : AutomorphicTensorProduct.Fl) (n : ℕ) : Ind n := Nat.strong_induction_on n fun n IH => ind_step F n IH

theorem fld (F : AutomorphicTensorProduct.Fl) (Q : UnitarySimilitudeShimura.StQ) (X : QuaternionJacquetLanglands.ExQ) : ClassFieldCompletionExtension := by
  intro d l P hP H hl sl oH hi
  have := hP
  obtain ⟨p, pp, pP⟩ := CharactersWithLocalConditions.exists_prime_under P
  obtain ⟨E₁, k₁, n₁, c₁, s, σ, η, c, b₁, u₁, hR⟩ :=
    Q d.K d.E₀ {p, l} d.base (unramifiedCM_of_unramified d.unr) (fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact pp
      · rw [Finset.mem_singleton.1 hq]; exact hl)
  have hp := hR p (by simp)
  have hl' := hR l (by simp)
  have D1 : ∀ (P' : Ideal Zb) (hP' : P'.IsMaximal) (q : ℕ), (q : Zb) ∈ P' → (∀ w : AutomorphicTensorProduct.Pl k₁,
      (q : 𝓞 k₁) ∈ w.asIdeal → UnitarySimilitudeShimura.SplitE E₁ w) → Dec P' ≤ Gal E₁ := fun P' hP' q hq hs =>
    dec_of_split b₁.iq b₁.le hP' (hs _ ((UnitarySimilitudeShimura.FromSplitPrimes.natCast_mem_placeBelow_iff hP').2 hq))
  let H₁ := H.comap (completionNorm c.le hP)
  have o₁ : IsOpen (H₁ : Set (pk k₁ P hP).Kˣ) := oH.preimage (LocalCoefficients.BaseChangeRankOne.continuous_nmP (placeBelow_le_placeBelow c.le hP))
  have i₁ : H₁.index ≠ 0 := by
    rw [Subgroup.index_comap]
    exact fun z => hi (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.relIndex_dvd_index_of_normal _ _))
  obtain ⟨k₂, n₂, c₂, h₂, b₂, u₂, hg₂, hn₂⟩ := ind_all F _ k₁ E₁ P hP H₁ b₁ u₁ (D1 P hP p pP hp.2.1) o₁ rfl i₁
  obtain ⟨d', eK, eE, eF⟩ := mkSt X k₂ E₁ b₂ (UnitarySimilitudeShimura.unr_of u₂)
  subst eK eE
  refine ⟨d', c.le.trans h₂, eF d.F (d.le.trans (c.le.trans h₂)), fun P' hP' hlP' => D1 P' hP' l hlP' hl'.2.1,
    D1 P hP p pP hp.2.1, fun g hm => ?_, fun x => by rw [completionNorm_trans c.le h₂ hP]; exact hn₂ x⟩
  have hD' := (WeilGroupRankOne.weil.le _).2 g.2
  have m : (g : G) ∈ Gal k₁ := hp.2.2 P hP pP ⟨hD'.1, hD'.2⟩
  let g' : (pk k₁ P hP).W := ⟨g, (E.memW (placeBelow_le_placeBelow c.le hP)).2 ⟨g.2, hD'.1, m⟩⟩
  have rn : completionNorm c.le hP (weilReciprocityMap (pk k₁ P hP) g') = weilReciprocityMap (pk d.K P hP) g := BaseChangeAndInduction.SupportCharacterSeparation.localNorm_reciprocity (placeBelow_le_placeBelow c.le hP) g' g.2
  exact hg₂ g' (show completionNorm c.le hP _ ∈ H by rw [rn]; exact hm)

end HilbertGaloisRepresentation.A
