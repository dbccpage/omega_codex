import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.IdeleCharacterExtension
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
open scoped NumberField Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev afH plE completionTransportEquiv localIdeleEmbedding₂ cjI finiteAdeleNorm₂ nmI incl)
open LocalCoefficients.BaseChangeRankOne (IsUnramifiedLocalChar heckeCharCompNorm)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.IdeleCharacterExtension₃
section
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem inc_finiteAdeleNorm_eq_mul_cu (hd : Module.finrank F L = 2) (x : (FiniteAdeles₄ L)ˣ) : inc F L (Units.map (finiteAdeleNorm₂ F) x) = x * cu L x := by
  have : Algebra.IsQuadraticExtension F L := { finrank_eq_two' := hd }
  let g : L ≃ₐ[F] L := AlgEquiv.ofRingEquiv (f := cc L) QuaternionJacquetLanglands.AdelicConjugation₂.star_alg
  have g1 : g ≠ 1 := fun e => IsCMField.complexConj_ne_one L (AlgEquiv.ext fun y => DFunLike.congr_fun e y)
  have c : Nat.card (L ≃ₐ[F] L) = 2 := (IsGalois.card_aut_eq_finrank F L).trans hd
  have hg : ∀ y, y ∈ Subgroup.zpowers g := fun _ => mem_zpowers_of_prime_card c g1
  have := NonSolubleDescent.CoboundaryLemmas.cc_inc hg x.val
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, c, LocalCoefficients.Lift.cc, Finset.prod_range_succ, Finset.prod_range_one] at this
  exact Units.ext this.symm
theorem key (hd : Module.finrank F L = 2) {ω : Hecke F} (hω : ∀ x, ω.χ (x, 1) = 1) {χ : Hecke L} (h1 : ∀ x, χ.χ (x, 1) = 1)
    (h2 : ∀ t, χ.χ (1, inc F L t) = (ω.χ (1, t))⁻¹) (x : AutomorphicRepresentationsGL.IdeleGroup₃ L) :
    χ.χ x * χ.χ (cjI (cc L) x) * (ω.nm L).χ x = 1 := by
  have := h2 (Units.map (finiteAdeleNorm₂ F) x.2)
  rw [inc_finiteAdeleNorm_eq_mul_cu hd, ← AutomorphicRepresentationsGL.relativeIdeleNorm_finite, eq_inv_iff_mul_eq_one] at this
  rw [LocalCoefficients.BaseChangeRankOne.split χ x, LocalCoefficients.BaseChangeRankOne.split χ (cjI _ x), show (ω.nm L).χ x = ω.χ (nmI F x) from rfl, LocalCoefficients.BaseChangeRankOne.split ω, h1, h1, hω,
    one_mul, one_mul, one_mul, ← map_mul, Prod.mk_mul_mk, one_mul]
  exact this
theorem hecke_cjI_unif_eq_loc (χ : Hecke L) (σ : L ≃+* L) {v w : AdelicSymplecticBasics.Pl L} (h : v = plE σ w) (u : IsUnramifiedLocalChar (χ.loc w)) :
    χ.χ (cjI σ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v))) = χ.loc w (SymplecticTransfer.unif w) := by
  subst h
  rw [NonSolubleDescent.SatakeConjugation.conjIdele_localEmbedding₂, ← χ.loc_apply, u.val (k := 1), zpow_one]
  rw [AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport σ w), zpow_neg_one]
  exact (AutomorphicRepresentationsGL.norm_completionTransportEquiv w _).trans (SymplecticTransfer.norm_unif _)
end
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem heckeCharCompNorm_trivial_at_infinity (h : k ≤ k') {ω : Hecke k} (hω : ∀ x, ω.χ (x, 1) = 1) (x) : (heckeCharCompNorm h ω).χ (x, 1) = 1 := by
  let _ := (incl h).toAlgebra
  rw [show (heckeCharCompNorm h ω).χ (x, 1) = ω.χ (nmI k (x, 1)) from rfl, LocalCoefficients.BaseChangeRankOne.split, hω, AutomorphicRepresentationsGL.relativeIdeleNorm_finite, map_one, one_mul]
  exact map_one _
theorem heckeCharCompNorm_comp_loc_unif (h : k ≤ k') (h' : k' ≤ k'') (ω : Hecke k) (w : AutomorphicTensorProduct.Pl k'') (u : IsUnramifiedLocalChar (ω.loc (AutomorphicTensorProduct.und (h.trans h') w))) :
    (heckeCharCompNorm h' (heckeCharCompNorm h ω)).loc w (SymplecticTransfer.unif w) =
      ω.loc (AutomorphicTensorProduct.und (h.trans h') w) (SymplecticTransfer.unif (AutomorphicTensorProduct.und (h.trans h') w)) ^ AutomorphicTensorProduct.fd (h.trans h') w := by
  have e := BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm (h := h') (w := w) rfl (heckeCharCompNorm h ω)
  rw [BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm (BaseChangeAndInduction.placeUnder_trans₂ h h' w).symm, ← BaseChangeAndInduction.characterCompNorm_trans h h' w (BaseChangeAndInduction.placeUnder_trans₂ h h' w).symm] at e
  rw [← BaseChangeAndInduction.inertiaDegree_eq_residueDegree]
  exact (DFunLike.congr_fun e _).trans (LocalCoefficients.BaseChangeRankOne.ur_norm_of_ur (BaseChangeAndInduction.pointUnder_le (h.trans h') w) (c := ω.loc _) u).2
theorem cv_eq_plE [IsCMField k] (w : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.cv w = plE (cc k) w := BaseChangeAndInduction.below_eq.2 rfl
theorem und_conjPlace [IsCMField k'] [IsTotallyReal k] (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') : AutomorphicTensorProduct.und h (AutomorphicTensorProduct.cv w) = AutomorphicTensorProduct.und h w := by
  let _ := (incl h).toAlgebra
  refine (BaseChangeAndInduction.below_comp _ _ w).symm.trans (congrArg (AutomorphicTensorProduct.below · w) (RingHom.ext fun x => QuaternionJacquetLanglands.AdelicConjugation₂.star_alg x))
theorem eventually_cofinite_und (h : k ≤ k') {p : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ v in cofinite, p v) : ∀ᶠ w in cofinite, p (AutomorphicTensorProduct.und h w) :=
  (Set.Finite.biUnion H fun v _ => (BaseChangeAndInduction.ov h v).finite_toSet).subset fun w hw =>
    Set.mem_biUnion (x := AutomorphicTensorProduct.und h w) hw (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
end TotallyRealModularity.IdeleCharacterExtension₃
namespace TotallyRealModularity.G
open TotallyRealModularity.IdeleCharacterExtension₃
theorem existsConjugateTwistingCharacter_holds : ExistsConjugateTwistingCharacter := fun F _ d h ω P hP hF hω hl => by
  have sp : AutomorphicTensorProduct.Split (k := d.K) (placeUnderMaximalIdeal₃ d.K P) := (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.split_iff (k := d.K) P).2 fun g hg =>
    hl ⟨hg.1, Gal_anti (hF.trans (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal d.K d.le)) hg.2⟩
  have e0 : (PolarisedDeformation.pt d.K P hP).v = placeUnderMaximalIdeal₃ d.K P := HeightOneSpectrum.ext rfl
  have un : ∀ w : AutomorphicTensorProduct.Pl d.K, w.under (𝓞 d.F) = AutomorphicTensorProduct.und d.le w := fun w => ((BaseChangeAndInduction.placeUnder_eq_iff_comap₂ (h := d.le) (w := w)).2 rfl).symm
  have hω' := heckeCharCompNorm_trivial_at_infinity hF hω
  obtain ⟨χ, h1, h2, h3⟩ := exists_hecke_extending_inv_unramified d.two (heckeCharCompNorm hF ω) hω' sp (by rw [un, un, und_conjPlace])
  refine ⟨χ, h1, ?_, e0 ▸ h3⟩
  filter_upwards [(plE (cc d.K)).injective.tendsto_cofinite.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae χ), eventually_cofinite_und h (LocalCoefficients.BaseChangeRankOne.unr_ae ω)]
    with w u1 u2
  have := key d.two hω' h1 h2 (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))
  rw [← cv_eq_plE] at u1
  rw [hecke_cjI_unif_eq_loc χ _ ((AutomorphicTensorProduct.conjPlace_conjPlace₂ w).symm.trans (cv_eq_plE _)) u1, ← χ.loc_apply, ← Hecke.loc_apply] at this
  rw [← heckeCharCompNorm_comp_loc_unif hF d.le ω w u2]
  exact this
end TotallyRealModularity.G
