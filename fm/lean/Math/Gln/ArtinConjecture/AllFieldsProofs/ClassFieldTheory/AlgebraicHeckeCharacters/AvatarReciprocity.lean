import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Uniqueness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinAllFieldsLemmas.ReciprocityAvatarPullback
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.Z.PadicHeckeCharacter
open ArtinSoluble.C.Zeta (pl grp)

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K]

theorem pull_eq {S : Set QPlace} {χ : GQ → ℂ_[p]} (h : IsChar K.fixingSubgroup S χ)
    (rec : ArtinAllFieldsProofs.Z.Gal K (ArtinAllFieldsProofs.Z.G.levelOf K S) ≃* (K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S)))
    {g : ArtinAllFieldsProofs.Z.Gal K (ArtinAllFieldsProofs.Z.G.levelOf K S)} {x : K.fixingSubgroup} (e : rec g = QuotientGroup.mk x) :
    ArtinAllFieldsProofs.Z.G.pull rec χ g = χ x := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S)) x
  have hk1 := ArtinAllFieldsLemmas.KatzUniqueness.galKer_le_ker K h k.2
  rw [MonoidHom.mem_ker, Units.ext_iff, ArtinAllFieldsLemmas.KatzUniqueness.unitsHom_coe] at hk1
  unfold ArtinAllFieldsProofs.Z.G.pull
  rw [e, hk, Subgroup.coe_mul, h.mul x x.2 _ (k : K.fixingSubgroup).2, hk1, Units.val_one, mul_one]

theorem isUniformiser_localIdele_of_norm (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (x : (AdelicSymplecticBasics.Fv K w)ˣ) (hx : ‖x.val‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹) :
    ArtinAllFieldsProofs.Z.IsUnif K w (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x).2 := by
  refine ⟨?_, fun w' ne => ?_⟩
  · show Valued.v (Function.update (fun u => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) u) w x.val w) = _
    rw [Function.update_self]
    have hb := HeightOneSpectrum.one_lt_absNorm_nnreal w
    rw [FinitePlace.norm_def] at hx
    apply (WithZeroMulInt.toNNReal_strictMono hb).injective
    apply NNReal.coe_injective
    refine hx.trans ?_
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero, WithZero.unzero_coe, toAdd_ofAdd, zpow_neg_one]
    simp [LocalCorrespondence.LF.q]
  · show Function.update (fun u => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) u) w x.val w' = _
    rw [Function.update_of_ne ne]
    rfl

theorem main : ArtinAllFieldsProofs.Z.G.AvatarOfReciprocity (p := p) := by
  intro ι K _ S hS rec hrec η a ha χ' hχ' hval
  obtain ⟨ψ, b⟩ := exists_padicAvatar ι ha
  refine b.congr (eq_of_frob b.char.cont hχ'.cont ?_)
  filter_upwards [(eventually_ne_atTop p).comap QPlace.char, tendsto_place_cofinite₃.eventually (BaseChangeAndInduction.eta_unr_ae η),
    tendsto_place_cofinite₃.eventually (ArtinAllFieldsLemmas.KatzUniqueness.levelOf_finite K S hS).compl_mem_cofinite] with v hv u hw φ f
  obtain ⟨m, n⟩ := frob_recip f
  have hy := isUniformiser_localIdele_of_norm (pl K v) _ n
  have hp : (p : 𝓞 K) ∉ (pl K v).asIdeal := fun h => hv (QPlace.char_eq_of_mem Fact.out (by
    have h' : algebraMap (𝓞 K) AlgebraicIntegers₃ p ∈ v.ideal := h
    rwa [map_natCast] at h'))
  have e := (pull_eq hχ' rec (hrec.2.2 (pl K v) hw _ hy v φ f rfl)).symm.trans (hval _ hw hp _ hy)
  refine (b.loc v hv ⟨φ, m⟩).trans ?_
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
  exact e.symm

end ArtinAllFieldsLemmas.ReciprocityAvatarPullback

theorem ArtinAllFieldsProofs.Z.G.avatarOfReciprocityAllPrimes_holds : ArtinAllFieldsProofs.Z.G.AvatarOfReciprocityAllPrimes := by
  intro p _
  exact ArtinAllFieldsLemmas.ReciprocityAvatarPullback.main
