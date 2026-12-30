import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzUniqueness
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

theorem levelOf_finite (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace)
    (hS : IsFinitePlaceSet K.fixingSubgroup S) : (ArtinAllFieldsProofs.Z.G.levelOf K S).Finite := by
  have e : ArtinAllFieldsProofs.Z.G.levelOf K S = ArtinSoluble.C.Zeta.pl K '' S := by
    ext w
    simp only [ArtinAllFieldsProofs.Z.G.levelOf, Set.mem_ofPred_eq, Set.mem_image]
    exact exists_congr fun v => and_congr_right fun _ =>
      ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h, fun h => congrArg HeightOneSpectrum.asIdeal h⟩
  rw [e]
  exact ArtinSoluble.C.Zeta.ArtinReciprocity.finite_place_image_of_finite_char K hS.finite

def unitsHom (K : IntermediateField ℚ Qb) {S : Set QPlace} {χ : GQ → ℂ_[p]} (h : IsChar K.fixingSubgroup S χ) :
    K.fixingSubgroup →* ℂ_[p]ˣ :=
  ({ toFun := fun g => χ g
     map_one' := h.one
     map_mul' := fun a b => h.mul a a.2 b b.2 } : K.fixingSubgroup →* ℂ_[p]).toHomUnits

theorem unitsHom_coe (K : IntermediateField ℚ Qb) {S : Set QPlace} {χ : GQ → ℂ_[p]}
    (h : IsChar K.fixingSubgroup S χ) (g : K.fixingSubgroup) : (unitsHom K h g : ℂ_[p]) = χ g := rfl

theorem galKer_le_ker (K : IntermediateField ℚ Qb) [NumberField K] {S : Set QPlace} {χ : GQ → ℂ_[p]}
    (h : IsChar K.fixingSubgroup S χ) : ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S) ≤ (unitsHom K h).ker := by
  have hc : IsClosed ((unitsHom K h).ker : Set K.fixingSubgroup) := by
    have e : ((unitsHom K h).ker : Set K.fixingSubgroup) = (fun g : K.fixingSubgroup => χ g) ⁻¹' {1} := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff, Units.ext_iff,
        unitsHom_coe, Units.val_one]
    rw [e]
    exact isClosed_singleton.preimage h.cont.domRestrict
  refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) hc
  · exact Abelianization.commutator_subset_ker _
  · refine Subgroup.normalClosure_le_normal ?_
    rintro g ⟨v, hv, hg⟩
    have hvS : v ∉ S := fun hm => hv (ArtinSoluble.C.Zeta.pl K v) ⟨v, hm, rfl⟩ rfl
    exact MonoidHom.mem_ker.2 (Units.ext ((unitsHom_coe K h g).trans (h.unr v hvS g g.2 hg)))

theorem eq_of_pull (K : IntermediateField ℚ Qb) [NumberField K] {S : Set QPlace} {χ χ' : GQ → ℂ_[p]}
    (h : IsChar K.fixingSubgroup S χ) (h' : IsChar K.fixingSubgroup S χ')
    (rec : ArtinAllFieldsProofs.Z.Gal K (ArtinAllFieldsProofs.Z.G.levelOf K S) ≃* (K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S)))
    (e : ∀ g, ArtinAllFieldsProofs.Z.G.pull rec χ g = ArtinAllFieldsProofs.Z.G.pull rec χ' g) : ∀ x ∈ K.fixingSubgroup, χ x = χ' x := by
  intro x hx
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S)) ⟨x, hx⟩
  have key : ∀ (ψ : GQ → ℂ_[p]), IsChar K.fixingSubgroup S ψ →
      ArtinAllFieldsProofs.Z.G.pull rec ψ (rec.symm (QuotientGroup.mk ⟨x, hx⟩)) = ψ x := by
    intro ψ hψ
    have hk1 : ψ ((k : K.fixingSubgroup) : GQ) = 1 := by
      have := galKer_le_ker K hψ k.2
      rw [MonoidHom.mem_ker, Units.ext_iff, unitsHom_coe] at this
      exact this
    unfold ArtinAllFieldsProofs.Z.G.pull
    rw [MulEquiv.apply_symm_apply, hk, Subgroup.coe_mul, hψ.mul x hx _ (k : K.fixingSubgroup).2, hk1, mul_one]
  rw [← key χ h, ← key χ' h', e]

theorem cont_of_read (K : IntermediateField ℚ Qb) [NumberField K] {S : Set QPlace} {χ' : GQ → ℂ_[p]}
    (h : IsChar K.fixingSubgroup S χ')
    (rec : ArtinAllFieldsProofs.Z.Gal K (ArtinAllFieldsProofs.Z.G.levelOf K S) ≃* (K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S)))
    (hr : Continuous rec) {χ : ArtinAllFieldsProofs.Z.Gal K (ArtinAllFieldsProofs.Z.G.levelOf K S) →* ℂ_[p]ˣ}
    (e : ∀ g, (χ g : ℂ_[p]) = ArtinAllFieldsProofs.Z.G.pull rec χ' g) : ArtinAllFieldsProofs.Z.Cont χ := by
  have hF : Continuous fun q : K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S) => χ' (q.out : GQ) := by
    refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    have : (fun q : K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S) => χ' (q.out : GQ)) ∘ QuotientGroup.mk
        = fun x : K.fixingSubgroup => χ' x := by
      funext x
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S)) x
      have := galKer_le_ker K h k.2
      rw [MonoidHom.mem_ker, Units.ext_iff, unitsHom_coe] at this
      rw [Function.comp_apply, hk, Subgroup.coe_mul, h.mul x x.2 _ (k : K.fixingSubgroup).2, this, Units.val_one, mul_one]
    rw [this]
    exact continuousOn_iff_continuous_domRestrict.1 h.cont
  have : (fun g => (χ g : ℂ_[p])) = (fun q : K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S) =>
      χ' (q.out : GQ)) ∘ rec := funext e
  unfold ArtinAllFieldsProofs.Z.Cont
  rw [this]
  exact hF.comp hr

theorem congr_of_bound {G : Subgroup GQ} {S : Set QPlace} {θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (hb : ∀ f, IsFn G S f → ∀ r : ℝ, (∀ g ∈ G, ‖f g‖ ≤ r) → ‖θ f‖ ≤ r)
    {f f' : GQ → ℂ_[p]} (e : ∀ g ∈ G, f g = f' g) : θ f = θ f' := by
  have z : ∀ g ∈ G, (f - f') g = 0 := fun g hg => by rw [Pi.sub_apply, e g hg, sub_self]
  have hfn : IsFn G S (f - f') :=
    ⟨continuousOn_const.congr z,
      fun g hg a ha b hb => by rw [z _ (G.mul_mem hg (G.mul_mem ha hb)), z _ (G.mul_mem hg (G.mul_mem hb ha))],
      fun v _ g hg i hi _ => by rw [z _ (G.mul_mem hg hi), z _ hg]⟩
  have h0 := hb _ hfn 0 fun g hg => by rw [z g hg, norm_zero]
  rw [map_sub] at h0
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))

theorem agree (B : Base p) {π : Form} {S : Set QPlace} {θ θ' : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (hθ : B.IsKatz false π S (B.P false) θ) (hθ' : B.IsKatz false π S (B.P false) θ')
    {χ' χ'' : GQ → ℂ_[p]} {π' : Form} (hc : IsChar π.G S χ'') (ht : π.IsTwist B.ι χ'' π')
    (hcr : π'.Critical (B.type false)) (e : ∀ g ∈ π.G, χ' g = χ'' g) : θ χ' = θ' χ' := by
  rw [congr_of_bound hθ.bound e, congr_of_bound hθ'.bound e,
    (hθ.val χ'' π' hc ht hcr).2, (hθ'.val χ'' π' hc ht hcr).2]

theorem hSUnique_of : ArtinAllFieldsProofs.Z.G.KatzMeasureUnique (p := p) := by
  intro hE hNFE hSet hU hD B hB hC hT π S h1 h2 h3 θ hθ f hf
  have hK : B.IsKatz false π S (B.P false) (B.katz false π S) :=
    Classical.epsilon_spec (hE B hB hC hT π S h1 h2 h3)
  have : NumberField (ArtinAllFieldsProofs.Z.G.fieldE B) := hNFE B
  obtain ⟨hle, hcx⟩ := hSet B π.K h2
  obtain ⟨rec, hrec⟩ := hC.1 π.K hcx _ (levelOf_finite π.K S h3.finS)
  refine hD B hB π S h1 h2 h3 hle rec hrec θ (B.katz false π S) hθ.bound hK.bound ?_ f hf
  intro χ' χ hχ' hread hcrit
  obtain ⟨k, hk⟩ := hcrit
  have hcont : ArtinAllFieldsProofs.Z.Cont χ := cont_of_read π.K hχ' rec hrec.1 hread
  obtain ⟨χ'', π', hc, hr, ht, hcr⟩ := hU B hB π S h1 h2 h3 hle rec hrec χ hcont k hk
  exact agree B hθ hK hc ht hcr (eq_of_pull π.K hχ' hc rec fun g => by rw [← hread g, hr g])

end ArtinAllFieldsLemmas.KatzUniqueness

open ArtinSoluble ArtinSoluble.Z in
theorem ArtinAllFieldsProofs.Z.G.hSUniqueAll_holds : ArtinAllFieldsProofs.Z.G.KatzMeasureUniqueAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.KatzMeasureUniqueAllPrimes
  intro p _
  exact ArtinAllFieldsLemmas.KatzUniqueness.hSUnique_of
