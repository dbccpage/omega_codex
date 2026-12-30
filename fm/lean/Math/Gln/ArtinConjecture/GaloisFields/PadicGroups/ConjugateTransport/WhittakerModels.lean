import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.CompletionIsomorphism
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.UniformPureSystems
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateCompletionIso

section iso
variable {x : LocalCorrespondence.LF}

def IsIsomorphicIrrep {r : ℕ} (σ σ' : LocalCorrespondence.Irr x r) : Prop :=
  ∃ T : σ.V ≃ₗ[ℂ] σ'.V, ∀ g a, T (σ.π g a) = σ'.π g (T a)

theorem isIsomorphicIrrep_symm {r : ℕ} {σ σ' : LocalCorrespondence.Irr x r} (h : IsIsomorphicIrrep σ σ') : IsIsomorphicIrrep σ' σ := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T.symm, fun g a => ?_⟩
  apply T.injective
  rw [hT, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem whittaker_subset_of_isIsomorphicIrrep {r : ℕ} {σ σ' : LocalCorrespondence.Irr x r} (h : IsIsomorphicIrrep σ σ') (ψ : AddChar x.K Circle) : σ.Wh ψ ⊆ σ'.Wh ψ := by
  obtain ⟨T, hT⟩ := h
  rintro W ⟨Λ, a, hΛ, rfl⟩
  refine ⟨Λ.comp T.symm.toLinearMap, T a, fun u hu hd b => ?_, ?_⟩
  · have e1 : T.symm (σ'.π u b) = σ.π u (T.symm b) := by
      apply T.injective; rw [hT, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e1]
    exact hΛ u hu hd _
  · funext g
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hT, LinearEquiv.symm_apply_apply]

theorem whittaker_eq_of_isIsomorphicIrrep {r : ℕ} {σ σ' : LocalCorrespondence.Irr x r} (h : IsIsomorphicIrrep σ σ') (ψ : AddChar x.K Circle) : σ.Wh ψ = σ'.Wh ψ :=
  (whittaker_subset_of_isIsomorphicIrrep h ψ).antisymm (whittaker_subset_of_isIsomorphicIrrep (isIsomorphicIrrep_symm h) ψ)

theorem cc_of {r : ℕ} {σ σ' : LocalCorrespondence.Irr x r} (h : IsIsomorphicIrrep σ σ') {ω : x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω) : σ'.IsCentralCharacter ω := by
  obtain ⟨T, hT⟩ := h
  intro z a
  have := hT (RamanujanSelberg.blockScalarDiagonal r z) (T.symm a)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [← this, hω, map_smul, LinearEquiv.apply_symm_apply]

theorem le_imp (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (τ τ' : LocalCorrespondence.Irr x m) (hT : IsIsomorphicIrrep τ τ') {P Pd ε : ℂ → ℂ}
    (h : LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε) : LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ' P Pd ε := by
  intro ω hω
  obtain ⟨h1, h2⟩ := h ω (cc_of (isIsomorphicIrrep_symm hT) hω)
  have hw : τ.Wh D.ψ⁻¹ = τ'.Wh D.ψ⁻¹ := whittaker_eq_of_isIsomorphicIrrep hT _
  refine ⟨fun hmn => by rw [← hw]; exact h1 hmn, fun k hn hm => ?_⟩
  have hw' : (hm ▸ τ : LocalCorrespondence.Irr x (k + 1)).Wh D.ψ⁻¹ = (hm ▸ τ' : LocalCorrespondence.Irr x (k + 1)).Wh D.ψ⁻¹ := by
    subst hm; exact hw
  rw [← hw']
  exact h2 k hn hm

theorem gam_eq (D : LocalCorrespondence.Ms x) {m r : ℕ} (τ : LocalCorrespondence.Irr x m) (σ σ' : LocalCorrespondence.Irr x r) (hT : IsIsomorphicIrrep σ σ') (s : ℂ) :
    ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ s = ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ' s := by
  have : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ = LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' := by
    funext P Pd ε
    exact propext ⟨le_imp D τ σ σ' hT, le_imp D τ σ' σ (isIsomorphicIrrep_symm hT)⟩
  let f : ((ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop) → ℂ := fun L =>
    if h : ∃ P Pd ε : ℂ → ℂ, L P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε then
      h.choose_spec.choose_spec.choose s * h.choose s / h.choose_spec.choose (1 - s) else 0
  show f (LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ) = f (LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ')
  rw [this]

theorem irr_comp {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (f : H →* G) (hf : Function.Surjective f) (hρ : ρ.IsIrreducible) : Representation.IsIrreducible (ρ.comp f) := by
  let o : Subrepresentation (ρ.comp f) ≃o Subrepresentation ρ :=
    { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
        obtain ⟨h, rfl⟩ := hf g
        exact S.apply_mem_toSubmodule h hv⟩
      invFun := fun S => ⟨S.toSubmodule, fun h v hv => S.apply_mem_toSubmodule (f h) hv⟩
      left_inv := fun S => rfl
      right_inv := fun S => rfl
      map_rel_iff' := Iff.rfl }
  exact o.isSimpleOrder
end iso

section tr
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

abbrev mS (w : RamanujanSelberg.Pl k) (r : ℕ) : (LocalCorrespondence.lf w).G r →* (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).G r :=
  Matrix.GeneralLinearGroup.map (E w).symm.toRingHom
abbrev mE (w : RamanujanSelberg.Pl k) (r : ℕ) : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).G r →* (LocalCorrespondence.lf w).G r :=
  Matrix.GeneralLinearGroup.map (E w).toRingHom

theorem mS_mE_eq_self (w : RamanujanSelberg.Pl k) (r : ℕ) (g : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).G r) : mS w r (mE w r g) = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (E w).symm (E w (g.val i j)) = g.val i j
  exact (E w).symm_apply_apply _

theorem mE_mS_eq_self (w : RamanujanSelberg.Pl k) (r : ℕ) (g : (LocalCorrespondence.lf w).G r) : mE w r (mS w r g) = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (E w) ((E w).symm (g.val i j)) = g.val i j
  exact (E w).apply_symm_apply _

theorem mS_surjective (w : RamanujanSelberg.Pl k) (r : ℕ) : Function.Surjective (mS w r) := fun g => ⟨mE w r g, mS_mE_eq_self w r g⟩

theorem continuous_conjPlaceMap (w : RamanujanSelberg.Pl k) (r : ℕ) : Continuous (mS w r) := by
  apply Continuous.units_map
  exact continuous_id.matrix_map (E_symm_cont w)

def tr (w : RamanujanSelberg.Pl k) {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) r) : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r where
  V := σb.V
  π := σb.π.comp (mS w r)
  smooth a := (σb.smooth a).preimage (continuous_conjPlaceMap w r)
  irr := irr_comp σb.π (mS w r) (mS_surjective w r) σb.irr

theorem tr_pi (w : RamanujanSelberg.Pl k) {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) r) (g : (LocalCorrespondence.lf w).G r) (a : σb.V) :
    (tr w σb).π g a = σb.π (mS w r g) a := rfl

theorem trp_self_tr (w : RamanujanSelberg.Pl k) {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) r) :
    ArtinGalois.AutomorphicHeckeAnalysis.L8.IsConjugateTransport₂ σb (tr w σb) := by
  refine ⟨E w, LinearEquiv.refl ℂ _, E_cont w, E_alg w, fun g y => ?_⟩
  change σb.π g y = σb.π (mS w r (mE w r g)) y
  rw [mS_mE_eq_self]

theorem tr_generic (w : RamanujanSelberg.Pl k) {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) r) (h : σb.Generic) :
    (tr w σb).Generic := by
  intro ψ hψ h1
  let ψ' : AddChar (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).K Circle := ψ.compAddMonoidHom (E w).toAddMonoidHom
  have hψ' : Continuous ψ' := hψ.comp (E_cont w)
  have h1' : ψ' ≠ 1 := by
    intro hc
    apply h1
    refine DFunLike.ext _ _ fun b => ?_
    have := congrArg (fun χ : AddChar _ Circle => χ ((E w).symm b)) hc
    simp only [ψ', AddChar.compAddMonoidHom_apply, AddChar.one_apply] at this
    rw [AddChar.one_apply]
    simpa using this
  obtain ⟨W, ⟨Λ, a, hΛ, rfl⟩, hW⟩ := h ψ' hψ' h1'
  refine ⟨fun g => Λ ((tr w σb).π g a), ⟨Λ, a, fun u hu hd (b : σb.V) => ?_, rfl⟩, ?_⟩
  · change Λ (σb.π (mS w r u) b) = _
    have hu' : (mS w r u).val.BlockTriangular id := fun i j hij => by
      change (E w).symm (u.val i j) = 0
      rw [hu hij, map_zero]
    have hd' : ∀ i, (mS w r u).val i i = 1 := fun i => by
      change (E w).symm (u.val i i) = 1
      rw [hd i, map_one]
    rw [hΛ _ hu' hd' b]
    have hs : ψ' (∑ i, ∑ j, if i.val + 1 = j.val then (mS w r u).val i j else 0) =
        ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) := by
      change ψ (E w (∑ i, ∑ j, if i.val + 1 = j.val then (E w).symm (u.val i j) else 0)) = _
      congr 1
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hs]
    rfl
  · intro hc
    apply hW
    funext g
    have := congrFun hc (mE w r g)
    change Λ (σb.π (mS w r (mE w r g)) a) = 0 at this
    rwa [mS_mE_eq_self] at this

theorem isIsomorphicIrrep_transport (w : RamanujanSelberg.Pl k) {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r)
    (h : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsConjugateTransport₂ σb σ₂) : IsIsomorphicIrrep (tr w σb) σ₂ := by
  obtain ⟨e, T, he, ha, hT⟩ := h
  have hee : ∀ z, e z = E w z := E_uniq w e he ha
  refine ⟨T, fun g (a : σb.V) => ?_⟩
  change T (σb.π (mS w r g) a) = _
  rw [hT]
  have hg : Matrix.GeneralLinearGroup.map e.toRingHom (mS w r g) = g := Units.ext (Matrix.ext fun i j => by
    change e ((E w).symm (g.val i j)) = g.val i j
    rw [hee, RingEquiv.apply_symm_apply])
  rw [hg]
  rfl
end tr
end ArtinGaloisProofs.ConjugateCompletionIso
