import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.TowerScalarProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedTwists
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
noncomputable section
namespace BaseChangeAndInduction.CharacterScalarProductTower
variable {K K' : Fld} [NumberField K] [NumberField K']
lemma weilChar_compNorm_on_inertia (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) (χ : BaseChangeAndInduction.Chr (pt K P hP)) {g : G}
    (hg : g ∈ Ine P ⊓ Gal K') : WeilDeligneTheory.chQ (pt K' P hP) (BaseChangeAndInduction.cN (v := (pt K P hP).v) h (pt K' P hP).v χ) g =
      WeilDeligneTheory.chQ (pt K P hP) χ g := by
  have l : (pt K P hP).IsLocalExtension (pt K' P hP) := ⟨h, rfl⟩
  have h1 : g ∈ (pt K' P hP).W := (LocalCoefficients.Loc.WeilGroupRankOne.weil.le (pt K' P hP)).1 hg
  have h2 : g ∈ (pt K P hP).W := ((LocalCoefficients.Loc.WeilGroupRankOne.weil.sub _ _ l).1.le h1).1
  have e1 := DefiniteUnitaryGroup.weilCharacter_apply (x := pt K' P hP) (BaseChangeAndInduction.cN (v := (pt K P hP).v) h (pt K' P hP).v χ) ⟨g, h1⟩
  have e2 := DefiniteUnitaryGroup.weilCharacter_apply (x := pt K P hP) χ ⟨g, h2⟩
  refine e1.trans (Eq.trans ?_ e2.symm)
  exact congrArg (fun u => ((χ u : ℂˣ) : ℂ)) (BaseChangeAndInduction.SupportCharacterSeparation.localNorm_reciprocity l ⟨g, h1⟩ h2)
lemma unramified_twist_of_eq_on_inertia (x : WeilDeligneTheory.Pt) (χ χ' : BaseChangeAndInduction.Chr x) (h : ∀ g ∈ Ine x.P ⊓ Gal x.k, WeilDeligneTheory.chQ x χ g = WeilDeligneTheory.chQ x χ' g) :
    ∃ z, χ = BaseChangeAndInduction.nu x z * χ' := by
  obtain ⟨z, e⟩ := kb.unr_ex x (χ * χ'⁻¹) fun g hg => by
    have h1 : g ∈ x.W := (LocalCoefficients.Loc.WeilGroupRankOne.weil.le x).1 hg
    have e1 := DefiniteUnitaryGroup.weilCharacter_apply (x := x) (χ * χ'⁻¹) ⟨g, h1⟩
    have e2 := DefiniteUnitaryGroup.weilCharacter_apply (x := x) χ ⟨g, h1⟩
    have e3 := DefiniteUnitaryGroup.weilCharacter_apply (x := x) χ' ⟨g, h1⟩
    have e4 := h g hg
    rw [e2, e3] at e4
    refine e1.trans ?_
    have e5 : χ (WeilDeligneTheory.weilReciprocityMap x ⟨g, h1⟩) = χ' (WeilDeligneTheory.weilReciprocityMap x ⟨g, h1⟩) := Units.ext e4
    simp [e5]
  exact ⟨z, by rw [← e]; exact (inv_mul_cancel_right χ χ').symm⟩
variable (S : Hy)
include S
lemma lift {X : Multiset (G → ℂ)} {P : Ideal Zb} (t : FieldTower₃ K K') (h : K ≤ K') {A : Isob K} (u : AutomorphicTensorProduct.Unit A)
    (p : IsUnlinkedPrincipalSeriesIsobaric A P X) : ∃ hP, ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A' ∧ ∃ Y : Multiset (BaseChangeAndInduction.Chr (pt K' P hP)), (∀ χ ∈ Y, Continuous χ) ∧
      isobaricSupport A' (pt K' P hP).v = Y.map (BaseChangeAndInduction.ch (x := ptV K' (pt K' P hP).v)) ∧
      Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K', WeilDeligneTheory.chQ (pt K' P hP) χ g = ξ g) Y X := by
  obtain ⟨hP, Y, e, c, r⟩ := p
  obtain ⟨A', u', b⟩ := exists_weakBaseChange_tower₂ S t h A u
  have e' := supI_eq_map_character_norm_of_tower S t h (pt K' P hP).v _ (ka.under_place_point h P hP) A A' u u' b (Y := Y) (fun χ m => (c χ m).1) e
  refine ⟨hP, A', u', b, Y.map (BaseChangeAndInduction.cN (v := (pt K P hP).v) h (pt K' P hP).v), fun χ m => ?_, ?_, ?_⟩
  · obtain ⟨χ', m', rfl⟩ := Multiset.mem_map.1 m
    exact BaseChangeAndInduction.continuous_compNorm (ka.under_place_point h P hP) (c χ' m').1
  · exact e'.trans (Multiset.map_map (BaseChangeAndInduction.ch (x := ptV K' (pt K' P hP).v)) _ Y).symm
  · exact Multiset.rel_map_left.2 (r.mono fun χ _ ξ _ k g hg =>
      (weilChar_compNorm_on_inertia h P hP χ hg).trans (k g ⟨hg.1, Gal_anti h hg.2⟩))
end BaseChangeAndInduction.CharacterScalarProductTower
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
noncomputable section
namespace BaseChangeAndInduction.CharacterScalarProductTower
variable {K : Fld} [NumberField K] {n : ℕ}
lemma unitary_singleton_of_unitary₃ {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) : AutomorphicTensorProduct.Unit {cf π hn} := fun _ m => by
  rw [Multiset.mem_singleton] at m; subst m; exact u
lemma support_singleton_of_supercuspidal {π : Cusp K (Fin n)} (hn : 0 < n) {v : AutomorphicTensorProduct.Pl K} (c : Cu (localComponentClass π v)) : isobaricSupport {cf π hn} v = {localComponentClass π v} := by
  rw [isobaricSupport, Multiset.singleton_bind]; exact c.supp
lemma eq_twist_of_inner_singleton_ne_zero {v : AutomorphicTensorProduct.Pl K} {a b : Cl (ptV K v)} {χ : BaseChangeAndInduction.Chr (ptV K v)} (k : BaseChangeAndInduction.ip {a} (Multiset.map (BaseChangeAndInduction.tw χ) {b}) ≠ 0) :
    a = BaseChangeAndInduction.tw χ b := by
  obtain ⟨c, ma, mb⟩ := inner_ne_zero_iff.1 k
  rw [Multiset.map_singleton, Multiset.mem_singleton] at mb
  rw [Multiset.mem_singleton] at ma
  exact ma.symm.trans mb
lemma clv_eq_tw_of_ip_ne_zero {π π' : Cusp K (Fin n)} (hn : 0 < n) {v : AutomorphicTensorProduct.Pl K} (c : Cu (localComponentClass π v)) (c' : Cu (localComponentClass π' v)) {χ : BaseChangeAndInduction.Chr (ptV K v)}
    (k : BaseChangeAndInduction.ip (isobaricSupport {cf π' hn} v) ((isobaricSupport {cf π hn} v).map (BaseChangeAndInduction.tw χ)) ≠ 0) : localComponentClass π' v = BaseChangeAndInduction.tw χ (localComponentClass π v) := by
  rw [support_singleton_of_supercuspidal hn c, support_singleton_of_supercuspidal hn c'] at k
  exact eq_twist_of_inner_singleton_ne_zero k
lemma ip_map_tw_nu_ne_zero {v : AutomorphicTensorProduct.Pl K} {S T : Multiset (Cl (ptV K v))} {Y Y' : Multiset (BaseChangeAndInduction.Chr (ptV K v))} (e : S = Y.map BaseChangeAndInduction.ch)
    (e' : T = Y'.map BaseChangeAndInduction.ch) {χ χ' : BaseChangeAndInduction.Chr (ptV K v)} (m : χ ∈ Y) (m' : χ' ∈ Y') {z : ℂ} (h : χ' = BaseChangeAndInduction.nu _ z * χ) :
    BaseChangeAndInduction.ip T (S.map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z))) ≠ 0 := by
  refine inner_ne_zero_iff.2 ⟨BaseChangeAndInduction.ch χ', e' ▸ Multiset.mem_map_of_mem _ m', ?_⟩
  rw [e, Multiset.map_map]
  exact Multiset.mem_map.2 ⟨χ, m, by simp only [Function.comp]; rw [BaseChangeAndInduction.twist_charClass, h]⟩
variable (S : Hy)
include S
theorem unramifiedTwist_of_common_inertialChar (hK : Fd K) (hn : 0 < n) {π π' : Cusp K (Fin n)} (u : π.Unitary) (u' : π'.Unitary) {P : Ideal Zb}
    {X X' : Multiset (G → ℂ)} (p : IsPotentiallyPrincipalSeries π P X) (p' : IsPotentiallyPrincipalSeries π' P X') (c : IsSupercuspidalAt₂ π P) (c' : IsSupercuspidalAt₂ π' P) {ξ ξ' : G → ℂ} (m : ξ ∈ X)
    (m' : ξ' ∈ X') (e : ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g) : IsUnramifiedTwistAt π' π P := by
  obtain ⟨K₁, _, h₁, hn₁, A₁, t₁, i₁, u₁, b₁, s₁⟩ := p
  obtain ⟨K₂, _, h₂, hn₂, A₂, t₂, i₂, u₂, b₂, s₂⟩ := p'
  have f₁ := (ke.fieldTower_isUnramifiedCMField_and_le t₁ hK).1
  have T₁ : FieldTower₃ K₁ (K₁ ⊔ K₂) := ke.fieldTower_sup_of_towers hK t₂ t₁
  have T₂ : FieldTower₃ K₂ (K₁ ⊔ K₂) := by rw [sup_comm]; exact ke.fieldTower_sup_of_towers hK t₁ t₂
  have := da.nf (ke.fieldTower_isUnramifiedCMField_and_le T₁ f₁).1
  have l₁ : K₁ ≤ K₁ ⊔ K₂ := le_sup_left
  have l₂ : K₂ ≤ K₁ ⊔ K₂ := le_sup_right
  obtain ⟨hP, B₁, v₁, d₁, Y₁, -, e₁, r₁⟩ := lift S T₁ l₁ u₁ s₁
  obtain ⟨hQ, B₂, v₂, d₂, Y₂, -, e₂, r₂⟩ := lift S T₂ l₂ u₂ s₂
  obtain rfl : hP = hQ := rfl
  obtain ⟨χ₁, n₁, k₁⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 r₁) m
  obtain ⟨χ₂, n₂, k₂⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 r₂) m'
  have hi : Ine P ⊓ Gal K ≤ Gal (K₁ ⊔ K₂) := fun x hx => mem_Gal_sup.2 ⟨i₁ hx, i₂ hx⟩
  obtain ⟨z, ez⟩ := unramified_twist_of_eq_on_inertia (pt (K₁ ⊔ K₂) P hP) χ₂ χ₁ fun g hg =>
    (k₂ g hg).trans ((e g ⟨hg.1, Gal_anti (h₁.trans l₁) hg.2⟩).symm.trans (k₁ g hg).symm)
  have top := ip_map_tw_nu_ne_zero (K := K₁ ⊔ K₂) (v := (pt (K₁ ⊔ K₂) P hP).v) e₁ e₂ n₁ n₂
    (ez.trans (congrArg (· * χ₁) (kb.nu_eq P hP z)))
  obtain ⟨z', k⟩ := inner_support_ne_zero_descend_tower S (t₁.trans T₁) (h₁.trans l₁) P hP hi {cf π' hn} {cf π hn} B₂ B₁ (unitary_singleton_of_unitary₃ hn u')
    (unitary_singleton_of_unitary₃ hn u) v₂ v₁ (trans S b₂ d₂) (trans S b₁ d₁) z top
  obtain ⟨h3, cu⟩ := c
  obtain ⟨h4, cu'⟩ := c'
  exact ⟨hP, z', (clv_eq_tw_of_ip_ne_zero hn (v := (pt K P hP).v) cu cu' k).trans (congrArg (BaseChangeAndInduction.tw · (clP π P hP)) (kb.nu_eq P hP z').symm)⟩
theorem inertialChars_potentialPrincipalSeries_unique (hK : Fd K) {π : Cusp K (Fin n)} {P : Ideal Zb} {X X' : Multiset (G → ℂ)}
    (p : IsPotentiallyPrincipalSeries π P X) (p' : IsPotentiallyPrincipalSeries π P X') :
    Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g) X X' := by
  obtain ⟨K₁, _, h₁, hn₁, A₁, t₁, i₁, u₁, b₁, s₁⟩ := p
  obtain ⟨K₂, _, h₂, hn₂, A₂, t₂, i₂, u₂, b₂, s₂⟩ := p'
  have f₁ := (ke.fieldTower_isUnramifiedCMField_and_le t₁ hK).1
  have T₁ : FieldTower₃ K₁ (K₁ ⊔ K₂) := ke.fieldTower_sup_of_towers hK t₂ t₁
  have T₂ : FieldTower₃ K₂ (K₁ ⊔ K₂) := by rw [sup_comm]; exact ke.fieldTower_sup_of_towers hK t₁ t₂
  have := da.nf (ke.fieldTower_isUnramifiedCMField_and_le T₁ f₁).1
  have l₁ : K₁ ≤ K₁ ⊔ K₂ := le_sup_left
  have l₂ : K₂ ≤ K₁ ⊔ K₂ := le_sup_right
  obtain ⟨hP, B₁, v₁, d₁, Y₁, -, e₁, r₁⟩ := lift S T₁ l₁ u₁ s₁
  obtain ⟨hQ, B₂, v₂, d₂, Y₂, -, e₂, r₂⟩ := lift S T₂ l₂ u₂ s₂
  obtain rfl : hP = hQ := rfl
  have hi : Ine P ⊓ Gal K ≤ Gal (K₁ ⊔ K₂) := fun x hx => mem_Gal_sup.2 ⟨i₁ hx, i₂ hx⟩
  obtain rfl : B₁ = B₂ := uniq S v₁ v₂ (trans S b₁ d₁) (trans S b₂ d₂)
  obtain rfl : Y₁ = Y₂ := Multiset.map_injective BaseChangeAndInduction.charClass_injective (e₁.symm.trans e₂)
  exact kb.rel_comp (fun ξ χ ξ' a b g hg => (a g ⟨hg.1, hi hg⟩).symm.trans (b g ⟨hg.1, hi hg⟩))
    (Multiset.rel_flip.2 r₁) r₂
theorem depthZeroType_unique (hK : Fd K) {π : Cusp K (Fin n)} {P : Ideal Zb} {t t' : ℕ} {θ θ' : G → ℂˣ}
    (h : IsDepthZeroSupercuspidalType π P t θ) (h' : IsDepthZeroSupercuspidalType π P t' θ') : Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g)
      (charPowerOrbit n (GaloisComparison.qq K P) θ) (charPowerOrbit n (GaloisComparison.qq K P) θ') := inertialChars_potentialPrincipalSeries_unique S hK h.2.2.2 h'.2.2.2
end BaseChangeAndInduction.CharacterScalarProductTower
namespace BaseChangeAndInduction
open CharacterScalarProductTower
theorem depthZeroTypeSupercuspidal_holds (S : Hy) (hSc : PolarisedDeformation.kb.TypeImpliesSupercuspidal) (hUT : PolarisedDeformation.kb.TypeUnramifiedTwist) : DepthZeroTypeSupercuspidal := fun m K _ π P t θ hm hK hu hT => by
  have hn := hm.pos
  have sc : ∀ (π' : Cusp K (Fin m)), π'.Unitary → IsDepthZeroSupercuspidalType π' P t θ → IsSupercuspidalAt₂ π' P := fun π' u' h =>
    hSc m K π' P hn hK u' t θ h
  refine ⟨sc π hu hT, fun π' u' => ⟨fun h => ?_, fun h => hUT m K π' π P hn hK u' hu h t θ hT⟩⟩
  have : 0 < (charPowerOrbit m (GaloisComparison.qq K P) θ).card := by simpa [charPowerOrbit] using hn
  obtain ⟨ξ, m'⟩ := Multiset.card_pos_iff_exists_mem.1 this
  exact unramifiedTwist_of_common_inertialChar S hK hn hu u' hT.2.2.2 h.2.2.2 (sc π hu hT) (sc π' u' h) m' m' fun _ _ => rfl
end BaseChangeAndInduction
end
end
section
open PolarisedDeformation
namespace BaseChangeAndInduction
theorem depthZeroTypeSupercuspidal_of_unramifiedTwist (h₁ : UnitaryIsobaricStrongMultiplicityOne) (h₂ : WeakLiftFormalProperties) (h₃ : WeakLiftNonSplitProperties) (h₄ : BCw) (h₅ : WeakLiftSplitExactness) (hSc : kb.TypeImpliesSupercuspidal) (hUT : kb.TypeUnramifiedTwist) : DepthZeroTypeSupercuspidal :=
  depthZeroTypeSupercuspidal_holds ⟨h₁, h₂, h₃, h₄, h₅⟩ hSc hUT
end BaseChangeAndInduction
end
