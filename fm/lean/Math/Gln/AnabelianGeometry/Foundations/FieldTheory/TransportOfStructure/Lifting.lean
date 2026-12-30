import Gln.AnabelianGeometry.Foundations.FieldTheory.TransportOfStructure.UnramifiedCharacters
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.TransportStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.CyclotomicStatements

namespace PadicSections
namespace G

section CharLiftingTransport
variable {E A A' : Type} [Field E] [Field A] [Field A'] [Algebra E A] [Algebra E A']
variable (φ : A ≃ₐ[E] A') (p : ℕ)

theorem unrC_back (r c : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A)
    (ψ : GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x) →* Multiplicative (ZMod (r ^ c)))
    (hψ : IsUnramifiedCharModPrimePow p r c (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x) ψ) :
    IsUnramifiedCharModPrimePow p r c N x (ψ.comp (GeometricSpanCongr φ p N x).toMonoidHom) := by
  obtain ⟨⟨N₁', hN₁, hψ1⟩, hψ2⟩ := hψ
  obtain ⟨N₁, rfl⟩ := subgroupConjByFieldIso_surj φ N₁'
  exact ⟨⟨N₁, (isOpenNormalGalois_subgroupConjByFieldIso_iff φ N₁).mp hN₁, fun h hN => hψ1 (GeometricSpanCongr φ p N x h)
      ((subgroupConjByFieldIso_mem φ N₁ h).mpr hN)⟩,
    fun h W hW hI => hψ2 (GeometricSpanCongr φ p N x h) (ValuationSubringImageUnderIso φ W) ((valuationSubringImageUnderIso_top φ W).not.mpr hW)
      ((isInertiaElement_conjByFieldIso_iff φ h W).mpr hI)⟩

theorem unrC_fwd (r c : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A)
    (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) (hψ : IsUnramifiedCharModPrimePow p r c N x ψ) :
    IsUnramifiedCharModPrimePow p r c (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x) (ψ.comp (GeometricSpanCongr φ p N x).symm.toMonoidHom) := by
  obtain ⟨⟨N₁, hN₁, hψ1⟩, hψ2⟩ := hψ
  refine ⟨⟨SubgroupConjByFieldIso φ N₁, (isOpenNormalGalois_subgroupConjByFieldIso_iff φ N₁).mpr hN₁, ?_⟩, ?_⟩
  · intro h' hN
    obtain ⟨h, rfl⟩ := (GeometricSpanCongr φ p N x).surjective h'
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hψ1 h ((subgroupConjByFieldIso_mem φ N₁ h).mp hN)
  · intro h' W' hW hI
    obtain ⟨h, rfl⟩ := (GeometricSpanCongr φ p N x).surjective h'
    obtain ⟨W, rfl⟩ := valuationSubringImageUnderIso_surj φ W'
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hψ2 h W ((valuationSubringImageUnderIso_top φ W).not.mp hW) ((isInertiaElement_conjByFieldIso_iff φ h W).mp hI)

end CharLiftingTransport

theorem isFiniteFunctionFieldSetting_algClosure {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) : IsFiniteFunctionFieldSetting p ka E (HE.Cl E) :=
  ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, inferInstance⟩

theorem unramifiedCharLiftTransport_holds : UnramifiedCharLiftTransport := by
  intro hCl p ka E A _ _ _ _ _ hS r hr hrp x' hx N' hN' χ hχ c hc
  have := hS.2.2.2.2
  let φ : HE.Cl E ≃ₐ[E] A := IsAlgClosure.equiv E (HE.Cl E) A
  obtain ⟨x, rfl⟩ := conjByFieldIso_surj φ x'
  obtain ⟨N, rfl⟩ := subgroupConjByFieldIso_surj φ N'
  obtain ⟨ψ, hψ, hcast⟩ := hCl p ka E (isFiniteFunctionFieldSetting_algClosure hS) r hr hrp x ((conjByFieldIso_mem_geometricGroup_iff φ p x).mp hx) N
    ((isOpenNormalGalois_subgroupConjByFieldIso_iff φ N).mp hN') _ (unr_back φ p N x χ hχ) c hc
  refine ⟨ψ.comp (GeometricSpanCongr φ p N x).symm.toMonoidHom, unrC_fwd φ p r c N x ψ hψ, ?_⟩
  intro h'
  obtain ⟨h, rfl⟩ := (GeometricSpanCongr φ p N x).surjective h'
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  exact hcast h

theorem charBoundClosureTransport_holds : CharBoundClosureTransport := by
  intro hCl p ka E A _ _ _ _ _ hS r hr hrp x' y' hx h1 hpr a ha hroot hrel N' hN' hno
  have := hS.2.2.2.2
  let φ : HE.Cl E ≃ₐ[E] A := IsAlgClosure.equiv E (HE.Cl E) A
  obtain ⟨x, rfl⟩ := conjByFieldIso_surj φ x'
  obtain ⟨y, rfl⟩ := conjByFieldIso_surj φ y'
  obtain ⟨N, rfl⟩ := subgroupConjByFieldIso_surj φ N'
  obtain ⟨e, he⟩ := hCl p ka E (isFiniteFunctionFieldSetting_algClosure hS) r hr hrp x y ((conjByFieldIso_mem_geometricGroup_iff φ p x).mp hx)
    ((map_ne_one_iff (ConjByFieldIso φ) (ConjByFieldIso φ).injective).mp h1) ((proPrime_conjByFieldIso_iff φ r x).mp hpr)
    a ha hroot ((powerRelation_conjByFieldIso_iff φ r x y a).mp hrel) N ((isOpenNormalGalois_subgroupConjByFieldIso_iff φ N).mp hN')
    (fun j hj hmem => hno j hj (by rw [← map_pow]; exact (conjByFieldIso_mem_geometricSpanWith_iff φ p N x _).mpr hmem))
  exact ⟨e, fun c ψ hψ => he c _ (unrC_back φ p r c N x ψ hψ)⟩

end G
end PadicSections
