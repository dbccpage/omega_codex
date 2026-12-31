import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.ConjugatePlaces

open scoped Classical Topology
open NumberField IsDedekindDomain LocalCorrespondence ArtinGalois.AutZ ArtinGalois.OddCardinalityValueVanishing
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
variable {K : Type} [Field K] [NumberField K]

theorem nu_isNu (hc : ∀ v : InfinitePlace K, v.IsComplex) : IsNu (nu K) := by
  refine Classical.epsilon_spec ⟨CharacterNormComposite.nu0 K, fun e he u => ?_, fun w y => ?_⟩
  · show (CharacterNormComposite.ideleAbsCharacter K (CharacterNormComposite.toI K (ofInf u)) : ℂ) = _
    simp only [zpow_one, CharacterNormComposite.embeddingComponent_ofInfinite he]
    rw [CharacterNormComposite.ideleAbsCharacter_val, CharacterNormComposite.prod_emb hc _ (CharacterNormComposite.toIdeleModel_ofInfinite_snd u)]
  · show (CharacterNormComposite.ideleAbsCharacter K (CharacterNormComposite.toI K (locId w y)) : ℂ) = _
    rw [CharacterNormComposite.ideleAbsCharacter_val, CharacterNormComposite.toIdeleModel_localIdele, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]

theorem locId_map {i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K} {w w' : RamanujanSelberg.Pl K}
    {φ : w.adicCompletion K ≃+* w'.adicCompletion K} (h : ∀ y, i (adeleSingle₂ w y) = adeleSingle₂ w' (φ y))
    (y : (w.adicCompletion K)ˣ) :
    Units.map i.toRingHom.toMonoidHom (locId w y) = locId w' (Units.map φ.toRingHom.toMonoidHom y) := by
  refine Units.ext ?_
  show i ((locId w y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) = _
  rw [locId_eq, locId_eq, map_add, map_one, h, map_sub, map_one]
  rfl

theorem beta_rel (hc : ∀ v : InfinitePlace K, v.IsComplex) {c : K ≃+* K} {β : HeckeCharacter₂ K} (hb : NormNu c β)
    {i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K} (hi : AdExt c i) {w w' : RamanujanSelberg.Pl K}
    {φ : w.adicCompletion K ≃+* w'.adicCompletion K} (h : ∀ y, i (adeleSingle₂ w y) = adeleSingle₂ w' (φ y))
    (y : (w.adicCompletion K)ˣ) :
    (β.χ (locId w y) : ℂ) * (β.χ (locId w' (Units.map φ.toRingHom.toMonoidHom y)) : ℂ) =
      ((‖(y : w.adicCompletion K)‖ : ℝ) : ℂ) := by
  rw [← locId_map h, hb i hi, (nu_isNu hc).2]

theorem psi_rel {c : K ≃+* K} {ψ' : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle} (hp : IsPsiAnti c ψ')
    {i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K} (hi : AdExt c i) {w w' : RamanujanSelberg.Pl K}
    {φ : w.adicCompletion K ≃+* w'.adicCompletion K} (h : ∀ y, i (adeleSingle₂ w y) = adeleSingle₂ w' (φ y))
    (h2 : ∀ y, i (i (adeleSingle₂ w y)) = adeleSingle₂ w y) (y : (lf w).K) : ψ' w' (φ y) = (ψ' w y)⁻¹ := by
  obtain ⟨Ψ, -, -, -, hfix, hψ⟩ := hp
  have e : Ψ (adeleSingle₂ w y + adeleSingle₂ w' (φ y)) = 1 :=
    hfix i hi _ (by rw [map_add, h, ← h y, h2, h, add_comm])
  rw [AddChar.map_add_eq_mul] at e
  rw [hψ, hψ]
  exact eq_inv_of_mul_eq_one_right e

theorem psi_cont {c : K ≃+* K} {ψ' : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle} (hp : IsPsiAnti c ψ')
    (w : RamanujanSelberg.Pl K) : Continuous (ψ' w) := by
  obtain ⟨Ψ, hc, -, -, -, hψ⟩ := hp
  rw [show (ψ' w : (lf w).K → Circle) = fun y => Ψ (adeleSingle₂ w y) from funext (hψ w)]
  refine hc.comp ?_
  have e : (adeleSingle₂ w : (lf w).K → RamanujanSelberg.Ad K) = fun y => ((0 : InfiniteAdeles₂ K), AutomorphicRepresentationsGL.upd w 0 y) := funext fun y => by
    refine Prod.ext rfl (AutomorphicRepresentationsGL.ext_ev fun u => ?_)
    by_cases h : u = w
    · subst h
      rw [AutomorphicRepresentationsGL.ev_update_self]
      exact RestrictedProduct.single_eq_same (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) _ _
    · rw [AutomorphicRepresentationsGL.ev_update_ne h, map_zero]
      exact RestrictedProduct.single_eq_of_ne (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) _ h
  rw [e]
  exact Continuous.prodMk continuous_const (AutomorphicRepresentationsGL.continuous_update_finiteAdele w (zero_mem _))

end ArtinGaloisProofs.SplitTateLocalConstantDuality
