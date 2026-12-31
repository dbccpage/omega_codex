import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterTriviality
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.Main02
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.xiUnr
open ArtinGalois.Fam.F8B_hk2 ArtinGaloisProofs.F8B_hk2 ArtinGaloisProofs.CharacterNormComposite

section gen
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem hk_comp_NN {c : (RamanujanSelberg.Ad k)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) : IsUnitaryHeckeCharacter₆ (c.comp (NN k K)) := by
  refine ⟨hk.1.comp (continuous_ofIdeleModel.comp (AutomorphicRepresentationsGL.continuous_relativeIdeleNorm.comp continuous_toIdeleModel)), fun y => ?_⟩
  show c (ofI k (AutomorphicRepresentationsGL.nmI k (toI K _))) = 1
  rw [toIdeleModel_algebraMap, AutomorphicRepresentationsGL.relativeIdeleNorm_principal, ← toIdeleModel_algebraMap, ofIdeleModel_toIdeleModel]
  exact hk.2 _

theorem norm_localIdele_eq_localIdele_localNorm (P : RamanujanSelberg.Pl K) (x : (P.adicCompletion K)ˣ) :
    NN k K (uF P x) = uF (P.under (𝓞 k)) (Units.map (AutomorphicRepresentationsGL.nmL (P.under (𝓞 k)) P) x) := by
  have hv : P ∈ AutomorphicRepresentationsGL.placesOver₃ K (P.under (𝓞 k)) := AutomorphicRepresentationsGL.mem_placesOver_iff₃.2 rfl
  show ofI k (AutomorphicRepresentationsGL.nmI k (toI K (ArtinGalois.AutZ.locId P x))) = ArtinGalois.AutZ.locId _ _
  rw [toIdeleModel_localIdele, AutomorphicRepresentationsGL.relativeIdeleNorm_localInclusion hv, ← toIdeleModel_localIdele, ofIdeleModel_toIdeleModel]

end gen

section loc
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem val_unit {P : RamanujanSelberg.Pl K} (u : (P.adicCompletionIntegers K)ˣ) :
    Valued.v (((u : P.adicCompletionIntegers K) : P.adicCompletion K)) = 1 := by
  have h1 := (u : P.adicCompletionIntegers K).2
  have h2 := ((u⁻¹ : (P.adicCompletionIntegers K)ˣ) : P.adicCompletionIntegers K).2
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h1 h2
  have e : Valued.v (((u : P.adicCompletionIntegers K) : P.adicCompletion K)) *
      Valued.v ((((u⁻¹ : (P.adicCompletionIntegers K)ˣ) : P.adicCompletionIntegers K) : P.adicCompletion K)) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]; simp
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := e.symm
    _ ≤ Valued.v (((u : P.adicCompletionIntegers K) : P.adicCompletion K)) * 1 := mul_le_mul' le_rfl h2
    _ = _ := mul_one _

theorem norm_one_of_unit {v : RamanujanSelberg.Pl k} {P : RamanujanSelberg.Pl K} (hv : P ∈ AutomorphicRepresentationsGL.placesOver₃ K v) (y : (P.adicCompletion K)ˣ)
    (hy : Valued.v (y : P.adicCompletion K) = 1) : Valued.v (AutomorphicRepresentationsGL.nmL v P (y : P.adicCompletion K)) = 1 := by
  have n1 : ‖(y : P.adicCompletion K)‖ ≤ 1 := WeilDeligneTheory.F.nle.2 hy.le
  have n2 : ‖((y⁻¹ : (P.adicCompletion K)ˣ) : P.adicCompletion K)‖ ≤ 1 := WeilDeligneTheory.F.nle.2 (by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hy, inv_one])
  have a1 := WeilDeligneTheory.F.nle.1 (AutomorphicRepresentationsGL.norm_localNorm_le_one hv n1)
  have a2 := WeilDeligneTheory.F.nle.1 (AutomorphicRepresentationsGL.norm_localNorm_le_one hv n2)
  refine le_antisymm a1 ?_
  have e : Valued.v (AutomorphicRepresentationsGL.nmL v P (y : P.adicCompletion K))
      * Valued.v (AutomorphicRepresentationsGL.nmL v P ((y⁻¹ : (P.adicCompletion K)ˣ) : P.adicCompletion K)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  calc (1 : _) = _ := e.symm
    _ ≤ Valued.v (AutomorphicRepresentationsGL.nmL v P (y : P.adicCompletion K)) * 1 := mul_le_mul' le_rfl a2
    _ = _ := mul_one _

theorem pow_of_sat {φ : RamanujanSelberg.G k 1 → ℂ} {c : (RamanujanSelberg.Ad k)ˣ →* Circle} (hc : Cen φ c) (hne : φ ≠ 0) {v : RamanujanSelberg.Pl k} {f : ℕ}
    (hS : ∃ a, RamanujanSelberg.Sat v φ a) (hd : ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φ v) f = 1) (ϖ : (v.adicCompletion k)ˣ)
    (hϖ : RamanujanSelberg.Unif v ϖ) : c (uF v ϖ) ^ f = 1 := by
  rw [ArtinGalois.Pair.sat, dif_pos hS] at hd
  have ha := hS.choose_spec
  have hu := cen_unif hc hne ha ϖ hϖ
  obtain ⟨α, hα⟩ := Multiset.card_eq_one.1 ha.1
  rw [hα] at hu hd
  simp only [ArtinGalois.Pair.ps, Multiset.map_singleton, Multiset.sum_singleton, Multiset.prod_singleton] at hd hu
  apply Circle.ext
  rw [Circle.coe_pow, hu, Circle.coe_one]
  exact hd

theorem loc_triv (c : (RamanujanSelberg.Ad k)ˣ →* Circle) (P : RamanujanSelberg.Pl K)
    (hunit : ∀ u : ((P.under (𝓞 k)).adicCompletionIntegers k)ˣ,
      c (uF (P.under (𝓞 k)) (Units.map ((P.under (𝓞 k)).adicCompletionIntegers k).subtype.toMonoidHom u)) = 1)
    (hpow : ∀ ϖ, RamanujanSelberg.Unif (P.under (𝓞 k)) ϖ → c (uF (P.under (𝓞 k)) ϖ) ^ P.asIdeal.inertiaDeg (𝓞 k) = 1)
    (he : P.asIdeal.ramificationIdx (𝓞 k) = 1) (x : (P.adicCompletion K)ˣ) :
    c (uF (P.under (𝓞 k)) (Units.map (AutomorphicRepresentationsGL.nmL (P.under (𝓞 k)) P) x)) = 1 := by
  set v := P.under (𝓞 k) with hvdef
  have hv : P ∈ AutomorphicRepresentationsGL.placesOver₃ K v := AutomorphicRepresentationsGL.mem_placesOver_iff₃.2 rfl
  obtain ⟨e, heo⟩ := (ArtinGalois.AbelianUnramifiedComparison.nDeg_holds ArtinGaloisProofs.l3b.llc k K P).1
  have hdeg := ((ArtinGalois.AbelianUnramifiedComparison.nDeg_holds ArtinGaloisProofs.l3b.llc k K P).2 e heo).1
  have hf : WeilDeligneTheory.F.Ex (algebraMap k K) e.f := ⟨e.cont, heo⟩
  let ψ : (P.adicCompletion K)ˣ →* Circle := (c.comp (localIdeleHom v)).comp (Units.map (AutomorphicRepresentationsGL.nmL v P))
  have h1 : ∀ u : (P.adicCompletionIntegers K)ˣ,
      ψ (Units.map (P.adicCompletionIntegers K).subtype.toMonoidHom u) = 1 := by
    intro u
    obtain ⟨u', hu'⟩ := exists_integral_unit_of_valuation_eq_one (Units.map (AutomorphicRepresentationsGL.nmL v P) (Units.map (P.adicCompletionIntegers K).subtype.toMonoidHom u))
      (norm_one_of_unit hv _ (val_unit u))
    show c (localIdeleHom v _) = 1
    rw [uFh_apply, ← hu']
    exact hunit u'
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.HeckeCharacterApproximation₂.unifEx v
  have hϖ' : RamanujanSelberg.Unif P (Units.map e.f.toMonoidHom ϖ) := by
    have hx := SimpleTraceFormula.CompletionExtension₄.v_ext (F := k) (L := K) (ι := e.f) ⟨e.cont, heo⟩ (ϖ : v.adicCompletion k)
    unfold RamanujanSelberg.Unif at hϖ ⊢
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [hx, hϖ]
    simp [SimpleTraceFormula.CompletionExtension₄.eX, he]
  obtain ⟨m, hm⟩ := exists_val x
  have key := char_val ψ h1 hϖ' x m hm
  have hψϖ : ψ (Units.map e.f.toMonoidHom ϖ) = 1 := by
    show c (localIdeleHom v (Units.map (AutomorphicRepresentationsGL.nmL v P) (Units.map e.f.toMonoidHom ϖ))) = 1
    have hn : Units.map (AutomorphicRepresentationsGL.nmL v P) (Units.map e.f.toMonoidHom ϖ) = ϖ ^ P.asIdeal.inertiaDeg (𝓞 k) := by
      apply Units.ext
      simp only [Units.coe_map, Units.val_pow_eq_pow_val, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rw [AutomorphicRepresentationsGL.localNorm_eq hf]
      letI := e.f.toAlgebra
      have hn1 := Algebra.norm_algebraMap (R := v.adicCompletion k) (S := P.adicCompletion K) (ϖ : v.adicCompletion k)
      have hfr : Module.finrank (v.adicCompletion k) (P.adicCompletion K) = P.asIdeal.inertiaDeg (𝓞 k) := by
        have h2 := hdeg; unfold LocalCorrespondence.Ext.deg at h2; rw [he, one_mul] at h2; exact h2
      rw [hfr] at hn1
      exact hn1
    rw [hn, map_pow, map_pow, uFh_apply]
    exact hpow ϖ hϖ
  show ψ x = 1
  rw [key, hψϖ, one_zpow]

end loc
end ArtinGaloisProofs.xiUnr
