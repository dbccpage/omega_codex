import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ConductorBounds.IsobaricSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.FieldIsomorphismTransport
open NumberField ArtinGalois.Aut
namespace ArtinSoluble.X.CyclicBaseChange₂

open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.GaloisRepresentationBasics Matrix in
theorem parE_cuspTransport {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {n} (σ : K ≃+* F) {π : Cusp F (Fin n)} {ρ : Cusp K (Fin n)}
    (e : ρ.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ))) (w : CP F) : ρ.parameterAtEmbedding ((coE w).comp σ.toRingHom) = π.parC w := by
  classical
  let Θ := (cjE σ : GA K (Fin n) ≃ₜ* GA F (Fin n)).toMulEquiv.toMonoidHom
  have hV : ∀ φ ∈ π.1, φ ∘ Θ ∈ ρ.1 := fun φ h => e.ge ⟨φ, h, rfl⟩
  have j (g) : Θ (jC (cpE σ w) g) = jC w (GeneralLinearGroup.map (tau σ w) g) := by
    refine Prod.ext (Prod.ext rfl (funext fun w' => ?_)) (map_one (GeneralLinearGroup.map (afH σ)))
    show GeneralLinearGroup.map (tau σ w') (Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) (cpE σ w) g (cpE σ w')) =
      Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) w _ w'
    by_cases e : w' = w <;> simp [e]
  have p := (LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl
  have q := LocalHarmonicAnalysis.parC_jC_iff_eq ρ (cpE σ w)
  have t := complexEmbedding_transport σ w
  rcases tau_or σ w with h | h <;> rw [h] at t j
  · rw [show (coE w).comp σ.toRingHom = coE (cpE σ w) from RingHom.ext fun a => (t a).symm, embeddingParam_complex]
    obtain ⟨a, a1, a2, a3⟩ := p
    exact ((q _).1 ⟨a, a1, a2, AutomorphicRepresentationsGL.Loc.maps_aut (MonoidHom.id _) (fun _ => rfl) (fun _ h => h) (fun X => ⟨X, fun _ => rfl⟩) Θ (cjE σ).surjective j hV
      (fun _ h => h) (fun _ h => h) a3⟩).symm
  · rw [show (coE w).comp σ.toRingHom = conjugateEmbedding₄ (coE (cpE σ w)) from RingHom.ext fun a => (t a).symm, embeddingParam_conj_complex,
      ← (q _).1 (AutomorphicRepresentationsGL.Loc.complexParameter_conj Θ (cjE σ).surjective j hV p)]
    simp

theorem complexParameter_iff {F : Type} [Field F] [NumberField F] {f : CharactersWithLocalConditions.Fld} [NumberField f] {s : f ≃+* F} {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {φ : RamanujanSelberg.Form F} {ρ : AutomorphicRepresentationsGL.Cusp f (Fin φ.n)} (h : ConductorStepBounds.Bridge.OfForm s r φ ρ) (w : InfinitePlace F) (hw : w.IsComplex) (P) :
    HasComplexLocalParameter w hw φ.φ P ↔ P = ρ.parameterAtEmbedding (w.embedding.comp s.toRingHom) := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F φ.n
  obtain ⟨π', u, l⟩ := RamanujanSelberg.down F φ
  have sp : Sph φ.φ := h.sat.mono fun _ h => ⟨_, h⟩
  have D (v) := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F φ.n φ.φ π' v l).1
  have one := ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e he (ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e he φ.pos π' u φ.φ (h.sat.mono fun v h => (D v _ h).2 ▸ h)) w hw
  obtain ⟨_, -, ex, -⟩ := ArtinGaloisProofs.F8B_inf.core φ.pos φ.φ φ.cusp sp
  have ex := (ex w hw _).2 rfl
  obtain ⟨ρ', eq⟩ : ∃ ρ' : AutomorphicRepresentationsGL.Cusp f (Fin φ.n), ρ'.1 = π'.1.map (LinearMap.funLeft ℂ ℂ (AutomorphicRepresentationsGL.cjG s)) := ⟨⟨_, AutomorphicRepresentationsGL.isCusp_map_adelicTransport s π'.2⟩, rfl⟩
  obtain rfl : ρ' = ρ := by
    obtain ⟨_, a, b⟩ := AutomorphicTensorProduct.exists_common_member_of_satake_eq CyclicBaseChange.Top.inn {AutomorphicTensorProduct.cf ρ' φ.pos} {AutomorphicTensorProduct.cf ρ φ.pos} ((AutomorphicRepresentationsGL.plE s).surjective.le_map_cofinite (Filter.mem_map.2 (h.sat.mono fun v h => by
      change AutomorphicTensorProduct.satI _ _ = AutomorphicTensorProduct.satI _ _
      simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
      exact ((TotallyRealModularity.EllipticConductor.LocalMatrixIdentities.sph_sat s eq (AutomorphicRepresentationsGL.over_placeTransport s v)).2 (D v _ h).1).trans (D v _ h).2))) (by simp)
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val ((Multiset.mem_singleton.1 a).symm.trans (Multiset.mem_singleton.1 b)))).2
  rw [show ρ'.parameterAtEmbedding (w.embedding.comp s.toRingHom) = _ from parE_cuspTransport s eq ⟨w, hw⟩]
  exact ⟨one P, fun h => (one _ ex).trans h.symm ▸ ex⟩

end ArtinSoluble.X.CyclicBaseChange₂
