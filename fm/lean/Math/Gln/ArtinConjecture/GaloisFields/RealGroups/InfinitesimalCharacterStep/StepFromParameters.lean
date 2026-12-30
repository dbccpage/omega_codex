import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.SatakeOfFiniteVector
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.StepInfinitesimalCharacter
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem sp_eq {φ χ : RamanujanSelberg.G k n → ℂ} (hφ : ArtinGalois.Aut.Sph φ) (hχ : ArtinGalois.Aut.Sph χ)
    (h : ∀ᶠ v in Filter.cofinite, ∀ a, RamanujanSelberg.Sat v φ a ↔ RamanujanSelberg.Sat v χ a) : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan χ := by
  unfold ArtinGalois.Aut.SatakeSpan
  congr 1
  ext ψ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, c, hs⟩
    exact ⟨hχ, c, (hs.and h).mono fun v hv a ha => hv.1 a ((hv.2 a).2 ha)⟩
  · rintro ⟨-, c, hs⟩
    exact ⟨hφ, c, (hs.and h).mono fun v hv a ha => hv.1 a ((hv.2 a).1 ha)⟩

theorem sat_iff (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (hE : RamanujanSelberg.IsAdelicModelComparison e) {φ : RamanujanSelberg.G k n → ℂ} {π : AutomorphicRepresentationsGL.Cusp k (Fin n)}
    (hl : RamanujanSelberg.Link φ π) {ψ : RamanujanSelberg.GK k n → ℂ} (hψ : ψ ∈ π.fin) (h0 : ψ ≠ 0) (v : RamanujanSelberg.Pl k) {a a' : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) (ha' : RamanujanSelberg.Sat v (fun g => ψ (e g)) a') (c : Multiset ℂ) :
    RamanujanSelberg.Sat v φ c ↔ RamanujanSelberg.Sat v (fun g => ψ (e g)) c := by
  have L := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n φ π v hl).1
  obtain ⟨hS, hsa⟩ := L a ha
  have hcard : Multiset.card (RamanujanSelberg.satR π v) = n := hsa ▸ ha.1
  have e' := sat_fin e hE π v hψ h0 hS hcard ha'
  constructor
  · intro hc
    rw [← (L c hc).2, ← e']
    exact ha'
  · intro hc
    rw [sat_fin e hE π v hψ h0 hS hcard hc, hsa]
    exact ha

theorem inf_emb (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (w : InfinitePlace k) (hw : w.IsComplex) (τ : k →+* ℂ)
    (hτ : InfinitePlace.mk τ = w) (h : τ = w.embedding) : π.inf τ = AutomorphicRepresentationsGL.pz (π.parC ⟨w, hw⟩) := by
  subst hτ
  unfold AutomorphicRepresentationsGL.Cusp.inf
  rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw), if_pos h]

theorem inf_conj (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (w : InfinitePlace k) (hw : w.IsComplex) (τ : k →+* ℂ)
    (hτ : InfinitePlace.mk τ = w) (h : τ ≠ w.embedding) : π.inf τ = AutomorphicRepresentationsGL.antiholomorphicExponents (π.parC ⟨w, hw⟩) := by
  subst hτ
  unfold AutomorphicRepresentationsGL.Cusp.inf
  rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw), if_neg h]

theorem icc_neg (b : ℕ) : (Finset.Icc (-(b : ℤ)) b).val.map (fun j => -j) = (Finset.Icc (-(b : ℤ)) b).val := by
  refine (Multiset.Nodup.ext ((Finset.Icc _ _).nodup.map neg_injective) (Finset.Icc _ _).nodup).2 fun x => ?_
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨-x, ⟨by omega, by omega⟩, by omega⟩

theorem pz_stepPar_eq_map_stepW (b κ : ℕ) :
    AutomorphicRepresentationsGL.pz (ArtinGalois.Aut.stepPar b (κ : ℤ)) = (ArtinGalois.Data.stepWeights b κ).map fun a : ℤ => (a : ℂ) := by
  simp only [AutomorphicRepresentationsGL.pz, ArtinGalois.Aut.stepPar, ArtinGalois.Data.stepWeights, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  push_cast
  ring

theorem qz_stepPar_eq_map_stepW (b κ : ℕ) :
    AutomorphicRepresentationsGL.antiholomorphicExponents (ArtinGalois.Aut.stepPar b (κ : ℤ)) = (ArtinGalois.Data.stepWeights b κ).map fun a : ℤ => (a : ℂ) := by
  rw [← pz_stepPar_eq_map_stepW]
  simp only [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, ArtinGalois.Aut.stepPar, Multiset.map_map, Function.comp_def]
  conv_rhs => rw [← icc_neg b, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

end ArtinGaloisProofs.StepInfinitesimalCharacter
