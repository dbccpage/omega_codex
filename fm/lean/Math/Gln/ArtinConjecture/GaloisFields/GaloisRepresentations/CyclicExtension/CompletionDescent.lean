import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.CompletionDescentCore
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open IsLocalRing
noncomputable section

theorem ArtinGalois.ReciprocityTheoremAssembly.r14_T_holds : ArtinGalois.ReciprocityTheoremAssembly.CyclicExtensionTrace := by
  intro hAlg hs h12 p _ 𝓦 hL 𝔰
  obtain ⟨-, hE, -, hF, -⟩ := hAlg
  obtain ⟨e, he1, he2⟩ := 𝔰.gam.coord
  obtain ⟨J, hJ⟩ := hL.und 𝔰.i 𝔰.k
  have hP : 𝔰.a'.P = (𝓦.ax 𝔰.i 𝔰.k).P.comap (𝓦.bc 𝔰.h 𝔰.k).b := by
    show RingHom.ker ((MvPowerSeries.map _).comp 𝔰.a'.ax) =
      (RingHom.ker ((MvPowerSeries.map _).comp (𝓦.ax 𝔰.i 𝔰.k).ax)).comap _
    rw [RingHom.comap_ker, 𝔰.pull.1]
    rfl
  have hT' := (𝓦.Y 𝔰.i' 𝔰.k).cover
  have hT := (𝓦.Y 𝔰.i 𝔰.k).cover
  haveI : IsNoetherianRing (𝓦.Y 𝔰.i' 𝔰.k).T := by
    have := hT'.2.2.2.1; exact Algebra.FiniteType.isNoetherianRing (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) _
  haveI : IsNoetherianRing (𝓦.Y 𝔰.i 𝔰.k).T := by
    have := hT.2.2.2.1; exact Algebra.FiniteType.isNoetherianRing (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) _
  have hcore := fun j a ha c ix => ArtinGaloisProofs.r14_t.core hE hF hs h12 hT' hT (𝓦.sm 𝔰.h 𝔰.k) (𝓦.bc 𝔰.h 𝔰.k).b
    (𝓦.bc 𝔰.h 𝔰.k).hb 𝔰.γ 𝔰.gam.inv e he1 he2 (𝓦.ax 𝔰.i 𝔰.k).P 𝔰.a'.P hP J hJ 𝔰.et 𝔰.γh 𝔰.hγ 𝔰.σ' 𝔰.hσ'
    𝔰.sh 𝔰.hsh 𝔰.Φ j a ha c ix
  refine ⟨(hcore 0 Fin.elim0 (fun l => Fin.elim0 l) 0 Fin.elim0).1, ⟨?_, ?_⟩, ?_⟩
  · have k1 := ArtinGaloisProofs.r14_t.hat_comp _ _ _ _ _ 𝔰.σ' 𝔰.bh 𝔰.hσ' 𝔰.hbh
    have k2 := ArtinGaloisProofs.r14_t.hat_comp _ _ _ _ _ 𝔰.sh 𝔰.Φ.σ 𝔰.hsh 𝔰.Φ.hσ
    rw [show (𝓦.bc 𝔰.h 𝔰.k).b.comp (algebraMap _ _) =
      (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) (𝓦.Y 𝔰.i 𝔰.k).T).comp (𝓦.sm 𝔰.h 𝔰.k).toRingHom from
      RingHom.ext (𝓦.bc 𝔰.h 𝔰.k).hb] at k1
    have key := ArtinGaloisProofs.r14_t.hat_ext _ _ _ _ _ k1 k2
    show (𝔰.Φ.e.comp 𝔰.bh).comp 𝔰.σ' = _
    rw [RingHom.comp_assoc, key, RingHom.comp_assoc]
  · have k1 := ArtinGaloisProofs.r14_t.hat_comp _ _ _ _ _ 𝔰.γh 𝔰.bh 𝔰.hγ 𝔰.hbh
    rw [show (𝓦.bc 𝔰.h 𝔰.k).b.comp 𝔰.γ.toRingHom = (𝓦.bc 𝔰.h 𝔰.k).b from
      RingHom.ext 𝔰.gam.inv] at k1
    have key := ArtinGaloisProofs.r14_t.hat_ext _ _ _ _ _ k1 𝔰.hbh
    show (𝔰.Φ.e.comp 𝔰.bh).comp 𝔰.γh = _
    rw [RingHom.comp_assoc, key]
    rfl
  · intro j a ha c ix
    obtain ⟨-, s, hs⟩ := hcore j a ha c ix
    refine ⟨s, hs.trans ?_⟩
    push_cast
    ring
