import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.a12_as

theorem dn_cen (K : Type) [Field K] [NumberField K] (f : RamanujanSelberg.Form K) :
    ∃ (π : AutomorphicRepresentationsGL.Cusp K (Fin f.n)) (e : RamanujanSelberg.G K f.n ≃ₜ* RamanujanSelberg.GK K f.n) (s : ℂ), RamanujanSelberg.IsAdelicModelComparison e ∧ s.re = 0 ∧ AutomorphicRepresentationsGL.Cen π.1 s ∧
      AutomorphicRepresentationsGL.Cen (Submodule.span ℂ {fun x => f.φ (e.symm x)}) s ∧ RamanujanSelberg.Link f.φ π := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K f.n
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB K f.n e he
  set ph : RamanujanSelberg.GK K f.n → ℂ := fun x => f.φ (e.symm x) with hph
  have hc : ∀ g, ph (e g) = f.φ g := fun g => by simp [hph]
  have hfun : (fun g => ph (e g)) = f.φ := funext hc
  have hcb : RamanujanSelberg.Cb ph := RamanujanSelberg.isoC RamanujanSelberg.isoB K f.n e ph he (by rw [hfun]; exact f.cusp)
  obtain ⟨π, μ, D, hPr, ψ, hψ, hne⟩ := RamanujanSelberg.cuspFormPairsWithCuspidal_holds K f.n ph f.pos hcb
  obtain ⟨B, hS, hB⟩ := RamanujanSelberg.spec2 K f.n ph π μ D f.pos hcb hPr
  have hex : ∃ ψ ∈ π.fin, B ph ψ ≠ 0 := ⟨ψ, hψ, by rw [hB ψ hψ.1]; exact hne⟩
  obtain ⟨-, -, -, s, h0, h1, h2⟩ := hPr
  refine ⟨π, e, s, he, h0, h1, h2, ?_, ?_⟩
  · intro v hv
    have key : ∀ k g, ph (e g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) = f.φ (g * RamanujanSelberg.finitePlaceEmbedding v k) := fun k g => by
      rw [← hjF v k, ← map_mul, hc]
    have hset : {k | SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) ph = ph} = {k | ∀ g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = f.φ g} := by
      ext k
      constructor
      · intro h g
        exact (key k g).symm.trans ((congrFun h (e g)).trans (hc g))
      · intro h
        funext x
        obtain ⟨g, rfl⟩ := e.surjective x
        exact (key k g).trans ((h g).trans (hc g).symm)
    obtain ⟨y, hy, hA⟩ := RamanujanSelberg.finV K f.n ph π B v hS hex (by rw [hset]; exact hv)
    refine ⟨y, hy, fun ι _ c g h => hA ι c g ?_⟩
    funext x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [Finset.sum_apply, Pi.zero_apply, ← h x]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (key (g i) x)
  · intro τ l hI
    obtain ⟨𝕜, _, j, hj, hi⟩ := RamanujanSelberg.FunctionRepresentationPassage.exists_infA_iff_infAt π (RamanujanSelberg.jAll K f.n π) τ
    have hIA : RamanujanSelberg.HasInfCharProductModel τ ph l := (RamanujanSelberg.infE RamanujanSelberg.isoB K f.n e ph τ l he).1 (by rw [hfun]; exact hI)
    exact (RamanujanSelberg.pairedInfCharTransfer_holds RamanujanSelberg.capCalc RamanujanSelberg.weak RamanujanSelberg.smFam RamanujanSelberg.smT K f.n ph π B 𝕜 j l (π.inf τ) hS hex hj ((hi _ _).1 hIA)
      fun ψ hψ => (hi _ _).1 (RamanujanSelberg.fin_inf K f.n π ψ hψ τ)).symm

end ArtinGaloisProofs.a12_as
