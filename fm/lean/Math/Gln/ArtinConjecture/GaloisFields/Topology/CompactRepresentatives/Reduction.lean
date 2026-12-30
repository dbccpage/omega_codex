import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CompactRepresentatives
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CompactRepresentative
open ArtinGalois.CompactRepresentativeBorel
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinSoluble

theorem formExtDeriv_apply {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m n : ℕ} (h : m + 1 = n)
    (β : X.ValuedDifferentialForm m) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin n → X.H) :
    dF X h β x a v = extDeriv (β · a) x (fun i => v (Fin.cast h i)) := by
  subst h; rfl

theorem compactRep_of_split (hB : BorelNear) (hD : DiffSInv) (hM : CptOfFar) : ArtinGalois.StraightSimplexDeRham.CompactRep := by
  unfold ArtinGalois.StraightSimplexDeRham.CompactRep
  intro K _ _ N X E _ _ e Φ 𝒱 k eq hMa hStd f η hW hC w0 hw0 hEx
  obtain ⟨c, hc, h0 | ⟨m, h, β, hβ, hβw⟩⟩ := hB K N X E e Φ 𝒱 k eq hMa hStd f η hW hC w0 hw0 hEx
  · exact ⟨w0, hM K N X X.q w0 c hStd hc hw0 h0, Or.inl fun _ _ _ => rfl⟩
  · refine ⟨fun x a => w0 x a - dF X h β x a, hM K N X X.q _ c hStd hc (hD K N X m X.q h w0 β hw0 hβ) ?_, ?_⟩
    · intro a x hx hs
      rw [hβw a x hx hs, sub_self]
    · refine Or.inr ⟨m, h, β, hβ, fun a x _ v => ?_⟩
      simp only [ContinuousAlternatingMap.sub_apply, sub_sub_cancel, formExtDeriv_apply]

end ArtinGaloisProofs.CompactRepresentative
