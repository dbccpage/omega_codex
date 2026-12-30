import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormLeibniz.PrimitiveDerivative
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizReindex

lemma card_ι_pos {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) : 0 < Fintype.card X.ι := by
  obtain ⟨σ₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hσ : ∃ σ, σ ∈ X.Φ := by
    by_cases h : σ₀ ∈ X.Φ
    · exact ⟨σ₀, h⟩
    · exact ⟨_, (X.typ σ₀).not.mp h |> not_not.mp⟩
  obtain ⟨σ, hσ⟩ := hσ
  have : Nonempty X.ι := ⟨(⟨σ, hσ⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩
  exact Fintype.card_pos

end ArtinGaloisProofs.OmegaLeibnizReindex

open ArtinGaloisProofs.OmegaLeibnizReindex in
theorem ArtinGalois.ThetaKernelLeibniz.omegaLeibnizOfKernel_holds : ArtinGalois.ThetaKernelLeibniz.OmegaLeibnizOfKernel := by
  unfold ArtinGalois.ThetaKernelLeibniz.OmegaLeibnizOfKernel
  intro hKS hKC hThC hW hDec hInv hThD
  unfold ArtinGalois.OmegaClosedThetaDecay.OmegaLeibniz
  intro hH _ _ K _ _ N X D φ η hD hη hφ a x hx v k
  unfold ArtinGalois.QuotientStokesForms.Hyp at hH
  obtain ⟨_, hT1a, _, _, hPS, _⟩ := hH
  have hKS' := fun a' => hKS hThD hT1a hPS K N X φ hφ a a'
  choose T hTs hTsum using hKS'
  have hTcl : ∀ a', ∀ p ∈ X.cone ×ˢ X.cone, extDeriv (T a') p = 0 := fun a' =>
    hKC (hThC hT1a) hThD hT1a hPS K N X φ hφ a a' (T a') (hTs a') (hTsum a')
  have ho : IsOpen (X.cone ×ˢ X.cone) := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)
  have hW' := fun a' => hW (X.H × X.H) X.δ (Fintype.card X.ι) X.q (X.cone ×ˢ X.cone) ho (T a') (ηE X η a')
    (hTs a') (ηE_smooth X hη a') (hTcl a') (ηE_closed X hη a')
  choose Ω hΩs hΩcl hΩf using hW'
  have hΩw : ∀ a', ∀ p ∈ X.cone ×ˢ X.cone, ∀ W, ((cN X : ℕ) : ℂ) • ArtinGalois.ThetaKernelLeibniz.omW X φ η a a' p W =
      Ω a' p (fun k => W ((eι X).symm (finSumFinEquiv.symm k))) := fun a' p hp W => by
    unfold cN; exact omega_eq X φ η a a' (T a') (Ω a') (hTsum a') (hΩf a') p hp W
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card X.ι = n + 1 := ⟨Fintype.card X.ι - 1, by have := card_ι_pos X; omega⟩
  have h : Fintype.card X.ι + X.q = n + (X.q + 1) := by omega
  have hI := fun a' p hp W => hInv K N X φ η hη hφ a a' p hp W
  have hβI := β_inv X φ η a x Ω hΩw hx h v k hI
  refine ⟨n, (finCongr hn.symm).trans (Fintype.equivFin X.ι).symm, fun y a' => βL X h v k (Ω a' (x, y)),
    ⟨fun a' => β_smooth X x Ω hΩs hx h v k a', hβI.1, hβI.2, β_supp X φ η a x Ω hΩw hη hx h v k,
      β_decay X φ η a x Ω hΩw hΩs hx h v k (fun a' => hDec hThD hT1a hPS K N X φ η hη hφ a a' x hx)⟩,
    fun z hz => β_ident X φ η a x Ω hΩw hΩs hΩcl hx hn h v k z hz⟩
