import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.UnramifiedTwist
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.StandardAdditiveCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonGammaBounds
open ArtinGalois.Par
open LocalCorrespondence (lf WD)

variable {x : LocalCorrespondence.LF} {n m : ℕ} {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec}

theorem eps_indep (hL : LocalCorrespondence.LLC) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (h' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') (V : WD x n) (D : LocalCorrespondence.Ms x) (Φ : x.W) (s : ℂ) :
    V.eps ε Φ D.ψ s = V.eps ε' Φ D.ψ s := by
  obtain ⟨-, -, -, hA, hE, -⟩ := hL
  have e : a = a' := hA a a' h.1 h'.1
  subst e
  unfold LocalCorrespondence.WD.eps
  rw [← tr_tw, hE a ε ε' h.1 h.2.1 h'.2.1 x D n]

theorem detOn_congr (A B : LocalCorrespondence.Mat n) (S : Submodule ℂ (Fin n → ℂ)) (h : ∀ v ∈ S, A.mulVecLin v = B.mulVecLin v) :
    LocalCorrespondence.detOn A S = LocalCorrespondence.detOn B S := by
  have e : (∀ v ∈ S, A.mulVecLin v ∈ S) ↔ ∀ v ∈ S, B.mulVecLin v ∈ S :=
    forall₂_congr fun v hv => by rw [h v hv]
  unfold LocalCorrespondence.detOn
  by_cases c : ∀ v ∈ S, A.mulVecLin v ∈ S
  · rw [dif_pos c, dif_pos (e.1 c)]
    congr 1
    ext v : 1
    exact Subtype.ext (h v.1 v.2)
  · rw [dif_neg c, dif_neg (fun d => c (e.2 d))]

theorem frob_eq (V : WD x n) {Φ Φ' : x.W} (h : LocalCorrespondence.LF.deg Φ = LocalCorrespondence.LF.deg Φ') {v : Fin n → ℂ} (hv : v ∈ V.inv) :
    (V.ρ Φ).mulVecLin v = (V.ρ Φ').mulVecLin v := by
  have hd : LocalCorrespondence.LF.deg (Φ'⁻¹ * Φ) = 0 := by
    have h1 := deg_mul Φ'⁻¹ Φ
    have h2 := deg_mul Φ'⁻¹ Φ'
    rw [inv_mul_cancel, deg_one] at h2
    omega
  have h3 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hv (Φ'⁻¹ * Φ)) hd
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h3
  calc (V.ρ Φ).mulVecLin v = (V.ρ (Φ' * (Φ'⁻¹ * Φ))).mulVecLin v := by rw [mul_inv_cancel_left]
    _ = (V.ρ Φ').mulVecLin v := by
      rw [map_mul, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, h3]

theorem eps_phi (V : WD x n) {Φ Φ' : x.W} (h : LocalCorrespondence.LF.deg Φ = LocalCorrespondence.LF.deg Φ') (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps ε Φ ψ s = V.eps ε Φ' ψ s := by
  unfold LocalCorrespondence.WD.eps
  have k : ∀ c : ℂ, ∀ v ∈ V.inv, (c • V.ρ Φ).mulVecLin v = (c • V.ρ Φ').mulVecLin v := fun c v hv => by
    have := frob_eq V h hv
    simp only [Matrix.mulVecLin_apply] at this
    simp only [Matrix.mulVecLin_apply, Matrix.smul_mulVec, this]
  rw [detOn_congr _ _ V.inv (k _), detOn_congr _ _ V.inertiaInvariantsKerMonodromy fun v hv => k _ v hv.1]

theorem iso_trans {V U Z : WD x n} (h : V.Iso U) (h' : U.Iso Z) : V.Iso Z :=
  (ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).2 (((ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).1 h).trans ((ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).1 h'))

theorem aW_eq_of_isL (hL : LocalCorrespondence.LLC) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (h' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') (V : WD x n) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε' V := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  simp only [eps_indep hL h h' V]

theorem aW_eq_of_iso {V U : WD x n} (h : V.Iso U) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  simp only [fun Φ => (iso_facts h Φ).2 ε]

theorem aW_cast_eq (h : n = m) (V : WD x n) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (h ▸ V : WD x m) = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := by
  subst h; rfl

variable {F : Type} [Field F] [NumberField F]

theorem ofForm_r (hL : LocalCorrespondence.LLC) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (h' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') {f : RamanujanSelberg.Form F} {φ : Fam F}
    (hf : OfForm r f φ) : OfForm r' f φ := by
  obtain ⟨-, -, -, -, -, hR, -⟩ := hL
  obtain ⟨hn, π, ψ, hπ, ⟨hr, hi⟩, hx⟩ := hf
  refine ⟨hn, π, ψ, hπ, ⟨fun v => ?_, hi⟩, hx⟩
  obtain ⟨σ, h1, h2⟩ := hr v
  exact ⟨σ, h1, iso_trans (hR a' ε' r' a ε r h' h _ _ σ) h2⟩

theorem fIso_of_ofForm (hC : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} (hf : ArtinGalois.Aut.Sph f.φ) {φ φ' : Fam F}
    (h1 : OfForm r f φ) (h2 : OfForm r f φ') : IsLocallyIsomorphicFamily φ φ' := by
  obtain ⟨-, hu⟩ := hC a ε r h F (single f) fun _ => hf
  obtain ⟨-, -, -, h3⟩ := hu φ (ArtinGaloisProofs.LocalParameterResInd.single_iff.2 h1)
  exact h3 φ' (ArtinGaloisProofs.LocalParameterResInd.single_iff.2 h2)

theorem ofForm_ex (hC : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} (hf : ArtinGalois.Aut.Sph f.φ) :
    ∃ φ, OfForm r f φ := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := hC a ε r h F (single f) fun _ => hf
  exact ⟨φ, ArtinGaloisProofs.LocalParameterResInd.single_iff.1 hφ⟩

theorem prod_indep (hL : LocalCorrespondence.LLC) (hC : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (h' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') {f g : RamanujanSelberg.Form F}
    (hf : ArtinGalois.Aut.Sph f.φ) (hg : ArtinGalois.Aut.Sph g.φ) {φ ψ η φ' ψ' η' : Fam F} {D D' : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)}
    {Φ Φ' : ∀ v : RamanujanSelberg.Pl F, (lf v).W} (h1 : OfForm r f φ) (h2 : OfForm r g ψ) (h3 : IsTensorFamily₃ φ ψ η)
    (h1' : OfForm r' f φ') (h2' : OfForm r' g ψ') (h3' : IsTensorFamily₃ φ' ψ' η') (hD : StdPsi D) (hD' : StdPsi D')
    (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ') (s : ℂ) :
    ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s = ∏ᶠ v, (η'.fin v).eps ε' (Φ' v) (D' v).ψ s := by
  refine finprod_congr fun v => ?_
  rw [eps_indep hL h h' (η.fin v) (D v), eps_phi (η.fin v) (show LocalCorrespondence.LF.deg (Φ v) = LocalCorrespondence.LF.deg (Φ' v) by rw [hΦ v, hΦ' v]),
    stdPsi_uniq hD hD' v]
  obtain ⟨-, hn1, e1⟩ := ArtinGaloisProofs.LocalParameterResInd.family_iso_iff.1 (fIso_of_ofForm hC h hf h1 (ofForm_r hL h' h h1'))
  obtain ⟨-, hn2, e2⟩ := ArtinGaloisProofs.LocalParameterResInd.family_iso_iff.1 (fIso_of_ofForm hC h hg h2 (ofForm_r hL h' h h2'))
  have k : ∀ {n₁ n₂ n₃ : ℕ} {V W : WD (lf v) n₁} {V' W' : WD (lf v) n₂} {U U' : WD (lf v) n₃},
      V.Iso W → V'.Iso W' → V.IsTensorProductWD V' U → W.IsTensorProductWD W' U' → U.Iso U' := fun {_ _ _ _ _ _ _ U U'} hV hV' t t' =>
    ArtinGaloisProofs.LocalParameterResInd.isTensor_unique₂ (ArtinGaloisProofs.LocalParameterResInd.isTensor_symm₂ (ArtinGaloisProofs.LocalParameterResInd.isTensor_congr hV' ((ArtinGaloisProofs.LocalParameterResInd.iso_iff U U).2 rfl)
      (ArtinGaloisProofs.LocalParameterResInd.isTensor_symm₂ (ArtinGaloisProofs.LocalParameterResInd.isTensor_congr hV ((ArtinGaloisProofs.LocalParameterResInd.iso_iff U U).2 rfl) t)))) t'
  obtain ⟨p, φf, _, _, _, _, _⟩ := φ
  obtain ⟨p', φf', _, _, _, _, _⟩ := φ'
  obtain ⟨q, ψf, _, _, _, _, _⟩ := ψ
  obtain ⟨q', ψf', _, _, _, _, _⟩ := ψ'
  obtain ⟨l, ηf, _, _, _, _, _⟩ := η
  obtain ⟨l', ηf', _, _, _, _, _⟩ := η'
  dsimp only at hn1 hn2
  subst hn1 hn2
  obtain ⟨t0, t⟩ := h3
  obtain ⟨t0', t'⟩ := h3'
  obtain rfl : l = l' := (t0 v).1.trans (t0' v).1.symm
  exact (iso_facts (k ((ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).2 (e1 v)) ((ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).2 (e2 v)) (t0 v) (t0' v))
    (Φ' v)).2 ε' (D' v).ψ s

end ArtinGaloisProofs.EpsilonGammaBounds
