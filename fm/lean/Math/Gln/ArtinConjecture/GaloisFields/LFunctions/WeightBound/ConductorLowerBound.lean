import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.FiniteBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW Matrix

theorem wd_iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem isTen_iso {x : LocalCorrespondence.LF} {n m l : ℕ} {V₀ V : LocalCorrespondence.WD x n} {V' : LocalCorrespondence.WD x m} {U : LocalCorrespondence.WD x l}
    (hiso : V₀.Iso V) (h : V.IsTensorProductWD V' U) : V₀.IsTensorProductWD V' U := by
  obtain ⟨X, hXN, hXρ⟩ := hiso
  obtain ⟨hl, t, hspan, ht⟩ := h
  refine ⟨hl, t ∘ₗ (Matrix.mulVecLin X.val), ?_, fun a b => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff, ← hspan]
    apply Submodule.span_mono
    rintro c ⟨a, b, rfl⟩
    refine ⟨(X⁻¹ : GL (Fin n) ℂ).val *ᵥ a, b, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [(ht (X.val *ᵥ a) b).1, Matrix.mulVec_mulVec, hXN, ← Matrix.mulVec_mulVec]
  · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [(ht (X.val *ᵥ a) b).2 w, Matrix.mulVec_mulVec, hXρ w, ← Matrix.mulVec_mulVec]

theorem exists_isTen_dim_mul_aW_eq {x : LocalCorrespondence.LF} {n m l : ℕ} {V : LocalCorrespondence.WD x n} {V' : LocalCorrespondence.WD x m} {U : LocalCorrespondence.WD x l} (ε : LocalCorrespondence.EpsilonFactorFunction)
    (h : V.IsTensorProductWD V' U) : ∃ U' : LocalCorrespondence.WD x (n * m), V.IsTensorProductWD V' U' ∧ weilDeligneArtinConductor ε U' = weilDeligneArtinConductor ε U := by
  have hl := h.1
  subst hl
  exact ⟨U, h, rfl⟩

theorem deep_apply (hCD : CondDeep) (hEP : ArtinGalois.BaseChangeLemmaOfInputs.EllPar) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF} {n n' m e : ℕ} (h : n = n') (σ : LocalCorrespondence.Irr x n) (hp : n.Prime) (ho : Odd n)
    (he : 2 ≤ e) (hEll : ArtinGalois.EllipticPrimeRank.Ell e σ) (V : LocalCorrespondence.WD x n') (V' : LocalCorrespondence.WD x m) (hiso : (h ▸ r x n σ).Iso V)
    (U : LocalCorrespondence.WD x (n' * m)) (hten : V.IsTensorProductWD V' U) (hmn : m < n') :
    n' * m * e ≤ weilDeligneArtinConductor ε U ∧ n' * weilDeligneArtinConductor ε V' ≤ weilDeligneArtinConductor ε U := by
  subst h
  obtain ⟨hirr, -, hz, haw, htw⟩ := hEP a ε r hL x n e σ hp ho he hEll
  have := hCD a ε r hL x n m e (r x n σ) V' U hp hmn he hirr hz haw htw (isTen_iso hiso hten)
  exact ⟨this.1, this.2.1⟩

theorem aExp_le {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hCF : LocalComponentsExistUnique₂)
    {F : Type} [Field F] [NumberField F] (g : RamanujanSelberg.Form F) (hg : ArtinGalois.Aut.Sph g.φ) (ψ : ArtinGalois.Par.Fam F)
    (hψ : ArtinGalois.Par.OfForm r g ψ) (v : RamanujanSelberg.Pl F) : aExp g v ≤ weilDeligneArtinConductor ε (ψ.fin v) := by
  obtain ⟨h, hpar⟩ := (hCF a ε r hL F g hg).2.2 ψ hψ
  unfold aExp
  by_cases hS : {c : ℕ | ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r v g.φ V → weilDeligneArtinConductor ε V = c}.Nonempty
  · obtain ⟨c, hc⟩ := hS
    have key : ∀ {n m : ℕ} (h : n = m) (W : LocalCorrespondence.WD (LocalCorrespondence.lf v) m), h ▸ (h.symm ▸ W) = W := by
      intro n m h W; subst h; rfl
    have key2 : ∀ {n m : ℕ} (h : m = n) (W : LocalCorrespondence.WD (LocalCorrespondence.lf v) m), weilDeligneArtinConductor ε (h ▸ W) = weilDeligneArtinConductor ε W := by
      intro n m h W; subst h; rfl
    have hP : ArtinGalois.Aut.HasFiniteLocalParameter r v g.φ (h.symm ▸ ψ.fin v) := (hpar v _).2 (by rw [key]; exact wd_iso_refl _)
    have := hc a ε r hL _ hP
    rw [key2] at this
    rw [this]
    exact Nat.sInf_le hc
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [hS, Nat.sInf_empty]; exact Nat.zero_le _

theorem condLow_of (hEL : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.EntirenessBoundedConductor.EllLoc) (hFB : ArtinGaloisProofs.a12_wt.FixBd) :
    ArtinGaloisProofs.a12_wt.CondLow := by
  intro hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k _ _ hk Tw R hR
  obtain ⟨B, hB⟩ := hFB hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k hk Tw
  refine ⟨Tw.N * (R * B), ?_⟩
  intro a ε r hIsL e t f g φ ψ η hmem hg hgR hφ hψ hη
  have hfN : f.n = Tw.N := hmem.1.1
  have hφn : f.n = φ.n := hφ.1
  have hψn : g.n = ψ.n := hψ.1
  have hsf : ArtinGalois.Aut.Sph f.φ := member_sph Tw hmem
  have hA := fun v => aExp_le hIsL ht.compF g hg.1 ψ hψ v
  have hU : ∀ v, ∃ U' : LocalCorrespondence.WD (LocalCorrespondence.lf v) (φ.n * ψ.n), (φ.fin v).IsTensorProductWD (ψ.fin v) U' ∧ weilDeligneArtinConductor ε U' = weilDeligneArtinConductor ε (η.fin v) :=
    fun v => exists_isTen_dim_mul_aW_eq ε (hη.1 v)
  have hdeep : ∀ v ∈ Tw.Sd, φ.n * ψ.n * e ≤ weilDeligneArtinConductor ε (η.fin v) ∧ φ.n * weilDeligneArtinConductor ε (ψ.fin v) ≤ weilDeligneArtinConductor ε (η.fin v) := by
    intro v hv
    obtain ⟨U', hten, hUeq⟩ := hU v
    obtain ⟨⟨σ, hloc, -⟩, -⟩ := (ht.compF a ε r hIsL k f hsf).1 v
    have hell : Elliptic e v f := hmem.2.2.2.1 v hv
    have hEll := hEL hsp hsl k f e v σ hsf hell hloc
    obtain ⟨h, hpar⟩ := (ht.compF a ε r hIsL k f hsf).2.2 φ hφ
    have hiso := (hpar v (r (LocalCorrespondence.lf v) f.n σ)).1 ⟨σ, hloc, wd_iso_refl _⟩
    have hp : f.n.Prime := by rw [hfN]; exact Tw.prime
    have ho : Odd f.n := by rw [hfN]; exact Tw.odd
    have hmn : ψ.n < φ.n := by rw [← hψn, ← hφn, hfN]; omega
    have := deep_apply hcd hep hIsL h σ hp ho hell.1 hEll (φ.fin v) (ψ.fin v) hiso U' hten hmn
    rw [hUeq] at this
    exact this
  have hoff : ∀ v, v ∉ Tw.Sd → v ∉ Tw.Sf → weilDeligneArtinConductor ε (η.fin v) = φ.n * weilDeligneArtinConductor ε (ψ.fin v) := by
    intro v hd hf
    obtain ⟨U', hten, hUeq⟩ := hU v
    have hvS : v ∉ Tw.S := by simp [Tower.S, hd, hf]
    have hunr := ((hnp a ε r hIsL k f φ hφ).2.1 v (t ⟨v, hvS⟩) (hmem.2.2.1 ⟨v, hvS⟩)).1
    rw [← hUeq]
    exact (hct a ε r hIsL (LocalCorrespondence.lf v) φ.n ψ.n (φ.fin v) (ψ.fin v) U' hten).2.2 hunr
  have hNφ : φ.n = Tw.N := by rw [← hφn, hfN]
  have hgψ : g.n = ψ.n := hψn
  refine ⟨fun v hv => ?_, fun v hvf => ?_, fun v => ?_⟩
  · have := (hdeep v hv).1; rw [hNφ, ← hψn] at this; exact this
  · by_cases hvd : v ∈ Tw.Sd
    · have := (hdeep v hvd).2; rw [hNφ] at this
      exact le_trans (Nat.mul_le_mul_left _ (hA v)) this
    · rw [hoff v hvd hvf, hNφ]; exact Nat.mul_le_mul_left _ (hA v)
  · by_cases hvf : v ∈ Tw.Sf
    · obtain ⟨U', hten, hUeq⟩ := hU v
      have h2 := (hct a ε r hIsL (LocalCorrespondence.lf v) φ.n ψ.n (φ.fin v) (ψ.fin v) U' hten).2.1
      have hBv := hB a ε r hIsL e t f φ hmem hφ v hvf
      have hAv := hA v
      generalize weilDeligneArtinConductor ε (φ.fin v) = X at h2 hBv
      generalize weilDeligneArtinConductor ε (ψ.fin v) = Y at h2 hAv
      rw [hUeq, hNφ] at h2
      have h3 : ψ.n * X ≤ R * B := Nat.mul_le_mul (by rw [← hψn]; exact hgR) hBv
      have h4 := Nat.mul_le_mul_left Tw.N hAv
      have h5 := Nat.mul_le_mul_left Tw.N h3
      omega
    · by_cases hvd : v ∈ Tw.Sd
      · have := (hdeep v hvd).2; rw [hNφ] at this
        have h4 := Nat.mul_le_mul_left Tw.N (hA v)
        omega
      · rw [hoff v hvd hvf, hNφ]
        have h4 := Nat.mul_le_mul_left Tw.N (hA v)
        omega
end ArtinGaloisProofs.a12_wt
