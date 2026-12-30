import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InvariantPairing.LocalHecke
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InvariantPairing.InvariantForm
set_option autoImplicit false
open NumberField
open scoped ComplexConjugate
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.HeckePairingTransfer.heckeAcrossPairing_holds : ArtinGalois.AutomorphicHeckeAnalysis.HeckePairingTransfer.HeckeAcrossPairing := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.HeckePairingTransfer.HeckeAcrossPairing
  intro k _ _ N Sg F A a π hN hAdm hF hA hP
  unfold ArtinGalois.AutomorphicHeckeAnalysis.HeckePairingTransfer.IsHeckeAlgebraOperator₂ at hA
  obtain ⟨e, μ, D, he, hPr, ψ, hψ, hne⟩ := hP
  have P1 : ∀ f : RamanujanSelberg.G k N → ℂ, ∀ u c, (∀ g, f (u * g) = c * f g) → ∀ g, A f (u * g) = c * A f g := by
    refine hA (fun A₀ _ => ∀ f : RamanujanSelberg.G k N → ℂ, ∀ u c, (∀ g, f (u * g) = c * f g) → ∀ g, A₀ f (u * g) = c * A₀ f g)
      (fun f u c hf g => hf g) ?_ ?_ ?_ ?_ ?_
    · intro w _ ϖ hϖ i hi f u c hf g
      have hfin := ((RamanujanSelberg.hkL k N w).2.2.2 ϖ hϖ i hi).1
      simp only [RamanujanSelberg.hecke]
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, hf]
    · intro w _ x _ f u c hf g
      show f (u * g * RamanujanSelberg.finitePlaceEmbedding w x) = c * f (g * RamanujanSelberg.finitePlaceEmbedding w x)
      rw [mul_assoc, hf]
    · intro A₁ a₁ A₂ a₂ h1 h2 f u c hf g
      simp only [Pi.add_apply]
      rw [h1 f u c hf, h2 f u c hf, mul_add]
    · intro c' A₁ a₁ h1 f u c hf g
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1 f u c hf]; ring
    · intro A₁ a₁ A₂ a₂ h1 h2 f u c hf g
      exact h1 (A₂ f) u c (h2 f u c hf) g
  obtain ⟨hμ, hD, hc, s, s0, c1, c2⟩ := hPr
  have hx0 : ∃ x0, A F (e.symm x0) ≠ 0 := by
    by_contra hc'
    push Not at hc'
    exact hne (by simp [RamanujanSelberg.ipK, hc'])
  obtain ⟨x0, hx0⟩ := hx0
  have descentField1 : AutomorphicRepresentationsGL.Cen (Submodule.span ℂ {fun x => F (e.symm x)}) s := by
    intro f hf t g
    obtain ⟨c0, rfl⟩ := Submodule.mem_span_singleton.1 hf
    obtain ⟨z', hz'⟩ := (RamanujanSelberg.isoB k N e he).2.2.2.2.1 (AutomorphicRepresentationsGL.aI t)
    obtain ⟨cz, hcz⟩ := hF.cen z'
    have h1 := P1 F _ cz hcz (e.symm x0)
    have h2 := c2 _ (Submodule.mem_span_singleton_self _) t x0
    simp only [← hz', map_mul, e.symm_apply_apply] at h2
    rw [h1] at h2
    have hcz' : cz = Complex.exp (s * t) := mul_right_cancel₀ hx0 h2
    simp only [Pi.smul_apply, smul_eq_mul, ← hz', map_mul, e.symm_apply_apply, hcz, ← hcz']
    ring
  have hPr0 : RamanujanSelberg.PairsWithCuspidal (fun x => F (e.symm x)) π μ D := ⟨hμ, hD, hc, s, s0, c1, descentField1⟩
  have hCb : RamanujanSelberg.Cb (fun x => F (e.symm x)) :=
    RamanujanSelberg.isoC RamanujanSelberg.isoB k N e _ he (by convert hF using 1; funext g; simp)
  obtain ⟨B, hRin, hinv, hpos, hip⟩ := ArtinGaloisProofs.InvariantPairingHecke.exB hCb hPr0
  have P2 : ∀ h : RamanujanSelberg.G k N → ℂ, (fun x => h (e.symm x)) ∈ RamanujanSelberg.TranslateSpanSup (fun x => F (e.symm x)) π →
      (∀ w ∉ Sg, ∀ x ∈ RamanujanSelberg.KO w N, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding w x) = h g) →
      (fun x => A h (e.symm x)) ∈ RamanujanSelberg.TranslateSpanSup (fun x => F (e.symm x)) π ∧
      (∀ w ∉ Sg, ∀ x ∈ RamanujanSelberg.KO w N, ∀ g, A h (g * RamanujanSelberg.finitePlaceEmbedding w x) = A h g) ∧
      ∀ χ ∈ π.fin, B (fun x => A h (e.symm x)) χ = a (RamanujanSelberg.satR π) * B (fun x => h (e.symm x)) χ := by
    refine hA (fun A₀ a₀ => ∀ h : RamanujanSelberg.G k N → ℂ, (fun x => h (e.symm x)) ∈ RamanujanSelberg.TranslateSpanSup (fun x => F (e.symm x)) π →
      (∀ w ∉ Sg, ∀ x ∈ RamanujanSelberg.KO w N, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding w x) = h g) →
      (fun x => A₀ h (e.symm x)) ∈ RamanujanSelberg.TranslateSpanSup (fun x => F (e.symm x)) π ∧
      (∀ w ∉ Sg, ∀ x ∈ RamanujanSelberg.KO w N, ∀ g, A₀ h (g * RamanujanSelberg.finitePlaceEmbedding w x) = A₀ h g) ∧
      ∀ χ ∈ π.fin, B (fun x => A₀ h (e.symm x)) χ = a₀ (RamanujanSelberg.satR π) * B (fun x => h (e.symm x)) χ)
      (fun h h1 h2 => ⟨h1, h2, fun χ _ => by simp⟩) ?_ ?_ ?_ ?_ ?_
    · intro w hw ϖ hϖ i hi h h1 h2
      have hfin := ((RamanujanSelberg.hkL k N w).2.2.2 ϖ hϖ i hi).1
      have htr := ArtinGaloisProofs.InvariantPairingHecke.tr_hecke e he w (RamanujanSelberg.blockScalarDiagonal i ϖ) h hfin
      refine ⟨?_, ?_, ?_⟩
      · rw [htr]
        exact Submodule.sum_mem _ fun c _ => hRin _ _ h1
      · intro w' hw' x hx g
        by_cases hww : w' = w
        · subst hww
          exact ArtinGaloisProofs.InvariantPairingHecke.hecke_K w' _ h (h2 w' hw') x hx g
        · exact ArtinGaloisProofs.InvariantPairingHecke.hecke_K' hww _ h (h2 w' hw') x hx g
      · intro χ hχ
        rw [htr]
        have hK : ∀ x ∈ RamanujanSelberg.KO w N, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w x) (fun y => h (e.symm y)) = fun y => h (e.symm y) :=
          fun x hx => by
            rw [ArtinGaloisProofs.InvariantPairingHecke.rightTranslate_jF_transport e he]
            funext y
            exact h2 w hw x hx _
        exact ArtinGaloisProofs.InvariantPairingHecke.invariantForm_hecke_sum_eq π B _ le_sup_right hinv hpos w _ h1 hK ϖ hϖ i hi hfin χ hχ
    · intro w hw x hx h h1 h2
      have hid : ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding w x) = h g := h2 w hw x hx
      simp only [hid, one_mul]
      exact ⟨h1, h2, fun _ _ => trivial⟩
    · intro A₁ a₁ A₂ a₂ hA1 hA2 h h1 h2
      obtain ⟨m1, k1, r1⟩ := hA1 h h1 h2
      obtain ⟨m2, k2, r2⟩ := hA2 h h1 h2
      have hs : (fun x => (A₁ + A₂) h (e.symm x)) = (fun x => A₁ h (e.symm x)) + (fun x => A₂ h (e.symm x)) := rfl
      refine ⟨hs ▸ Submodule.add_mem _ m1 m2, fun w hw x hx g => ?_, fun χ hχ => ?_⟩
      · simp only [Pi.add_apply]
        rw [k1 w hw x hx, k2 w hw x hx]
      · rw [hs, map_add, LinearMap.add_apply, r1 χ hχ, r2 χ hχ, Pi.add_apply, add_mul]
    · intro c A₁ a₁ hA1 h h1 h2
      obtain ⟨m1, k1, r1⟩ := hA1 h h1 h2
      have hs : (fun x => (c • A₁) h (e.symm x)) = c • (fun x => A₁ h (e.symm x)) := rfl
      refine ⟨hs ▸ Submodule.smul_mem _ c m1, fun w hw x hx g => ?_, fun χ hχ => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        rw [k1 w hw x hx]
      · rw [hs, map_smul, LinearMap.smul_apply, r1 χ hχ, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    · intro A₁ a₁ A₂ a₂ hA1 hA2 h h1 h2
      obtain ⟨m2, k2, r2⟩ := hA2 h h1 h2
      obtain ⟨m1, k1, r1⟩ := hA1 (A₂ h) m2 k2
      refine ⟨m1, k1, fun χ hχ => ?_⟩
      show B (fun x => A₁ (A₂ h) (e.symm x)) χ = (a₁ * a₂) (RamanujanSelberg.satR π) * _
      rw [r1 χ hχ, r2 χ hχ, Pi.mul_apply, mul_assoc]
  have hφ0 : (fun x => F (e.symm x)) ∈ RamanujanSelberg.TranslateSpanSup (fun x => F (e.symm x)) π :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨1, by funext g; simp [SymplecticTransfer.rt]⟩)
  obtain ⟨m, -, r⟩ := P2 F hφ0 hAdm.2.1
  have hψV : ψ ∈ RamanujanSelberg.TranslateSpanSup (fun x => F (e.symm x)) π := Submodule.mem_sup_right hψ.1
  have key := r ψ hψ
  rw [hip _ m _ hψV, hip _ hφ0 _ hψV] at key
  refine ⟨⟨e, μ, D, he, hPr0, ψ, hψ, fun h0 => ?_⟩, fun h0 => ?_⟩
  · rw [h0, mul_zero] at key
    exact hne key
  · rw [h0, zero_mul] at key
    exact hne key
