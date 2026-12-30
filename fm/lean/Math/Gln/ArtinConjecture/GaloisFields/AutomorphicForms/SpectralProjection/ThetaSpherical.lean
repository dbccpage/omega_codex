import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.LocalComponentMap
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AsaiFamilyMasses

section thko
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
  {κ : ℕ} {O : ℝ}

theorem finiteTestFunction_act_integralGL (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (S : Sys T Tw n gc g κ O)
    (X : Finset (places k).V × RamanujanSelberg.G k (2 * n + 1)) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S X) (i : ArtinGalois.PW.Fam Tw) (w : RamanujanSelberg.Pl k)
    (hw : ∀ v ∈ X.1, w ≠ v.1 ∧ w ≠ conjOf v.1) (x : GL (Fin (2 * n + 1)) (w.adicCompletion k))
    (hx : x ∈ RamanujanSelberg.KO w (2 * n + 1)) (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) :
    S.Φf i 0 (g.act s (RamanujanSelberg.finitePlaceEmbedding w x)) = S.Φf i 0 s := by
  obtain ⟨hWS, hbar, -, -, hcpt, -, hD⟩ := hX
  obtain ⟨D, hStd, -⟩ := hD i 0 (fun p hp => by simp at hp)
  obtain ⟨f, -, -, hPure, -, hloc⟩ := hStd
  obtain ⟨hprod, -, hTs, hTi⟩ := hPure
  have hJ : ∀ v, cpt v (RamanujanSelberg.finitePlaceEmbedding w x) ∈ RamanujanSelberg.KO v (2 * n + 1) := fun v => localComponent_finiteEmbedding_mem_integralGL w v x hx
  have hbJ : ∀ v, cpt v (g.bar (RamanujanSelberg.finitePlaceEmbedding w x)) ∈ RamanujanSelberg.KO v (2 * n + 1) := fun v => localComponent_conj_mem_integralGL g hCS v _ hJ
  have hs2 : g.InAdelicSymmetricSpace (g.act s (RamanujanSelberg.finitePlaceEmbedding w x)) := ArtinGaloisProofs.ThetaSpectralExpansion.act_mem_symmetricSpace₃ ArtinGaloisProofs.ThetaSpectralExpansion.inv g s _ hs
  rw [hprod _ hs2, hprod s hs]
  refine finprod_congr fun v => ?_
  have hother : ∀ u : RamanujanSelberg.Pl k, u ≠ w → conjOf u ≠ w → cpt u (g.act s (RamanujanSelberg.finitePlaceEmbedding w x)) = cpt u s :=
    fun u h1 h2 => ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt_other hCS g w u h1 h2 s x
  by_cases hv0 : w = v.1 ∨ w = conjOf v.1
  · have hvE : v ∉ X.1 := fun h => by
      rcases hv0 with e | e
      · exact (hw v h).1 e
      · exact (hw v h).2 e
    have hvS : v ∉ (W0 T Tw n gc).S := fun h => hvE (hWS v h)
    obtain ⟨c, -, hc1, hcs⟩ := hloc v hvS (fun p hp => by simp at hp)
    have hc : c = 1 := hc1 hvE
    have hT1 : cpt v.1 X.2 = 1 := (hcpt v (Or.inl hvE)).1
    let Lf : RamanujanSelberg.G k (2 * n + 1) → ℂ := fun s => if h : (places k).split v then
      D.Φs v h (cpt (g.Qs v h).w s).val else D.Φi v h (cpt (g.Qi v h).w s).val
    have hsh : ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 (2 * n + 1) → Lf s = 1) ∧
        (Lf s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
          cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 (2 * n + 1)) := by
      intro s hs
      have hs' : g.InAdelicSymmetricSpace (g.act s X.2) := ArtinGaloisProofs.ThetaSpectralExpansion.act_mem_symmetricSpace₃ ArtinGaloisProofs.ThetaSpectralExpansion.inv g s X.2 hs
      have h := hcs (g.act s X.2) hs'
      have e1 : g.act (g.act s X.2) X.2⁻¹ = s := by rw [ArtinGaloisProofs.ThetaSpectralExpansion.act_act, mul_inv_cancel, act_one]
      have e2 : cpt v.1 (g.act s X.2) = cpt v.1 s := by
        rw [ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt, hbar, hT1, inv_one, one_mul, mul_one]
      dsimp only at h
      rw [e1, e2, hc] at h
      refine ⟨h.1, fun h0 => ?_⟩
      obtain ⟨z, hz, hz1, -⟩ := h.2 h0
      refine ⟨z, hz, ?_⟩
      rw [map_mul, e2] at hz1
      rw [map_mul]
      exact hz1
    show Lf (g.act s (RamanujanSelberg.finitePlaceEmbedding w x)) = Lf s
    have he : ∀ u : RamanujanSelberg.Pl k, cpt u (g.act s (RamanujanSelberg.finitePlaceEmbedding w x)) =
        (cpt u (RamanujanSelberg.finitePlaceEmbedding w x))⁻¹ * cpt u s * cpt u (g.bar (RamanujanSelberg.finitePlaceEmbedding w x)) :=
      fun u => ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt g u s _
    by_cases hsp : (places k).split v
    · have hu : (g.Qs v hsp).w = v.1 := (g.hs v hsp).1
      obtain ⟨ω, E, hTest, -⟩ := hTs v hsp
      refine loc_split g (u := (g.Qs v hsp).w) Lf (D.Φs v hsp) (fun s => dif_pos hsp) ω hTest.2.2
        (fun s hs hK => (hsh s hs).1 (by rw [← hu]; exact hK)) (fun s hs h0 => ?_)
        (fun z s hz hs => scalar_mul_mem_symmetricSpace_of_normOne g z s hz hs) s _ hs hs2 _ _ ((RamanujanSelberg.KO _ _).inv_mem (hJ _)) (hbJ _) (he _)
      obtain ⟨z, hz, hK⟩ := (hsh s hs).2 h0
      exact ⟨z, hz, by rw [hu]; exact hK⟩
    · have hu : (g.Qi v hsp).w = v.1 := (g.hi v hsp).1
      have hcu : conjOf (g.Qi v hsp).w = (g.Qi v hsp).w := by rw [hu]; exact not_not.1 hsp
      refine loc_inert g hCS (u := (g.Qi v hsp).w) hcu Lf (fun s hs hK => (hsh s hs).1 (by rw [← hu]; exact hK)) (fun s hs h0 => ?_)
        s _ hs hs2 _ _ ((RamanujanSelberg.KO _ _).inv_mem (hJ _)) (hbJ _) (he _)
      obtain ⟨z, hz, hK⟩ := (hsh s hs).2 h0
      exact ⟨z, hz, by rw [hu]; exact hK⟩
  · push_neg at hv0
    have h1 : v.1 ≠ w := fun e => hv0.1 e.symm
    have h2 : conjOf v.1 ≠ w := fun e => hv0.2 e.symm
    by_cases hsp : (places k).split v
    · rw [dif_pos hsp, dif_pos hsp]
      have hu := (g.hs v hsp).1
      rw [hother _ (by rw [hu]; exact h1) (by rw [hu]; exact h2)]
    · rw [dif_neg hsp, dif_neg hsp]
      have hu := (g.hi v hsp).1
      rw [hother _ (by rw [hu]; exact h1) (by rw [hu]; exact h2)]
end thko

theorem theta_rightInvariant_maximalCompact : ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.Hyps → ArtinGalois.SliceCentralCharacter.ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k),
    Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (w : RamanujanSelberg.Pl k),
      (∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, w ≠ v.1 ∧ w ≠ conjOf v.1) →
        ∀ x ∈ RamanujanSelberg.KO w (2 * n + 1), ∀ y, g.θ (S.Φ i 0) (y * RamanujanSelberg.finitePlaceEmbedding w x) = g.θ (S.Φ i 0) y := by
  intro hH
  obtain ⟨-, -, -, hCS, -⟩ := hH
  intro k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hN S hY i w hw x hx y
  obtain ⟨-, hex⟩ := hY
  have hE : ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S = hex.choose.1 := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0
    rw [dif_pos hex]
  rw [hE] at hw
  unfold ArtinGalois.SliceCentralCharacter.GlobalChoices.θ
  refine tsum_congr fun s => ?_
  show S.Φa (g.act s.out.1.1 (y * RamanujanSelberg.finitePlaceEmbedding w x)) * S.Φf i 0 (g.act s.out.1.1 (y * RamanujanSelberg.finitePlaceEmbedding w x)) =
    S.Φa (g.act s.out.1.1 y) * S.Φf i 0 (g.act s.out.1.1 y)
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.apply_act_mul_eq_of_Arch_of_Fin1 ArtinGaloisProofs.ThetaSpectralExpansion.thR g _ _ S.arch _ _ _ (ArtinGaloisProofs.ThetaSpectralExpansion.fin1_jFin w x),
    ← ArtinGaloisProofs.ThetaSpectralExpansion.act_act, finiteTestFunction_act_integralGL hCS S _ hex.choose_spec i w hw x hx _
      (ArtinGaloisProofs.ThetaSpectralExpansion.act_mem_symmetricSpace₃ ArtinGaloisProofs.ThetaSpectralExpansion.inv g _ y s.out.2)]

end ArtinGaloisProofs.HeckeSpectralProjection
