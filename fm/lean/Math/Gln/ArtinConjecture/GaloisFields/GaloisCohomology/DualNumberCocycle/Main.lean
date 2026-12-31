import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualNumberCocycle.IntegralCocycle
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel

theorem ArtinGalois.Sel.extractZ_holds : ArtinGalois.Sel.ExtractZ := by
  unfold ArtinGalois.Sel.ExtractZ
  intro p _ δ s F E r₀ ρ hE hF ok hl hρ hc hfst hu hcr
  have hfst' : ∀ g ∈ Gal F, (ρ g).val.map TrivSqZeroExt.fst = (r₀ g).val.map (toE E) := hfst
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.DualNumberCocycleExtraction.bound F ρ hc
  have hδ := ArtinGaloisProofs.AdjointCocycleLevel.sqrt_fix ok
  have hZ : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle F r₀ ρ k (g * h) =
      ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle F r₀ ρ k g + aO E δ r₀ g (ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle F r₀ ρ k h) := by
    intro g hg h hh
    apply ArtinGaloisProofs.DualNumberCocycleExtraction.map_inj
    have key := ArtinGaloisProofs.DualNumberCocycleExtraction.cocycle_key (D := ρ) hρ (R := fun g => (r₀ g).val.map (toE E))
      (Ri := fun g => (r₀ g)⁻¹.val.map (toE E)) hfst' (fun g _ => ArtinGaloisProofs.DualNumberCocycleExtraction.RRi r₀ g) hg hh
    rw [Matrix.map_add _ (map_add (toE E)), ArtinGaloisProofs.DualNumberCocycleExtraction.integralCocycle_map_toE hk ((Gal F).mul_mem hg hh), ArtinGaloisProofs.DualNumberCocycleExtraction.integralCocycle_map_toE hk hg,
      ArtinGaloisProofs.DualNumberCocycleExtraction.integralAdjoint_map_toE, ArtinGaloisProofs.DualNumberCocycleExtraction.integralCocycle_map_toE hk hh, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, key,
      smul_add]
    congr 1
    split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul]
  have hC1S : ∀ m, C1S F (fun P => (p : Zb) ∈ P) (red E m (ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle F r₀ ρ k)) := by
    intro m
    obtain ⟨K, hKF, hKs⟩ := ArtinGaloisProofs.DualNumberCocycleExtraction.small F ρ (ArtinGaloisProofs.AdjointCocycleLevel.twistedHom_apply_one hρ) hc k m
    have hpm : ∀ u ∈ (K : Set G), ∀ i j, ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle F r₀ ρ k u i j ∈ Ideal.span {(p : OE E) ^ m} := by
      intro u hu i j
      rw [ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle, if_pos (show u ∈ Gal F from hKF hu), Matrix.mul_apply]
      refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ ?_
      exact ArtinGaloisProofs.DualNumberCocycleExtraction.integralLift_mem_span_pow E _ m (hKs u hu i l)
    refine ArtinGaloisProofs.TamePoitouTateDuality.unramifiedCochain_of_conj_stable F _ _ K (fun g hg u hu => ?_) {t | t ∈ Gal F ∧ ρ t = 1 ∧ t δ = δ}
      (fun t ht => ht.1) (fun g hg t ht => ?_) (fun g hg t ht => ?_) (fun P hP hnS x hx => ⟨hx.2, hu P hP hnS x hx⟩)
    · refine Matrix.ext fun i j => ?_
      simp only [red, Matrix.map_apply]
      rw [hZ g hg u (hKF hu), Matrix.add_apply, map_add,
        Ideal.Quotient.eq_zero_iff_mem.2 (ArtinGaloisProofs.DualNumberCocycleExtraction.aO_entry_mem_ideal E r₀ _ g _ (hpm u hu) i j), add_zero]
    · have hgt : g * t ∈ Gal F := (Gal F).mul_mem hg ht.1
      refine ⟨(Gal F).mul_mem hgt ((Gal F).inv_mem hg), ?_, ?_⟩
      · rw [hρ _ hgt _ ((Gal F).inv_mem hg), ArtinGaloisProofs.AdjointCocycleLevel.ghom_mul_right_of_eq_one hρ hg ht.1 ht.2.1]
        have e : chi δ (g * t) = chi δ g := by
          simp [chi, AlgEquiv.mul_apply, ht.2.2]
        rw [e, ← hρ _ hg _ ((Gal F).inv_mem hg), mul_inv_cancel, ArtinGaloisProofs.AdjointCocycleLevel.twistedHom_apply_one hρ]
      · have e2 : g (g⁻¹ δ) = δ := g.apply_symm_apply δ
        show g (t (g⁻¹ δ)) = δ
        rcases hδ g⁻¹ with a | a <;> rw [a] at e2 ⊢ <;> simp [ht.2.2] <;> simpa using e2
    · have hgt : g * t ∈ Gal F := (Gal F).mul_mem hg ht.1
      have e1 : ρ (g * t) = ρ g := ArtinGaloisProofs.AdjointCocycleLevel.ghom_mul_right_of_eq_one hρ hg ht.1 ht.2.1
      have e2 : r₀ (g * t) = r₀ g := by
        apply Units.ext
        apply ArtinGaloisProofs.DualNumberCocycleExtraction.map_inj
        rw [← hfst' _ hgt, ← hfst' _ hg, e1]
      simp only [red]
      rw [ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle, ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle, if_pos hgt, if_pos hg, e1, e2]
  have hp0 : ((p : E) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨k, ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle F r₀ ρ k, fun g hg => ?_, ?_, ⟨hZ, fun m => ?_⟩, hC1S, fun P hP hpP => ?_⟩
  · rw [ArtinGaloisProofs.DualNumberCocycleExtraction.integralCocycle_map_toE hk hg, Matrix.mul_assoc, ArtinGaloisProofs.DualNumberCocycleExtraction.RiR, Matrix.mul_one]
  · funext g
    simp only [cut, ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle]
    split_ifs <;> rfl
  · obtain ⟨N, hN, hfac⟩ := hC1S m
    exact ⟨N, hN.1, hfac⟩
  · let φ := ArtinGaloisProofs.DualNumberCocycleExtraction.scE E ((p : E) ^ k) hp0
    refine ⟨push (φ : DualNumber E →+* DualNumber E) ρ, ArtinGaloisProofs.DualNumberCocycleExtraction.crysAAt_map E φ (hcr P hP hpP), fun g hg => ?_⟩
    have hgF : g ∈ Gal F := hg.2
    have a2 : ((1 : Matrix (Fin p) (Fin p) (DualNumber E)) + (ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle F r₀ ρ k g).map fun o => (TrivSqZeroExt.inr (toE E o) : DualNumber E)).map
        TrivSqZeroExt.fst = (1 : Matrix (Fin p) (Fin p) E) :=
      Matrix.ext fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have b2 : ((1 : Matrix (Fin p) (Fin p) (DualNumber E)) + (ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle F r₀ ρ k g).map fun o => (TrivSqZeroExt.inr (toE E o) : DualNumber E)).map
        TrivSqZeroExt.snd = (ArtinGaloisProofs.DualNumberCocycleExtraction.scaledIntegralCocycle F r₀ ρ k g).map (toE E) :=
      Matrix.ext fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have a3 : ((r₀ g).val.map fun o => algebraMap E (DualNumber E) (toE E o)).map TrivSqZeroExt.fst =
        (r₀ g).val.map (toE E) := Matrix.ext fun i j => by simp [TrivSqZeroExt.algebraMap_eq_inl]
    have b3 : ((r₀ g).val.map fun o => algebraMap E (DualNumber E) (toE E o)).map TrivSqZeroExt.snd = 0 :=
      Matrix.ext fun i j => by simp [TrivSqZeroExt.algebraMap_eq_inl]
    have a1 : (push (φ : DualNumber E →+* DualNumber E) ρ g).val.map TrivSqZeroExt.fst =
        (ρ g).val.map TrivSqZeroExt.fst :=
      Matrix.ext fun i j => by simp [push, φ, ArtinGaloisProofs.DualNumberCocycleExtraction.scE, ArtinGaloisProofs.DualNumberCocycleExtraction.sc_fst]
    have b1 : (push (φ : DualNumber E →+* DualNumber E) ρ g).val.map TrivSqZeroExt.snd =
        ((p : E) ^ k) • (ρ g).val.map TrivSqZeroExt.snd :=
      Matrix.ext fun i j => by simp [push, φ, ArtinGaloisProofs.DualNumberCocycleExtraction.scE, ArtinGaloisProofs.DualNumberCocycleExtraction.sc_snd]
    apply ArtinGaloisProofs.DualNumberCocycleExtraction.dn_ext E
    · rw [ArtinGaloisProofs.DualNumberCocycleExtraction.fst_mul, a1, a2, a3, Matrix.one_mul, hfst' g hgF]
    · rw [ArtinGaloisProofs.DualNumberCocycleExtraction.snd_mul, b1, a2, b2, b3, a3, Matrix.mul_zero, zero_add, ArtinGaloisProofs.DualNumberCocycleExtraction.integralCocycle_map_toE hk hgF,
        Matrix.mul_assoc, ArtinGaloisProofs.DualNumberCocycleExtraction.RiR, Matrix.mul_one]
