import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.FieldExtension
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.BlockDiagonal

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

theorem Pt.prod {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty T] (z : T → Pt g) :
    ∃ (g' : ℕ) (y : Pt g') (q : Fin (g + g) × T ≃ Fin (g' + g')),
      FrameComplexStructure₅ y.k = reindex q q (blockDiagonal fun t => FrameComplexStructure₅ (z t).k) ∧
      ∀ γ : ℂ ≃ₐ[y.K] ℂ, ∃ δ : ∀ t, ℂ ≃ₐ[(z t).K] ℂ, (∀ t x, δ t x = γ x) ∧ ∀ N, N ≠ 0 →
        y.X.r N γ = reindex q q (blockDiagonal fun t => (z t).X.r N (δ t)) := by
  classical
  obtain ⟨t₀⟩ : Nonempty T := inferInstance
  let K : IntermediateField ℚ ℂ := ⨆ t, (z t).K
  have hle : ∀ t, (z t).K ≤ K := fun t => le_iSup (fun t => (z t).K) t
  haveI : ∀ t, FiniteDimensional ℚ (z t).K := fun t => (z t).fin
  have hKfin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_iSup_of_finite
  let res : ∀ t, (ℂ ≃ₐ[K] ℂ) →* (ℂ ≃ₐ[(z t).K] ℂ) := fun t =>
    { toFun := fun γ => { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x, hle t x.2⟩ }
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  have hχ : ∀ N, N ≠ 0 → ∀ γ t, (z t).X.χ N (res t γ) = (z t₀).X.χ N (res t₀ γ) :=
    fun N hN γ t => zmod_eq_of_rootOfUnity_pow_val_eq hN
      (((z t).X.χ_spec N hN (res t γ)).symm.trans ((z t₀).X.χ_spec N hN (res t₀ γ)))
  let R : (N : ℕ) → (ℂ ≃ₐ[K] ℂ) →* Mat (ZMod N) (g * Fintype.card T + g * Fintype.card T) :=
    fun N => (reindexedBlockDiagonalHom (ZMod N) : (T → Mat (ZMod N) (g + g)) →+* _).toMonoidHom.comp
      (Pi.monoidHom fun t => ((z t).X.r N).comp (res t))
  have hR : ∀ N γ, R N γ = reindexedBlockDiagonalHom (ZMod N) (fun t => (z t).X.r N (res t γ)) := fun _ _ => rfl
  let X : GalRep K (g * Fintype.card T + g * Fintype.card T) :=
    { r := R
      rep_castHom_compatible := by
        intro M N h hN γ
        rw [hR, hR, reindexedBlockDiagonalHom_map _ (map_zero _)]
        congr 1; funext t
        exact (z t).X.rep_castHom_compatible h hN (res t γ)
      χ := fun N => ((z t₀).X.χ N).comp (res t₀)
      χ_spec := fun N hN γ => (z t₀).X.χ_spec N hN (res t₀ γ)
      ψ := reindexedBlockDiagonalHom ℤ (fun t => (z t).X.ψ)
      ψ_ne := by
        intro h
        apply (z t₀).X.ψ_ne
        ext i j
        have := congrFun (congrFun h (doubledBlockCoordEquiv g T (i, t₀))) (doubledBlockCoordEquiv g T (j, t₀))
        rw [reindexedBlockDiagonalHom_eq, reindex_blockDiagonal_double_apply, blockDiagonal_apply_eq] at this
        simpa using this
      ψ_eq := by
        intro N hN γ
        rw [hR, reindexedBlockDiagonalHom_map _ Int.cast_zero, reindexedBlockDiagonalHom_transpose, ← map_mul, ← map_mul]
        show _ = (z t₀).X.χ N (res t₀ γ) • _
        rw [smul_reindexedBlockDiagonalHom]
        congr 1; funext t
        rw [← hχ N hN γ t]
        exact (z t).X.ψ_eq N hN (res t γ) }
  have hcont : OpenKer X := by
    intro N hN
    choose F hF hFix using fun t => (z t).cont N hN
    haveI : ∀ t, FiniteDimensional ℚ (F t) := hF
    refine ⟨⨆ t, F t, IntermediateField.finiteDimensional_iSup_of_finite, ?_⟩
    intro γ hγ
    show R N γ = 1
    rw [hR, ← map_one (reindexedBlockDiagonalHom (ZMod N) (g := g) (T := T))]
    congr 1; funext t
    exact hFix t (res t γ) (fun w hw => hγ w (le_iSup F t hw))
  let kk : Mat ℝ (g * Fintype.card T + g * Fintype.card T) := reindexedBlockDiagonalHom ℝ (fun t => (z t).k)
  have hF : ∀ x, (∏ t, (z t).c) * thetaConstantWithChar (per (cx kk)) x =
      ∏ t, (z t).c * thetaConstantWithChar (per (cx (z t).k)) (fun j => x (doubledBlockCoordEquiv g T (j, t))) := by
    intro x
    rw [per_reindexedBlockDiagonalHom _ (fun t => (z t).sp), theta_blockDiagonal_eq_prod, ← Finset.prod_mul_distrib]
  let y : Pt (g * Fintype.card T) :=
    { k := kk
      sp := isSymplectic_blockDiagonal _ (fun t => (z t).sp)
      K := K
      fin := hKfin
      X := X
      cont := hcont
      c := ∏ t, (z t).c
      c_ne := Finset.prod_ne_zero_iff.2 fun t _ => (z t).c_ne
      law := by
        intro γ N hN
        choose U χ hC h32 hU hχN using fun t => (z t).law (res t γ) N hN
        have hdiff : ∀ t, (2 * (N : ℤ) ^ 2) ∣ χ t - χ t₀ :=
          fun t => two_mul_sq_dvd_sub_of_expTwoPiI_eq hN (((hC t).2.1).symm.trans (hC t₀).2.1)
        refine ⟨reindexedBlockDiagonalHom ℤ U, χ t₀, ⟨?_, (hC t₀).2.1, ?_⟩, ?_, ?_, hχN t₀⟩
        · intro m
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [hF, hF, map_prod]
          refine Finset.prod_congr rfl fun t _ => ?_
          have h1 := (hC t).1 (fun j => m (doubledBlockCoordEquiv g T (j, t)))
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          have h2 : (fun j => rr N (reindexedBlockDiagonalHom ℤ U *ᵥ m) (doubledBlockCoordEquiv g T (j, t))) =
              rr N (U t *ᵥ fun j => m (doubledBlockCoordEquiv g T (j, t))) := by
            rw [← mulVec_doubledBlockCoordEquiv]; rfl
          rw [h2]
          exact h1
        · have hM : (reindexedBlockDiagonalHom ℤ U)ᵀ * StandardAlternatingMatrix₂ ℤ (g * Fintype.card T) * reindexedBlockDiagonalHom ℤ U -
              χ t₀ • StandardAlternatingMatrix₂ ℤ (g * Fintype.card T) =
              reindexedBlockDiagonalHom ℤ (fun t => (U t)ᵀ * StandardAlternatingMatrix₂ ℤ g * U t - χ t₀ • StandardAlternatingMatrix₂ ℤ g) := by
            rw [← blockDiagonal_symplecticForm, reindexedBlockDiagonalHom_transpose, ← map_mul, ← map_mul, smul_reindexedBlockDiagonalHom, ← map_sub]
            rfl
          rw [hM]
          intro i j
          obtain ⟨⟨a, t⟩, rfl⟩ := (doubledBlockCoordEquiv g T).surjective i
          obtain ⟨⟨b, s⟩, rfl⟩ := (doubledBlockCoordEquiv g T).surjective j
          rw [reindexedBlockDiagonalHom_eq, reindex_blockDiagonal_double_apply, blockDiagonal_apply]
          split_ifs with hts
          · subst hts
            have e1 : ((U t)ᵀ * StandardAlternatingMatrix₂ ℤ g * U t - χ t₀ • StandardAlternatingMatrix₂ ℤ g) a b =
                ((U t)ᵀ * StandardAlternatingMatrix₂ ℤ g * U t - χ t • StandardAlternatingMatrix₂ ℤ g) a b + (χ t - χ t₀) * StandardAlternatingMatrix₂ ℤ g a b := by
              simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
            rw [e1]
            exact dvd_add ((hC t).2.2 a b) (dvd_mul_of_dvd_left (hdiff t) _)
          · exact dvd_zero _
        · intro i j
          rw [← map_one (reindexedBlockDiagonalHom ℤ (g := g) (T := T)), ← map_sub]
          obtain ⟨⟨a, t⟩, rfl⟩ := (doubledBlockCoordEquiv g T).surjective i
          obtain ⟨⟨b, s⟩, rfl⟩ := (doubledBlockCoordEquiv g T).surjective j
          rw [reindexedBlockDiagonalHom_eq, reindex_blockDiagonal_double_apply, blockDiagonal_apply]
          split_ifs with hts
          · subst hts; exact h32 t a b
          · exact dvd_zero _
        · show _ = R N γ
          rw [hR, reindexedBlockDiagonalHom_map _ Int.cast_zero]
          congr 1; funext t
          exact hU t
      H := ∏ t, (z t).H
      size := by
        intro N m hN
        rw [hF]
        exact small_finset_prod _ (fun t _ => (z t).size N (fun j => m (doubledBlockCoordEquiv g T (j, t))) hN) }
  refine ⟨g * Fintype.card T, y, doubledBlockCoordEquiv g T, ?_, ?_⟩
  · exact complexStructure_blockDiagonal₂ _ (fun t => (z t).sp)
  · intro γ
    exact ⟨fun t => res t γ, fun t x => rfl, fun N _ => rfl⟩

end MumfordTateTateForms
