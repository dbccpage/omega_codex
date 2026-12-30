import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.CasselmanShalikaMeasurable
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaMeasurability

variable {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k}

theorem split_unit (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (x : (LocalCorrespondence.lf w).Kˣ) :
    ∃ (ν : ℤ) (c : (LocalCorrespondence.lf w).Kˣ), ‖(c : (LocalCorrespondence.lf w).K)‖ = 1 ∧ x = D.ϖ ^ ν * c := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (x : (LocalCorrespondence.lf w).K) = WithZero.exp m :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 x.ne_zero)).symm⟩
  refine ⟨-m, x * D.ϖ ^ m, ?_, by rw [mul_comm x, ← mul_assoc, ← _root_.zpow_add]; simp⟩
  have hv : Valued.v ((x * D.ϖ ^ m : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) = WithZero.exp 0 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hm]
    have hu : Valued.v (D.ϖ : (LocalCorrespondence.lf w).K) = WithZero.exp (-1) := D.unif
    rw [hu, ← WithZero.exp_zsmul, ← WithZero.exp_add]; congr 1; simp
  have := SymplecticTransfer.norm_of_val (F := k) w (x := ((x * D.ϖ ^ m : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K)) hv
  simpa using this

theorem dgl_eq_diagonal_uniformizer_zpow (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) {N : ℕ} (ν : Fin N → ℤ) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D ν = SymplecticTransfer.dg (fun i => D.ϖ ^ ν i) := Units.ext rfl

theorem diagonalGL_comm₄ {A : Type} [CommRing A] {N : ℕ} (a b : Fin N → Aˣ) : SymplecticTransfer.dg a * SymplecticTransfer.dg b = SymplecticTransfer.dg b * SymplecticTransfer.dg a := by
  rw [← SymplecticTransfer.diagonalGL_mul₂, ← SymplecticTransfer.diagonalGL_mul₂, mul_comm]

theorem decomp (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) {N : ℕ} (t : GL (Fin N) (LocalCorrespondence.lf w).K) (ht : t.val.IsDiag)
    (g : GL (Fin N) (LocalCorrespondence.lf w).K) :
    ∃ (u : GL (Fin N) (LocalCorrespondence.lf w).K) (ν : Fin N → ℤ) (h : GL (Fin N) (LocalCorrespondence.lf w).K),
      u.val.BlockTriangular id ∧ (∀ i, u.val i i = 1) ∧ h ∈ RamanujanSelberg.KO w N ∧
      g = u * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D ν * (t * h * t⁻¹) := by
  have h0 : ∀ i, t.val i i ≠ 0 := fun i hi => t.det_ne_zero (by
    rw [show t.val = diagonal fun i => t.val i i from by
      ext a b; by_cases hab : a = b
      · simp [hab]
      · rw [ht hab, diagonal_apply_ne _ hab]]
    rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  set dt : Fin N → (LocalCorrespondence.lf w).Kˣ := fun i => Units.mk0 _ (h0 i)
  have htd : t = SymplecticTransfer.dg dt := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [SymplecticTransfer.dg, dt]
    · simp [SymplecticTransfer.dg, dt, ht hab, diagonal_apply_ne _ hab]
  obtain ⟨u, μ, k0, hk0, hu, e⟩ := SymplecticTransfer.iwasawa_GL (F := k) (v := w) (g * t)
  choose ν c hc hx using fun i => split_unit D (SymplecticTransfer.unif w ^ μ i * (dt i)⁻¹)
  have hk : SymplecticTransfer.dg c ∈ RamanujanSelberg.KO w N := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.diagonal_mem_integralGL_iff.2 hc
  have htμ : SymplecticTransfer.tμ N w μ = ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D ν * SymplecticTransfer.dg c * SymplecticTransfer.dg dt := by
    rw [dgl_eq_diagonal_uniformizer_zpow, ← SymplecticTransfer.diagonalGL_mul₂, ← SymplecticTransfer.diagonalGL_mul₂, SymplecticTransfer.tμ]; congr 1; funext i
    simp only [Pi.mul_apply]; rw [← hx i]; group
  refine ⟨u, ν, SymplecticTransfer.dg c * k0, ?_, ?_, mul_mem hk (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk0), ?_⟩
  · intro a b hab; have := hu a b (le_of_lt hab); rw [this]; exact one_apply_ne (fun h => (ne_of_lt hab) h.symm)
  · intro a; have := hu a a le_rfl; rw [this, one_apply_eq]
  · have e2 : g = u * SymplecticTransfer.tμ N w μ * k0 * t⁻¹ := by rw [← e]; group
    rw [e2, htμ, htd]
    have := diagonalGL_comm₄ c dt
    calc u * (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D ν * SymplecticTransfer.dg c * SymplecticTransfer.dg dt) * k0 * (SymplecticTransfer.dg dt)⁻¹
        = u * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D ν * (SymplecticTransfer.dg c * SymplecticTransfer.dg dt) * k0 * (SymplecticTransfer.dg dt)⁻¹ := by group
      _ = u * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D ν * (SymplecticTransfer.dg dt * SymplecticTransfer.dg c) * k0 * (SymplecticTransfer.dg dt)⁻¹ := by rw [this]
      _ = _ := by group

end ArtinGaloisProofs.CasselmanShalikaMeasurability
