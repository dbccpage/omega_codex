import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.MatrixNorm
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
open ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.CompactAdeleDenominator

theorem ArtinGalois.AutomorphicHeckeAnalysis.Th.xCptBd_holds : ArtinGalois.AutomorphicHeckeAnalysis.Th.XCptBd := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Th.XCptBd ArtinGalois.AutomorphicHeckeAnalysis.Th.CptBd
  intro _ k _ _ g N C hC
  have hbi : Continuous fun y : RamanujanSelberg.G k N => ((g.bar y)⁻¹).val := by
    simp_rw [bar_inv_val]
    exact Units.continuous_coe_inv.matrix_map g.hc.1
  have hb1 : ∀ w : InfinitePlace k, ∃ B : ℝ, ∀ y ∈ C, ‖ArtinGalois.KA.entrywiseNorm (cI w y)‖ ≤ B := fun w =>
    hC.exists_bound_of_continuousOn (mnorm_cont w _ Units.continuous_val).continuousOn
  have hb2 : ∀ w : InfinitePlace k, ∃ B : ℝ, ∀ y ∈ C, ‖ArtinGalois.KA.entrywiseNorm (cI w (g.bar y)⁻¹)‖ ≤ B := fun w =>
    hC.exists_bound_of_continuousOn (mnorm_cont w _ hbi).continuousOn
  choose B1 hB1 using hb1
  choose B2 hB2 using hb2
  set B : ℝ := 1 + ∑ w, |B1 w| * |B2 w| with hBdef
  have hB : 0 < B := by
    have : 0 ≤ ∑ w, |B1 w| * |B2 w| := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  let K : Set (FiniteAdeleRing (𝓞 k) k) := ⋃ p : Fin N × Fin N,
    ((fun y : RamanujanSelberg.G k N => (y.val p.1 p.2).2) '' C ∪ (fun y : RamanujanSelberg.G k N => (((g.bar y)⁻¹).val p.1 p.2).2) '' C)
  have hval : Continuous fun y : RamanujanSelberg.G k N => (y.val : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) := Units.continuous_val
  have hsnd : Continuous fun a : RamanujanSelberg.Ad k => a.2 := continuous_snd
  have hK : IsCompact K := isCompact_iUnion fun p =>
    (hC.image (hsnd.comp (hval.matrix_elem p.1 p.2))).union
      (hC.image (hsnd.comp (hbi.matrix_elem p.1 p.2)))
  obtain ⟨n, hn, hnK⟩ := den_cpt K hK
  refine ⟨B⁻¹, n * n, inv_pos.2 hB, Nat.mul_pos hn hn, fun y hy s => ⟨fun w => ?_, fun L z hL w i j => ?_⟩⟩
  · have e := congrArg (cI w) (decomp g s y)
    rw [archComponent_mul_eq, archComponent_mul_eq] at e
    have h1 : ArtinGalois.KA.entrywiseNorm (cI w y) ≤ |B1 w| := (le_abs_self _).trans ((hB1 w y hy).trans (le_abs_self _))
    have h2 : ArtinGalois.KA.entrywiseNorm (cI w (g.bar y)⁻¹) ≤ |B2 w| := (le_abs_self _).trans ((hB2 w y hy).trans (le_abs_self _))
    have hs : ArtinGalois.KA.entrywiseNorm (cI w s) ≤ |B1 w| * |B2 w| * ArtinGalois.KA.entrywiseNorm (cI w (g.act s y)) := by
      rw [e]
      refine ((mnorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (mnorm_mul_le _ _) (mnorm_nonneg _))).trans ?_
      have h3 := mnorm_nonneg (cI w (g.act s y))
      have h4 := mnorm_nonneg (cI w y)
      have h5 := mnorm_nonneg (cI w (g.bar y)⁻¹)
      calc ArtinGalois.KA.entrywiseNorm (cI w y) * ArtinGalois.KA.entrywiseNorm (cI w (g.act s y)) * ArtinGalois.KA.entrywiseNorm (cI w (g.bar y)⁻¹)
          ≤ |B1 w| * ArtinGalois.KA.entrywiseNorm (cI w (g.act s y)) * |B2 w| := by gcongr
        _ = |B1 w| * |B2 w| * ArtinGalois.KA.entrywiseNorm (cI w (g.act s y)) := by ring
    have hw : |B1 w| * |B2 w| ≤ B := by
      have := Finset.single_le_sum (f := fun w => |B1 w| * |B2 w|) (fun _ _ => by positivity) (Finset.mem_univ w)
      linarith
    rw [inv_mul_le_iff₀ hB]
    exact hs.trans (mul_le_mul_of_nonneg_right hw (mnorm_nonneg _))
  · have e : RamanujanSelberg.blockScalarDiagonal N z * s = y * (RamanujanSelberg.blockScalarDiagonal N z * g.act s y) * (g.bar y)⁻¹ := by
      calc RamanujanSelberg.blockScalarDiagonal N z * s = RamanujanSelberg.blockScalarDiagonal N z * (y * g.act s y * (g.bar y)⁻¹) := by rw [← decomp g s y]
        _ = (RamanujanSelberg.blockScalarDiagonal N z * y) * g.act s y * (g.bar y)⁻¹ := by simp only [mul_assoc]
        _ = y * (RamanujanSelberg.blockScalarDiagonal N z * g.act s y) * (g.bar y)⁻¹ := by rw [adelicScalar_comm_norm]; simp only [mul_assoc]
    have key : ∀ a b c : w.adicCompletion k, ((L * (n * n) : ℕ) : w.adicCompletion k) * (a * b * c) =
        ((n : w.adicCompletion k) * a) * ((L : w.adicCompletion k) * b) * ((n : w.adicCompletion k) * c) :=
      fun a b c => by push_cast; ring
    rw [e, (cpt w).map_mul, (cpt w).map_mul, Units.val_mul, Units.val_mul, ← mem_adicCompletionIntegers (𝓞 k) k w]
    simp only [Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine sum_mem fun l _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine sum_mem fun m _ => ?_
    rw [key]
    refine mul_mem (mul_mem ?_ ((mem_adicCompletionIntegers (𝓞 k) k w).2 (hL w m l))) ?_
    · rw [cpt_val]
      exact hnK _ (Set.mem_iUnion.2 ⟨(i, m), Or.inl ⟨y, hy, rfl⟩⟩) w
    · rw [cpt_val]
      exact hnK _ (Set.mem_iUnion.2 ⟨(l, j), Or.inr ⟨y, hy, rfl⟩⟩) w
