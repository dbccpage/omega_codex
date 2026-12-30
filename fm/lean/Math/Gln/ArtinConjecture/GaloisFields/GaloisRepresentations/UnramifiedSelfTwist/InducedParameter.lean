import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedSelfTwist.WeilDeligneLemmas
set_option autoImplicit false
open scoped Classical
open Matrix Module LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.a5_e2d

theorem span_top {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (hirr : V.Irr) (v : Fin n → ℂ) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun w => V.ρ w *ᵥ v) = ⊤ := by
  have st : ∀ w, ∀ a ∈ Submodule.span ℂ (Set.range fun w => V.ρ w *ᵥ v),
      V.ρ w *ᵥ a ∈ Submodule.span ℂ (Set.range fun w => V.ρ w *ᵥ v) := by
    intro w a ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w', rfl⟩ := hb
      rw [Matrix.mulVec_mulVec, ← map_mul]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add b c _ _ hb hc => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hb hc
    | smul r b _ hb => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ r hb
  rcases hirr.2 _ st with h | h
  · exfalso; apply hv
    have : V.ρ 1 *ᵥ v ∈ Submodule.span ℂ (Set.range fun w => V.ρ w *ᵥ v) := Submodule.subset_span ⟨1, rfl⟩
    rw [h, Submodule.mem_bot, map_one, Matrix.one_mulVec] at this; exact this
  · exact h

theorem main : ArtinGalois.EllipticWhittakerLocal.WeilDeligneClifford := by
  intro a εf rr hL _hAll hSan x n σ ϖ hnp hsc hϖ hχ
  obtain ⟨χ, hu, hprim, htw⟩ := hχ
  have hn : 0 < n := hnp.pos
  obtain ⟨y, j, hdeg, hq, hϖ'⟩ := unr_ext x n hn ϖ hϖ
  have hirr : (rr x n σ).Irr := (hL.2.2.sc x n σ hn).1 hsc
  have hcont : Continuous χ := ArtinGaloisProofs.UnramifiedTwistZeta.cont_unr χ hu
  obtain ⟨X, -, hX⟩ := hL.2.2.tw x n σ σ χ hcont htw
  let c : x.W →* ℂˣ := χ.comp (a x)
  have hc : ∀ w, c w = (χ ϖ) ^ (-(deg w)) := fun w =>
    chi_val hu hϖ (a x w) (deg w) ((hL.1 x).2.1 w)
  have hz : (χ ϖ) ^ n = 1 := Units.ext (by push_cast; exact hprim.pow_eq_one)
  obtain ⟨Φ, hΦ⟩ := (hSan.1 x).2.2
  have hcΦ : IsPrimitiveRoot ((c Φ : ℂˣ) : ℂ) n := by rw [hc, hΦ]; simpa using hprim
  obtain ⟨v, hv0, hv⟩ := clifford_exists_common_eigenvector hn (rr x n σ).ρ X c (fun g => hX g) Φ hcΦ
  obtain ⟨U, Y, -, hY⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex j (rr x n σ)
  obtain ⟨f', hf'q, hf'⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex j
  have fn : f' = n := by
    have q1 : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
    exact Nat.pow_right_injective q1 (hf'q.symm.trans hq)
  have im1 : ∀ w' w, j.Im w' w → c w = 1 := by
    intro w' w hi
    obtain ⟨w2, hi2, hd2⟩ := hf' w'
    have e : w = w2 := (hSan.2.1 x y j w').unique hi hi2
    rw [e, hc, hd2, fn, neg_mul_eq_mul_neg, _root_.zpow_mul, zpow_natCast, hz, _root_.one_zpow]
  have hU : ∀ w', ∃ μ : ℂ, U.ρ w' *ᵥ (Y.val *ᵥ v) = μ • (Y.val *ᵥ v) := by
    intro w'
    obtain ⟨w, hw, -⟩ := hSan.2.1 x y j w'
    obtain ⟨μ, hμ⟩ := hv w (im1 w' w hw)
    refine ⟨μ, ?_⟩
    rw [Matrix.mulVec_mulVec, hY w' w hw, ← Matrix.mulVec_mulVec, hμ, Matrix.mulVec_smul]
  have v'0 : Y.val *ᵥ v ≠ 0 := fun h => hv0 (by
    have : (Y⁻¹).val *ᵥ (Y.val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← this, h, Matrix.mulVec_zero])
  obtain ⟨ψ, hψ, hψ1⟩ := char_of_eig U.ρ _ v'0 hU
  have sm : IsOpen {w : y.W | ψ w = 1} := by
    have e : {w : y.W | ψ w = 1} = (ψ.ker : Set y.W) := by ext w; simp [MonoidHom.mem_ker]
    rw [e]
    refine Subgroup.isOpen_of_mem_nhds ψ.ker (g := 1) ?_
    refine Filter.mem_of_superset (U.smooth.mem_nhds (by simp)) ?_
    intro w hw
    exact (MonoidHom.mem_ker).2 (hψ1 w hw)
  have ss : ∀ w, Module.End.IsSemisimple (ψ w).mulVecLin := fun w => by
    have e : (ψ w).mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ)) (ψ w 0 0) = 0 := by
      refine LinearMap.ext fun u => funext fun i => ?_
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp [Matrix.mulVec, dotProduct]
    exact (Module.End.isSemisimple_sub_algebraMap_iff).1 (by rw [e]; exact Module.End.isSemisimple_zero)
  refine ⟨y, j, ⟨ψ, 0, sm, IsNilpotent.zero, fun w => by simp, ss⟩, hdeg, hq, hϖ', ?_⟩
  refine ⟨by simp [hdeg], fun _ => Matrix.of fun i _ => v i, ?_, fun _ => ⟨?_, ?_⟩⟩
  · rw [eq_top_iff, ← span_top (rr x n σ) hirr v hv0, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem w ⟨fun _ => 1, ?_⟩)
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    simp [Matrix.mulVec, dotProduct]
  · rw [N_zero _ hirr]; simp
  · intro w' w hi
    obtain ⟨μ, hμ⟩ := hv w (im1 w' w hi)
    have e1 : U.ρ w' *ᵥ (Y.val *ᵥ v) = μ • (Y.val *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hY w' w hi, ← Matrix.mulVec_mulVec, hμ, Matrix.mulVec_smul]
    have e2 : μ = ψ w' 0 0 := by
      have h5 := e1.symm.trans (hψ w')
      obtain ⟨i, hi0⟩ := Function.ne_iff.1 v'0
      have h3 := congrFun h5 i
      simp only [Pi.smul_apply, smul_eq_mul] at h3
      exact mul_right_cancel₀ hi0 h3
    ext i k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    have h4 := congrFun hμ i
    rw [e2] at h4
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h4

end ArtinGaloisProofs.a5_e2d

theorem ArtinGalois.EllipticWhittakerLocal.e2d_holds : ArtinGalois.EllipticWhittakerLocal.E2d := by
  unfold ArtinGalois.EllipticWhittakerLocal.E2d
  exact ArtinGaloisProofs.a5_e2d.main
