import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalComponentsAction
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs

section loc
variable {k : Fld} [NumberField k] {N : ℕ}

def evu (u : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* u.adicCompletion k where
  toFun a := a.2 u
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem localComponent_scalar₃ (u : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) :
    cpt u (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N (Units.map (evu u : RamanujanSelberg.Ad k →* u.adicCompletion k) z) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.cpt_apply]
  simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, if_pos a.isLt, if_pos b.isLt]
  split_ifs
  · rfl
  · rfl

theorem local_scalar_mul_val {u : RamanujanSelberg.Pl k} (y : (u.adicCompletion k)ˣ) (M : GL (Fin N) (u.adicCompletion k)) :
    (RamanujanSelberg.blockScalarDiagonal N y * M).val = (y : u.adicCompletion k) • M.val := by
  ext a b
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, a.isLt]

theorem localScalar_mul_comm {u : RamanujanSelberg.Pl k} (y : (u.adicCompletion k)ˣ) (M : GL (Fin N) (u.adicCompletion k)) :
    RamanujanSelberg.blockScalarDiagonal N y * M = M * RamanujanSelberg.blockScalarDiagonal N y := by
  ext a b
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, a.isLt, b.isLt, mul_comm]
end loc

section aux
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k)

theorem loc_split_aux {u : RamanujanSelberg.Pl k} (Lf : RamanujanSelberg.G k N → ℂ) (Φ : Matrix (Fin N) (Fin N) (u.adicCompletion k) → ℂ)
    (hL : ∀ s, Lf s = Φ (cpt u s).val) (ω : (u.adicCompletion k)ˣ →* ℂˣ)
    (hω : ∀ (z : (u.adicCompletion k)ˣ) M, Φ ((z : u.adicCompletion k) • M) = ω z * Φ M)
    (F1 : ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → cpt u s ∈ RamanujanSelberg.KO u N → Lf s = 1)
    (F2 : ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → Lf s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ cpt u (RamanujanSelberg.blockScalarDiagonal N z * s) ∈ RamanujanSelberg.KO u N)
    (hdInS : ∀ (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N), z.val * g.c z.val = 1 → g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N z * s))
    (s s₂ : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) (hs₂ : g.InAdelicSymmetricSpace s₂) (A B : GL (Fin N) (u.adicCompletion k))
    (hA : A ∈ RamanujanSelberg.KO u N) (hB : B ∈ RamanujanSelberg.KO u N) (he : cpt u s₂ = A * cpt u s * B) (h0 : Lf s ≠ 0) :
    Lf s₂ = Lf s := by
  obtain ⟨z, hz, hzK⟩ := F2 s hs h0
  have h1 := F1 _ (hdInS z s hz hs) hzK
  rw [hL, map_mul, localComponent_scalar₃, local_scalar_mul_val, hω] at h1
  have hK2 : cpt u (RamanujanSelberg.blockScalarDiagonal N z * s₂) ∈ RamanujanSelberg.KO u N := by
    rw [map_mul, localComponent_scalar₃, he, ← mul_assoc, ← mul_assoc, localScalar_mul_comm _ A, mul_assoc A]
    rw [map_mul, localComponent_scalar₃] at hzK
    exact (RamanujanSelberg.KO u N).mul_mem ((RamanujanSelberg.KO u N).mul_mem hA hzK) hB
  have h2 := F1 _ (hdInS z s₂ hz hs₂) hK2
  rw [hL, map_mul, localComponent_scalar₃, local_scalar_mul_val, hω] at h2
  rw [hL, hL]
  exact mul_left_cancel₀ (Units.ne_zero _) (h2.trans h1.symm)

theorem loc_split {u : RamanujanSelberg.Pl k} (Lf : RamanujanSelberg.G k N → ℂ) (Φ : Matrix (Fin N) (Fin N) (u.adicCompletion k) → ℂ)
    (hL : ∀ s, Lf s = Φ (cpt u s).val) (ω : (u.adicCompletion k)ˣ →* ℂˣ)
    (hω : ∀ (z : (u.adicCompletion k)ˣ) M, Φ ((z : u.adicCompletion k) • M) = ω z * Φ M)
    (F1 : ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → cpt u s ∈ RamanujanSelberg.KO u N → Lf s = 1)
    (F2 : ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → Lf s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ cpt u (RamanujanSelberg.blockScalarDiagonal N z * s) ∈ RamanujanSelberg.KO u N)
    (hdInS : ∀ (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N), z.val * g.c z.val = 1 → g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N z * s))
    (s s₂ : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) (hs₂ : g.InAdelicSymmetricSpace s₂) (A B : GL (Fin N) (u.adicCompletion k))
    (hA : A ∈ RamanujanSelberg.KO u N) (hB : B ∈ RamanujanSelberg.KO u N) (he : cpt u s₂ = A * cpt u s * B) : Lf s₂ = Lf s := by
  by_cases h0 : Lf s ≠ 0
  · exact loc_split_aux g Lf Φ hL ω hω F1 F2 hdInS s s₂ hs hs₂ A B hA hB he h0
  · push_neg at h0
    by_contra hne
    have h2 : Lf s₂ ≠ 0 := by rw [h0] at hne; exact hne
    have he' : cpt u s = A⁻¹ * cpt u s₂ * B⁻¹ := by rw [he]; group
    have := loc_split_aux g Lf Φ hL ω hω F1 F2 hdInS s₂ s hs₂ hs A⁻¹ B⁻¹ ((RamanujanSelberg.KO u N).inv_mem hA)
      ((RamanujanSelberg.KO u N).inv_mem hB) he' h2
    exact hne this.symm
theorem norm_one_of (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (u : RamanujanSelberg.Pl k) (hcu : conjOf u = u) (z : (RamanujanSelberg.Ad k)ˣ)
    (hz : z.val * g.c z.val = 1) : ‖z.val.2 u‖ = 1 := by
  have hc := (hCS k g.c g.hc).2 z.val u
  rw [hcu] at hc
  have h1 : ‖(z.val * g.c z.val).2 u‖ = 1 := by
    rw [hz]
    exact norm_one
  have h2 : (z.val * g.c z.val).2 u = z.val.2 u * (g.c z.val).2 u := rfl
  rw [h2, norm_mul, hc] at h1
  rcases mul_self_eq_one_iff.1 h1 with h | h
  · exact h
  · linarith [norm_nonneg (z.val.2 u)]

theorem int_of_norm {u : RamanujanSelberg.Pl k} (y : u.adicCompletion k) (hy : ‖y‖ ≤ 1) : y ∈ u.adicCompletionIntegers k := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
  exact (Valued.toNormedField.norm_le_one_iff).1 hy

theorem localScalar_mem_integralGL {u : RamanujanSelberg.Pl k} (y : (u.adicCompletion k)ˣ) (hy : ‖(y : u.adicCompletion k)‖ = 1) :
    (RamanujanSelberg.blockScalarDiagonal N y : GL (Fin N) (u.adicCompletion k)) ∈ RamanujanSelberg.KO u N := by
  have hy' : ‖((y⁻¹ : (u.adicCompletion k)ˣ) : u.adicCompletion k)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hy, inv_one]
  refine ArtinGaloisProofs.ThetaSpectralExpansion.mem_integralGL_of_inv_entries_mem u _ (fun a b => ?_) (fun a b => ?_)
  · show (Matrix.diagonal fun a : Fin N => if (a : ℕ) < N then (y : u.adicCompletion k) else 1) a b ∈ _
    rw [Matrix.diagonal_apply, if_pos a.isLt]
    split_ifs
    · exact int_of_norm _ hy.le
    · exact (u.adicCompletionIntegers k).zero_mem
  · show (Matrix.diagonal fun a : Fin N => if (a : ℕ) < N then ((y⁻¹ : (u.adicCompletion k)ˣ) : u.adicCompletion k)
      else 1) a b ∈ _
    rw [Matrix.diagonal_apply, if_pos a.isLt]
    split_ifs
    · exact int_of_norm _ hy'.le
    · exact (u.adicCompletionIntegers k).zero_mem

theorem loc_inert (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {u : RamanujanSelberg.Pl k} (hcu : conjOf u = u) (Lf : RamanujanSelberg.G k N → ℂ)
    (F1 : ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → cpt u s ∈ RamanujanSelberg.KO u N → Lf s = 1)
    (F2 : ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s → Lf s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ cpt u (RamanujanSelberg.blockScalarDiagonal N z * s) ∈ RamanujanSelberg.KO u N)
    (s s₂ : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) (hs₂ : g.InAdelicSymmetricSpace s₂) (A B : GL (Fin N) (u.adicCompletion k))
    (hA : A ∈ RamanujanSelberg.KO u N) (hB : B ∈ RamanujanSelberg.KO u N) (he : cpt u s₂ = A * cpt u s * B) : Lf s₂ = Lf s := by
  have key : ∀ s' : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s' → Lf s' ≠ 0 → cpt u s' ∈ RamanujanSelberg.KO u N := by
    intro s' hs' h0
    obtain ⟨z, hz, hzK⟩ := F2 s' hs' h0
    rw [map_mul, localComponent_scalar₃] at hzK
    have hd := localScalar_mem_integralGL (N := N) (Units.map (evu u : RamanujanSelberg.Ad k →* u.adicCompletion k) z) (norm_one_of g hCS u hcu z hz)
    have e : cpt u s' = (RamanujanSelberg.blockScalarDiagonal N (Units.map (evu u : RamanujanSelberg.Ad k →* u.adicCompletion k) z))⁻¹ *
        (RamanujanSelberg.blockScalarDiagonal N (Units.map (evu u : RamanujanSelberg.Ad k →* u.adicCompletion k) z) * cpt u s') := by group
    rw [e]
    exact (RamanujanSelberg.KO u N).mul_mem ((RamanujanSelberg.KO u N).inv_mem hd) hzK
  by_cases hK : cpt u s ∈ RamanujanSelberg.KO u N
  · have hK2 : cpt u s₂ ∈ RamanujanSelberg.KO u N := by
      rw [he]; exact (RamanujanSelberg.KO u N).mul_mem ((RamanujanSelberg.KO u N).mul_mem hA hK) hB
    rw [F1 s hs hK, F1 s₂ hs₂ hK2]
  · have h0 : Lf s = 0 := by
      by_contra h
      exact hK (key s hs h)
    have h2 : Lf s₂ = 0 := by
      by_contra h
      apply hK
      have h3 := key s₂ hs₂ h
      rw [he] at h3
      have e : cpt u s = A⁻¹ * (A * cpt u s * B) * B⁻¹ := by group
      rw [e]
      exact (RamanujanSelberg.KO u N).mul_mem ((RamanujanSelberg.KO u N).mul_mem ((RamanujanSelberg.KO u N).inv_mem hA) h3) ((RamanujanSelberg.KO u N).inv_mem hB)
    rw [h0, h2]
end aux

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k)

omit [IsCMField k] in
theorem adelicScalar_map_mul (a b : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.blockScalarDiagonal N (a * b) : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N a * RamanujanSelberg.blockScalarDiagonal N b := by
  refine Units.ext (Matrix.ext fun x y => ?_)
  simp only [RamanujanSelberg.blockScalarDiagonal, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, x.isLt, if_true]

omit [IsCMField k] in
theorem adelicScalar_map_one : (RamanujanSelberg.blockScalarDiagonal N (1 : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.G k N) = 1 := by
  refine Units.ext (Matrix.ext fun x y => ?_)
  simp only [RamanujanSelberg.blockScalarDiagonal, Units.val_one, Matrix.diagonal_apply, x.isLt, if_true, Matrix.one_apply]

theorem conj_adelicScalar (z : (RamanujanSelberg.Ad k)ˣ) :
    g.bar (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N (Units.map (g.c : RamanujanSelberg.Ad k →* RamanujanSelberg.Ad k) z) := by
  refine Units.ext (Matrix.ext fun x y => ?_)
  show g.c ((RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N).val x y) = _
  simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, x.isLt, if_true]
  split_ifs
  · rfl
  · exact map_zero _

theorem scalar_mul_mem_symmetricSpace_of_normOne (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) (hz : z.val * g.c z.val = 1) (hs : g.InAdelicSymmetricSpace s) :
    g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N z * s) := by
  unfold ArtinGalois.SliceCentralCharacter.GlobalChoices.InAdelicSymmetricSpace at *
  have hb : g.bar (RamanujanSelberg.blockScalarDiagonal N z * s) = g.bar (RamanujanSelberg.blockScalarDiagonal N z) * g.bar s := map_mul _ _ _
  have hu : z * Units.map (g.c : RamanujanSelberg.Ad k →* RamanujanSelberg.Ad k) z = 1 := Units.ext hz
  rw [hb, conj_adelicScalar, mul_assoc, ← mul_assoc s, ← ArtinGaloisProofs.ThetaSpectralExpansion.adelicScalar_comm_cusp _ s, mul_assoc, hs, mul_one,
    ← adelicScalar_map_mul, hu, adelicScalar_map_one]

theorem act_one (s : RamanujanSelberg.G k N) : g.act s 1 = s := by
  unfold ArtinGalois.SliceCentralCharacter.GlobalChoices.act ArtinGalois.SliceCentralCharacter.GlobalChoices.bar
  simp

theorem norm_entry_le_one_of_mem_KO {u : RamanujanSelberg.Pl k} {M : GL (Fin N) (u.adicCompletion k)} (h : M ∈ RamanujanSelberg.KO u N) (a b : Fin N) :
    ‖M.val a b‖ ≤ 1 := by
  obtain ⟨M', rfl⟩ := h
  show ‖((M'.val a b : u.adicCompletionIntegers k) : u.adicCompletion k)‖ ≤ 1
  exact (Valued.toNormedField.norm_le_one_iff).2
    ((IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (M'.val a b).2)

theorem localComponent_finiteEmbedding_mem_integralGL (w u : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) (hx : x ∈ RamanujanSelberg.KO w N) :
    cpt u (RamanujanSelberg.finitePlaceEmbedding w x) ∈ RamanujanSelberg.KO u N := by
  by_cases h : u = w
  · subst h
    rw [ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self]
    exact hx
  · rw [ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' w u x h]
    exact (RamanujanSelberg.KO u N).one_mem

theorem localComponent_conj_mem_integralGL (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (u : RamanujanSelberg.Pl k) (J : RamanujanSelberg.G k N)
    (hJ : ∀ v, cpt v J ∈ RamanujanSelberg.KO v N) : cpt u (g.bar J) ∈ RamanujanSelberg.KO u N := by
  have hc := (hCS k g.c g.hc).2
  refine ArtinGaloisProofs.ThetaSpectralExpansion.mem_integralGL_of_inv_entries_mem u _ (fun a b => ?_) (fun a b => ?_)
  · apply int_of_norm
    show ‖(g.c (J.val a b)).2 u‖ ≤ 1
    rw [hc]
    exact norm_entry_le_one_of_mem_KO (hJ (conjOf u)) a b
  · apply int_of_norm
    have e : (cpt u (g.bar J))⁻¹ = cpt u (g.bar J⁻¹) := by
      rw [← map_inv]
      congr 1
    rw [e]
    show ‖(g.c ((J⁻¹).val a b)).2 u‖ ≤ 1
    rw [hc]
    have h := norm_entry_le_one_of_mem_KO ((RamanujanSelberg.KO (conjOf u) N).inv_mem (hJ (conjOf u))) a b
    rw [← map_inv] at h
    exact h
end glob

end ArtinGaloisProofs.HeckeSpectralProjection
