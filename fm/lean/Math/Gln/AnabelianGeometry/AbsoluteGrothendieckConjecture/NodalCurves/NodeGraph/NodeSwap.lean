import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.Statements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section

def pre_eps (n k : ℕ) : Fin (n + (k + k)) ≃ Fin (n + (k + k)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin n))
    (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin k) (Fin k)).trans finSumFinEquiv)))).trans finSumFinEquiv

theorem pre_eps_b (n k : ℕ) (b : Fin n) : pre_eps n k (Fin.castAdd (k + k) b) = Fin.castAdd (k + k) b := by
  simp only [pre_eps, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, Equiv.sumComm_apply, Sum.swap_inl,
    Sum.swap_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

theorem pre_eps_i (n k : ℕ) (j : Fin k) :
    pre_eps n k (Fin.natAdd n (Fin.castAdd k j)) = Fin.natAdd n (Fin.natAdd k j) := by
  simp only [pre_eps, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, Equiv.sumComm_apply, Sum.swap_inl,
    Sum.swap_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

theorem pre_eps_i' (n k : ℕ) (j : Fin k) :
    pre_eps n k (Fin.natAdd n (Fin.natAdd k j)) = Fin.natAdd n (Fin.castAdd k j) := by
  simp only [pre_eps, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, Equiv.sumComm_apply, Sum.swap_inl,
    Sum.swap_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

theorem pre_fam_cases {n k : ℕ} (P : Fin (n + (k + k)) → Prop) (hb : ∀ b, P (Fin.castAdd (k + k) b))
    (hi : ∀ j, P (Fin.natAdd n (Fin.castAdd k j))) (hi' : ∀ j, P (Fin.natAdd n (Fin.natAdd k j))) :
    ∀ s, P s := by
  intro s
  induction s using Fin.addCases with
  | left b => exact hb b
  | right s =>
    induction s using Fin.addCases with
    | left j => exact hi j
    | right j => exact hi' j

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group D] {n k : ℕ}

theorem pre_fam_b (i i' : F →* D) (x : Fin n → F) (c : Fin k → F) (b : Fin n) :
    Fam i i' x c (Fin.castAdd (k + k) b) = i (x b) := by
  simp only [Fam, Fin.append_left]

theorem pre_fam_i (i i' : F →* D) (x : Fin n → F) (c : Fin k → F) (j : Fin k) :
    Fam i i' x c (Fin.natAdd n (Fin.castAdd k j)) = i (c j) := by
  simp only [Fam, Fin.append_left, Fin.append_right]

theorem pre_fam_i' (i i' : F →* D) (x : Fin n → F) (c : Fin k → F) (j : Fin k) :
    Fam i i' x c (Fin.natAdd n (Fin.natAdd k j)) = i' (c j) := by
  simp only [Fam, Fin.append_right]

theorem pre_fam_r0 (i i' : F →* D) (x : Fin n → F) (c : Fin k → F) (r0 : D →* F) (hri : ∀ z, r0 (i z) = z)
    (hri' : ∀ z, r0 (i' z) = z) (s : Fin (n + (k + k))) :
    r0 (Fam i i' x c s) = Fam (MonoidHom.id F) (MonoidHom.id F) x c s := by
  refine pre_fam_cases (fun s => r0 (Fam i i' x c s) = Fam (MonoidHom.id F) (MonoidHom.id F) x c s)
    (fun b => ?_) (fun j => ?_) (fun j => ?_) s
  · rw [pre_fam_b, pre_fam_b, hri]; rfl
  · rw [pre_fam_i, pre_fam_i, hri]; rfl
  · rw [pre_fam_i', pre_fam_i', hri']; rfl
end

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group D] [TopologicalSpace D]
  [IsTopologicalGroup D] {n k : ℕ}

theorem pre_eps_cc (i i' : F →* D) (x : Fin n → F) (c : Fin k → F) (τ : D ≃* D) (t : Fin n → D)
    (hτi : ∀ u, τ (i u) = i' u) (hτi' : ∀ u, τ (i' u) = i u)
    (hrel : ∀ b, i (x b) = t b * i' (x b) * (t b)⁻¹) (s : Fin (n + (k + k))) :
    ConjCyc (Fam i i' x c (pre_eps n k s)) (τ (Fam i i' x c s)) := by
  refine pre_fam_cases (fun s => ConjCyc (Fam i i' x c (pre_eps n k s)) (τ (Fam i i' x c s)))
    (fun b => ?_) (fun j => ?_) (fun j => ?_) s
  · rw [pre_eps_b, pre_fam_b, hτi]
    exact ⟨(t b)⁻¹, by rw [hrel b]; congr 1; group⟩
  · rw [pre_eps_i, pre_fam_i, pre_fam_i', hτi]
    exact conjCyc_refl₂ _
  · rw [pre_eps_i', pre_fam_i, pre_fam_i', hτi']
    exact conjCyc_refl₂ _
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
