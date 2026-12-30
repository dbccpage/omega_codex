import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.EigenvectorCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.ConjugationIsometry
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.EpsilonInductivity
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.depthResZ
open Matrix

theorem eig_data {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {x y z : LocalCorrespondence.LF} (jy : LocalCorrespondence.Ext x y) (j : LocalCorrespondence.Ext x z) {n : ℕ} (hn : 0 < n) (hdeg : jy.deg = n)
    (hq : y.q = x.q ^ n) (χ : LocalCorrespondence.WD y 1) (V : LocalCorrespondence.WD x n)
    (hInd : LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => jy) (fun _ => χ) V) (U : LocalCorrespondence.WD z n) (hU : ArtinGalois.SupportRestrictionCharacters.IsResS j V U)
    (χs : Fin n → (z.W →* ℂˣ)) (X : GL (Fin n) ℂ)
    (hX : ∀ w, U.ρ w * X.val = X.val * Matrix.diagonal fun b => ((χs b w : ℂˣ) : ℂ)) (b : Fin n) :
    ∃ w : x.W, ∀ h : z.W, LocalCorrespondence.LF.deg h = 0 → ∀ g : x.W, j.Im h g →
      ∃ k : y.W, jy.Im k (w⁻¹ * g * w) ∧ ((χs b h : ℂˣ) : ℂ) = χ.ρ k 0 0 := by
  classical
  obtain ⟨X0, hX0⟩ := hU
  obtain ⟨-, j0, hspan, hj0⟩ := hInd
  obtain ⟨fz, -, hqz⟩ := ArtinGaloisProofs.BoundedConductorFiniteness₂.q_pow hT.llc j
  let S : Set z.W := {h | LocalCorrespondence.LF.deg h = 0}
  let col : x.W → (Fin n → ℂ) := fun w r => (V.ρ w * j0 0) r 0
  let u : x.W → (Fin n → ℂ) := fun w => X0.val *ᵥ col w
  have hlift : ∀ (w : x.W) (h : z.W), LocalCorrespondence.LF.deg h = 0 → ∃ k : y.W, ∃ g : x.W, j.Im h g ∧ jy.Im k (w⁻¹ * g * w) := by
    intro w h hh
    obtain ⟨g, hg, -⟩ := hT.llc.2.1.2.1 x z j h
    have hdg : LocalCorrespondence.LF.deg g = 0 := by rw [ArtinGaloisProofs.SmallnessUnderOperations.deg_im j hqz hg, hh, mul_zero]
    have hdiv : (n : ℤ) ∣ LocalCorrespondence.LF.deg (w⁻¹ * g * w) := by
      have := deg_conj w⁻¹ g
      rw [inv_inv] at this
      rw [this, hdg]; exact dvd_zero _
    obtain ⟨k, hk⟩ := ArtinGaloisProofs.SmallnessUnderOperations.im_ex hT.llc jy hn hdeg hq hdiv
    exact ⟨k, g, hg, hk⟩
  let kOf : x.W → z.W → y.W := fun w h =>
    if H : ∃ k : y.W, ∃ g : x.W, j.Im h g ∧ jy.Im k (w⁻¹ * g * w) then H.choose else 1
  have hkOf : ∀ (w : x.W) (h : z.W), LocalCorrespondence.LF.deg h = 0 → ∃ g : x.W, j.Im h g ∧ jy.Im (kOf w h) (w⁻¹ * g * w) := by
    intro w h hh
    have H := hlift w h hh
    simp only [kOf, dif_pos H]
    exact H.choose_spec
  let lam : x.W → S → ℂ := fun w h => χ.ρ (kOf w h.1) 0 0
  have heig : ∀ w (h : S), U.ρ h.1 *ᵥ u w = lam w h • u w := by
    intro w h
    obtain ⟨g, hg, hk⟩ := hkOf w h.1 h.2
    have e1 : V.ρ g * (V.ρ w * j0 0) = V.ρ w * j0 0 * χ.ρ (kOf w h.1) := by
      rw [← Matrix.mul_assoc, ← map_mul, show g * w = w * (w⁻¹ * g * w) by group, map_mul, Matrix.mul_assoc,
        (hj0 0).2 _ _ hk, ← Matrix.mul_assoc]
    have e2 : V.ρ g *ᵥ col w = lam w h • col w := by
      funext r
      have := congrFun (congrFun e1 r) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one] at this
      simp only [Matrix.mulVec, dotProduct, col, Pi.smul_apply, smul_eq_mul, lam]
      rw [← Matrix.mul_apply, Matrix.mul_apply] at this
      simp only [Matrix.mul_apply, Fin.sum_univ_one] at *
      rw [this]; ring
    show U.ρ h.1 *ᵥ (X0.val *ᵥ col w) = lam w h • (X0.val *ᵥ col w)
    rw [Matrix.mulVec_mulVec, hX0 h.1 g hg, ← Matrix.mulVec_mulVec, e2, Matrix.mulVec_smul]
  have hspan' : Submodule.span ℂ (Set.range u) = ⊤ := by
    have hcol : Submodule.span ℂ (Set.range col) = ⊤ := by
      rw [eq_top_iff, ← hspan]
      refine iSup_le fun i => iSup_le fun w => ?_
      rintro v ⟨c, rfl⟩
      have : (V.ρ w * j0 i).mulVecLin c = c 0 • col w := by
        funext r
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, col, Pi.smul_apply,
          smul_eq_mul, Subsingleton.elim i 0]
        ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
    have hu : Set.range u = X0.val.mulVecLin '' Set.range col := by
      ext v; simp [u, Set.mem_image, Set.mem_range, Matrix.mulVecLin_apply]
    rw [hu, Submodule.span_image, hcol, Submodule.map_top, LinearMap.range_eq_top]
    intro v
    refine ⟨(X0⁻¹ : GL (Fin n) ℂ).val *ᵥ v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, show X0.val * (X0⁻¹ : GL (Fin n) ℂ).val = 1 from by simp,
      Matrix.one_mulVec]
  obtain ⟨w, -, hw⟩ := match_char U χs X hX S u lam hspan' heig b
  refine ⟨w, fun h hh g hg => ?_⟩
  obtain ⟨g', hg', hk⟩ := hkOf w h hh
  obtain ⟨g0, -, huniq⟩ := hT.llc.2.1.2.1 x z j h
  have : g' = g := (huniq g' hg').trans (huniq g hg).symm
  subst this
  exact ⟨kOf w h, hk, (hw ⟨h, hh⟩).symm⟩

end ArtinGaloisProofs.depthResZ
