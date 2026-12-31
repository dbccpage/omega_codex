import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
open scoped Classical
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.InducingCharacterTwist

variable {x y : LocalCorrespondence.LF}

def nmU (j : LocalCorrespondence.Ext x y) : y.Kˣ →* x.Kˣ := letI := j.f.toAlgebra; Units.map (Algebra.norm x.K : y.K →* x.K)

theorem normUnits_val (j : LocalCorrespondence.Ext x y) (u : y.Kˣ) : (nmU j u : x.K) = j.nm u := rfl

theorem normUnits_eq_one_of_deg_eq_zero (j : LocalCorrespondence.Ext x y) (h : j.deg = 0) (u : y.Kˣ) : nmU j u = 1 := by
  refine Units.ext ?_
  letI := j.f.toAlgebra
  show Algebra.norm x.K (u : y.K) = 1
  refine Algebra.norm_eq_one_of_not_exists_basis _ ?_ _
  rintro ⟨s, ⟨b⟩⟩
  have h1 : Module.finrank x.K y.K = s.card := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
  have h2 : s.card = 0 := h1.symm.trans h
  have : IsEmpty s := by rw [Finset.card_eq_zero.1 h2]; infer_instance
  have : Subsingleton y.K := b.repr.toEquiv.subsingleton
  exact not_subsingleton y.K this

theorem one_ext {A B : Mat 1} (h : A 0 0 = B 0 0) : A = B := by
  ext i k; rw [Subsingleton.elim i 0, Subsingleton.elim k 0]; exact h

theorem ss1 (A : Mat 1) : Module.End.IsSemisimple A.mulVecLin := by
  have e : A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ)) (A 0 0) = 0 := by
    refine LinearMap.ext fun u => funext fun i => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Matrix.mulVec, dotProduct]
  exact (Module.End.isSemisimple_sub_algebraMap_iff).1 (by rw [e]; exact Module.End.isSemisimple_zero)

def twH (f : y.W →* Mat 1) (c : y.W →* ℂˣ) : y.W →* Mat 1 where
  toFun w := (c w : ℂ) • f w
  map_one' := by simp
  map_mul' v w := by
    rw [map_mul, map_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem main : ArtinGalois.EllipticWhittakerLocal.IndTwSt := by
  intro a εf rr hL _hAll hSan hnat x y j n σ τ χ μ hμ htw hI
  obtain ⟨X, hXN, hX⟩ := hL.2.2.tw x n σ τ μ hμ htw
  obtain ⟨hn, J, hspan, hJ⟩ := hI
  let c : y.W →* ℂˣ := (μ.comp (nmU j)).comp (a y)
  let ρ' : y.W →* Mat 1 := twH χ.ρ c
  have hc : ∀ w' w, j.Im w' w → c w' = μ (a x w) := fun w' w hi => by
    show μ (nmU j (a y w')) = μ (a x w)
    exact congrArg μ (Units.ext (((hnat x y j).1 w' w hi).symm))
  have key : ∀ w' w, j.Im w' w → (rr x n τ).ρ w * (X.val * J 0) = X.val * J 0 * ρ' w' := fun w' w hi => by
    rw [← Matrix.mul_assoc, hX, Matrix.smul_mul, Matrix.mul_assoc, (hJ 0).2 w' w hi, ← hc w' w hi]
    show _ = X.val * J 0 * ((c w' : ℂ) • χ.ρ w')
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  have sm : IsOpen {w : y.W | ρ' w = 1} := by
    have e : {w : y.W | ρ' w = 1} = (ρ'.ker : Set y.W) := by ext w; simp [MonoidHom.mem_ker]
    rw [e]
    refine Subgroup.isOpen_of_mem_nhds ρ'.ker (g := 1) ?_
    obtain ⟨U, Y, -, hY⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex j (rr x n τ)
    refine Filter.mem_of_superset ((U.smooth.inter χ.smooth).mem_nhds (x := 1) ⟨by simp, by simp⟩) ?_
    rintro w' ⟨hU : U.ρ w' = 1, hw : χ.ρ w' = 1⟩
    refine (MonoidHom.mem_ker).2 ?_
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hd : j.deg = 0 := by
        subst h0
        simpa using hn.symm
      show (c w' : ℂ) • χ.ρ w' = 1
      have hc1 : c w' = 1 := by
        show μ (nmU j (a y w')) = 1
        rw [normUnits_eq_one_of_deg_eq_zero j hd, map_one]
      rw [hc1, hw]; simp
    · obtain ⟨w, hi, -⟩ := hSan.2.1 x y j w'
      have h1 : (rr x n τ).ρ w = 1 := by
        have h2 := hY w' w hi
        rw [hU, Matrix.one_mul] at h2
        exact Y.isUnit.mul_left_cancel (h2.symm.trans (Matrix.mul_one _).symm)
      have hne : X.val * J 0 ≠ 0 := by
        intro h
        have hJ0 : J 0 = 0 := by
          have h8 := congrArg ((X⁻¹).val * ·) h
          simpa [← Matrix.mul_assoc] using h8
        have hb : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ ⊥ := by
          rw [← hspan]
          refine iSup_le fun i => iSup_le fun v => ?_
          rw [Subsingleton.elim i 0, hJ0]
          simp
        have h3 := hb (Submodule.mem_top (x := fun _ => (1 : ℂ)))
        exact one_ne_zero (congrFun ((Submodule.mem_bot ℂ).1 h3) ⟨0, hpos⟩)
      have h4 := key w' w hi
      rw [h1, Matrix.one_mul] at h4
      apply one_ext
      by_contra h5
      apply hne
      ext i k
      rw [Subsingleton.elim k 0]
      have h6 := congrFun (congrFun h4 i) 0
      rw [Matrix.mul_apply (M := X.val * J 0), Fin.sum_univ_one] at h6
      exact (mul_right_eq_self₀.1 h6.symm).resolve_left (by simpa using h5)
  refine ⟨⟨ρ', χ.N, sm, χ.nil, fun w => ?_, fun w => ss1 _⟩, ⟨hn, fun i => X.val * J i, ?_, fun i => ⟨?_, ?_⟩⟩,
    fun w z hz => ?_⟩
  · show (c w : ℂ) • χ.ρ w * χ.N = nrm 1 w • (χ.N * ((c w : ℂ) • χ.ρ w))
    rw [Matrix.smul_mul, χ.rel, Matrix.mul_smul, smul_comm]
  · rw [eq_top_iff]
    intro v _
    have hv : ((X⁻¹).val *ᵥ v) ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := Submodule.mem_top
    rw [← hspan] at hv
    have h7 := Submodule.mem_map_of_mem (f := X.val.mulVecLin) hv
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec, Submodule.map_iSup] at h7
    refine SetLike.le_def.1 (iSup_le fun i => ?_) h7
    rw [Submodule.map_iSup]
    refine iSup_le fun w => le_iSup_of_le i (le_iSup_of_le w ?_)
    rw [← LinearMap.range_comp]
    rintro _ ⟨u, rfl⟩
    refine ⟨(μ (a x w) : ℂ)⁻¹ • u, ?_⟩
    rw [map_smul, Matrix.mulVecLin_apply, ← Matrix.mul_assoc, hX, Matrix.smul_mul, Matrix.smul_mulVec, smul_smul,
      inv_mul_cancel₀ (Units.ne_zero _), one_smul, Matrix.mul_assoc]
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  · rw [← Matrix.mul_assoc, hXN, Matrix.mul_assoc, (hJ i).1, Matrix.mul_assoc]
  · intro w' w hi
    rw [Subsingleton.elim i 0]
    exact key w' w hi
  · show ((c w : ℂ) • χ.ρ w) 0 0 = χ.ρ w 0 0 * (μ z : ℂ)
    have hc' : c w = μ z := congrArg μ (Units.ext hz.symm)
    rw [hc', Matrix.smul_apply, smul_eq_mul, mul_comm]

end ArtinGaloisProofs.InducingCharacterTwist

theorem ArtinGalois.EllipticWhittakerLocal.e3IndTw_holds : ArtinGalois.EllipticWhittakerLocal.E3IndTw := by
  unfold ArtinGalois.EllipticWhittakerLocal.E3IndTw
  exact ArtinGaloisProofs.InducingCharacterTwist.main
