import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedEpsilonFactor
variable {x y : LocalCorrespondence.LF} {m n : ℕ}

def triv (y : LocalCorrespondence.LF) : LocalCorrespondence.WD y 1 where
  ρ := 1
  N := 0
  smooth := by simp
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := fun w => by
    simp only [MonoidHom.one_apply, Matrix.mulVecLin_one]
    exact Module.End.isSemisimple_id

theorem triv_one (y : LocalCorrespondence.LF) (w : y.W) : (triv y).ρ w = 1 := rfl

theorem tr_twist {V V' : LocalCorrespondence.WD x n} {s : ℂ} (h : ∀ w, V'.ρ w = LocalCorrespondence.LF.nrm s w • V.ρ w) :
    V'.tr = V.tr * LocalCorrespondence.LF.nrm s := by
  funext w
  show (V'.ρ w).trace = (V.ρ w).trace * _
  rw [h, Matrix.trace_smul, smul_eq_mul, mul_comm]

theorem ind_unit {j : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD y m} {U : LocalCorrespondence.WD x n}
    (h : LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => V) U) :
    LocalCorrespondence.WD.IsInd (fun _ : Unit => j) (fun _ => V) U := by
  obtain ⟨hn, f, hs, hj⟩ := h
  refine ⟨by simpa using hn, fun _ => f 0, ?_, fun _ => hj 0⟩
  rw [ciSup_unique] at hs ⊢
  exact hs

theorem q_gt (x : LocalCorrespondence.LF) : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem char_inv {χ : LocalCorrespondence.WD y 1} (h : ArtinGalois.EllipticWhittakerLocal.IsRamifiedWeilCharacter χ) : χ.inv = ⊥ := by
  obtain ⟨w, hw, hne⟩ := h
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at hv
  have h0 := congrFun (hv w hw) 0
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.sub_apply,
    Matrix.one_apply_eq, Pi.zero_apply, mul_eq_zero] at h0
  have hc : χ.ρ w 0 0 - 1 ≠ 0 := fun h => hne (by
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, sub_eq_zero.1 h, Matrix.one_apply_eq])
  funext i
  rw [Subsingleton.elim i 0]
  exact h0.resolve_left hc

theorem detOn_bot {A : LocalCorrespondence.Mat n} {S : Submodule ℂ (Fin n → ℂ)} (h : S = ⊥) : LocalCorrespondence.detOn A S = 1 := by
  subst h
  unfold LocalCorrespondence.detOn
  rw [dif_pos (by intro a ha; simp only [Submodule.mem_bot] at ha ⊢; rw [ha, map_zero])]
  exact LinearMap.det_eq_one_of_subsingleton _

theorem ratio_one {V : LocalCorrespondence.WD x n} (h : V.inv = ⊥) (A : LocalCorrespondence.Mat n) :
    LocalCorrespondence.detOn A V.inv / LocalCorrespondence.detOn A V.inertiaInvariantsKerMonodromy = 1 := by
  rw [detOn_bot h, detOn_bot (show V.inertiaInvariantsKerMonodromy = ⊥ by rw [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, h, bot_inf_eq]), div_one]

theorem mulVec_one_col (A : Matrix (Fin n) (Fin 1) ℂ) (v : Fin 1 → ℂ) :
    A *ᵥ v = v 0 • (A *ᵥ fun _ => (1 : ℂ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem ind_inv {j : LocalCorrespondence.Ext x y} {χ : LocalCorrespondence.WD y 1} {U : LocalCorrespondence.WD x n} (hu : ArtinGalois.EllipticWhittakerLocal.UnrExt j n)
    (hr : ArtinGalois.EllipticWhittakerLocal.IsRamifiedWeilCharacter χ) (h : LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) U) : U.inv = ⊥ := by
  obtain ⟨hd, hd1, hq⟩ := hu
  obtain ⟨-, f, hs, hj⟩ := h
  rw [ciSup_unique] at hs
  let b : x.W → (Fin n → ℂ) := fun g => U.ρ g *ᵥ (f default *ᵥ fun _ => (1 : ℂ))
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    rw [← hs]
    refine iSup_le fun g => ?_
    rintro v ⟨c, rfl⟩
    rw [Matrix.mulVecLin_apply, mulVec_one_col, ← Matrix.mulVec_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have heig : ∀ g w w', j.Im w' (g⁻¹ * w * g) → U.ρ w *ᵥ b g = χ.ρ w' 0 0 • b g := fun g w w' hi => by
    have h2 := (hj default).2 w' _ hi
    calc U.ρ w *ᵥ b g = U.ρ g *ᵥ ((U.ρ (g⁻¹ * w * g) * f default) *ᵥ fun _ => (1 : ℂ)) := by
          simp only [b, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul]
          congr 3
          group
      _ = _ := by
          rw [h2, ← Matrix.mulVec_mulVec, mulVec_one_col, Matrix.mulVec_smul]
          simp [b, Matrix.mulVec, dotProduct]
  obtain ⟨t, ht, hts, hli⟩ := exists_linearIndependent ℂ (Set.range b)
  let B : Module.Basis t ℂ (Fin n → ℂ) := Module.Basis.mk hli (by
    rw [Subtype.range_coe, hts]; exact hspan)
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at hv
  refine B.repr.injective ?_
  rw [map_zero]
  ext k
  obtain ⟨g, hg⟩ := ht k.2
  obtain ⟨w₀, hw₀, hne⟩ := hr
  obtain ⟨e, -, he⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex j
  obtain ⟨u, hu, hdu⟩ := he w₀
  have hdw : LocalCorrespondence.LF.deg (g * u * g⁻¹) = 0 := by
    have h' := ArtinGaloisProofs.LocalParameterResInd.deg_conj g⁻¹ u
    rw [inv_inv] at h'
    rw [h', hdu, hw₀, mul_zero]
  have hk : U.ρ (g * u * g⁻¹) *ᵥ B k = χ.ρ w₀ 0 0 • B k := by
    rw [Module.Basis.mk_apply, ← hg]
    exact heig g _ w₀ (by simpa [mul_assoc] using hu)
  have hdiag : (B.coord k).comp (U.ρ (g * u * g⁻¹)).mulVecLin = χ.ρ w₀ 0 0 • B.coord k := by
    refine B.ext fun i => ?_
    rcases eq_or_ne i k with rfl | hik
    · simp [hk, -map_mul]
    · obtain ⟨g', hg'⟩ := ht i.2
      obtain ⟨w', hw', -⟩ := ArtinGaloisProofs.LocalParameterResInd.im_onto j (hd.symm ▸ hq) (q_gt x) (by omega)
        (g'⁻¹ * (g * u * g⁻¹) * g') ((ArtinGaloisProofs.LocalParameterResInd.deg_conj _ _).trans hdw)
      have hi : U.ρ (g * u * g⁻¹) *ᵥ B i = χ.ρ w' 0 0 • B i := by
        rw [Module.Basis.mk_apply, ← hg']
        exact heig g' _ w' hw'
      simp [hi, hik, -map_mul]
  have h1 := hv _ hdw
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
  have h3 := LinearMap.congr_fun hdiag v
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, h1, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h3
  have hc : χ.ρ w₀ 0 0 ≠ 1 := fun h => hne (by
    ext a c
    rw [Subsingleton.elim a 0, Subsingleton.elim c 0, h, Matrix.one_apply_eq])
  by_contra hz
  exact hc (mul_right_cancel₀ hz (h3.symm.trans (one_mul _).symm))

theorem eps_ind (hT : ArtinGalois.EllipticWhittakerLocal.TwNrmSt) (hO : ArtinGalois.EllipticWhittakerLocal.IndOneSt) : ArtinGalois.EllipticWhittakerLocal.EpsIndUnrSt := by
  intro a εf rr hL hA hS x y j n D D' χ U Φ Φ' hu hψ hψ' _ _ hr hI
  obtain ⟨U', hU'⟩ := hO hA hS x y j n (triv y) hu (triv_one y)
  have hE := hL.2.1
  refine ⟨εf x D.ψ U'.tr / εf y D'.ψ (triv y).tr, div_ne_zero (hE.ne x D n U') (hE.ne y D' 1 (triv y)),
    fun s => ?_⟩
  obtain ⟨tw, tind⟩ := hT hS
  obtain ⟨χs, hχN, hχs⟩ := tw y 1 χ s
  obtain ⟨os, hoN, hos⟩ := tw y 1 (triv y) s
  obtain ⟨Us, hUN, hUs⟩ := tw x n U s
  obtain ⟨U's, hU'N, hU's⟩ := tw x n U' s
  have i1 := ind_unit (tind x y j n 1 n χ χs U Us s hu hχN hχs hUN hUs hI)
  have i2 := ind_unit (tind x y j n 1 n (triv y) os U' U's s hu hoN hos hU'N hU's hU')
  have e1 := hE.ind x y j D D' 1 n χs os Us U's hψ' i1 i2
  have e2 := hE.ind x y j D D' 1 n os (triv y) U's U' hψ' i2 (ind_unit hU')
  have h1 := hE.ne y D' 1 os
  have h2 := hE.ne y D' 1 (triv y)
  unfold LocalCorrespondence.WD.eps
  rw [ratio_one (ind_inv hu hr hI), ratio_one (char_inv hr), mul_one, mul_one, ← tr_twist hUs, ← tr_twist hχs,
    div_mul_eq_mul_div, eq_div_iff h2]
  refine mul_right_cancel₀ h1 ?_
  linear_combination (εf y D'.ψ (triv y).tr) * e1 + (εf y D'.ψ χs.tr) * e2

end ArtinGaloisProofs.InducedEpsilonFactor

theorem ArtinGalois.EllipticWhittakerLocal.e3EpsInd_holds : ArtinGalois.EllipticWhittakerLocal.E3EpsInd := by
  unfold ArtinGalois.EllipticWhittakerLocal.E3EpsInd
  exact ArtinGaloisProofs.InducedEpsilonFactor.eps_ind
