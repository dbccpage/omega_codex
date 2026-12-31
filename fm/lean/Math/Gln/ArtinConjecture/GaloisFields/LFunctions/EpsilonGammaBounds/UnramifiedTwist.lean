import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonGammaBounds
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF} {m n : ℕ}

theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := rfl
theorem deg_one : deg (1 : x.W) = 0 := rfl
theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
theorem nrm_mul (s : ℂ) (a b : x.W) : nrm s (a * b) = nrm s a * nrm s b := by
  unfold nrm
  rw [deg_mul, ← Complex.cpow_add _ _ (q_ne x)]
  congr 1
  push_cast
  ring

def twH (ρ : x.W →* Mat n) (s : ℂ) : x.W →* Mat n where
  toFun w := nrm s w • ρ w
  map_one' := by simp [nrm, deg_one]
  map_mul' a b := by rw [map_mul, nrm_mul, smul_mul_smul_comm]

def weilDegreeHom₈ (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

def unramifiedTwistWeilDeligne (V : WD x n) (s : ℂ) : WD x n where
  ρ := twH V.ρ s
  N := V.N
  smooth := by
    have hd : IsOpen (((weilDegreeHom₈ x).ker : Subgroup x.W) : Set x.W) := by
      have : Continuous (weilDegreeHom₈ x) := continuous_snd.comp continuous_subtype_val
      convert (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage this using 1
      ext w
      exact MonoidHom.mem_ker
    have h0 : IsOpen ((V.ρ.ker ⊓ (weilDegreeHom₈ x).ker : Subgroup x.W) : Set x.W) := by
      rw [Subgroup.coe_inf]
      exact IsOpen.inter V.smooth hd
    have h1 : (V.ρ.ker ⊓ (weilDegreeHom₈ x).ker : Subgroup x.W) ≤ (twH V.ρ s).ker := by
      intro w hw
      have a : V.ρ w = 1 := hw.1
      have b : deg w = 0 := congrArg Multiplicative.toAdd hw.2
      show nrm s w • V.ρ w = 1
      simp [a, nrm, b]
    exact Subgroup.isOpen_mono h1 h0
  nil := V.nil
  rel w := by
    show (nrm s w • V.ρ w) * V.N = nrm 1 w • (V.N * (nrm s w • V.ρ w))
    rw [smul_mul_assoc, V.rel w, mul_smul_comm, smul_comm]
  ss w := by
    show Module.End.IsSemisimple (nrm s w • V.ρ w).mulVecLin
    have : (nrm s w • V.ρ w).mulVecLin = nrm s w • (V.ρ w).mulVecLin := by
      ext1; simp
    rw [this]
    exact Module.End.IsSemisimple_smul _ (V.ss w)

theorem tr_tw (V : WD x n) (s : ℂ) : (unramifiedTwistWeilDeligne V s).tr = V.tr * nrm s := by
  funext w
  show (nrm s w • V.ρ w).trace = (V.ρ w).trace * nrm s w
  rw [Matrix.trace_smul, smul_eq_mul, mul_comm]

theorem detOn_conj (f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (A B : Mat n)
    (h : ∀ a, f (A.mulVecLin a) = B.mulVecLin (f a)) (S : Submodule ℂ (Fin n → ℂ)) :
    detOn A S = detOn B (S.map f.toLinearMap) := by
  have e : (∀ a ∈ S, A.mulVecLin a ∈ S) ↔
      ∀ a ∈ S.map f.toLinearMap, B.mulVecLin a ∈ S.map f.toLinearMap := by
    constructor
    · rintro hA _ ⟨a, ha, rfl⟩
      exact ⟨_, hA a ha, h a⟩
    · intro hB a ha
      obtain ⟨b, hb, he⟩ := hB _ ⟨a, ha, rfl⟩
      have : b = A.mulVecLin a := f.injective (he.trans (h a).symm)
      exact this ▸ hb
  unfold detOn
  by_cases hA : ∀ a ∈ S, A.mulVecLin a ∈ S
  · rw [dif_pos hA, dif_pos (e.1 hA), ← LinearMap.det_conj _ (f.submoduleMap S)]
    refine congrArg LinearMap.det (LinearMap.ext fun b => Subtype.ext ?_)
    show f (A.mulVecLin ((f.submoduleMap S).symm b : S)) = B.mulVecLin b
    rw [h]
    congr 1
    exact f.apply_symm_apply _
  · rw [dif_neg hA, dif_neg (mt e.2 hA)]

theorem iso_facts {V U : WD x n} (h : V.Iso U) (Φ : x.W) :
    (∀ s, V.WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ s) ∧ ∀ (ε : LocalCorrespondence.EpsilonFactorFunction) (ψ : AddChar x.K Circle) (s : ℂ),
      V.eps ε Φ ψ s = U.eps ε Φ ψ s := by
  obtain ⟨X, hN, hρ⟩ := h
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear X.val.mulVecLin (X⁻¹).val.mulVecLin
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
  have hf : ∀ a, f a = X.val *ᵥ a := fun a => rfl
  have cρ : ∀ w a, f (V.ρ w *ᵥ a) = U.ρ w *ᵥ f a := fun w a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hρ]
  have cN : ∀ a, f (V.N *ᵥ a) = U.N *ᵥ f a := fun a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN]
  have e1 : U.inv = V.inv.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero, ← cρ, f.injective.eq_iff]
  have e2 : U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, e1, Submodule.mem_map_equiv, f.symm_apply_apply, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, ← cN, f.map_eq_zero_iff]
  have c : ∀ (t : ℂ) a, f ((t • V.ρ Φ).mulVecLin a) = (t • U.ρ Φ).mulVecLin (f a) := fun t a => by
    show f ((t • V.ρ Φ) *ᵥ a) = (t • U.ρ Φ) *ᵥ f a
    simp only [Matrix.smul_mulVec, map_smul, cρ]
  refine ⟨fun s => ?_, fun ε ψ s => ?_⟩
  · rw [WD.WeilDeligneLFactorInv, WD.WeilDeligneLFactorInv, e2]
    refine detOn_conj f _ _ (fun a => ?_) _
    show f ((1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ a) = (1 - (x.q : ℂ) ^ (-s) • U.ρ Φ) *ᵥ f a
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, Matrix.smul_mulVec, map_smul, cρ]
  · have ht : V.tr = U.tr := by
      funext w
      show (V.ρ w).trace = (U.ρ w).trace
      rw [← Matrix.trace_units_conj X (V.ρ w), ← hρ w, mul_assoc, Units.mul_inv, mul_one]
    rw [WD.eps, WD.eps, ht, e1, e2, detOn_conj f _ _ (c _), detOn_conj f _ _ (c _)]

end ArtinGaloisProofs.EpsilonGammaBounds
