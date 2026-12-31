import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.UnramifiedTensorFactor
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.ReverseCharpoly
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Matrix Polynomial
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

def oneSubMulProd (a : Multiset ℂ) (y : ℂ) : ℂ := (a.map fun z => 1 - z * y).prod

section FrobeniusDeterminantRoots
variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem lp_eval (a : Multiset ℂ) (y : ℂ) : (ArtinGaloisProofs.DescendedBaseChange.lp a).eval y = oneSubMulProd a y := by
  unfold ArtinGaloisProofs.DescendedBaseChange.lp oneSubMulProd
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

theorem mat_det_one_sub {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (y : ℂ) :
    (1 - y • M).det = oneSubMulProd M.charpoly.roots y := by
  rw [← lp_eval, ← ArtinGaloisProofs.DescendedBaseChange.rev_eq, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, Matrix.sub_apply]
  split_ifs <;> simp [mul_comm]

theorem det_one_sub (f : E →ₗ[ℂ] E) (y : ℂ) : LinearMap.det (1 - y • f) = oneSubMulProd f.charpoly.roots y := by
  let b := Module.finBasis ℂ E
  rw [← LinearMap.det_toMatrix b, ← LinearMap.charpoly_toMatrix f b, map_sub, map_smul, LinearMap.toMatrix_one]
  exact mat_det_one_sub _ y
end FrobeniusDeterminantRoots

section frob
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem detOn_eq_prod_charpoly_roots (V : LocalCorrespondence.WD x n) (Φ : x.W) (y : ℂ) :
    LocalCorrespondence.detOn (1 - y • V.ρ Φ) V.inertiaInvariantsKerMonodromy =
      oneSubMulProd ((Matrix.mulVecLin (V.ρ Φ)).restrict (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V Φ)).charpoly.roots y := by
  have hst : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (Matrix.mulVecLin (1 - y • V.ρ Φ)) a ∈ V.inertiaInvariantsKerMonodromy := by
    intro a ha
    show (1 - y • V.ρ Φ) *ᵥ a ∈ V.inertiaInvariantsKerMonodromy
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem _ (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V Φ a ha))
  unfold LocalCorrespondence.detOn
  rw [dif_pos hst, ← det_one_sub]
  congr 1
  ext v
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  left; rfl

theorem detOn_frob (V : LocalCorrespondence.WD x n) {Φ Φ' : x.W} (h : LocalCorrespondence.LF.deg Φ = LocalCorrespondence.LF.deg Φ') (y : ℂ) :
    LocalCorrespondence.detOn (1 - y • V.ρ Φ) V.inertiaInvariantsKerMonodromy = LocalCorrespondence.detOn (1 - y • V.ρ Φ') V.inertiaInvariantsKerMonodromy := by
  rw [detOn_eq_restrictedDet, detOn_eq_restrictedDet]
  refine restrictedDet_congr _ _ _ fun v hv => ?_
  show (1 - y • V.ρ Φ) *ᵥ v = (1 - y • V.ρ Φ') *ᵥ v
  have hi : LocalCorrespondence.LF.deg (Φ⁻¹ * Φ') = 0 := by
    rw [deg_mul']
    have := deg_mul' Φ⁻¹ Φ
    rw [inv_mul_cancel] at this
    have h1 : LocalCorrespondence.LF.deg (1 : x.W) = 0 := by
      have := deg_mul' (1 : x.W) 1; rw [one_mul] at this; linarith
    linarith
  have hfix : V.ρ (Φ⁻¹ * Φ') *ᵥ v = v := ((mem_inertiaInvariantsKerN_iff.1 hv).1 _ hi)
  have : V.ρ Φ' *ᵥ v = V.ρ Φ *ᵥ v := by
    conv_lhs => rw [show Φ' = Φ * (Φ⁻¹ * Φ') by group]
    rw [map_mul, ← Matrix.mulVec_mulVec, hfix]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, this]

theorem detOn_iso {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (Φ : x.W) (y : ℂ) :
    LocalCorrespondence.detOn (1 - y • V.ρ Φ) V.inertiaInvariantsKerMonodromy = LocalCorrespondence.detOn (1 - y • U.ρ Φ) U.inertiaInvariantsKerMonodromy := by
  obtain ⟨X, hN, hρ⟩ := h
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := eqvOf X.val X⁻¹.val X.mul_inv X.inv_mul
  have hmap : V.inertiaInvariantsKerMonodromy.map f.toLinearMap = U.inertiaInvariantsKerMonodromy := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : v ∈ V.inertiaInvariantsKerMonodromy := hv
      rw [mem_inertiaInvariantsKerN_iff] at hv' ⊢
      refine ⟨fun w hw => ?_, ?_⟩
      · show U.ρ w *ᵥ (X.val *ᵥ v) = X.val *ᵥ v
        rw [Matrix.mulVec_mulVec, hρ w, ← Matrix.mulVec_mulVec, hv'.1 w hw]
      · show U.N *ᵥ (X.val *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, hN, ← Matrix.mulVec_mulVec, hv'.2, Matrix.mulVec_zero]
    · intro hu
      refine ⟨X⁻¹.val *ᵥ u, ?_, ?_⟩
      · show X⁻¹.val *ᵥ u ∈ V.inertiaInvariantsKerMonodromy
        rw [mem_inertiaInvariantsKerN_iff] at hu ⊢
        have hXX : X.val * X⁻¹.val = 1 := Units.mul_inv X
        have hXX' : X⁻¹.val * X.val = 1 := Units.inv_mul X
        have hρ' : ∀ w, X⁻¹.val * U.ρ w = V.ρ w * X⁻¹.val := fun w => by
          calc X⁻¹.val * U.ρ w = X⁻¹.val * U.ρ w * (X.val * X⁻¹.val) := by rw [hXX, Matrix.mul_one]
            _ = X⁻¹.val * (U.ρ w * X.val) * X⁻¹.val := by simp only [Matrix.mul_assoc]
            _ = X⁻¹.val * (X.val * V.ρ w) * X⁻¹.val := by rw [hρ w]
            _ = V.ρ w * X⁻¹.val := by rw [← Matrix.mul_assoc, hXX', Matrix.one_mul]
        have hN' : X⁻¹.val * U.N = V.N * X⁻¹.val := by
          calc X⁻¹.val * U.N = X⁻¹.val * U.N * (X.val * X⁻¹.val) := by rw [hXX, Matrix.mul_one]
            _ = X⁻¹.val * (U.N * X.val) * X⁻¹.val := by simp only [Matrix.mul_assoc]
            _ = X⁻¹.val * (X.val * V.N) * X⁻¹.val := by rw [hN]
            _ = V.N * X⁻¹.val := by rw [← Matrix.mul_assoc, hXX', Matrix.one_mul]
        refine ⟨fun w hw => ?_, ?_⟩
        · rw [Matrix.mulVec_mulVec, ← hρ' w, ← Matrix.mulVec_mulVec, hu.1 w hw]
        · rw [Matrix.mulVec_mulVec, ← hN', ← Matrix.mulVec_mulVec, hu.2, Matrix.mulVec_zero]
      · show X.val *ᵥ (X⁻¹.val *ᵥ u) = u
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  rw [detOn_conj f (1 - y • V.ρ Φ) (1 - y • U.ρ Φ) (fun a => ?_) V.inertiaInvariantsKerMonodromy, hmap]
  show X.val *ᵥ ((1 - y • V.ρ Φ) *ᵥ a) = (1 - y • U.ρ Φ) *ᵥ (X.val *ᵥ a)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← hρ Φ]
end frob

section rootsπ
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem restrictedDet_top {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (g : E →ₗ[ℂ] E) :
    restrictedDet g ⊤ = LinearMap.det g := by
  unfold restrictedDet
  rw [dif_pos (show ∀ v ∈ (⊤ : Submodule ℂ E), g v ∈ (⊤ : Submodule ℂ E) from fun _ _ => trivial),
    ← LinearMap.det_conj _ (Submodule.topEquiv (R := ℂ) (M := E))]
  congr 1

theorem inertiaInvariantsKerN_eq_top_of_unramified {V : LocalCorrespondence.WD x n} (hV : V.Unr) : V.inertiaInvariantsKerMonodromy = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_inertiaInvariantsKerN_iff]
  exact ⟨fun w hw => by rw [unr_rho hV hw, Matrix.one_mulVec], by rw [hV.1, Matrix.zero_mulVec]⟩

theorem detOn_unr {V : LocalCorrespondence.WD x n} (hV : V.Unr) (Φ : x.W) (y : ℂ) :
    LocalCorrespondence.detOn (1 - y • V.ρ Φ) V.inertiaInvariantsKerMonodromy = oneSubMulProd (V.ρ Φ).charpoly.roots y := by
  rw [inertiaInvariantsKerN_eq_top_of_unramified hV, detOn_eq_restrictedDet, restrictedDet_top, ← mat_det_one_sub, ← LinearMap.det_toLin']
  rfl

theorem cast_cancel {n' : ℕ} (h : n = n') (X : LocalCorrespondence.WD x n') : (h ▸ (h.symm ▸ X : LocalCorrespondence.WD x n) : LocalCorrespondence.WD x n') = X := by
  subst h; rfl

theorem detOn_cast {n' : ℕ} (h : n = n') (V : LocalCorrespondence.WD x n) (Φ : x.W) (y : ℂ) :
    LocalCorrespondence.detOn (1 - y • (h ▸ V : LocalCorrespondence.WD x n').ρ Φ) (h ▸ V : LocalCorrespondence.WD x n').inertiaInvariantsKerMonodromy = LocalCorrespondence.detOn (1 - y • V.ρ Φ) V.inertiaInvariantsKerMonodromy := by
  subst h; rfl
end rootsπ

set_option maxHeartbeats 1000000 in
theorem detOn_roots (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {k : DworkFamily.St.Fld} [NumberField k] (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (φ : ArtinGalois.Par.Fam k)
    (hφ : ArtinGalois.Par.OfForm r f φ) (w : RamanujanSelberg.Pl k) (Φ : (LocalCorrespondence.lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (y : ℂ) :
    LocalCorrespondence.detOn (1 - y • (φ.fin w).ρ Φ) (φ.fin w).inertiaInvariantsKerMonodromy = oneSubMulProd (ArtinGalois.PW.roots f w) y := by
  have hNP : ArtinGalois.BaseChangeIntermediate.NearPar := hP.2.2.2.2.2.2.2.2.2.2.1
  have hllc : LocalCorrespondence.LLC := hP.1.llc
  unfold ArtinGalois.PW.roots
  by_cases hs : ∃ a, RamanujanSelberg.Sat w f.φ a
  · rw [dif_pos hs]
    have h1 := (hNP a ε r hL k f φ hφ).2.1 w hs.choose hs.choose_spec
    rw [detOn_unr h1.1, h1.2 Φ hΦ]
  · rw [dif_neg hs]
    obtain ⟨hn, hpar⟩ := (hP.1.compF a ε r hL k f hf).2.2 φ hφ
    have hs' : ∃ (V : LocalCorrespondence.WD (LocalCorrespondence.lf w) f.n) (Φ' : (LocalCorrespondence.lf w).W), LocalCorrespondence.LF.deg Φ' = -1 ∧
        (∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ArtinGalois.Aut.HasFiniteLocalParameter r w f.φ V) ∧
        ∀ x ∈ V.inertiaInvariantsKerMonodromy, (Matrix.mulVecLin (V.ρ Φ')) x ∈ V.inertiaInvariantsKerMonodromy := by
      refine ⟨hn.symm ▸ φ.fin w, Φ, hΦ, ⟨a, ε, r, hL, (hpar w _).2 ?_⟩, ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN _ Φ⟩
      rw [cast_cancel]; exact iso_refl' _
    rw [dif_pos hs']
    obtain ⟨hdeg, ⟨a₁, ε₁, r₁, hL₁, hpar₁⟩, hst⟩ := hs'.choose_spec.choose_spec
    rw [← detOn_eq_prod_charpoly_roots, ← detOn_frob _ (hdeg.trans hΦ.symm)]
    have hops := ArtinGalois.EN.nOpsEx_holds hllc a₁ ε₁ r₁ hL₁ k k
    obtain ⟨φ₁, hφ₁0⟩ := (hP.1.comp a₁ ε₁ r₁ hL₁ k (ArtinGalois.Par.single f) (fun _ => hf)).1
    have hφ₁ : ArtinGalois.Par.OfForm r₁ f φ₁ := (hops.2.2.2.2.2 f φ₁).1 hφ₁0
    obtain ⟨hn₁, hpar₁'⟩ := (hP.1.compF a₁ ε₁ r₁ hL₁ k f hf).2.2 φ₁ hφ₁
    have i1 := (hpar₁' w _).1 hpar₁
    obtain ⟨e, i2⟩ := par_iso hP.1 hllc hL hL₁ f hf hφ hφ₁ w
    rw [← detOn_cast hn₁, detOn_iso i1, ← detOn_iso i2, detOn_cast]

end ArtinGaloisProofs.TensorFunctionalEquation
