import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Uniqueness

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroMatchConjugation

theorem map_conj_smul {G G' : Type} [Group G] [Group G'] (φ : G →* G') (f : G) (H : Subgroup G) :
    (MulAut.conj f • H).map φ = MulAut.conj (φ f) • H.map φ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hy
    exact (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨φ z, ⟨z, hz, rfl⟩, by simp [MulAut.smul_def]⟩
  · intro hx
    obtain ⟨w, ⟨z, hz, rfl⟩, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact ⟨f * z * f⁻¹, (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, hz, rfl⟩,
      by simp [MulAut.smul_def]⟩

theorem nrm_pos {K : Type} [Field K] (u : ValuationSubring (HE.Cl K)) (g : HE.GK K)
    (hg : HE.FrobAt g u) : 1 ≤ GenusZeroNumberField.nrm u := by
  have h := hg.2 0 u.zero_mem
  by_contra hq
  have hq0 : GenusZeroNumberField.nrm u = 0 := by omega
  unfold GenusZeroNumberField.nrm at hq0
  rw [hq0, pow_zero, map_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at h
  exact lt_irrefl _ h


section Parts

variable {k : Type} [Field k] {l n : ℕ} {b b' : Fin n → Option k}
variable {E : Type} [Group E] [TopologicalSpace E]
variable {E' : Type} [Group E'] [TopologicalSpace E']

theorem exists_map_cuspSubgroup_eq_conj [IsTopologicalGroup E] [IsTopologicalGroup E'] {F : Subgroup E} {F' : Subgroup E'} (c : Fin n → F) (c' : Fin n → F')
    (al : HR.MarkedLineGaloisGroup l b ≃ₜ* F) (al' : HR.MarkedLineGaloisGroup l b' ≃ₜ* F') (θ : HR.MarkedLineGaloisGroup l b ≃ₜ* HR.MarkedLineGaloisGroup l b')
    (hM : HR.Mark F c l b al) (hM' : HR.Mark F' c' l b' al')
    (hTW : ∀ (i : Fin n) (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS b)), GenusZeroSpecialisation.Over l b (b i) W →
      ∃ W' : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS b'), GenusZeroSpecialisation.Over l b' (b' i) W' ∧ (twStab W).map θ.toMulEquiv.toMonoidHom = twStab W')
    (hJ : ∀ (i : Fin n) (W W' : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS b')), GenusZeroSpecialisation.Over l b' (b' i) W → GenusZeroSpecialisation.Over l b' (b' i) W' →
      ∃ d : HR.MarkedLineGaloisGroup l b', twStab W' = MulAut.conj d • twStab W)
    (i : Fin n) : ∃ f : F', (GenusZeroNumberField.KernelMarkedClosure F c i).map (al.symm.trans (θ.trans al')).toMulEquiv.toMonoidHom =
      MulAut.conj f • GenusZeroNumberField.KernelMarkedClosure F' c' i := by
  obtain ⟨Wi, hWi, fi, hfi⟩ := hM i
  obtain ⟨Wi', hWi', fi', hfi'⟩ := hM' i
  obtain ⟨W'', hW'', hst⟩ := hTW i Wi hWi
  obtain ⟨dd, hdd⟩ := hJ i Wi' W'' hWi' hW''
  refine ⟨(al.symm.trans (θ.trans al')) fi⁻¹ * al' dd * fi', ?_⟩
  have hZ : GenusZeroNumberField.KernelMarkedClosure F c i = MulAut.conj fi⁻¹ • (twStab Wi).map al.toMulEquiv.toMonoidHom := by
    show (Subgroup.zpowers (c i)).topologicalClosure = _
    rw [hfi, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hZ' : (twStab Wi').map al'.toMulEquiv.toMonoidHom = MulAut.conj fi' • GenusZeroNumberField.KernelMarkedClosure F' c' i := hfi'
  have hcomp : ((twStab Wi).map al.toMulEquiv.toMonoidHom).map
      (al.symm.trans (θ.trans al')).toMulEquiv.toMonoidHom =
      ((twStab Wi).map θ.toMulEquiv.toMonoidHom).map al'.toMulEquiv.toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext s
    show ((al' (θ (al.symm (al s))) : F') : E') = ((al' (θ s) : F') : E')
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [hZ, map_conj_smul, hcomp, hst, hdd, map_conj_smul, hZ', smul_smul, smul_smul, ← map_mul, ← map_mul]
  try rfl

theorem transport_conj_coe_eq {F : Subgroup E} {F' : Subgroup E'} (ph : HR.MarkedLineTower l b ≃+* HR.MarkedLineTower l b)
    (ph' : HR.MarkedLineTower l b' ≃+* HR.MarkedLineTower l b') (Th : HR.MarkedLineTower l b ≃+* HR.MarkedLineTower l b') (θ : HR.MarkedLineGaloisGroup l b ≃ₜ* HR.MarkedLineGaloisGroup l b')
    (hθ : ∀ (s : HR.MarkedLineGaloisGroup l b) (x : HR.MarkedLineTower l b'), θ s x = Th (s (Th.symm x))) (d : HR.MarkedLineGaloisGroup l b')
    (h1 : ∀ w, ph' (d w) = Th (ph (Th.symm w))) (al : HR.MarkedLineGaloisGroup l b ≃ₜ* F) (al' : HR.MarkedLineGaloisGroup l b' ≃ₜ* F')
    (e : E) (e0 e' : E') (hrel : HR.Rel F l b ph al e) (hrel' : HR.Rel F' l b' ph' al' e0)
    (hcn : ∀ s : HR.MarkedLineGaloisGroup l b, ∃ s2, twIsConj ph s s2)
    (hconjE : ∀ X : E', X ∈ F' →
      e' * X * e'⁻¹ = e0 * (((al' d : F') : E') * X * ((al' d : F') : E')⁻¹) * e0⁻¹)
    (x y : F) (hxy : (y : E) = e * (x : E) * e⁻¹) :
    (((al.symm.trans (θ.trans al')) y : F') : E') =
      e' * (((al.symm.trans (θ.trans al')) x : F') : E') * e'⁻¹ := by
  obtain ⟨τ2, hτ2⟩ := hcn (al.symm x)
  have hy : al τ2 = y := by
    apply Subtype.ext
    rw [hrel _ _ hτ2, ContinuousMulEquiv.apply_symm_apply, hxy]
  have hcj : twIsConj ph' (d * θ (al.symm x) * d⁻¹) (θ τ2) := by
    intro z
    have hw : Th.symm (d⁻¹ (ph'.symm z)) = ph.symm (Th.symm z) := by
      have := h1 (d⁻¹ (ph'.symm z))
      rw [show d (d⁻¹ (ph'.symm z)) = ph'.symm z by simp, RingEquiv.apply_symm_apply] at this
      conv_rhs => rw [this]
      simp
    calc θ τ2 z = Th (τ2 (Th.symm z)) := hθ τ2 z
      _ = Th (ph (al.symm x (ph.symm (Th.symm z)))) := congrArg Th (hτ2 _)
      _ = Th (ph (al.symm x (Th.symm (d⁻¹ (ph'.symm z))))) :=
        congrArg (fun w => Th (ph (al.symm x w))) hw.symm
      _ = Th (ph (Th.symm (Th (al.symm x (Th.symm (d⁻¹ (ph'.symm z))))))) :=
        congrArg (fun w => Th (ph w)) (Th.symm_apply_apply _).symm
      _ = Th (ph (Th.symm (θ (al.symm x) (d⁻¹ (ph'.symm z))))) :=
        congrArg (fun w => Th (ph (Th.symm w))) (hθ _ _).symm
      _ = ph' (d (θ (al.symm x) (d⁻¹ (ph'.symm z)))) := (h1 _).symm
      _ = ph' ((d * θ (al.symm x) * d⁻¹) (ph'.symm z)) := rfl
  have hρ : ((al' (θ τ2) : F') : E') = e0 * ((al' (d * θ (al.symm x) * d⁻¹) : F') : E') * e0⁻¹ :=
    hrel' _ _ hcj
  have hyy : al.symm y = τ2 := by rw [← hy]; exact al.symm_apply_apply τ2
  calc (((al.symm.trans (θ.trans al')) y : F') : E') = ((al' (θ τ2) : F') : E') := by
        show ((al' (θ (al.symm y)) : F') : E') = _
        rw [hyy]
    _ = e0 * ((al' (d * θ (al.symm x) * d⁻¹) : F') : E') * e0⁻¹ := hρ
    _ = e0 * (((al' d : F') : E') * ((al' (θ (al.symm x)) : F') : E') * ((al' d : F') : E')⁻¹) * e0⁻¹ := by
      rw [map_mul, map_mul, map_inv]; rfl
    _ = e' * (((al.symm.trans (θ.trans al')) x : F') : E') * e'⁻¹ := (hconjE _ (al' _).2).symm

theorem marking_apply_eq_conj_of_conj_eq {F' : Subgroup E'} (al' : HR.MarkedLineGaloisGroup l b' ≃ₜ* F') (s d : HR.MarkedLineGaloisGroup l b') (c0 : F')
    (h : d * s * d⁻¹ = al'.symm c0) : al' s = (al' d)⁻¹ * c0 * ((al' d)⁻¹)⁻¹ := by
  have ht : s = d⁻¹ * (d * s * d⁻¹) * d := by group
  rw [ht, h, map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply, inv_inv]

theorem exists_conj_eq_conj_pow {F' : Subgroup E'} (hF : F'.Normal) (al' : HR.MarkedLineGaloisGroup l b' ≃ₜ* F') (d s2 dd2 : HR.MarkedLineGaloisGroup l b')
    (c0 : F') (Q : ℕ) (e0 e' : E') (hr : ((al' s2 : F') : E') = e0 * (c0 : E') * e0⁻¹)
    (hun2 : s2 = dd2 * (al'.symm c0) ^ Q * dd2⁻¹)
    (hconjE : ∀ X : E', X ∈ F' →
      e' * X * e'⁻¹ = e0 * (((al' d : F') : E') * X * ((al' d : F') : E')⁻¹) * e0⁻¹) :
    ∃ f : F', e' * (c0 : E') * e'⁻¹ = (f : E') * ((c0 : E') ^ Q) * (f : E')⁻¹ := by
  have hw : e0 * ((al' d : F') : E') * e0⁻¹ ∈ F' := hF.conj_mem _ (al' d).2 e0
  refine ⟨⟨_, hw⟩ * al' dd2, ?_⟩
  have h3 : ((al' s2 : F') : E') = ((al' dd2 : F') : E') * (c0 : E') ^ Q * ((al' dd2 : F') : E')⁻¹ := by
    rw [hun2, map_mul, map_mul, map_inv, map_pow, ContinuousMulEquiv.apply_symm_apply]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
  rw [hconjE _ c0.2]
  simp only [Subgroup.coe_mul]
  calc e0 * (((al' d : F') : E') * (c0 : E') * ((al' d : F') : E')⁻¹) * e0⁻¹
      = (e0 * ((al' d : F') : E') * e0⁻¹) * (e0 * (c0 : E') * e0⁻¹) *
        (e0 * ((al' d : F') : E') * e0⁻¹)⁻¹ := by group
    _ = _ := by rw [← hr, h3]; group

end Parts

end GenusZeroMatchConjugation
end G
end PadicSections
