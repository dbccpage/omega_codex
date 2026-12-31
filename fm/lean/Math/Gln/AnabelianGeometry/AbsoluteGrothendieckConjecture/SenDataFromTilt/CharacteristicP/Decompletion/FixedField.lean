import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.TateSenDescent.BoundedMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem mem_tiltKerChiFixed_iff {x : Cb} :
    x ∈ (tiltKerChiFixed p : Set Cb) ↔ ∀ σ ∈ cyclotomicCharKer p, σ • x = x := Iff.rfl

def tiltKerChiFixedSubfield : Subfield Cb where
  carrier := tiltKerChiFixed p
  mul_mem' {a b} ha hb := (mem_tiltKerChiFixed_iff p).2 fun σ hσ => by
    rw [smul_mul', (mem_tiltKerChiFixed_iff p).1 ha σ hσ, (mem_tiltKerChiFixed_iff p).1 hb σ hσ]
  one_mem' := (mem_tiltKerChiFixed_iff p).2 fun σ _ => smul_one σ
  add_mem' {a b} ha hb := (mem_tiltKerChiFixed_iff p).2 fun σ hσ => by
    rw [smul_add, (mem_tiltKerChiFixed_iff p).1 ha σ hσ, (mem_tiltKerChiFixed_iff p).1 hb σ hσ]
  zero_mem' := (mem_tiltKerChiFixed_iff p).2 fun σ _ => smul_zero σ
  neg_mem' {a} ha := (mem_tiltKerChiFixed_iff p).2 fun σ hσ => by
    rw [smul_neg, (mem_tiltKerChiFixed_iff p).1 ha σ hσ]
  inv_mem' a ha := (mem_tiltKerChiFixed_iff p).2 fun σ hσ => by
    rw [smul_inv'', (mem_tiltKerChiFixed_iff p).1 ha σ hσ]

theorem isClosed_tiltKerChiFixedSubfield (TD : CyclotomicTiltData p Cb) :
    IsClosed ((tiltKerChiFixedSubfield p : Subfield Cb) : Set Cb) := by
  have e : ((tiltKerChiFixedSubfield p : Subfield Cb) : Set Cb) = ⋂ σ ∈ cyclotomicCharKer p, {x : Cb | σ • x = x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_tiltKerChiFixed_iff p
  rw [e]
  refine isClosed_biInter fun σ _ => isClosed_eq ?_ continuous_id
  have hc := AddMonoidHomClass.continuous_of_bound (DistribMulAction.toAddMonoidHom Cb σ) 1
    (fun x => by simp [TD.isom])
  exact hc

theorem isNullColMatrix_subfield_iff_coe {F : Subfield Cb} {J : Type} (M : J → J → F) :
    isNullColMatrix M ↔ isNullColMatrix (fun i j => (M i j : Cb)) := by
  unfold isNullColMatrix
  constructor
  · rintro ⟨hb, hc⟩
    refine ⟨hb, fun j => ?_⟩
    have h1 := tendsto_zero_iff_norm_tendsto_zero.1 (hc j)
    exact (tendsto_zero_iff_norm_tendsto_zero (f := fun i => (M i j : Cb))).2 h1
  · rintro ⟨hb, hc⟩
    refine ⟨hb, fun j => ?_⟩
    have h1 := tendsto_zero_iff_norm_tendsto_zero.1 (hc j)
    exact (tendsto_zero_iff_norm_tendsto_zero (f := fun i => M i j)).2 h1

theorem matrixSupNorm_subfield_eq_coe {F : Subfield Cb} {J : Type} (M : J → J → F) :
    matrixSupNorm M = matrixSupNorm (fun i j => (M i j : Cb)) := rfl

theorem subfield_coe_one_matrix {F : Subfield Cb} {J : Type} :
    (fun i j => ((infiniteIdentityMatrix : J → J → F) i j : Cb)) = (infiniteIdentityMatrix : J → J → Cb) := by
  classical
  funext i j
  unfold infiniteIdentityMatrix
  split_ifs <;> simp

theorem subfield_coe_one_matrix_apply {F : Subfield Cb} {J : Type} (i j : J) :
    (((infiniteIdentityMatrix : J → J → F) i j : F) : Cb) = (infiniteIdentityMatrix : J → J → Cb) i j :=
  congrFun (congrFun (subfield_coe_one_matrix (F := F) (J := J)) i) j

theorem subfield_coe_tsumMatrixMul {F : Subfield Cb} [CompleteSpace F] {J : Type} (M N : J → J → F)
    (hM : isNullColMatrix M) (hN : isNullColMatrix N) :
    (fun i j => ((tsumMatrixMul M N i j : F) : Cb)) =
      tsumMatrixMul (fun i j => (M i j : Cb)) (fun i j => (N i j : Cb)) := by
  funext i j
  have h := nullColMatrix_hasSum_mul (⟨M, hM⟩ : nullColMatrix F J) ⟨N, hN⟩ i j
  have h2 := h.map F.subtype continuous_subtype_val
  calc ((tsumMatrixMul M N i j : F) : Cb) = F.subtype (((⟨M, hM⟩ * ⟨N, hN⟩ : nullColMatrix F J)).1 i j) := rfl
    _ = ∑' k, (⇑F.subtype ∘ fun k => (⟨M, hM⟩ : nullColMatrix F J).1 i k *
          (⟨N, hN⟩ : nullColMatrix F J).1 k j) k := h2.tsum_eq.symm
    _ = ∑' k, (M i k : Cb) * (N k j : Cb) := by
          congr 1
    _ = tsumMatrixMul (fun i j => (M i j : Cb)) (fun i j => (N i j : Cb)) i j := rfl

theorem exists_decompletion_tiltKerChiFixed_normFieldLevel (TD : CyclotomicTiltData p Cb) {J : Type} [Nonempty J]
    (hEm : normFieldLevelProps p TD) (hT23 : TiltTateSenConditions p TD)
    (m u : ℕ) (γ : baseGaloisGroup p) (hm : 2 ≤ m) (hu : ¬ p ∣ u)
    (hγ : cyclotomicCharPadicInt₂ p γ = ((1 + p ^ m * u : ℕ) : ℤ_[p]))
    (A : J → J → Cb) (β : ℝ) (hA : isNullColMatrix A) (hAE : ∀ i j, A i j ∈ (tiltKerChiFixed p : Set Cb))
    (hβ0 : 0 ≤ β)
    (hβ : tateSenConstTwo p m ^ 2 * (tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) * β < 1)
    (hA1 : matrixSupNorm (A - infiniteIdentityMatrix) ≤ β) :
    ∃ X Y : J → J → Cb, isNullColMatrix X ∧ isNullColMatrix Y ∧ (∀ i j, X i j ∈ (tiltKerChiFixed p : Set Cb)) ∧
      (∀ i j, Y i j ∈ normFieldLevel p TD m) ∧
      matrixSupNorm X ≤ tateSenConstTwo p m * (tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) * β ∧
      matrixSupNorm (Y - infiniteIdentityMatrix) ≤ tateSenConstTwo p m * β ∧
      tsumMatrixMul ((infiniteIdentityMatrix : J → J → Cb) + X) Y =
        tsumMatrixMul A (fun i j => γ • ((infiniteIdentityMatrix : J → J → Cb) + X) i j) := by
  classical
  set F : Subfield Cb := tiltKerChiFixedSubfield p with hF
  have : CompleteSpace F := (isClosed_tiltKerChiFixedSubfield p TD).completeSpace_coe
  obtain ⟨R, hRm, hRb, hRV⟩ := hT23 m u γ hm hu hγ
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  obtain ⟨hE0, hE1, hEring, hEsub, -, -, -, -⟩ := hEm m hm1
  have hnorm : (cyclotomicCharKer p).Normal := by unfold cyclotomicCharKer; exact MonoidHom.normal_ker _
  have hgF : ∀ (g : baseGaloisGroup p) (x : Cb), x ∈ (tiltKerChiFixed p : Set Cb) →
      g • x ∈ (tiltKerChiFixed p : Set Cb) := by
    intro g x hx
    refine (mem_tiltKerChiFixed_iff p).2 fun σ hσ => ?_
    have h1 : g⁻¹ * σ * g ∈ cyclotomicCharKer p := by simpa using hnorm.conj_mem σ hσ g⁻¹
    calc σ • g • x = g • ((g⁻¹ * σ * g) • x) := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g • x := by rw [(mem_tiltKerChiFixed_iff p).1 hx _ h1]
  let gS : F ≃+* F :=
    { toFun := fun x => ⟨γ • (x : Cb), hgF γ x.1 x.2⟩
      invFun := fun x => ⟨γ⁻¹ • (x : Cb), hgF γ⁻¹ x.1 x.2⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul γ x.1)
      right_inv := fun x => Subtype.ext (smul_inv_smul γ x.1)
      map_mul' := fun x y => Subtype.ext (smul_mul' γ x.1 y.1)
      map_add' := fun x y => Subtype.ext (smul_add γ x.1 y.1) }
  have hgS : ∀ x : F, ((gS x : F) : Cb) = γ • (x : Cb) := fun x => rfl
  have hgSn : ∀ x : F, ‖gS x‖ = ‖x‖ := fun x => TD.isom γ x.1
  let Sm : Subring F :=
    { carrier := {x : F | (x : Cb) ∈ normFieldLevel p TD m}
      mul_mem' := fun {a b} ha hb => (hEring _ ha _ hb).2.1
      one_mem' := hE1
      add_mem' := fun {a b} ha hb => (hEring _ ha _ hb).1
      zero_mem' := hE0
      neg_mem' := fun {a} ha => (hEring _ ha _ ha).2.2.1 }
  have hSmC : IsClosed (Sm : Set F) := isClosed_closure.preimage continuous_subtype_val
  let RS : F →+ F :=
    { toFun := fun x => ⟨R x.1, hEsub (hRm x.1 x.2)⟩
      map_zero' := Subtype.ext (map_zero R)
      map_add' := fun x y => Subtype.ext (map_add R x.1 y.1) }
  set C₂ : ℝ := tateSenConstTwo p m with hC₂
  set C₃ : ℝ := tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1)) with hC₃
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hC₂1 : 1 ≤ C₂ := by
    refine Real.one_le_rpow hp1 (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))
  have hC₃1 : 1 ≤ C₃ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC₂1)
      (Real.one_le_rpow hp1 (div_nonneg zero_le_one (by linarith)))
  let AS : J → J → F := fun i j => ⟨A i j, hAE i j⟩
  have hAS : isNullColMatrix AS := (isNullColMatrix_subfield_iff_coe AS).2 hA
  have hAS1 : matrixSupNorm (AS - infiniteIdentityMatrix) ≤ β := by
    rw [matrixSupNorm_subfield_eq_coe]
    have e : (fun i j => (((AS - (infiniteIdentityMatrix : J → J → F)) i j : F) : Cb)) = A - infiniteIdentityMatrix := by
      funext i j
      simp only [Pi.sub_apply]
      rw [Subfield.coe_sub, subfield_coe_one_matrix_apply]
    rw [e]; exact hA1
  have hV : ∀ x : F, ∃ V : F, x - RS x = V - gS V ∧ ‖V‖ ≤ C₂ * C₃ * ‖x‖ := by
    intro x
    obtain ⟨V, hV0, hV1, hV2⟩ := hRV x.1 x.2
    exact ⟨⟨V, hV0⟩, Subtype.ext hV1, hV2⟩
  obtain ⟨XS, YS, hXS, hXn, ⟨X', hX', h1, h2⟩, hYS, hYm, hrel, hYn⟩ :=
    AbsoluteGrothendieck.SenDataFromTilt.WeakDecompletion.weak_decompletion_matrices F J gS Sm RS C₂ C₃ β AS hgSn hSmC (fun x => hRm x.1 x.2)
      (fun x => hRb x.1 x.2) hV hC₂1 hC₃1 hβ0 hβ hAS hAS1
  refine ⟨fun i j => (XS i j : Cb), fun i j => (YS i j : Cb), (isNullColMatrix_subfield_iff_coe XS).1 hXS,
    (isNullColMatrix_subfield_iff_coe YS).1 hYS, fun i j => (XS i j).2, fun i j => hYm i j, ?_, ?_, ?_⟩
  · rw [← matrixSupNorm_subfield_eq_coe]; exact hXn
  · have e : (fun i j => (YS i j : Cb)) - infiniteIdentityMatrix =
        fun i j => (((YS - (infiniteIdentityMatrix : J → J → F)) i j : F) : Cb) := by
      funext i j
      simp only [Pi.sub_apply]
      rw [Subfield.coe_sub, subfield_coe_one_matrix_apply]
    rw [e, ← matrixSupNorm_subfield_eq_coe]; exact hYn
  · have hP : isNullColMatrix ((infiniteIdentityMatrix : J → J → F) + XS) := isMat_add isMat_one hXS
    have hgP : isNullColMatrix (fun i j => gS (((infiniteIdentityMatrix : J → J → F) + XS) i j)) :=
      isMat_map (fun x => gS x) hgSn ⟨_, hP⟩
    have eP : (infiniteIdentityMatrix : J → J → Cb) + (fun i j => (XS i j : Cb)) =
        fun i j => ((((infiniteIdentityMatrix : J → J → F) + XS) i j : F) : Cb) := by
      funext i j
      simp only [Pi.add_apply]
      rw [Subfield.coe_add, subfield_coe_one_matrix_apply]
    have hL := subfield_coe_tsumMatrixMul _ _ hP hYS
    have hR := subfield_coe_tsumMatrixMul _ _ hAS hgP
    rw [hrel] at hL
    rw [eP, ← hL, hR]
    rfl
