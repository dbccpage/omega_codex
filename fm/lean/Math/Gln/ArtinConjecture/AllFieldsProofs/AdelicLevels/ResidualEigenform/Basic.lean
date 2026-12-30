import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.IntegralGroups
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.TriangularCosets
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Reduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

structure EigenformSetting (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (p : ℕ) [Fact p.Prime] (κ : ℕ) (W₀ P : Finset (Pl k)) (w₁ : Pl k) {dξ : ℕ}
    (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) where
  hS : ∀ w, w ∉ Z.SB
  dec : FrameLocalDescription Z
  half : IsHalf p W₀ P
  iwasawaDecomposition₄ : HasIwasawaDecomposition Z p P
  M : IntegralHighestWeightModel Z κ W₀ P ξ
  split : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w
  w₁p : (p : 𝓞 k) ∈ w₁.asIdeal
  qp : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ 2
  two_le : 2 ≤ κ

variable {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} {p : ℕ} [Fact p.Prime] {κ : ℕ} {W₀ P : Finset (Pl k)} {w₁ : Pl k} {dξ : ℕ}
  {ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)}

def IntegralAbovePSubgroup (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (p : ℕ) : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) where
  carrier := {g | IsIntegralAboveP₂ Z p g}
  one_mem' w _ := by simp [one_mem]
  mul_mem' {a b} ha hb w hw := by simpa using mul_mem (ha w hw) (hb w hw)
  inv_mem' {a} ha w hw := by simpa using inv_mem (ha w hw)

theorem mem_integralSubgroupAboveP {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} : g ∈ IntegralAbovePSubgroup Z p ↔ IsIntegralAboveP₂ Z p g := Iff.rfl

theorem level_KA_le_KP : EverywhereIntegralSubgroup Z ≤ IntegralAbovePSubgroup Z p := fun _ h w _ => h w

theorem prime_mem_conjPlace_asIdeal_iff {w : Pl k} : (p : 𝓞 k) ∈ (cP w).asIdeal ↔ (p : 𝓞 k) ∈ w.asIdeal := UnitarySimilitudeShimura.E.nat_mem_cPl w p

namespace EigenformSetting

variable (A : EigenformSetting Z p κ W₀ P w₁ ξ)
include A

theorem c₁ : cP w₁ ≠ w₁ := A.split w₁ A.w₁p

theorem up_iff {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} : Up Z P g ↔ ∀ w ∈ P, (cmp Z A.hS w g).val.BlockTriangular id :=
  ⟨fun h w hw => h w hw (A.hS w), fun h w hw _ => h w hw⟩

theorem up_mul {a b : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (ha : Up Z P a) (hb : Up Z P b) : Up Z P (a * b) := by
  rw [A.up_iff] at ha hb ⊢
  intro w hw
  rw [map_mul, Units.val_mul]
  exact (ha w hw).mul (hb w hw)

theorem up_inv {a : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (ha : Up Z P a) : Up Z P a⁻¹ := by
  rw [A.up_iff] at ha ⊢
  intro w hw
  rw [map_inv]
  exact (diag_inv (ha w hw)).1

theorem upperTriangular_of_isDiagonalAboveP {a : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (ha : IsDiagonalAboveP Z p a) : Up Z P a := fun w hw hw' i j hij =>
  ha w (A.half.mem w hw).1 hw' i j (ne_of_gt hij)

theorem chi_eq {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : Up Z P g) : A.M.φ ⬝ᵥ (A.M.ξ0 g *ᵥ A.M.v) = A.M.χ g := by
  rw [A.M.hv g hg, dotProduct_smul, A.M.φv, smul_eq_mul, mul_one]

theorem chi_mul {a b : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (ha : Up Z P a) (hb : Up Z P b) : A.M.χ (a * b) = A.M.χ a * A.M.χ b := by
  rw [← A.chi_eq (A.up_mul ha hb), map_mul, ← Matrix.mulVec_mulVec, A.M.hv b hb, Matrix.mulVec_smul, A.M.hv a ha,
    smul_smul, dotProduct_smul, A.M.φv, smul_eq_mul, mul_one, mul_comm]

def rho (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Matrix (Fin dξ) (Fin dξ) (Res p) := rdM (A.M.ξ0 g)

theorem rho_mul {a b : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (ha : a ∈ IntegralAbovePSubgroup Z p) (hb : b ∈ IntegralAbovePSubgroup Z p) : A.rho (a * b) = A.rho a * A.rho b := by
  rw [rho, map_mul, reduction_matrix_mul _ _ (A.M.intK a ha) (A.M.intK b hb)]
  rfl

theorem rho_one : A.rho 1 = 1 := by rw [rho, map_one, reduction_matrix_one]

theorem rho_vec {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : Up Z P g) (hK : g ∈ IntegralAbovePSubgroup Z p) : A.rho g *ᵥ rdV A.M.v = rdV A.M.v := by
  rw [rho, ← reduction_mulVec₂ _ _ (A.M.intK g hK) A.M.v_le, A.M.hv g hg]
  have h1 := A.M.χ_one g hg hK
  have hc : ‖A.M.χ g‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (A.M.χ g - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h1.le le_rfl)
  funext r
  show rd (A.M.χ g * A.M.v r) = rd (A.M.v r)
  rw [reduction_mul₅ hc (A.M.v_le r), (reduction_eq_iff_norm_sub_lt_one hc norm_one.le).2 h1, reduction_one₄, one_mul]

theorem rho_covec {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : IsDiagonalAboveP Z p g) (hK : g ∈ IntegralAbovePSubgroup Z p) : rdV A.M.φ ᵥ* A.rho g = rdV A.M.φ := by
  have hT : ∀ r s, ‖(A.M.ξ0 g)ᵀ r s‖ ≤ 1 := fun r s => A.M.intK g hK s r
  have h1 := A.M.χ_one g (A.upperTriangular_of_isDiagonalAboveP hg) hK
  have hc : ‖A.M.χ g‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (A.M.χ g - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h1.le le_rfl)
  calc rdV A.M.φ ᵥ* A.rho g = rdM ((A.M.ξ0 g)ᵀ) *ᵥ rdV A.M.φ := (Matrix.mulVec_transpose _ _).symm
    _ = rdV ((A.M.ξ0 g)ᵀ *ᵥ A.M.φ) := (reduction_mulVec₂ _ _ hT A.M.φ_le).symm
    _ = rdV A.M.φ := by
      rw [Matrix.mulVec_transpose, A.M.hφ g hg]
      funext r
      show rd (A.M.χ g * A.M.φ r) = rd (A.M.φ r)
      rw [reduction_mul₅ hc (A.M.φ_le r), (reduction_eq_iff_norm_sub_lt_one hc norm_one.le).2 h1, reduction_one₄, one_mul]

theorem exists_iwasawa_decomposition₁₁ (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : ∃ β u, Up Z P β ∧ u ∈ EverywhereIntegralSubgroup Z ∧ g = β * u := by
  obtain ⟨β, u, hβ, hu, rfl⟩ := A.iwasawaDecomposition₄ g
  suffices H : ∀ S : Finset (Pl k), S ⊆ P → ∃ u' ∈ EverywhereIntegralSubgroup Z, (∀ v ∈ S, cmp Z A.hS v u' = cmp Z A.hS v u) ∧
      ∀ v ∈ P, v ∉ S → cmp Z A.hS v u' = 1 by
    obtain ⟨u', hu', h1, -⟩ := H P subset_rfl
    refine ⟨β * u * u'⁻¹, u', ?_, hu', by group⟩
    rw [A.up_iff] at hβ ⊢
    intro v hv
    rw [map_mul, map_mul, map_inv, h1 v hv, mul_assoc, mul_inv_cancel, mul_one]
    exact hβ v hv
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1, one_mem _, by simp, fun v _ _ => map_one _⟩
  | insert w S hwS ih =>
    intro hsub
    obtain ⟨u', hu', h1, h2⟩ := ih ((Finset.subset_insert w S).trans hsub)
    have hw : w ∈ P := hsub (Finset.mem_insert_self w S)
    obtain ⟨hwp, hwc⟩ := A.half.mem w hw
    have hc := A.split w hwp
    have hx : cmp Z A.hS w u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := (cmp_mem_integralGLSubgroup Z A.hS w u).2 (hu w hwp)
    refine ⟨u' * unitaryElementAtSplitPlace Z w (A.hS w) (cmp Z A.hS w u), mul_mem hu' (A.dec.unitaryElementAtSplitPlace_mem_integralAdelicSubgroup A.hS hc hx), fun v hv => ?_, fun v hv hvS => ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv'
      · rw [map_mul, h2 v hw hwS, one_mul, A.dec.cmp_j v hc]
      · rw [map_mul, A.dec.cmp_off hc _ (fun e => hwS (e ▸ hv')) (fun e => hwc (e ▸ hsub hv)), mul_one, h1 v hv']
    · rw [Finset.mem_insert, not_or] at hvS
      rw [map_mul, h2 v hv hvS.2, one_mul, A.dec.cmp_off hc _ hvS.1 (fun e => hwc (e ▸ hv))]

theorem norm_absNorm {w : Pl k} (hw : (p : 𝓞 k) ∈ w.asIdeal) :
    ‖(Ideal.absNorm w.asIdeal : AutomorphyLiftingStatement.Ql p)‖ = (SymplecticTransfer.qv w)⁻¹ := by
  have h := A.qp w hw
  rw [SymplecticTransfer.qv.eq_1] at h ⊢
  have e : Ideal.absNorm w.asIdeal = p ^ 2 := by exact_mod_cast h
  rw [e]
  push_cast
  have hp : ‖(p : AutomorphyLiftingStatement.Ql p)‖ = (p : ℝ)⁻¹ := by
    rw [show (p : AutomorphyLiftingStatement.Ql p) = ((p : ℚ_[p]) : AutomorphyLiftingStatement.Ql p) from (map_natCast _ _).symm]
    exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans Padic.norm_p
  rw [norm_pow, hp, inv_pow]

omit A in
theorem sum_first (i : ℕ) (hi : i ≤ 2 * n + 1) :
    2 * (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => j.val < i), ((n : ℤ) - j.val)) = i * (2 * n + 1 - i : ℕ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hlt : i < 2 * n + 1 := hi
    have e : Finset.univ.filter (fun j : Fin (2 * n + 1) => j.val < i + 1) =
        insert (⟨i, hlt⟩ : Fin (2 * n + 1)) (Finset.univ.filter fun j : Fin (2 * n + 1) => j.val < i) := by
      ext j; simp [Fin.ext_iff]; omega
    rw [e, Finset.sum_insert (by simp), mul_add, ih hlt.le]
    rw [Nat.cast_sub hlt.le, Nat.cast_sub hi]
    push_cast
    ring

theorem norm_term {w : Pl k} (hw : w ∈ W₀) (hwp : (p : 𝓞 k) ∈ w.asIdeal) {i : ℕ} (hi : i ≤ 2 * n + 1)
    {b : GLv (Fin (2 * n + 1)) w} (hb : b.val.BlockTriangular id)
    (hor : ∀ j, ‖b.val j j‖ = 1 ∨ ‖b.val j j‖ = SymplecticTransfer.qv w)
    (hcard : (Finset.univ.filter fun j => ‖b.val j j‖ = SymplecticTransfer.qv w).card = i) :
    ((∀ j : Fin (2 * n + 1), j.val < i → ‖b.val j j‖ = SymplecticTransfer.qv w) →
        ‖sc (p := p) n κ W₀ w i * A.M.χ (unitaryElementAtSplitPlace Z w (A.hS w) b)‖ = 1) ∧
    (¬(∀ j : Fin (2 * n + 1), j.val < i → ‖b.val j j‖ = SymplecticTransfer.qv w) →
        ‖sc (p := p) n κ W₀ w i * A.M.χ (unitaryElementAtSplitPlace Z w (A.hS w) b)‖ < 1) := by
  have hq1 : (1 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.one_lt_residueCard₇ w
  set S := Finset.univ.filter fun j => ‖b.val j j‖ = SymplecticTransfer.qv w with hSdef
  have hprod : ∏ j : Fin (2 * n + 1), ‖b.val j j‖ ^ (((κ : ℤ) - 1) * ((n : ℤ) - j.val)) =
      SymplecticTransfer.qv w ^ (((κ : ℤ) - 1) * ∑ j ∈ S, ((n : ℤ) - j.val)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => ‖b.val j j‖ = SymplecticTransfer.qv w),
      Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2]),
      Finset.prod_eq_one (s := Finset.univ.filter fun j => ¬‖b.val j j‖ = SymplecticTransfer.qv w)
        (fun j hj => by rw [(hor j).resolve_right (Finset.mem_filter.1 hj).2, one_zpow]), mul_one, Finset.mul_sum,
      ← hSdef]
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by linarith)]
  have hE : (((κ - 1) * i * (2 * n + 1 - i) / 2 : ℕ) : ℤ) =
      ((κ : ℤ) - 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => j.val < i), ((n : ℤ) - j.val) := by
    set F := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => j.val < i), ((n : ℤ) - j.val) with hF
    have h2 := sum_first (n := n) i hi
    rw [← hF] at h2
    have hk : ((κ - 1 : ℕ) : ℤ) = (κ : ℤ) - 1 := by have := A.two_le; omega
    have : (((κ - 1) * i * (2 * n + 1 - i) : ℕ) : ℤ) = ((κ : ℤ) - 1) * F * 2 := by
      rw [Nat.cast_mul, Nat.cast_mul, hk, mul_assoc, ← h2]; ring
    rw [Int.natCast_div, this]
    exact Int.mul_ediv_cancel _ (by norm_num)
  have hval : ‖sc (p := p) n κ W₀ w i * A.M.χ (unitaryElementAtSplitPlace Z w (A.hS w) b)‖ =
      SymplecticTransfer.qv w ^ (((κ : ℤ) - 1) * ((∑ j ∈ S, ((n : ℤ) - j.val)) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => j.val < i), ((n : ℤ) - j.val))) := by
    rw [norm_mul, A.M.χ_w0 w hw (A.hS w) b hb, hprod, sc, if_pos hw, norm_pow, A.norm_absNorm hwp, inv_pow,
      ← zpow_natCast, hE, ← zpow_neg, ← zpow_add₀ (by linarith), mul_sub, neg_add_eq_sub]
  set F₀ := Finset.univ.filter (fun j : Fin (2 * n + 1) => j.val < i) with hF₀
  have hc0 : F₀.card = i := by rw [hF₀, Fin.card_filter_val_lt, min_eq_right hi]
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have : F₀ = S := Finset.eq_of_subset_of_card_le (fun j hj => by
      simp only [hF₀, hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hf j hj) (by rw [hc0, hcard])
    rw [hval, this, sub_self, mul_zero, zpow_zero]
  · rw [hval, zpow_lt_one_iff_right₀ hq1]
    have hk : (0 : ℤ) < (κ : ℤ) - 1 := by have := A.two_le; omega
    refine mul_neg_of_pos_of_neg hk ?_
    have hcd : (S \ F₀).card = (F₀ \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter S F₀
      have h2 := Finset.card_sdiff_add_card_inter F₀ S
      rw [Finset.inter_comm] at h2
      omega
    have hne : (F₀ \ S).Nonempty := by
      push_neg at hf
      obtain ⟨j, hj, hj'⟩ := hf
      exact ⟨j, by simp [hF₀, hSdef, hj, hj']⟩
    rw [← Finset.sum_sdiff_sub_sum_sdiff, sub_neg]
    calc ∑ j ∈ S \ F₀, ((n : ℤ) - j.val) ≤ ∑ _j ∈ S \ F₀, ((n : ℤ) - i) := Finset.sum_le_sum fun j hj => by
          simp [hF₀] at hj; omega
      _ = ∑ _j ∈ F₀ \ S, ((n : ℤ) - i) := by rw [Finset.sum_const, Finset.sum_const, hcd]
      _ < ∑ j ∈ F₀ \ S, ((n : ℤ) - j.val) := Finset.sum_lt_sum_of_nonempty hne fun j hj => by
          simp [hF₀] at hj; omega

end EigenformSetting
end ArtinAllFieldsProofs.ResidualEigenfunction
