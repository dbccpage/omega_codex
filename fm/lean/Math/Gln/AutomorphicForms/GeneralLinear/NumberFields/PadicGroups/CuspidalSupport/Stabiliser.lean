import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.CompactWhittakerSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.LeviRepresentation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.LocalBijection hiding lower

namespace RowStabiliser
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {m₁ m₂ : ℕ}

theorem lower_mat (x : Fin m₂ → Fin m₁ → kv v) : (lower x).val = blockMatrix₂ rfl 1 0 (of x) 1 := lower_val x

theorem rows {F : Type} [Field F] {n l : ℕ} (R : Matrix (Fin n) (Fin l) F) {i₁ i₀ : ℕ} (h : i₁ ≤ i₀) {x lam} (hx : R *ᵥ x ≠ 0) (hx' : ∀ j : Fin n, i₁ ≤ j → (R *ᵥ x) j = 0)
    (hl : lam ≠ 0) (hl' : ∀ j : Fin n, j < i₀ → lam j = 0) (e : lam ᵥ* R = 0) :
    ∃ (i j : Fin n) (x : Fin l → F) (lam : Fin n → F), i.val + 1 = j ∧ (R *ᵥ x) i = 1 ∧ (∀ a, i < a → (R *ᵥ x) a = 0) ∧ lam j = 1 ∧ (∀ a, a < j → lam a = 0) ∧ lam ᵥ* R = 0 := by
  let free (i : Fin n) : Prop := ∃ x, (R *ᵥ x) i ≠ 0 ∧ ∀ a, i < a → (R *ᵥ x) a = 0
  obtain ⟨a, ha, ha'⟩ := Set.exists_max_image {a | (R *ᵥ x) a ≠ 0} id (Set.toFinite _) (Function.ne_iff.1 hx)
  obtain ⟨b, hb, hb'⟩ := Set.exists_min_image {a | lam a ≠ 0} id (Set.toFinite _) (Function.ne_iff.1 hl)
  have ab : a < b := by have := mt (hx' a) ha; have := mt (hl' b) hb; omega
  obtain ⟨i, ⟨ib, y, y1, y2⟩, hi⟩ := Set.exists_max_image {i | i < b ∧ free i} id (Set.toFinite _) ⟨a, ab, x, ha, fun c h => by_contra fun h' => h.not_ge (ha' c h')⟩
  let j : Fin n := ⟨i + 1, by omega⟩
  have nj : ¬ free j := fun ⟨z, z1, z2⟩ => by
    rcases (show j ≤ b from ib).eq_or_lt with h | h
    · have := congrArg (· ⬝ᵥ z) e
      simp only [← dotProduct_mulVec, zero_dotProduct] at this
      rw [dotProduct, Finset.sum_eq_single b (fun c _ hc => ?_) (by simp)] at this
      · exact mul_ne_zero hb (h ▸ z1) this
      · rcases hc.lt_or_gt with hc | hc
        · rw [show lam c = 0 from by_contra fun h' => hc.not_ge (hb' c h'), zero_mul]
        · rw [z2 c (h ▸ hc), mul_zero]
    · exact absurd (hi j ⟨h, z, z1, z2⟩) (by simp [j, Fin.lt_def])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (mem_span_of_iInf_ker_le_ker (L := fun a => if j < a then (LinearMap.proj a : (Fin n → F) →ₗ[F] F) ∘ₗ R.mulVecLin else 0)
    (K := (LinearMap.proj j : (Fin n → F) →ₗ[F] F) ∘ₗ R.mulVecLin) fun z hz => by_contra fun h => nj ⟨z, by simpa using h, fun a h' => by simpa [h'] using (Submodule.mem_iInf _).1 hz a⟩)
  refine ⟨i, j, ((R *ᵥ y) i)⁻¹ • y, Pi.single j 1 - fun a => if j < a then c a else 0, rfl, by simp [mulVec_smul, y1], fun a h => by simp [mulVec_smul, y2 a h], by simp,
    fun a h => by simp [h.ne, h.le.not_gt], funext fun k => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single k 1)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, DFunLike.ite_apply] at this
  simpa [sub_vecMul, vecMul, dotProduct, sub_eq_zero, sub_mul, Pi.single_apply] using this.symm
end RowStabiliser
open RowStabiliser

theorem s_stabiliser {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (v : Pl K) : St_stabiliser v := fun m₁ m₂ g t h => by
  obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 h
  obtain ⟨y, y0, hy⟩ := exists_vecMul_eq_zero_iff.2 h
  let R := g.val.submatrix id (hi rfl)
  let ext (x : Fin m₂ → kv v) : Fin (m₁ + m₂) → kv v := Fin.append 0 x
  have e₁ x i : ext x (lo rfl i) = 0 := Fin.append_left _ _ i
  have e₂ x i : ext x (hi rfl i) = x i := Fin.append_right _ _ i
  have e x : g.val *ᵥ ext x = R *ᵥ x := funext fun a => by simp [R, mulVec, dotProduct, sum_lo_hi rfl, e₁, e₂]
  have n x (h : ext x = 0) : x = 0 := funext fun i => (e₂ x i).symm.trans (congrFun h _)
  obtain ⟨i, j, z, l, ij, z1, z2, l1, l2, l3⟩ := rows R le_rfl (x := x) (lam := ext y) (i₁ := m₁)
    (fun h => x0 (n x (mulVec_injective_of_isUnit g.isUnit (by rw [e, h, mulVec_zero]))))
    (by simp only [forall_lo_hi rfl]; exact ⟨fun i h => absurd i.2 h.not_gt, fun i _ => congrFun hx i⟩) (mt (n y) y0)
    (by simp [forall_lo_hi rfl, e₁]) (funext fun a => Eq.trans (by simp [R, vecMul, dotProduct, sum_lo_hi rfl, e₁, e₂]; rfl) (congrFun hy a))
  let X (a : Fin m₂) (b : Fin m₁) := t * z a * (l ᵥ* g.val) (lo rfl b)
  have hX : (lower X).val = 1 + vecMulVec (ext (t • z)) (l ᵥ* g.val) := Matrix.ext (by
    have (b : Fin m₂) : (l ᵥ* g.val) (hi rfl b) = 0 := congrFun l3 b
    simp [forall_lo_hi rfl, lower_mat, one_apply, vecMulVec_apply, e₁, e₂, this, X])
  have hu a b : (g * lower X * g⁻¹).val a b = (if a = b then 1 else 0) + t * (R *ᵥ z) a * l b := by
    simp [hX, mul_add, add_mul, mul_vecMulVec, vecMulVec_mul, e, vecMulVec_apply, one_apply, mulVec_smul, mul_assoc]
  have v0 a b (h : ¬(a ≤ i ∧ j ≤ b)) : t * (R *ᵥ z) a * l b = 0 := by
    rcases not_and_or.1 h with h | h
    · simp [z2 a (not_le.1 h)]
    · simp [l2 b (not_le.1 h)]
  refine ⟨g * lower X * g⁻¹, X, fun a b h => by rw [hu, v0 a b (by omega), add_zero], by simp, ?_⟩
  refine (Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun h => ?_) (by simp)).trans
    ((Finset.sum_eq_single j (fun b _ hb => ite_eq_right (by omega)) (by simp)).trans ?_)
  · rw [hu, v0 a b (by omega), ite_eq_right (by omega), add_zero]
  · rw [ite_eq_left ⟨zero_le, ij⟩, hu, ite_eq_right (by omega), z1, l1]; simp

end GeneralLinearForms.Deligne
