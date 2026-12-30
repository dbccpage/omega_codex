import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.NetLinearForms
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DefiningPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Bihomogeneous
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.PolynomialCondition
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.PolynomialReduction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.LocalParameter
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.LinearConditionsOnMembers
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {p l n : ℕ} {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] {be : HPlace k F ≃ HPlace k' F'} {mp : WGa k F n →+ Pic k' F'} {y : F}
  {Z B₀ : HDiv k F} {g : F} {W : HDiv k F} {N : VectorNetData k} {φ : N.X → HPlace k F}

theorem dd_ne_zero_of_netTransferHypotheses (hI : NetTransferHypotheses p l n be mp y Z B₀ g W N φ) : dd (k := k) y ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, hF, -, -, hy, -, hZB, hB, hB0, -⟩ := hI
  have : IsAlgClosed k := hF.1
  obtain ⟨-, hunif, -, -⟩ := PadicSections.V.CBaseT_base k F hF.2.2.2
  obtain ⟨V, hV⟩ : ∃ V, B₀ V ≠ 0 := by
    by_contra h
    push Not at h
    exact hB0 (Finsupp.ext h)
  have hB1 : B₀ V = 1 := (hB V).resolve_left hV
  have hZ0 : Z V = 0 := (hZB V).resolve_right hV
  obtain ⟨π, hπ⟩ := hunif V
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h5 := hy V π hπ
    rw [map_zero] at h5
    exact zpow_ne_zero _ (Voc_unif_ne_zero V hπ) h5.symm
  have hv : V.1.valuation y⁻¹ = V.1.valuation π := by
    rw [map_inv₀, hy V π hπ, Finsupp.sub_apply, hZ0, hB1]
    simp
  have hU : IsUnif V y⁻¹ := ⟨hv ▸ hπ.1, fun a ha => hv ▸ hπ.2 a ha⟩
  have h1 := dd_ne_of_isUnif hF.2.2.2 hU
  intro h0
  apply h1
  have e : KaehlerDifferential.D k F (y * y⁻¹) = 0 := by rw [mul_inv_cancel₀ hy0, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz] at e
  simp only [dd] at h0 ⊢
  rw [h0, smul_zero, add_zero] at e
  exact (smul_eq_zero.1 e).resolve_left hy0
end

section
variable {p l n : ℕ} {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] {be : HPlace k F ≃ HPlace k' F'} {mp : WGa k F n →+ Pic k' F'} {y : F}
  {Z B₀ : HDiv k F} {g : F} {W : HDiv k F} {N : VectorNetData k} {φ : N.X → HPlace k F}

theorem JLin_one_y_g_eq₂ (s : Fin 3 → k) :
    LinearSystemMember ![(1 : F), y, g] s =
      algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g := by
  simp [LinearSystemMember, Fin.sum_univ_three]

theorem linearForm_ne_zero_of_reduced (hI : NetTransferHypotheses p l n be mp y Z B₀ g W N φ) {s : Fin 3 → k} (hs : N.Red s) :
    LinearSystemMember ![(1 : F), y, g] s ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hli, -⟩ := hI
  have hs0 := N.Red_ne s hs
  intro h0
  apply hs0
  have := Fintype.linearIndependent_iff.1 hli s (by
    rw [← h0]; simp [LinearSystemMember, Algebra.smul_def])
  exact funext this

theorem netMemberAt_spec (hI : NetTransferHypotheses p l n be mp y Z B₀ g W N φ) {s : Fin 3 → k} (hs : N.Red s) :
    IsNetMember y g (B₀ + W) s (NetMemberAt y g (B₀ + W) s) ∧ 0 ≤ NetMemberAt y g (B₀ + W) s ∧
      ∀ x, (NetMemberAt y g (B₀ + W) s (φ x) ≠ 0 ↔ N.l x s = 0) := by
  classical
  obtain ⟨-, -, -, -, -, -, hF, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -, hl, -⟩ := hI
  have : IsAlgClosed k := hF.1
  obtain ⟨-, hunif, -, -⟩ := PadicSections.V.CBaseT_base k F hF.2.2.2
  obtain ⟨hs0, D, hD, hDr⟩ := (hR s).1 hs
  have hex : ∃ D, IsNetMember y g (B₀ + W) s D := ⟨D, hD⟩
  have hM : IsNetMember y g (B₀ + W) s (NetMemberAt y g (B₀ + W) s) := by
    unfold NetMemberAt; rw [dif_pos hex]; exact hex.choose_spec
  have uq : ∀ D₁ D₂, IsNetMember y g (B₀ + W) s D₁ → IsNetMember y g (B₀ + W) s D₂ → D₁ = D₂ := by
    intro D₁ D₂ h₁ h₂
    have := isDivOf_unique_of_isUnif hunif h₁ h₂
    simpa using this
  have hMD := uq _ _ hM hD
  refine ⟨hM, hMD ▸ hDr.1, fun x => ?_⟩
  rw [hl x s hs0]
  constructor
  · intro hne
    refine ⟨_, hM, ?_⟩
    have h0 := (hMD ▸ hDr.1 : 0 ≤ NetMemberAt y g (B₀ + W) s) (φ x)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
    omega
  · rintro ⟨D', hD', h1⟩
    rw [uq _ _ hM hD']
    omega
end

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

theorem pointDivisor_eq_zero_of_ne (Y : F →ₐ[k] K₁) (P : HPlace k K₁) (V : HPlace k F) (hV : V.1 ≠ VBs Y P) :
    VPt Y P V = 0 := by
  by_cases h : (∀ c : k, algebraMap k F c ∈ VBs Y P) ∧ VBs Y P ≠ ⊤
  · have e : VPt Y P = Finsupp.single (⟨VBs Y P, h⟩ : HPlace k F) 1 := by
      unfold VPt; rw [dif_pos h]; rfl
    rw [e]
    have hne : (⟨VBs Y P, h⟩ : HPlace k F) ≠ V := fun he => hV (by rw [← he])
    first
      | exact Finsupp.single_eq_of_ne hne
      | exact Finsupp.single_eq_of_ne hne.symm
  · unfold VPt; rw [dif_neg h]; rfl

theorem bihomogeneous_map_algebraMap (q : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hq : JBiHom q) :
    JBiHom (MvPolynomial.map (algebraMap k K₁) q) := by
  obtain ⟨a, b, ha, hb⟩ := hq
  refine ⟨a, b, fun m hm => ha ?_, fun m hm => hb ?_⟩ <;>
  · intro h0; apply hm; rw [MvPolynomial.coeff_map, h0, map_zero]

theorem eval_linearFormProduct_eq_zero_iff (S : Finset (HPlace k F)) (lf : HPlace k F → Module.Dual k (Fin 3 → k))
    (s s' : Fin 3 → k) :
    MvPolynomial.eval (Sum.elim s s') (PairedLinearFormProduct S lf) = 0 ↔
      ∃ V ∈ S, lf V s = 0 ∨ lf V s' = 0 := by
  unfold PairedLinearFormProduct
  rw [map_prod, Finset.prod_eq_zero_iff]
  simp only [map_mul, eval_linearFormPolynomial, Sum.elim_comp_inl, Sum.elim_comp_inr, mul_eq_zero]

theorem bihomogeneous_linearFormProduct (S : Finset (HPlace k F)) (lf : HPlace k F → Module.Dual k (Fin 3 → k)) :
    JBiHom (PairedLinearFormProduct S lf) := by
  unfold PairedLinearFormProduct
  apply bihomogeneous_finset_prod
  intro V _
  exact ⟨1 + 0, 0 + 1,
    (linearFormPolynomial_isWeightedHomogeneous Sum.inl (lf V) (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) 1 fun _ => rfl).mul
      (linearFormPolynomial_isWeightedHomogeneous Sum.inr (lf V) (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) 0 fun _ => rfl),
    (linearFormPolynomial_isWeightedHomogeneous Sum.inl (lf V) (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1)) 0 fun _ => rfl).mul
      (linearFormPolynomial_isWeightedHomogeneous Sum.inr (lf V) (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1)) 1 fun _ => rfl)⟩

theorem movingDivisor_cons [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) {N : ℕ}
    (Y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (a b : ℕ) (P : HPlace k K₁) :
    MovingPointsDivisor (fun j P => VBelowMap.placeBelowAlongEmbedding hF hK ((Fin.cons Y z : Fin (N + 1) → F →ₐ[k] K₁) j) P)
        (Fin.cons a (fun _ => b) : Fin (N + 1) → ℕ) P =
      (a : ℤ) • VPt Y P + (b : ℤ) • ∑ j, VPt (z j) P := by
  unfold MovingPointsDivisor
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.smul_sum]
  simp only [VBelowMap.pointDivisor_eq_single_placeBelow hF hK]

theorem placeBelow_mem_placesBelowPoint [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) {N : ℕ}
    (Y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (P : HPlace k K₁) (j : Fin (N + 1)) :
    VBelowMap.placeBelowAlongEmbedding hF hK ((Fin.cons Y z : Fin (N + 1) → F →ₐ[k] K₁) j) P ∈ PlacesBelowPoint Y z P := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact Or.inl rfl
  · exact Or.inr ⟨j, rfl⟩

theorem placeBelow_cons_injective [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) {N : ℕ}
    (Y : F →ₐ[k] K₁) (z : Fin N → F →ₐ[k] K₁) (P : HPlace k K₁)
    (h1 : ∀ j, VBs (z j) P ≠ VBs Y P) (h2 : ∀ i j, i ≠ j → VBs (z i) P ≠ VBs (z j) P) :
    Function.Injective
      (fun j : Fin (N + 1) => VBelowMap.placeBelowAlongEmbedding hF hK ((Fin.cons Y z : Fin (N + 1) → F →ₐ[k] K₁) j) P) := by
  intro a b hab
  have e : VBs ((Fin.cons Y z : Fin (N + 1) → F →ₐ[k] K₁) a) P =
      VBs ((Fin.cons Y z : Fin (N + 1) → F →ₐ[k] K₁) b) P := congrArg Subtype.val hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ j => exact absurd e.symm (by simpa using h1 j)
  | succ i =>
    induction b using Fin.cases with
    | zero => exact absurd e (by simpa using h1 i)
    | succ j =>
      by_cases hij : i = j
      · rw [hij]
      · exact absurd e (by simpa using h2 i j hij)

theorem divisor_combination_apply_eq_zero₂ (DZ DT W1 F0 Za Zb : HDiv k F) (a b c : ℤ) (V : HPlace k F) (h1 : DZ V = 0)
    (h2 : DT V = 0) (h3 : W1 V = 0) (h4 : F0 V = 0) (h5 : Za V = 0) (h6 : Zb V = 0) :
    (a • (DZ + DT - W1) + b • (F0 + Za) - c • (F0 + Zb)) V = 0 := by
  simp [h1, h2, h3, h4, h5, h6]

end G
end PadicSections

end
