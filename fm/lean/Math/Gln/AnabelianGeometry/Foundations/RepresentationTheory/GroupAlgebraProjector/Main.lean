import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GroupAlgebraProjector.Existence
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GroupAlgebraProjector.ArtinReesSplitting

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open MonoidAlgebra Matrix IsLocalRing

theorem asAlgebraHom_monoidAlgebraVector {W G E : Type} [CommRing W] [Group G] [Fintype G] [AddCommGroup E]
    [Module W E] {n : ℕ} (ρ : Representation W G E) (i : G → Fin n → W) (x : E) :
    (fun d => ρ.asAlgebraHom (monoidAlgebraVector i d) x) = repSumAction ρ i x := by
  funext d
  simp [repSumAction, monoidAlgebraVector, map_sum, Representation.asAlgebraHom_single]

theorem monoidAlgebraMatrixAction_smul_one_sub {W G E : Type} [CommRing W] [Group G] [Fintype G] [AddCommGroup E]
    [Module W E] {n : ℕ} (ρ : Representation W G E) (a : W)
    (P : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (x : Fin n → E) :
    monoidAlgebraMatrixAction ρ (a • (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) - P) x = a • x - monoidAlgebraMatrixAction ρ P x := by
  classical
  funext c
  simp [monoidAlgebraMatrixAction, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Finset.sum_sub_distrib,
    apply_ite, Finset.sum_ite_eq]
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem monoidAlgebraMatrixAction_eq_sum_columns {W G E : Type} [CommRing W] [Group G] [Fintype G] [AddCommGroup E]
    [Module W E] {n : ℕ} (ρ : Representation W G E)
    (P : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (y : Fin n → E) :
    monoidAlgebraMatrixAction ρ P y = ∑ d, (fun c => ρ.asAlgebraHom ((P *ᵥ Pi.single d 1) c) (y d)) := by
  classical
  funext c
  simp [monoidAlgebraMatrixAction, Finset.sum_apply, Matrix.mulVec_single_one]

theorem K8_holds : K8 := by
  intro W _ _ _ _ _ _ ϖ hϖ G _ _ E _ _ _ _ ρ N0 hN0 n E' hE' I h1 h2
  classical
  let Ninf : Submodule W (Fin n → MonoidAlgebra W G) :=
    { carrier := {v | ∀ x ∈ N0, (fun d => ρ.asAlgebraHom (v d) x) ∈ E'}
      zero_mem' := by
        intro x _
        have : (fun d => ρ.asAlgebraHom ((0 : Fin n → MonoidAlgebra W G) d) x) = 0 := by
          funext d; simp
        rw [this]; exact E'.zero_mem
      add_mem' := by
        intro a b ha hb x hx
        have : (fun d => ρ.asAlgebraHom ((a + b) d) x) =
            (fun d => ρ.asAlgebraHom (a d) x) + (fun d => ρ.asAlgebraHom (b d) x) := by
          funext d; simp
        rw [this]; exact E'.add_mem (ha x hx) (hb x hx)
      smul_mem' := by
        intro r a ha x hx
        have : (fun d => ρ.asAlgebraHom ((r • a) d) x) = r • (fun d => ρ.asAlgebraHom (a d) x) := by
          funext d; simp
        rw [this]; exact E'.smul_mem r (ha x hx) }
  have hNinf : ∀ v ∈ Ninf, ∀ g : G, (fun c => v c * single g (1 : W)) ∈ Ninf := by
    intro v hv g x hx
    have : (fun d => ρ.asAlgebraHom (v d * single g (1 : W)) x) =
        (fun d => ρ.asAlgebraHom (v d) (ρ g x)) := by
      funext d; simp [map_mul, Module.End.mul_apply]
    show (fun d => ρ.asAlgebraHom (v d * single g (1 : W)) x) ∈ E'
    rw [this]; exact hv _ (hN0 g x hx)
  obtain ⟨P, m, hPP, hPN, hPr⟩ := exists_monoidAlgebra_matrix_scaled_projector ϖ hϖ Ninf hNinf
  obtain ⟨c, hc⟩ := artinRees_exists_eq_add_pow_smul ϖ hϖ ρ N0 n E'
  have hϖm : ϖ ∈ maximalIdeal W := (mem_maximalIdeal _).mpr hϖ.not_isUnit
  set ph : Matrix (Fin n) (Fin n) (MonoidAlgebra W G) := ϖ ^ m • (1 : Matrix _ _ _) - P with hph
  have hK : ∀ x ∈ E', monoidAlgebraMatrixAction ρ P x = ϖ ^ m • x := by
    intro x hx
    have hzero : monoidAlgebraMatrixAction ρ ph x = 0 := by
      have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := W) (M := Fin n → E)
        (maximalIdeal W) (IsLocalRing.maximalIdeal.isMaximal W).ne_top
      have hin : monoidAlgebraMatrixAction ρ ph x ∈ (⨅ k : ℕ, maximalIdeal W ^ k • ⊤ : Submodule W (Fin n → E)) := by
        refine Submodule.mem_iInf _ |>.mpr (fun κ₁ => ?_)
        have hyp : ∀ i ∈ I (κ₁ + c), ∀ c', ∃ z : MonoidAlgebra W G,
            ph.mulVec (monoidAlgebraVector i) c' = ϖ ^ κ₁ • z := by
          intro i hi c'
          obtain ⟨u, w, huw, hu⟩ := hc κ₁ (monoidAlgebraVector i) (fun x hx => by
            rw [asAlgebraHom_monoidAlgebraVector]; exact h1 _ i hi x hx)
          have hu0 : ph *ᵥ u = 0 := by
            rw [hph, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hPN u hu, sub_self]
          refine ⟨(ph *ᵥ w) c', ?_⟩
          rw [huw, Matrix.mulVec_add, hu0, zero_add, Matrix.mulVec_smul, Pi.smul_apply]
        obtain ⟨z, hz⟩ := h2 (κ₁ + c) κ₁ (Nat.le_add_right _ _) ph hyp x hx
        rw [hz]
        exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hϖm _) Submodule.mem_top
      rw [hbot] at hin
      exact (Submodule.mem_bot W).mp hin
    rw [hph, monoidAlgebraMatrixAction_smul_one_sub, sub_eq_zero] at hzero
    exact hzero.symm
  refine ⟨P, m, m, hPP, fun x hx => ⟨x, hE' x hx, (hK x hx).symm⟩, fun y hy => ?_⟩
  refine E'.smul_mem _ ?_
  rw [monoidAlgebraMatrixAction_eq_sum_columns]
  exact Submodule.sum_mem _ (fun d _ => hPr (Pi.single d 1) (y d) (hy d))

end Hzk
end G
end PadicSections
