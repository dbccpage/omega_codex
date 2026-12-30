import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.MacaulayBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.MacaulayPowerStrictMono
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.MacaulayPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.EventualMaximalGrowth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GotzmannPersistence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GenericLinearFormRegular
section
namespace FermatProofs.S_MvPolynomial_le_finrank_piece_of_forall_succ_eq_macaulayPow_of_eventually_eq

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

namespace GotzmannMacaulayLowerBound

theorem lt_of_lt {n : ℕ} {K : Type} [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (H : ℕ → ℕ) (g : ℕ) (hg : 1 ≤ g) (hH : ∀ e, g ≤ e → H (e + 1) = Nat.macaulayPow e (H e))
    (d : ℕ) (hd : g ≤ d) (hlt : Module.finrank K (piece J d) < H d) :
    ∀ e, d ≤ e → Module.finrank K (piece J e) < H e := by
  intro e hde
  induction e with
  | zero =>
    obtain rfl : d = 0 := by omega
    exact hlt
  | succ e ih =>
    rcases Nat.lt_or_ge e d with h | h
    · obtain rfl : d = e + 1 := by omega
      exact hlt
    · calc Module.finrank K (piece J (e + 1)) ≤ Nat.macaulayPow e (Module.finrank K (piece J e)) :=
            MvPolynomial.finrank_piece_succ_le_macaulayPow n e (by omega) K J hJ
        _ < Nat.macaulayPow e (H e) := Nat.macaulayPow_lt_macaulayPow_of_lt (by omega) (ih h)
        _ = H (e + 1) := (hH e (by omega)).symm

theorem le_finrank_piece {n : ℕ} {K : Type} [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (H : ℕ → ℕ) (g : ℕ) (hg : 1 ≤ g) (hH : ∀ e, g ≤ e → H (e + 1) = Nat.macaulayPow e (H e))
    (hev : ∃ D₀ : ℕ, ∀ e, D₀ ≤ e → Module.finrank K (piece J e) = H e)
    (d : ℕ) (hd : g ≤ d) : H d ≤ Module.finrank K (piece J d) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨D₀, hD₀⟩ := hev
  have := lt_of_lt J hJ H g hg hH d hd hlt (max d D₀) (le_max_left _ _)
  rw [hD₀ _ (le_max_right _ _)] at this
  exact lt_irrefl _ this

end GotzmannMacaulayLowerBound

open GotzmannMacaulayLowerBound in
theorem solution
    (n g : ℕ) (hg : 1 ≤ g) (H : ℕ → ℕ)
    (hH : ∀ e : ℕ, g ≤ e → H (e + 1) = Nat.macaulayPow e (H e))
    (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (hev : ∃ D : ℕ, ∀ e : ℕ, D ≤ e → Module.finrank K (piece J e) = H e) :
    ∀ d : ℕ, g ≤ d → H d ≤ Module.finrank K (piece J d) := by
  intro d hd
  exact GotzmannMacaulayLowerBound.le_finrank_piece J hJ H g hg hH hev d hd
end S_MvPolynomial_le_finrank_piece_of_forall_succ_eq_macaulayPow_of_eventually_eq
end FermatProofs
end
section

set_option autoImplicit false
p2m_open "MvPolynomial~finrank_piece_succ_le_macaulayPow CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor"
attribute [local instance] MvPolynomial.gradedAlgebra

theorem MvPolynomial.le_finrank_piece_of_forall_succ_eq_macaulayPow_of_eventually_eq
    (n g : ℕ) (hg : 1 ≤ g) (H : ℕ → ℕ)
    (hH : ∀ e : ℕ, g ≤ e → H (e + 1) = Nat.macaulayPow e (H e))
    (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (hev : ∃ D : ℕ, ∀ e : ℕ, D ≤ e → Module.finrank K (piece J e) = H e) :
    ∀ d : ℕ, g ≤ d → H d ≤ Module.finrank K (piece J d) := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_le_finrank_piece_of_forall_succ_eq_macaulayPow_of_eventually_eq.solution
end
section
namespace FermatProofs.S_MvPolynomial_finrank_piece_sup_span_singleton_succ_add_finrank_piece_eq_of_forall_mul_mem_imp

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HilbertFunctionLinearSection

variable {K : Type} [Field K] {n : ℕ}

abbrev Jd (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (d : ℕ) : Submodule K ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) :=
  Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d).subtype (J.restrictScalars K)

theorem mem_degreePiece (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) : p ∈ Jd J d ↔ (p : MvPolynomial (Fin (n + 1)) K) ∈ J := by
  simp [Jd, Submodule.mem_comap, Submodule.restrictScalars_mem]

scoped instance finite_homogeneousSubmodule (d : ℕ) : Module.Finite K ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) := by
  have hle : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d ≤ MvPolynomial.restrictTotalDegree (Fin (n + 1)) K d := by
    intro p hp
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).totalDegree_le
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

noncomputable def mulLin (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1) (d : ℕ) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) →ₗ[K] ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K (d + 1)) where
  toFun p := ⟨(p : MvPolynomial (Fin (n + 1)) K) * ℓ, by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact ((MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2).mul hℓ⟩
  map_add' p q := by ext; simp [add_mul]
  map_smul' c p := by ext; simp [MvPolynomial.smul_eq_C_mul, mul_assoc]

theorem mulLin_apply (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1) (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) :
    (mulLin ℓ hℓ d p : MvPolynomial (Fin (n + 1)) K) = (p : MvPolynomial (Fin (n + 1)) K) * ℓ := rfl

theorem homogeneousComponent_mul_linear (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (h : MvPolynomial (Fin (n + 1)) K) (d : ℕ) :
    MvPolynomial.homogeneousComponent (d + 1) (h * ℓ) = MvPolynomial.homogeneousComponent d h * ℓ := by
  have := DirectSum.coe_decompose_mul_add_of_right_mem (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
    (a := h) (i := d) ((MvPolynomial.mem_homogeneousSubmodule 1 ℓ).mpr hℓ)
  rw [← MvPolynomial.decomposition.decompose'_apply, ← MvPolynomial.decomposition.decompose'_apply]
  rw [DirectSum.Decomposition.decompose'_eq]
  exact this

end HilbertFunctionLinearSection
p2m_reactivate "FermatProofs.S_MvPolynomial_finrank_piece_sup_span_singleton_succ_add_finrank_piece_eq_of_forall_mul_mem_imp.HilbertFunctionLinearSection"

open HilbertFunctionLinearSection in
theorem solution
    (n : ℕ) (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcolon : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d → ℓ * F ∈ J → F ∈ J)
    (d : ℕ) :
    Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) + Module.finrank K (piece J d) =
      Module.finrank K (piece J (d + 1)) := by
  classical

  let φ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) →ₗ[K] piece J (d + 1) := (Jd J (d + 1)).mkQ ∘ₗ mulLin ℓ hℓ d

  have hker : LinearMap.ker φ = Jd J d := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_degreePiece, mem_degreePiece,
      mulLin_apply]
    constructor
    · intro h
      exact hcolon d p.1 ((MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2) (by rwa [mul_comm] at h)
    · intro h
      exact Ideal.mul_mem_right _ _ h

  have hrange : LinearMap.range φ = (Jd J (d + 1) ⊔ LinearMap.range (mulLin ℓ hℓ d)).map (Jd J (d + 1)).mkQ := by
    rw [LinearMap.range_comp, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]

  have hJl : Jd (J ⊔ Ideal.span {ℓ}) (d + 1) = Jd J (d + 1) ⊔ LinearMap.range (mulLin ℓ hℓ d) := by
    apply le_antisymm
    · intro G hG
      rw [mem_degreePiece] at hG
      obtain ⟨j, hj, s, hs, hGjs⟩ := Submodule.mem_sup.mp hG
      obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hs

      have hGhom : (G : MvPolynomial (Fin (n + 1)) K).IsHomogeneous (d + 1) := (MvPolynomial.mem_homogeneousSubmodule _ _).mp G.2
      have hGeq : MvPolynomial.homogeneousComponent (d + 1) (G : MvPolynomial (Fin (n + 1)) K) = G := by
        rw [MvPolynomial.homogeneousComponent_of_mem G.2, if_pos rfl]
      have hdec : (G : MvPolynomial (Fin (n + 1)) K) =
          MvPolynomial.homogeneousComponent (d + 1) j + MvPolynomial.homogeneousComponent d h * ℓ := by
        rw [← hGeq, ← hGjs, map_add, homogeneousComponent_mul_linear ℓ hℓ h d]
      rw [Submodule.mem_sup]
      refine ⟨⟨MvPolynomial.homogeneousComponent (d + 1) j, MvPolynomial.homogeneousComponent_mem _ _⟩, ?_,
        mulLin ℓ hℓ d ⟨MvPolynomial.homogeneousComponent d h, MvPolynomial.homogeneousComponent_mem _ _⟩,
        LinearMap.mem_range_self _ _, ?_⟩
      · rw [mem_degreePiece]; exact hJ j hj (d + 1)
      · apply Subtype.ext
        rw [Submodule.coe_add, mulLin_apply, hdec]
    · refine sup_le ?_ ?_
      · intro p hp
        rw [mem_degreePiece] at hp ⊢
        exact Submodule.mem_sup_left hp
      · rintro _ ⟨p, rfl⟩
        rw [mem_degreePiece, mulLin_apply]
        exact Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨p, rfl⟩)

  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := (Jd J d).finrank_quotient_add_finrank
  have h3 := (LinearMap.range φ).finrank_quotient_add_finrank
  have h4 : Module.finrank K (piece J (d + 1) ⧸ LinearMap.range φ) = Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) := by
    rw [hrange]
    exact ((Submodule.quotientQuotientEquivQuotient (Jd J (d + 1)) (Jd J (d + 1) ⊔ LinearMap.range (mulLin ℓ hℓ d))
      le_sup_left).trans (Submodule.quotEquivOfEq _ _ hJl.symm)).finrank_eq
  rw [hker] at h1
  have h2' : Module.finrank K (piece J d) + Module.finrank K ↥(Jd J d) = Module.finrank K ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) := h2
  have h3' : Module.finrank K (piece J (d + 1) ⧸ LinearMap.range φ) + Module.finrank K ↥(LinearMap.range φ) =
      Module.finrank K (piece J (d + 1)) := h3
  omega

end
p2m_reactivate "FermatProofs.S_MvPolynomial_finrank_piece_sup_span_singleton_succ_add_finrank_piece_eq_of_forall_mul_mem_imp.HilbertFunctionLinearSection"
end S_MvPolynomial_finrank_piece_sup_span_singleton_succ_add_finrank_piece_eq_of_forall_mul_mem_imp
end FermatProofs
end
section

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem MvPolynomial.finrank_piece_sup_span_singleton_succ_add_finrank_piece_eq_of_forall_mul_mem_imp
    (n : ℕ) (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcolon : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d → ℓ * F ∈ J → F ∈ J)
    (d : ℕ) :
    Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) + Module.finrank K (piece J d) =
      Module.finrank K (piece J (d + 1)) := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_finrank_piece_sup_span_singleton_succ_add_finrank_piece_eq_of_forall_mul_mem_imp.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_mem_of_forall_exists_X_pow_mul_mem_of_forall_mem_iff_app_awayToSection_eq_zero

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (n : ℕ) (k : Type) [Field k]
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    (I : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hZ : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
          (F ∈ I ↔ ∀ i : Fin (n + 1),
            (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0))
    (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d)
    (hsat : ∀ i : Fin (n + 1), ∃ N : ℕ, MvPolynomial.X i ^ N * F ∈ I) :
    F ∈ I := by
  rw [hZ d F hF]
  intro i
  obtain ⟨N, hN⟩ := hsat i
  have hG : (X i ^ N * F).IsHomogeneous (N + d) := (MvPolynomial.isHomogeneous_X_pow i N).mul hF
  have h := (hZ (N + d) (X i ^ N * F) hG).mp hN i

  have heq : (HomogeneousLocalization.mk
      { deg := N + d
        num := ⟨X i ^ N * F, (MvPolynomial.mem_homogeneousSubmodule (N + d) _).mpr hG⟩
        den := ⟨MvPolynomial.X i ^ (N + d), (MvPolynomial.mem_homogeneousSubmodule (N + d) _).mpr
          (MvPolynomial.isHomogeneous_X_pow i (N + d))⟩
        den_mem := ⟨N + d, rfl⟩ } : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
      = (HomogeneousLocalization.mk
      { deg := d
        num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
        den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (MvPolynomial.isHomogeneous_X_pow i d)⟩
        den_mem := ⟨d, rfl⟩ } : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i)) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; ring⟩
  rw [← heq]
  exact h
end S_AlgebraicGeometry_HilbertFunctor_mem_of_forall_exists_X_pow_mul_mem_of_forall_mem_iff_app_awayToSection_eq_zero
end FermatProofs
end
section

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.mem_of_forall_exists_X_pow_mul_mem_of_forall_mem_iff_app_awayToSection_eq_zero
    (n : ℕ) (k : Type) [Field k]
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    (I : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hZ : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
          (F ∈ I ↔ ∀ i : Fin (n + 1),
            (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0))
    (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d)
    (hsat : ∀ i : Fin (n + 1), ∃ N : ℕ, MvPolynomial.X i ^ N * F ∈ I) :
    F ∈ I := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_mem_of_forall_exists_X_pow_mul_mem_of_forall_mem_iff_app_awayToSection_eq_zero.solution
end
section
namespace FermatProofs.S_MvPolynomial_exists_forall_sum_C_mul_X_mul_mem_imp_of_forall_exists_X_pow_mul_mem

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

namespace GenericLinearNonzeroDivisor

variable (n : ℕ) (K : Type) [Field K]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

attribute [local instance] MvPolynomial.gradedAlgebra

theorem hc_eq (p : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    homogeneousComponent k p = (DirectSum.decompose 𝒜 p k : MvPolynomial (Fin (n + 1)) K) := by
  rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply]

theorem hc_mul_left {a b : MvPolynomial (Fin (n + 1)) K} {i : ℕ} (ha : a.IsHomogeneous i) (j : ℕ) :
    homogeneousComponent (i + j) (a * b) = a * homogeneousComponent j b := by
  rw [hc_eq, hc_eq]
  exact DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := b) ((mem_homogeneousSubmodule i a).2 ha)

theorem homogeneousComponent_mem_of_span (d : ℕ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous d) ∧ J = Ideal.span s) :
    ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J := by
  obtain ⟨s, hs, rfl⟩ := hJ
  have hhom : (Ideal.span s).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) :=
    Ideal.homogeneous_span _ _ fun p hp => ⟨d, (mem_homogeneousSubmodule d p).2 (hs p hp)⟩
  intro p hp i
  have := hhom i hp
  rwa [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply] at this

theorem finite_homog (e : ℕ) : Module.Finite K ↥(𝒜 e) := by
  have hfin : Set.Finite {d : Fin (n + 1) →₀ ℕ | d.degree = e} :=
    (Finsupp.finite_of_degree_le (σ := Fin (n + 1)) e).subset fun d hd => le_of_eq hd
  haveI : Finite ↥{d : Fin (n + 1) →₀ ℕ | d.degree = e} := hfin.to_subtype
  rw [homogeneousSubmodule_eq_finsupp_supported]
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp _).symm

noncomputable def IdealDegreePart (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) : Submodule K ↥(𝒜 e) :=
  Submodule.comap (𝒜 e).subtype (I.restrictScalars K)

theorem mem_idealDegreePart {I : Ideal (MvPolynomial (Fin (n + 1)) K)} {e : ℕ} (x : ↥(𝒜 e)) :
    x ∈ IdealDegreePart n K I e ↔ (x : MvPolynomial (Fin (n + 1)) K) ∈ I := Iff.rfl

theorem finrank_piece_add (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) :
    Module.finrank K (piece I e) + Module.finrank K (IdealDegreePart n K I e) = Module.finrank K ↥(𝒜 e) := by
  haveI := finite_homog n K e
  exact Submodule.finrank_quotient_add_finrank _

theorem finrank_piece_le_of_le {I I' : Ideal (MvPolynomial (Fin (n + 1)) K)} (h : I ≤ I') (e : ℕ) :
    Module.finrank K (piece I' e) ≤ Module.finrank K (piece I e) := by
  haveI := finite_homog n K e
  have h1 := finrank_piece_add n K I e
  have h2 := finrank_piece_add n K I' e
  have h3 : Module.finrank K (IdealDegreePart n K I e) ≤ Module.finrank K (IdealDegreePart n K I' e) :=
    Submodule.finrank_mono fun x hx => h hx
  omega

theorem idealDegreePart_eq_of_le_of_finrank_eq {I I' : Ideal (MvPolynomial (Fin (n + 1)) K)} (h : I ≤ I') (e : ℕ)
    (he : Module.finrank K (piece I' e) = Module.finrank K (piece I e)) :
    IdealDegreePart n K I e = IdealDegreePart n K I' e := by
  haveI := finite_homog n K e
  have h1 := finrank_piece_add n K I e
  have h2 := finrank_piece_add n K I' e
  exact Submodule.eq_of_le_of_finrank_eq (fun x hx => h hx) (by omega)

theorem main [Infinite K] (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I)
    (hsat : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
      (∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * F ∈ I) → F ∈ I) :
    ∃ G : MvPolynomial (Fin (n + 1)) K, G ≠ 0 ∧ ∀ a : Fin (n + 1) → K, MvPolynomial.eval a G ≠ 0 →
      ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
        (∑ i, C (a i) * X i) * F ∈ I → F ∈ I := by
  classical
  set H : ℕ → ℕ := fun d => Module.finrank K (piece I d) with hH
  have hmac : ∀ d, 1 ≤ d → H (d + 1) ≤ Nat.macaulayPow d (H d) := fun d hd =>
    MvPolynomial.finrank_piece_succ_le_macaulayPow n d hd K I hI
  obtain ⟨D₀, hD₀⟩ := Nat.exists_forall_eq_macaulayPow_of_forall_le_macaulayPow H 1 le_rfl hmac
  set m : ℕ := max D₀ 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hgrow : ∀ e, m ≤ e → H (e + 1) = Nat.macaulayPow e (H e) := fun e he =>
    hD₀ e ((le_max_left _ _).trans he)

  set s : Set (MvPolynomial (Fin (n + 1)) K) := {p | p ∈ I ∧ p.IsHomogeneous m} with hs
  set J : Ideal (MvPolynomial (Fin (n + 1)) K) := Ideal.span s with hJ
  have hJs : ∃ s' : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s', p.IsHomogeneous m) ∧ J = Ideal.span s' :=
    ⟨s, fun p hp => hp.2, rfl⟩
  have hJI : J ≤ I := Ideal.span_le.2 fun p hp => hp.1
  have hJh : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J := homogeneousComponent_mem_of_span n K m J hJs

  have hIm : IdealDegreePart n K J m = IdealDegreePart n K I m := by
    apply le_antisymm
    · exact fun x hx => hJI hx
    · intro x hx
      have hx' : (x : MvPolynomial (Fin (n + 1)) K) ∈ I := hx
      show (x : MvPolynomial (Fin (n + 1)) K) ∈ J
      exact Ideal.subset_span ⟨hx', (mem_homogeneousSubmodule m _).1 x.2⟩
  have hHm : Module.finrank K (piece J m) = H m := by
    have h1 := finrank_piece_add n K J m
    have h2 := finrank_piece_add n K I m
    rw [hIm] at h1
    simp only [hH]
    omega

  have hmaxJ : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m)) := by
    apply le_antisymm
    · exact MvPolynomial.finrank_piece_succ_le_macaulayPow n m hm1 K J hJh
    · rw [hHm, ← hgrow m le_rfl]
      exact finrank_piece_le_of_le n K hJI (m + 1)

  have hpers := MvPolynomial.forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
    n m hm1 K J hJs hmaxJ

  have hHJ : ∀ k : ℕ, Module.finrank K (piece J (m + k)) = H (m + k) := by
    intro k
    induction k with
    | zero => simpa using hHm
    | succ k ih =>
        rw [← add_assoc, hpers (m + k) (Nat.le_add_right m k), ih, ← hgrow (m + k) (Nat.le_add_right m k)]
  have hIJ : ∀ e, m ≤ e → IdealDegreePart n K J e = IdealDegreePart n K I e := by
    intro e he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    exact idealDegreePart_eq_of_le_of_finrank_eq n K hJI (m + k) (hHJ k).symm
  have hmemIJ : ∀ e, m ≤ e → ∀ F : MvPolynomial (Fin (n + 1)) K, F.IsHomogeneous e → F ∈ I → F ∈ J := by
    intro e he F hF hFI
    have hx : (⟨F, (mem_homogeneousSubmodule e F).2 hF⟩ : ↥(𝒜 e)) ∈ IdealDegreePart n K I e := hFI
    rw [← hIJ e he] at hx
    exact hx

  obtain ⟨G, hG0, hG⟩ :=
    MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow n m K J hJs hmaxJ
  refine ⟨G, hG0, fun a ha d F hF hlF => ?_⟩
  have hℓ : (∑ i, C (a i) * X i : MvPolynomial (Fin (n + 1)) K).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (isHomogeneous_C (Fin (n + 1)) (a i)).mul (isHomogeneous_X K i)
  apply hsat d F hF
  intro i
  refine ⟨m, ?_⟩
  have hdeg : (X i ^ m * F).IsHomogeneous (m + d) := (isHomogeneous_X_pow i m).mul hF
  have h1 : (∑ i, C (a i) * X i) * (X i ^ m * F) ∈ I := by
    rw [mul_left_comm]
    exact I.mul_mem_left _ hlF
  have h2 : (∑ i, C (a i) * X i) * (X i ^ m * F) ∈ J :=
    hmemIJ (1 + (m + d)) (by omega) _ (hℓ.mul hdeg) h1
  exact hJI (hG a ha (m + d) (by omega) _ hdeg h2)

theorem exists_eval_ne_zero [Infinite K] {G : MvPolynomial (Fin (n + 1)) K} (hG : G ≠ 0) :
    ∃ a : Fin (n + 1) → K, MvPolynomial.eval a G ≠ 0 := by
  by_contra h
  push Not at h
  exact hG (MvPolynomial.funext fun a => by rw [h a, map_zero])

end GenericLinearNonzeroDivisor

theorem solution
    (n : ℕ) (K : Type) [Field K] [Infinite K] (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : ∀ p ∈ I, ∀ i : ℕ, homogeneousComponent i p ∈ I)
    (hsat : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
      (∀ i : Fin (n + 1), ∃ N : ℕ, MvPolynomial.X i ^ N * F ∈ I) → F ∈ I) :
    ∃ a : Fin (n + 1) → K, ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
      (∑ i : Fin (n + 1), MvPolynomial.C (a i) * MvPolynomial.X i) * F ∈ I → F ∈ I := by
  obtain ⟨G, hG0, hG⟩ := GenericLinearNonzeroDivisor.main n K I hI hsat
  obtain ⟨a, ha⟩ := GenericLinearNonzeroDivisor.exists_eval_ne_zero n K hG0
  exact ⟨a, hG a ha⟩
end S_MvPolynomial_exists_forall_sum_C_mul_X_mul_mem_imp_of_forall_exists_X_pow_mul_mem
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor open MvPolynomial hiding exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow
attribute [local instance] MvPolynomial.gradedAlgebra

theorem MvPolynomial.exists_forall_sum_C_mul_X_mul_mem_imp_of_forall_exists_X_pow_mul_mem
    (n : ℕ) (K : Type) [Field K] [Infinite K] (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : ∀ p ∈ I, ∀ i : ℕ, homogeneousComponent i p ∈ I)
    (hsat : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
      (∀ i : Fin (n + 1), ∃ N : ℕ, MvPolynomial.X i ^ N * F ∈ I) → F ∈ I) :
    ∃ a : Fin (n + 1) → K, ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
      (∑ i : Fin (n + 1), MvPolynomial.C (a i) * MvPolynomial.X i) * F ∈ I → F ∈ I := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_exists_forall_sum_C_mul_X_mul_mem_imp_of_forall_exists_X_pow_mul_mem.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_forall_finrank_piece_eq_eval_of_isClosedImmersion_of_forall_mem_iff_of_eventually_eq

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open Classical
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace GotzmannRegularity

def IsHilbPoly (n : ℕ) (P : Polynomial ℚ) : Prop :=
  ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
    (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
    ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)

theorem exists_gotzmann_bound (n : ℕ) (P : Polynomial ℚ) (hP : IsHilbPoly n P) :
    ∃ g : ℕ, 1 ≤ g ∧ ∃ H : ℕ → ℕ, (∀ e : ℕ, g ≤ e → (H e : ℚ) = P.eval (e : ℚ)) ∧
      (∀ e : ℕ, g ≤ e → H (e + 1) = Nat.macaulayPow e (H e)) := by
  obtain ⟨K, _, I, hI, d₁, hd₁⟩ := hP
  obtain ⟨D₀, hD₀⟩ := Nat.exists_forall_eq_macaulayPow_of_forall_le_macaulayPow
    (fun e => Module.finrank K (piece I e)) 1 le_rfl
    (fun d hd => MvPolynomial.finrank_piece_succ_le_macaulayPow n d hd K I hI)
  refine ⟨max (max d₁ D₀) 1, le_max_right _ _, fun e => Module.finrank K (piece I e), ?_, ?_⟩
  · intro e he
    exact hd₁ e (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) he)
  · intro e he
    exact hD₀ e (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) he)

def gotzmannNumber (n : ℕ) (P : Polynomial ℚ) : ℕ :=
  if h : IsHilbPoly n P then (exists_gotzmann_bound n P h).choose else 0

theorem gotzmannNumber_eq (n : ℕ) (P : Polynomial ℚ) (h : IsHilbPoly n P) : gotzmannNumber n P = (exists_gotzmann_bound n P h).choose := by
  unfold gotzmannNumber
  rw [dif_pos h]

variable {n : ℕ}

theorem isHomogeneous_of_forall {K : Type} [CommRing K] (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : ∀ p ∈ I, ∀ i : ℕ, homogeneousComponent i p ∈ I) :
    I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) := by
  intro i p hp
  rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) p i : MvPolynomial (Fin (n + 1)) K))
      = homogeneousComponent i p from decomposition.decompose'_apply p i]
  exact hI p hp i

theorem forall_of_isHomogeneous {K : Type} [CommRing K] (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K)) :
    ∀ p ∈ I, ∀ i : ℕ, homogeneousComponent i p ∈ I := by
  intro p hp i
  have := hI i hp
  rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) p i : MvPolynomial (Fin (n + 1)) K))
      = homogeneousComponent i p from decomposition.decompose'_apply p i] at this
  exact this

theorem homogeneous_sup_span_singleton {K : Type} [CommRing K] (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : ∀ p ∈ I, ∀ i : ℕ, homogeneousComponent i p ∈ I)
    (ℓ : MvPolynomial (Fin (n + 1)) K) {e : ℕ} (hℓ : ℓ.IsHomogeneous e) :
    ∀ p ∈ I ⊔ Ideal.span {ℓ}, ∀ i : ℕ, homogeneousComponent i p ∈ I ⊔ Ideal.span {ℓ} := by
  apply forall_of_isHomogeneous
  apply Ideal.IsHomogeneous.sup (isHomogeneous_of_forall I hI)
  apply Ideal.homogeneous_span
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨e, (mem_homogeneousSubmodule e _).mpr hℓ⟩

end GotzmannRegularity

open GotzmannRegularity in
theorem solution
    (n : ℕ) (P : Polynomial ℚ) :
    ∃ G : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
      (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)), IsClosedImmersion ιk →
      ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) k)),
        (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) →
        (∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
          (F ∈ I ↔ ∀ i : Fin (n + 1),
            (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0)) →
        (∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ)) →
        ∀ d : ℕ, G ≤ d → (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ) := by
  set Q : Polynomial ℚ := P - P.comp (Polynomial.X - 1) with hQ
  refine ⟨max (gotzmannNumber n P) (gotzmannNumber n Q), ?_⟩
  intro k _ _ Zk ιk hι I hhom hZ hev d hd
  obtain ⟨D₁, hD₁⟩ := hev

  have hP : IsHilbPoly n P := ⟨k, inferInstance, I, hhom, D₁, hD₁⟩
  obtain ⟨hg1, H, hHP, hHmax⟩ := (exists_gotzmann_bound n P hP).choose_spec
  rw [gotzmannNumber_eq n P hP] at hd
  set g : ℕ := (exists_gotzmann_bound n P hP).choose with hg

  have hevH : ∃ D : ℕ, ∀ e : ℕ, D ≤ e → Module.finrank k (piece I e) = H e := by
    refine ⟨max D₁ g, fun e he => ?_⟩
    have h1 := hD₁ e (le_trans (le_max_left _ _) he)
    have h2 := hHP e (le_trans (le_max_right _ _) he)
    exact_mod_cast h1.trans h2.symm
  have lo := MvPolynomial.le_finrank_piece_of_forall_succ_eq_macaulayPow_of_eventually_eq
    n g hg1 H hHmax k I hhom hevH

  have hsat : ∀ (e : ℕ) (F : MvPolynomial (Fin (n + 1)) k), F.IsHomogeneous e →
      (∀ i : Fin (n + 1), ∃ N : ℕ, MvPolynomial.X i ^ N * F ∈ I) → F ∈ I :=
    fun e F hF hs =>
      AlgebraicGeometry.HilbertFunctor.mem_of_forall_exists_X_pow_mul_mem_of_forall_mem_iff_app_awayToSection_eq_zero
        n k Zk ιk I hZ e F hF hs
  haveI : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨a, hcolon⟩ :=
    MvPolynomial.exists_forall_sum_C_mul_X_mul_mem_imp_of_forall_exists_X_pow_mul_mem n k I hhom hsat
  set ℓ : MvPolynomial (Fin (n + 1)) k := ∑ i : Fin (n + 1), MvPolynomial.C (a i) * MvPolynomial.X i with hℓ
  have hℓ1 : ℓ.IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro i _
    have := (isHomogeneous_C (Fin (n + 1)) (a i)).mul (isHomogeneous_X k i)
    simpa using this

  have ses := MvPolynomial.finrank_piece_sup_span_singleton_succ_add_finrank_piece_eq_of_forall_mul_mem_imp
    n k I hhom ℓ hℓ1 hcolon
  have hhom' := homogeneous_sup_span_singleton I hhom ℓ hℓ1

  have hQe : ∀ e : ℕ, Q.eval ((e + 1 : ℕ) : ℚ) = P.eval ((e + 1 : ℕ) : ℚ) - P.eval (e : ℚ) := by
    intro e
    simp only [hQ, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
      Nat.cast_succ, add_sub_cancel_right]
  have hQev : ∀ e : ℕ, D₁ + 1 ≤ e →
      (Module.finrank k (piece (I ⊔ Ideal.span {ℓ}) e) : ℚ) = Q.eval (e : ℚ) := by
    intro e he
    obtain ⟨e', rfl⟩ : ∃ e' : ℕ, e = e' + 1 := ⟨e - 1, by omega⟩
    have hs := ses e'
    have h1 := hD₁ (e' + 1) (by omega)
    have h0 := hD₁ e' (by omega)
    rw [hQe e', ← h1, ← h0]
    have : (Module.finrank k (piece (I ⊔ Ideal.span {ℓ}) (e' + 1)) : ℚ) + (Module.finrank k (piece I e') : ℚ)
        = (Module.finrank k (piece I (e' + 1)) : ℚ) := by exact_mod_cast hs
    linarith
  have hQ' : IsHilbPoly n Q := ⟨k, inferInstance, I ⊔ Ideal.span {ℓ}, hhom', D₁ + 1, hQev⟩
  obtain ⟨hg1', H', hH'P, hH'max⟩ := (exists_gotzmann_bound n Q hQ').choose_spec
  rw [gotzmannNumber_eq n Q hQ'] at hd
  set g' : ℕ := (exists_gotzmann_bound n Q hQ').choose with hg'
  have hevH' : ∃ D : ℕ, ∀ e : ℕ, D ≤ e → Module.finrank k (piece (I ⊔ Ideal.span {ℓ}) e) = H' e := by
    refine ⟨max (D₁ + 1) g', fun e he => ?_⟩
    have h1 := hQev e (le_trans (le_max_left _ _) he)
    have h2 := hH'P e (le_trans (le_max_right _ _) he)
    exact_mod_cast h1.trans h2.symm
  have lo' := MvPolynomial.le_finrank_piece_of_forall_succ_eq_macaulayPow_of_eventually_eq
    n g' hg1' H' hH'max k (I ⊔ Ideal.span {ℓ}) hhom' hevH'

  have step : ∀ e : ℕ, g' ≤ e + 1 →
      (Module.finrank k (piece I e) : ℚ) - P.eval (e : ℚ) ≤
        (Module.finrank k (piece I (e + 1)) : ℚ) - P.eval ((e + 1 : ℕ) : ℚ) := by
    intro e he
    have h := lo' (e + 1) he
    have hs := ses e
    have hH := hH'P (e + 1) he
    rw [hQe e] at hH
    have h' : (H' (e + 1) : ℚ) ≤ (Module.finrank k (piece (I ⊔ Ideal.span {ℓ}) (e + 1)) : ℚ) := by
      exact_mod_cast h
    have hs' : (Module.finrank k (piece (I ⊔ Ideal.span {ℓ}) (e + 1)) : ℚ) + (Module.finrank k (piece I e) : ℚ)
        = (Module.finrank k (piece I (e + 1)) : ℚ) := by exact_mod_cast hs
    linarith
  have key : ∀ j e : ℕ, g' ≤ e + 1 → D₁ ≤ e + j →
      (Module.finrank k (piece I e) : ℚ) - P.eval (e : ℚ) ≤ 0 := by
    intro j
    induction j with
    | zero =>
      intro e _ hD
      have := hD₁ e (by omega)
      linarith
    | succ j ih =>
      intro e he hD
      have h1 := step e he
      have h2 := ih (e + 1) (by omega) (by omega)
      linarith
  have hdg' : g' ≤ d := le_trans (le_max_right _ _) hd
  have up : (Module.finrank k (piece I d) : ℚ) - P.eval (d : ℚ) ≤ 0 :=
    key D₁ d (by omega) (by omega)
  have hlo := lo d (le_trans (le_max_left _ _) hd)
  have hHd := hHP d (le_trans (le_max_left _ _) hd)
  have hlo' : (H d : ℚ) ≤ (Module.finrank k (piece I d) : ℚ) := by exact_mod_cast hlo
  linarith
end
end S_AlgebraicGeometry_HilbertFunctor_exists_forall_finrank_piece_eq_eval_of_isClosedImmersion_of_forall_mem_iff_of_eventually_eq
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor open MvPolynomial hiding finrank_piece_succ_le_macaulayPow
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_forall_finrank_piece_eq_eval_of_isClosedImmersion_of_forall_mem_iff_of_eventually_eq
    (n : ℕ) (P : Polynomial ℚ) :
    ∃ G : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
      (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)), IsClosedImmersion ιk →
      ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) k)),
        (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) →
        (∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
          (F ∈ I ↔ ∀ i : Fin (n + 1),
            (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0)) →
        (∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ)) →
        ∀ d : ℕ, G ≤ d → (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_forall_finrank_piece_eq_eval_of_isClosedImmersion_of_forall_mem_iff_of_eventually_eq.solution
end
