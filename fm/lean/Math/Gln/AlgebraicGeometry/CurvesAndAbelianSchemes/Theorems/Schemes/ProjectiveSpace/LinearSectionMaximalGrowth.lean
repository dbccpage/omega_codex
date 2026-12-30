import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.StandardCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.MacaulayPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafClearDenominators
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.MacaulayPowerStrictMono
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.MacaulayBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GotzmannPersistence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.GradedRings.HomogeneousSpanDecomposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartIdealMembership
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafOfHomogeneousIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafEqKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GenericLinearFormRegular
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GenericLinearFormHyperplaneSection
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def awayMk {n : ℕ} (k : Type) [Field k] (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k)
    (hF : F.IsHomogeneous d) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) :=
  HomogeneousLocalization.mk
    { deg := d
      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
      den_mem := ⟨d, rfl⟩ }

theorem val_awayMk {n : ℕ} (k : Type) [Field k] (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k)
    (hF : F.IsHomogeneous d) :
    (awayMk k i d F hF).val = Localization.mk F (⟨MvPolynomial.X i ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k)) := by
  rw [awayMk, HomogeneousLocalization.val_mk]

theorem awayMk_mul {n : ℕ} (k : Type) [Field k] (i : Fin (n + 1)) (d d' : ℕ) (F F' : MvPolynomial (Fin (n + 1)) k)
    (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d') :
    awayMk k i d F hF * awayMk k i d' F' hF' = awayMk k i (d + d') (F * F') (hF.mul hF') := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, val_awayMk, val_awayMk, val_awayMk, Localization.mk_mul, Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp only [Submonoid.coe_mul]; ring)

theorem awayMk_X_pow_mul {n : ℕ} (k : Type) [Field k] (i : Fin (n + 1)) (N d : ℕ) (F : MvPolynomial (Fin (n + 1)) k)
    (hF : F.IsHomogeneous d) :
    awayMk k i (N + d) (MvPolynomial.X i ^ N * F) ((MvPolynomial.isHomogeneous_X_pow i N).mul hF) = awayMk k i d F hF := by
  apply HomogeneousLocalization.val_injective
  rw [val_awayMk, val_awayMk, Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp only; ring)

theorem solution
    (n m : ℕ) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (a : Fin (n + 1) → k)
    (hnzd : ∀ e : ℕ, m ≤ e → ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsHomogeneous e →
      (∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j) * f ∈ J → f ∈ J) :
    ∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
        (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := 1
                num := ⟨(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j), (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                  (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j)⟩
                den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0 := by
  classical
  intro i t ht
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k with h𝒜
  have hXi : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) ∈ 𝒜 1 := ProjSpace.X_mem_one k n i
  have isAffineOpen_coverInter : IsAffineOpen (Proj.basicOpen 𝒜 (MvPolynomial.X i)) := Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X i) hXi one_pos
  set ℓ : MvPolynomial (Fin (n + 1)) k := ∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j with hℓ
  have hℓhom : ℓ.IsHomogeneous 1 := by
    rw [hℓ]; exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j

  have hZ' : ∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
      (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen 𝒜 (MvPolynomial.X i))) (Proj.awayToSection 𝒜 (MvPolynomial.X i) (awayMk k i d F hF)) = 0) :=
    hZ
  have ht' : (ιk.app (Proj.basicOpen 𝒜 (MvPolynomial.X i))) (Proj.awayToSection 𝒜 (MvPolynomial.X i) (awayMk k i 1 ℓ hℓhom)) * t = 0 := ht
  clear hZ ht

  obtain ⟨s, rfl⟩ := ιk.app_surjective (Proj.basicOpen 𝒜 (MvPolynomial.X i)) isAffineOpen_coverInter t
  obtain ⟨z, rfl⟩ : ∃ z, Proj.awayToSection 𝒜 (MvPolynomial.X i) z = s := by
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X i) hXi one_pos).hom).2 s
    exact ⟨z, hz⟩
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
  obtain ⟨j, hj⟩ := c.den_mem
  have hj' : MvPolynomial.X i ^ j = (c.den : MvPolynomial (Fin (n + 1)) k) := hj
  have hdeg : j = c.deg :=
    DirectSum.degree_eq_of_mem_mem 𝒜 ((MvPolynomial.mem_homogeneousSubmodule j _).2 (MvPolynomial.isHomogeneous_X_pow i j))
      (hj' ▸ c.den.2) (pow_ne_zero j (MvPolynomial.X_ne_zero i))
  subst hdeg
  have hHe : (c.num : MvPolynomial (Fin (n + 1)) k).IsHomogeneous c.deg := (MvPolynomial.mem_homogeneousSubmodule c.deg _).1 c.num.2
  have ez : HomogeneousLocalization.mk c = awayMk k i c.deg (c.num : MvPolynomial (Fin (n + 1)) k) hHe := by
    apply HomogeneousLocalization.val_injective
    rw [val_awayMk, HomogeneousLocalization.val_mk]
    congr 1
    exact Subtype.ext hj'.symm
  rw [ez] at ht' ⊢

  rw [← map_mul, ← map_mul, awayMk_mul] at ht'
  have hmem : Proj.awayToSection 𝒜 (MvPolynomial.X i) (awayMk k i (1 + c.deg) (ℓ * (c.num : MvPolynomial (Fin (n + 1)) k)) (hℓhom.mul hHe)) ∈
      ιk.ker.ideal ⟨Proj.basicOpen 𝒜 (MvPolynomial.X i), isAffineOpen_coverInter⟩ := by
    rw [Scheme.Hom.ker_apply]
    exact ht'

  obtain ⟨N, hNm, hN⟩ := AlgebraicGeometry.ProjSpace.exists_forall_awayToSection_mk_X_pow_mul_mem_ideal_of_mem_ideal n k ιk.ker i (1 + c.deg)
    (ℓ * (c.num : MvPolynomial (Fin (n + 1)) k)) (hℓhom.mul hHe) hmem m

  have hJ1 : MvPolynomial.X i ^ N * (ℓ * (c.num : MvPolynomial (Fin (n + 1)) k)) ∈ J := by
    refine (hZ' (N + (1 + c.deg)) (by omega) _ ((MvPolynomial.isHomogeneous_X_pow i N).mul (hℓhom.mul hHe))).2 fun j' => ?_
    have := hN j'
    rw [Scheme.Hom.ker_apply] at this
    exact this

  have hJ2 : MvPolynomial.X i ^ N * (c.num : MvPolynomial (Fin (n + 1)) k) ∈ J := by
    apply hnzd (N + c.deg) (by omega) _ ((MvPolynomial.isHomogeneous_X_pow i N).mul hHe)
    have : ℓ * (MvPolynomial.X i ^ N * (c.num : MvPolynomial (Fin (n + 1)) k)) = MvPolynomial.X i ^ N * (ℓ * (c.num : MvPolynomial (Fin (n + 1)) k)) := by ring
    rw [this]; exact hJ1

  have h0 := (hZ' (N + c.deg) (by omega) _ ((MvPolynomial.isHomogeneous_X_pow i N).mul hHe)).1 hJ2 i
  rw [awayMk_X_pow_mul] at h0
  exact h0
end S_AlgebraicGeometry_ProjSpace_app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp
    (n m : ℕ) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (a : Fin (n + 1) → k)
    (hnzd : ∀ e : ℕ, m ≤ e → ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsHomogeneous e →
      (∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j) * f ∈ J → f ∈ J) :
    ∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
        (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := 1
                num := ⟨(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j), (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                  (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j)⟩
                den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp.solution
end
section
namespace FermatProofs.S_MvPolynomial_finrank_piece_span_sup_linearForm_eq_macaulayPow_and_lt

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (a : Fin (n + 1) → k)
    (hgrowth : Module.finrank k (piece (J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)}) (m + 1)) =
      Nat.macaulayPow m (Module.finrank k (piece (J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)}) m)))
    (hsum : Nat.macaulayPow m (Module.finrank k (piece (J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)}) m)) +
        Module.finrank k (piece J m) = Nat.macaulayPow m (Module.finrank k (piece J m))) :
    let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
      Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
    Module.finrank k (piece J' (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J' m)) ∧
    (0 < Module.finrank k (piece J m) → Module.finrank k (piece J' m) < Module.finrank k (piece J m)) := by
  classical
  intro J'
  set ℓ : MvPolynomial (Fin (n + 1)) k := ∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j with hℓ
  have hℓhom : ℓ.IsHomogeneous 1 := by
    rw [hℓ]; exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j

  obtain ⟨s, hs, rfl⟩ := hJ
  have hJle : Ideal.span s ≤ J' := by
    refine Ideal.span_le.2 fun t ht => Ideal.subset_span ⟨?_, hs t ht⟩
    exact Ideal.mem_sup_left (Ideal.subset_span ht)
  have hJ'le : J' ≤ Ideal.span s ⊔ Ideal.span {ℓ} := Ideal.span_le.2 fun f hf => hf.1

  have hJ'hom : J'.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    Ideal.homogeneous_span _ _ fun f hf => ⟨m, (MvPolynomial.mem_homogeneousSubmodule m f).2 hf.2⟩
  have hJ'comp : ∀ f ∈ J', ∀ i : ℕ, MvPolynomial.homogeneousComponent i f ∈ J' := by
    intro f hf i
    have := hJ'hom i hf
    rwa [← MvPolynomial.decomposition.decompose'_apply]

  have hmonoℓ : ∀ (c : MvPolynomial (Fin (n + 1)) k), c.IsHomogeneous m → c * ℓ ∈ J' := by
    intro c hc
    rw [c.as_sum, Finset.sum_mul]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdeg : d.degree = m := by
      rw [Finsupp.degree_eq_weight_one]; exact hc (MvPolynomial.mem_support_iff.1 hd)
    have hd0 : d ≠ 0 := fun h0 => by rw [h0, map_zero] at hdeg; omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd0
    have hi' : 1 ≤ d i := Nat.one_le_iff_ne_zero.2 (by simpa using hi)
    have hsplit : d = Finsupp.single i 1 + (d - Finsupp.single i 1) := by
      ext j
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have hdeg' : (d - Finsupp.single i 1).degree + 1 = m := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single] at this
      omega
    have hprod : (d.prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e) =
        MvPolynomial.X i * (d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), Finsupp.prod_single_index (by simp), pow_one]
    have hrest : (((d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e) * ℓ) ∈ J' := by
      refine Ideal.subset_span ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩), ?_⟩
      have hmono : ((d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e).IsHomogeneous (m - 1) := by
        have e1 : MvPolynomial.monomial (d - Finsupp.single i 1) (1 : k) =
            (d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
        rw [← e1]
        exact MvPolynomial.isHomogeneous_monomial _ (by omega)
      have := hmono.mul hℓhom
      rwa [Nat.sub_add_cancel hm] at this
    rw [MvPolynomial.monomial_eq, hprod]
    have e2 : MvPolynomial.C (MvPolynomial.coeff d c) * ((MvPolynomial.X i) * ((d - Finsupp.single i 1).prod fun j e =>
        (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e)) * ℓ =
        (MvPolynomial.C (MvPolynomial.coeff d c) * MvPolynomial.X i) *
          ((((d - Finsupp.single i 1).prod fun j e => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ^ e)) * ℓ) := by ring
    rw [e2]
    exact Ideal.mul_mem_left _ _ hrest

  have hcomp : ∀ c : MvPolynomial (Fin (n + 1)) k,
      MvPolynomial.homogeneousComponent (m + 1) (c * ℓ) = MvPolynomial.homogeneousComponent m c * ℓ := by
    intro c
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent c, Finset.sum_mul]
    rw [map_sum]
    have hterm : ∀ e : ℕ, MvPolynomial.homogeneousComponent (m + 1) (MvPolynomial.homogeneousComponent e c * ℓ) =
        if e = m then MvPolynomial.homogeneousComponent m c * ℓ else 0 := by
      intro e
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 ((MvPolynomial.homogeneousComponent_isHomogeneous e c).mul hℓhom))]
      by_cases he : e = m
      · subst he; simp
      · rw [if_neg (by omega), if_neg he]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hlt
    · rfl
    · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

  have hm1 : ∀ F : MvPolynomial (Fin (n + 1)) k, F.IsHomogeneous (m + 1) → F ∈ Ideal.span s ⊔ Ideal.span {ℓ} → F ∈ J' := by
    intro F hF hmem
    obtain ⟨j, hj, r, hr, rfl⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    have e := MvPolynomial.homogeneousComponent_of_mem (m := m + 1) ((MvPolynomial.mem_homogeneousSubmodule (m + 1) _).2 hF)
    rw [if_pos rfl] at e
    rw [← e, map_add, hcomp]
    exact Ideal.add_mem _ (hJ'comp j (hJle hj) (m + 1)) (hmonoℓ _ (MvPolynomial.homogeneousComponent_isHomogeneous m c))

  have exists_opens_agree_mem : ∀ d, (∀ F : MvPolynomial (Fin (n + 1)) k, F.IsHomogeneous d → (F ∈ J' ↔ F ∈ Ideal.span s ⊔ Ideal.span {ℓ})) →
      Module.finrank k (piece J' d) = Module.finrank k (piece (Ideal.span s ⊔ Ideal.span {ℓ}) d) := by
    intro d h
    apply LinearEquiv.finrank_eq
    apply Submodule.quotEquivOfEq
    ext ⟨F, hF⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem]
    exact h F ((MvPolynomial.mem_homogeneousSubmodule d F).1 hF)
  have hm_iff : ∀ F : MvPolynomial (Fin (n + 1)) k, F.IsHomogeneous m → (F ∈ J' ↔ F ∈ Ideal.span s ⊔ Ideal.span {ℓ}) :=
    fun F hF => ⟨fun h => hJ'le h, fun h => Ideal.subset_span ⟨h, hF⟩⟩
  have hm1_iff : ∀ F : MvPolynomial (Fin (n + 1)) k, F.IsHomogeneous (m + 1) → (F ∈ J' ↔ F ∈ Ideal.span s ⊔ Ideal.span {ℓ}) :=
    fun F hF => ⟨fun h => hJ'le h, fun h => hm1 F hF h⟩
  have hfm := exists_opens_agree_mem m hm_iff
  have hfm1 := exists_opens_agree_mem (m + 1) hm1_iff
  refine ⟨by rw [hfm, hfm1]; exact hgrowth, fun hpos => ?_⟩
  rw [hfm]
  by_contra hge
  push Not at hge
  have hmono : Nat.macaulayPow m (Module.finrank k (piece (Ideal.span s) m)) ≤
      Nat.macaulayPow m (Module.finrank k (piece (Ideal.span s ⊔ Ideal.span {ℓ}) m)) := by
    rcases hge.eq_or_lt with h | h
    · rw [h]
    · exact (Nat.macaulayPow_lt_macaulayPow_of_lt hm h).le
  omega
end S_MvPolynomial_finrank_piece_span_sup_linearForm_eq_macaulayPow_and_lt
end FermatProofs
end
section

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor

theorem MvPolynomial.finrank_piece_span_sup_linearForm_eq_macaulayPow_and_lt
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (a : Fin (n + 1) → k)
    (hgrowth : Module.finrank k (piece (J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)}) (m + 1)) =
      Nat.macaulayPow m (Module.finrank k (piece (J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)}) m)))
    (hsum : Nat.macaulayPow m (Module.finrank k (piece (J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)}) m)) +
        Module.finrank k (piece J m) = Nat.macaulayPow m (Module.finrank k (piece J m))) :
    let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
      Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
    Module.finrank k (piece J' (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J' m)) ∧
    (0 < Module.finrank k (piece J m) → Module.finrank k (piece J' m) < Module.finrank k (piece J m)) := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_finrank_piece_span_sup_linearForm_eq_macaulayPow_and_lt.solution
end
section
namespace FermatProofs.S_MvPolynomial_mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor

namespace HomogeneousIdealSaturation

def top (d a : ℕ) : ℕ := Nat.findGreatest (fun k => k.choose (d + 1) ≤ a) (a + d + 1)
def rem (d a : ℕ) : ℕ := a - (top d a).choose (d + 1)

theorem macaulayPow_zero (a : ℕ) : Nat.macaulayPow 0 a = 0 := by simp [Nat.macaulayPow]

theorem macaulayPow_succ (d a : ℕ) :
    Nat.macaulayPow (d + 1) a = (top d a + 1).choose (d + 2) + Nat.macaulayPow d (rem d a) := by
  rw [Nat.macaulayPow]; rfl

theorem sub_le_choose (d : ℕ) : ∀ k : ℕ, k - d ≤ k.choose (d + 1)
  | 0 => by simp
  | k + 1 => by
      rw [Nat.choose_succ_succ']
      have ih := sub_le_choose d k
      rcases lt_or_ge k d with h | h
      · have : k + 1 - d = 0 := by omega
        omega
      · have hpos : 1 ≤ k.choose d := Nat.choose_pos h
        omega

theorem choose_top_le (d a : ℕ) : (top d a).choose (d + 1) ≤ a :=
  Nat.findGreatest_spec (P := fun k => k.choose (d + 1) ≤ a) (Nat.zero_le _) (by simp)

theorem lt_choose_of_top_lt (d a : ℕ) {k : ℕ} (hk : top d a < k) : a < k.choose (d + 1) := by
  rcases le_or_gt k (a + d + 1) with h | h
  · have := Nat.findGreatest_is_greatest (P := fun k => k.choose (d + 1) ≤ a) hk h
    simpa using this
  · have := sub_le_choose d k
    omega

theorem lt_choose_top_succ (d a : ℕ) : a < (top d a + 1).choose (d + 1) :=
  lt_choose_of_top_lt d a (Nat.lt_succ_self _)

theorem le_top_of_choose_le (d a k : ℕ) (h : k.choose (d + 1) ≤ a) : k ≤ top d a := by
  by_contra h'
  push Not at h'
  have := lt_choose_of_top_lt d a h'
  omega

theorem top_lt_of_lt_choose (d a k : ℕ) (h : a < k.choose (d + 1)) : top d a < k := by
  by_contra h'
  push Not at h'
  have : k.choose (d + 1) ≤ (top d a).choose (d + 1) := Nat.choose_le_choose _ h'
  have := choose_top_le d a
  omega

theorem d_le_top (d a : ℕ) : d ≤ top d a := le_top_of_choose_le d a d (by simp)

theorem rem_add_choose (d a : ℕ) : rem d a + (top d a).choose (d + 1) = a := by
  unfold rem; have := choose_top_le d a; omega

theorem rem_lt (d a : ℕ) : rem d a < (top d a).choose d := by
  have h := lt_choose_top_succ d a
  rw [Nat.choose_succ_succ'] at h
  unfold rem; have := choose_top_le d a; omega

theorem top_zero_left (a : ℕ) : top 0 a = a := by
  apply le_antisymm
  · have := choose_top_le 0 a; simpa using this
  · exact le_top_of_choose_le 0 a a (by simp)

theorem rem_zero_left (a : ℕ) : rem 0 a = 0 := by simp [rem, top_zero_left]

theorem top_zero_right (d : ℕ) : top d 0 = d := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have h1 : (d + 1).choose (d + 1) ≤ (top d 0).choose (d + 1) := Nat.choose_le_choose _ h
    have h2 := choose_top_le d 0
    simp at h1; omega
  · exact d_le_top d 0

theorem rem_zero_right (d : ℕ) : rem d 0 = 0 := by simp [rem]

theorem macaulayPow_zero_right : ∀ d : ℕ, Nat.macaulayPow d 0 = 0
  | 0 => macaulayPow_zero 0
  | d + 1 => by
      rw [macaulayPow_succ, top_zero_right, rem_zero_right, macaulayPow_zero_right d,
        Nat.choose_eq_zero_of_lt (by omega)]

theorem macaulayPow_lt_choose : ∀ (d m r : ℕ), r < m.choose d →
    Nat.macaulayPow d r < (m + 1).choose (d + 1)
  | 0, m, r, _ => by simp [macaulayPow_zero]
  | d + 1, m, r, h => by
      rw [macaulayPow_succ]
      show _ < (m + 1).choose (d + 2)
      have hK : top d r < m := top_lt_of_lt_choose d r m h
      have hrem : Nat.macaulayPow d (rem d r) < (top d r + 1).choose (d + 1) :=
        macaulayPow_lt_choose d (top d r) (rem d r) (rem_lt d r)
      have h1 : (top d r + 1).choose (d + 2) + (top d r + 1).choose (d + 1) =
          (top d r + 2).choose (d + 2) := by
        rw [Nat.choose_succ_succ' (top d r + 1) (d + 1), add_comm]
      have h2 : (top d r + 2).choose (d + 2) ≤ (m + 1).choose (d + 2) :=
        Nat.choose_le_choose _ (by omega)
      omega

theorem macaulayPow_mono : ∀ (d : ℕ) {a b : ℕ}, a ≤ b → Nat.macaulayPow d a ≤ Nat.macaulayPow d b
  | 0, a, b, _ => by simp [macaulayPow_zero]
  | d + 1, a, b, h => by
      have ht : top d a ≤ top d b := le_top_of_choose_le d b _ ((choose_top_le d a).trans h)
      rcases ht.eq_or_lt with ht | ht
      · rw [macaulayPow_succ, macaulayPow_succ, ht]
        have hr : rem d a ≤ rem d b := by
          have ha := rem_add_choose d a; have hb := rem_add_choose d b; rw [ht] at ha; omega
        have := macaulayPow_mono d hr
        omega
      · have h1 : Nat.macaulayPow (d + 1) a < (top d a + 1 + 1).choose (d + 1 + 1) :=
          macaulayPow_lt_choose (d + 1) (top d a + 1) a (lt_choose_top_succ d a)
        have h2 : (top d a + 1 + 1).choose (d + 1 + 1) ≤ (top d b + 1).choose (d + 1 + 1) :=
          Nat.choose_le_choose _ (by omega)
        have h3 : (top d b + 1).choose (d + 1 + 1) ≤ Nat.macaulayPow (d + 1) b := by
          rw [macaulayPow_succ]; exact Nat.le_add_right _ _
        omega

variable (n : ℕ)

noncomputable def Mon (e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  ((Finsupp.finite_of_degree_le (σ := Fin (n + 1)) e).subset
    (fun m (hm : m ∈ {m : Fin (n + 1) →₀ ℕ | m.degree = e}) => le_of_eq hm)).toFinset

@[scoped simp] theorem mem_Mon (e : ℕ) (m : Fin (n + 1) →₀ ℕ) : m ∈ Mon n e ↔ m.degree = e := by
  simp [Mon]

noncomputable def MonW (w e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Mon n e).filter (fun m => ∀ i : Fin (n + 1), w ≤ (i : ℕ) → m i = 0)

theorem mem_MonW (w e : ℕ) (m : Fin (n + 1) →₀ ℕ) :
    m ∈ MonW n w e ↔ m.degree = e ∧ ∀ i : Fin (n + 1), w ≤ (i : ℕ) → m i = 0 := by
  simp [MonW]

theorem MonW_mono {w w' : ℕ} (h : w ≤ w') (e : ℕ) : MonW n w e ⊆ MonW n w' e := by
  intro m hm
  rw [mem_MonW] at hm ⊢
  exact ⟨hm.1, fun i hi => hm.2 i (h.trans hi)⟩

theorem MonW_of_le {w : ℕ} (h : n + 1 ≤ w) (e : ℕ) : MonW n w e = Mon n e := by
  ext m
  simp only [mem_MonW, mem_Mon, and_iff_left_iff_imp]
  intro _ i hi
  exact absurd (lt_of_lt_of_le i.2 (h.trans hi)) (lt_irrefl _)

noncomputable def var (j : ℕ) (h : j < n + 1) : Fin (n + 1) →₀ ℕ := Finsupp.single ⟨j, h⟩ 1

@[scoped simp] theorem var_apply (j : ℕ) (h : j < n + 1) (i : Fin (n + 1)) :
    var n j h i = if (i : ℕ) = j then 1 else 0 := by
  simp only [var, Finsupp.single_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

@[scoped simp] theorem degree_var (j : ℕ) (h : j < n + 1) : (var n j h).degree = 1 := by
  simp [var]

noncomputable def shift (j : ℕ) (B : Finset (Fin (n + 1) →₀ ℕ)) : Finset (Fin (n + 1) →₀ ℕ) :=
  if h : j < n + 1 then B.map (addRightEmbedding (var n j h)) else ∅

theorem shift_of_le {j : ℕ} (h : n + 1 ≤ j) (B : Finset (Fin (n + 1) →₀ ℕ)) : shift n j B = ∅ := by
  simp [shift, not_lt.mpr h]

theorem mem_shift {j : ℕ} (h : j < n + 1) (B : Finset (Fin (n + 1) →₀ ℕ)) (u : Fin (n + 1) →₀ ℕ) :
    u ∈ shift n j B ↔ ∃ b ∈ B, b + var n j h = u := by
  simp [shift, h]

theorem card_shift {j : ℕ} (h : j < n + 1) (B : Finset (Fin (n + 1) →₀ ℕ)) :
    (shift n j B).card = B.card := by
  simp [shift, h]

@[scoped simp] theorem shift_empty (j : ℕ) : shift n j (∅ : Finset (Fin (n + 1) →₀ ℕ)) = ∅ := by
  unfold shift; split_ifs <;> simp

theorem shift_mono (j : ℕ) {B B' : Finset (Fin (n + 1) →₀ ℕ)} (hB : B ⊆ B') :
    shift n j B ⊆ shift n j B' := by
  unfold shift; split_ifs
  · exact Finset.map_subset_map.mpr hB
  · exact Finset.Subset.refl _

theorem sub_var_add_var {j : ℕ} (h : j < n + 1) (u : Fin (n + 1) →₀ ℕ) (hu : 1 ≤ u ⟨j, h⟩) :
    u - var n j h + var n j h = u := by
  unfold var
  exact Finsupp.sub_add_single_one_cancel (by omega)

theorem add_var_sub_var {j : ℕ} (h : j < n + 1) (b : Fin (n + 1) →₀ ℕ) :
    b + var n j h - var n j h = b := by
  simp

theorem mem_shift_iff {j : ℕ} (h : j < n + 1) (B : Finset (Fin (n + 1) →₀ ℕ))
    (u : Fin (n + 1) →₀ ℕ) :
    u ∈ shift n j B ↔ 1 ≤ u ⟨j, h⟩ ∧ u - var n j h ∈ B := by
  rw [mem_shift n h]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨?_, by simpa using hb⟩
    simp [var]
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, sub_var_add_var n h u h1⟩

theorem degree_sub_var {j : ℕ} (h : j < n + 1) (u : Fin (n + 1) →₀ ℕ) (hu : 1 ≤ u ⟨j, h⟩) :
    (u - var n j h).degree + 1 = u.degree := by
  conv_rhs => rw [← sub_var_add_var n h u hu]
  rw [map_add, degree_var]

theorem MonW_succ {j : ℕ} (h : j < n + 1) (e : ℕ) :
    MonW n (j + 1) (e + 1) = MonW n j (e + 1) ∪ shift n j (MonW n (j + 1) e) := by
  ext u
  rw [Finset.mem_union, mem_shift_iff n h, mem_MonW, mem_MonW, mem_MonW]
  constructor
  · rintro ⟨hdeg, hsupp⟩
    by_cases huj : u ⟨j, h⟩ = 0
    · refine Or.inl ⟨hdeg, fun i hi => ?_⟩
      rcases hi.eq_or_lt with hij | hij
      · have : i = ⟨j, h⟩ := Fin.ext hij.symm
        rw [this]; exact huj
      · exact hsupp i hij
    · refine Or.inr ⟨by omega, ?_, fun i hi => ?_⟩
      · have := degree_sub_var n h u (by omega)
        omega
      · simp only [Finsupp.coe_tsub, Pi.sub_apply, var_apply]
        rw [hsupp i hi]; simp
  · rintro (⟨hdeg, hsupp⟩ | ⟨h1, hdeg, hsupp⟩)
    · exact ⟨hdeg, fun i hi => hsupp i (by omega)⟩
    · refine ⟨?_, fun i hi => ?_⟩
      · have := degree_sub_var n h u h1
        omega
      · have := hsupp i hi
        simp only [Finsupp.coe_tsub, Pi.sub_apply, var_apply] at this
        have hij : (i : ℕ) ≠ j := by omega
        simpa [hij] using this

theorem disjoint_MonW_shift (j e : ℕ) (B : Finset (Fin (n + 1) →₀ ℕ)) :
    Disjoint (MonW n j e) (shift n j B) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  by_cases h : j < n + 1
  · rw [mem_shift_iff n h] at hu'
    rw [mem_MonW] at hu
    have := hu.2 ⟨j, h⟩ le_rfl
    omega
  · rw [shift_of_le n (not_lt.mp h)] at hu'
    simp at hu'

theorem MonW_zero_succ (e : ℕ) : MonW n 0 (e + 1) = ∅ := by
  ext u
  simp only [mem_MonW, Finset.notMem_empty, iff_false, not_and]
  intro hdeg hsupp
  have : u = 0 := by
    ext i; exact hsupp i (Nat.zero_le _)
  rw [this, map_zero] at hdeg
  omega

theorem MonW_zero_right (w : ℕ) : MonW n w 0 = {0} := by
  ext u
  simp only [mem_MonW, Finset.mem_singleton, Finsupp.degree_eq_zero_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl; simp

theorem card_MonW : ∀ (w e : ℕ), w ≤ n + 1 → (MonW n w e).card = (w + e - 1).choose e
  | w, 0, _ => by simp [MonW_zero_right]
  | 0, e + 1, _ => by
      rw [MonW_zero_succ, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | w + 1, e + 1, hw => by
      rw [MonW_succ n (by omega), Finset.card_union_of_disjoint (disjoint_MonW_shift n _ _ _),
        card_shift n (by omega), card_MonW w (e + 1) (by omega), card_MonW (w + 1) e hw,
        show w + 1 + (e + 1) - 1 = (w + e) + 1 by omega, Nat.choose_succ_succ',
        show w + (e + 1) - 1 = w + e by omega, show w + 1 + e - 1 = w + e by omega, add_comm]

theorem card_Mon (e : ℕ) : (Mon n e).card = (n + e).choose n := by
  rw [← MonW_of_le n le_rfl, card_MonW n (n + 1) e le_rfl, show n + 1 + e - 1 = n + e by omega,
    Nat.choose_symm_add]

theorem degree_eq_of_mem_support (K : Type) [Field K] {e : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p.IsHomogeneous e) {m : Fin (n + 1) →₀ ℕ} (hm : m ∈ p.support) : m.degree = e := by
  have h : p ∈ homogeneousSubmodule (Fin (n + 1)) K e := hp
  rw [homogeneousSubmodule_eq_finsupp_supported] at h
  exact h hm

theorem finrank_piece_eq_card (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ)
    (D : Finset (Fin (n + 1) →₀ ℕ)) (hD : ∀ m ∈ D, m.degree = e)
    (hJ : ∀ p : MvPolynomial (Fin (n + 1)) K, p.IsHomogeneous e →
      (p ∈ J ↔ ∀ m ∈ D, coeff m p = 0)) :
    Module.finrank K (piece J e) = D.card := by
  classical
  set V := homogeneousSubmodule (Fin (n + 1)) K e with hV

  let φ : ↥V →ₗ[K] (↥D → K) :=
    { toFun := fun p m => coeff m.1 p.1
      map_add' := fun p q => by ext m; simp
      map_smul' := fun c p => by ext m; simp [coeff_smul] }
  have hφ : ∀ (p : ↥V) (m : ↥D), φ p m = coeff m.1 p.1 := fun _ _ => rfl

  have hker : LinearMap.ker φ = Submodule.comap V.subtype (J.restrictScalars K) := by
    ext p
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.subtype_apply,
      hJ p.1 p.2, funext_iff]
    constructor
    · intro h m hm; exact h ⟨m, hm⟩
    · intro h m; exact h m.1 m.2

  have hsurj : Function.Surjective φ := by
    intro f
    let q : MvPolynomial (Fin (n + 1)) K := ∑ m : ↥D, f m • monomial m.1 (1 : K)
    have hq : q ∈ V :=
      Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (isHomogeneous_monomial _ (hD m.1 m.2))
    refine ⟨⟨q, hq⟩, funext fun m' => ?_⟩
    rw [hφ]
    simp only [q, coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single m']
    · simp
    · intro m _ hm
      rw [if_neg]
      exact fun h => hm (Subtype.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have e₁ : piece J e ≃ₗ[K] (↥D → K) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)
  rw [e₁.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem macaulayPow_one (a : ℕ) : Nat.macaulayPow 1 a = (a + 1).choose 2 := by
  rw [macaulayPow_succ, top_zero_left, rem_zero_left, macaulayPow_zero]; rfl

theorem macaulayPow_lt_succ : ∀ (d a : ℕ), Nat.macaulayPow (d + 1) a < Nat.macaulayPow (d + 1) (a + 1)
  | 0, a => by
      rw [macaulayPow_one, macaulayPow_one]
      have h2 : (a + 1 + 1).choose 2 = (a + 1) + (a + 1).choose 2 := by
        have h := Nat.choose_succ_succ' (a + 1) 1
        rw [Nat.choose_one_right] at h
        exact h
      omega
  | d + 1, a => by
      have hT : top (d + 1) a ≤ top (d + 1) (a + 1) :=
        le_top_of_choose_le _ _ _ ((choose_top_le (d + 1) a).trans (Nat.le_succ a))
      rcases hT.eq_or_lt with hT | hT
      · rw [macaulayPow_succ (d + 1) a, macaulayPow_succ (d + 1) (a + 1), hT]
        have hr : rem (d + 1) (a + 1) = rem (d + 1) a + 1 := by
          have h1 := rem_add_choose (d + 1) a
          have h2 := rem_add_choose (d + 1) (a + 1)
          rw [hT] at h1
          omega
        rw [hr]
        have := macaulayPow_lt_succ d (rem (d + 1) a)
        omega
      · have h1 : Nat.macaulayPow (d + 1 + 1) a < (top (d + 1) a + 1 + 1).choose (d + 1 + 1 + 1) :=
          macaulayPow_lt_choose (d + 1 + 1) (top (d + 1) a + 1) a (lt_choose_top_succ (d + 1) a)
        have h2 : (top (d + 1) a + 1 + 1).choose (d + 1 + 1 + 1) ≤
            (top (d + 1) (a + 1) + 1).choose (d + 1 + 1 + 1) := Nat.choose_le_choose _ (by omega)
        have h3 : (top (d + 1) (a + 1) + 1).choose (d + 1 + 1 + 1) ≤ Nat.macaulayPow (d + 1 + 1) (a + 1) := by
          rw [macaulayPow_succ]; exact Nat.le_add_right _ _
        omega

theorem macaulayPow_strictMono (d : ℕ) : StrictMono (Nat.macaulayPow (d + 1)) :=
  strictMono_nat_of_lt_succ fun a => macaulayPow_lt_succ d a

theorem le_of_macaulayPow_le (d : ℕ) {a b : ℕ} (h : Nat.macaulayPow (d + 1) a ≤ Nat.macaulayPow (d + 1) b) :
    a ≤ b :=
  (macaulayPow_strictMono d).le_iff_le.mp h

theorem top_eq_of' (d a k : ℕ) (h₁ : k.choose (d + 1) ≤ a) (h₂ : a < (k + 1).choose (d + 1)) :
    top d a = k :=
  le_antisymm (Nat.lt_succ_iff.1 (top_lt_of_lt_choose d a (k + 1) h₂)) (le_top_of_choose_le d a k h₁)

theorem macaulayPow_choose (δ : ℕ) :
    Nat.macaulayPow (δ + 1) ((n + (δ + 1)).choose n) = (n + (δ + 2)).choose n := by
  have ha : (n + (δ + 1)).choose n = (n + (δ + 1)).choose (δ + 1) := Nat.choose_symm_add
  have ht : top δ ((n + (δ + 1)).choose n) = n + (δ + 1) := by
    refine top_eq_of' δ _ (n + (δ + 1)) (by rw [ha]) ?_
    rw [ha, Nat.choose_succ_succ' (n + (δ + 1)) δ]
    have : 0 < (n + (δ + 1)).choose δ := Nat.choose_pos (by omega)
    omega
  have hr : rem δ ((n + (δ + 1)).choose n) = 0 := by
    rw [rem, ht, ha, Nat.sub_self]
  rw [macaulayPow_succ, ht, hr, macaulayPow_zero_right, add_zero,
    show n + (δ + 1) + 1 = n + (δ + 2) by omega]
  exact Nat.choose_symm_add.symm

theorem finrank_piece_le (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) :
    Module.finrank K (piece J e) ≤ (n + e).choose n := by
  classical
  have h0 : Module.finrank K (piece (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) e) = (Mon n e).card := by
    refine finrank_piece_eq_card n K ⊥ e (Mon n e) (fun m hm => (mem_Mon n e m).1 hm) fun p hp => ?_
    rw [Ideal.mem_bot]
    constructor
    · rintro rfl m _; exact CompatibilityTheory.MvPolynomial.coeff_zero m
    · intro h
      ext m
      rw [CompatibilityTheory.MvPolynomial.coeff_zero]
      by_cases hm : m ∈ p.support
      · exact h m ((mem_Mon n e m).2 (degree_eq_of_mem_support n K hp hm))
      · exact CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm
  rw [card_Mon] at h0

  let V := homogeneousSubmodule (Fin (n + 1)) K e
  have hbot : Submodule.comap V.subtype ((⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)).restrictScalars K) = ⊥ := by
    rw [Submodule.restrictScalars_bot, Submodule.comap_bot, Submodule.ker_subtype]
  let e₀ : piece (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) e ≃ₗ[K] ↥V := Submodule.quotEquivOfEqBot _ hbot
  have hV : Module.finrank K ↥V = (n + e).choose n := by rw [← e₀.finrank_eq, h0]
  haveI : Module.Finite K ↥V :=
    Module.finite_of_finrank_pos (by rw [hV]; exact Nat.choose_pos (by omega))
  rw [← hV]
  exact Submodule.finrank_quotient_le _

attribute [local instance] MvPolynomial.gradedAlgebra in

theorem homogeneousComponent_mem_of_span (K : Type) [Field K] (d : ℕ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous d) ∧ J = Ideal.span s) :
    ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J := by
  obtain ⟨s, hs, rfl⟩ := hJ
  have hhom : (Ideal.span s).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) :=
    Ideal.homogeneous_span _ _ fun p hp => ⟨d, (mem_homogeneousSubmodule d p).2 (hs p hp)⟩
  intro p hp i
  have := hhom i hp
  rwa [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply] at this

section Sat

variable (K : Type) [Field K]

local notation "𝒮" => MvPolynomial (Fin (n + 1)) K
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

attribute [local instance] MvPolynomial.gradedAlgebra

theorem hc_eq (p : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    homogeneousComponent k p = (DirectSum.decompose 𝒜 p k : MvPolynomial (Fin (n + 1)) K) := by
  rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply]

theorem hc_mul_left {a b : MvPolynomial (Fin (n + 1)) K} {i : ℕ} (ha : a.IsHomogeneous i) (j : ℕ) :
    homogeneousComponent (i + j) (a * b) = a * homogeneousComponent j b := by
  rw [hc_eq, hc_eq]
  exact DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := b) ((mem_homogeneousSubmodule i a).2 ha)

theorem hc_mul_right {a b : MvPolynomial (Fin (n + 1)) K} {j : ℕ} (hb : b.IsHomogeneous j) (e : ℕ) :
    homogeneousComponent e (a * b) = if j ≤ e then homogeneousComponent (e - j) a * b else 0 := by
  classical
  rw [hc_eq, hc_eq]
  convert DirectSum.coe_decompose_mul_of_right_mem 𝒜 (a := a) e ((mem_homogeneousSubmodule j b).2 hb) using 2

noncomputable def sat (J : Ideal (MvPolynomial (Fin (n + 1)) K)) : Ideal (MvPolynomial (Fin (n + 1)) K) where
  carrier := {G | ∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * G ∈ J}
  zero_mem' := fun i => ⟨0, by rw [mul_zero]; exact J.zero_mem⟩
  add_mem' := fun {a b} ha hb i => by
    obtain ⟨N, hN⟩ := ha i
    obtain ⟨M, hM⟩ := hb i
    refine ⟨N + M, ?_⟩
    rw [mul_add]
    refine J.add_mem ?_ ?_
    · rw [pow_add, mul_comm (X i ^ N), mul_assoc]; exact J.mul_mem_left _ hN
    · rw [pow_add, mul_assoc]; exact J.mul_mem_left _ hM
  smul_mem' := fun c {a} ha i => by
    obtain ⟨N, hN⟩ := ha i
    exact ⟨N, by rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ hN⟩

theorem mem_sat {J : Ideal (MvPolynomial (Fin (n + 1)) K)} {G : MvPolynomial (Fin (n + 1)) K} :
    G ∈ sat n K J ↔ ∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * G ∈ J := Iff.rfl

theorem le_sat (J : Ideal (MvPolynomial (Fin (n + 1)) K)) : J ≤ sat n K J :=
  fun G hG i => ⟨0, by rw [pow_zero, one_mul]; exact hG⟩

theorem pow_mul_mem_of_le {J : Ideal (MvPolynomial (Fin (n + 1)) K)} {G : MvPolynomial (Fin (n + 1)) K}
    {i : Fin (n + 1)} {N M : ℕ} (h : X i ^ N * G ∈ J) (hNM : N ≤ M) : X i ^ M * G ∈ J := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [pow_add, mul_comm (X i ^ N), mul_assoc]
  exact J.mul_mem_left _ h

theorem sat_homogeneous {J : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hJh : ∀ p ∈ J, ∀ k : ℕ, homogeneousComponent k p ∈ J) :
    ∀ p ∈ sat n K J, ∀ k : ℕ, homogeneousComponent k p ∈ sat n K J := by
  intro p hp k i
  obtain ⟨N, hN⟩ := hp i
  refine ⟨N, ?_⟩
  rw [← hc_mul_left n K (isHomogeneous_X_pow i N)]
  exact hJh _ hN _

noncomputable def IdealDegreePart (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) : Submodule K ↥(𝒜 e) :=
  Submodule.comap (𝒜 e).subtype (I.restrictScalars K)

theorem mem_idealDegreePart {I : Ideal (MvPolynomial (Fin (n + 1)) K)} {e : ℕ} (x : ↥(𝒜 e)) :
    x ∈ IdealDegreePart n K I e ↔ (x : MvPolynomial (Fin (n + 1)) K) ∈ I := Iff.rfl

theorem finite_homog (e : ℕ) : Module.Finite K ↥(𝒜 e) := by
  classical
  have h0 : Module.finrank K (piece (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) e) = (Mon n e).card := by
    refine finrank_piece_eq_card n K ⊥ e (Mon n e) (fun m hm => (mem_Mon n e m).1 hm) fun p hp => ?_
    rw [Ideal.mem_bot]
    constructor
    · rintro rfl m _; exact CompatibilityTheory.MvPolynomial.coeff_zero m
    · intro h
      ext m
      rw [CompatibilityTheory.MvPolynomial.coeff_zero]
      by_cases hm : m ∈ p.support
      · exact h m ((mem_Mon n e m).2 (degree_eq_of_mem_support n K hp hm))
      · exact CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm
  rw [card_Mon] at h0
  have hbot : Submodule.comap (𝒜 e).subtype ((⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)).restrictScalars K) = ⊥ := by
    rw [Submodule.restrictScalars_bot, Submodule.comap_bot, Submodule.ker_subtype]
  let e₀ : piece (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) e ≃ₗ[K] ↥(𝒜 e) := Submodule.quotEquivOfEqBot _ hbot
  exact Module.finite_of_finrank_pos (by rw [← e₀.finrank_eq, h0]; exact Nat.choose_pos (by omega))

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

theorem exists_le_of_degree_ge (N : ℕ) (μ : Fin (n + 1) →₀ ℕ) (h : (n + 1) * N ≤ μ.degree) :
    ∃ i : Fin (n + 1), N ≤ μ i := by
  by_contra hcon
  push Not at hcon
  have hN : 0 < N := by have := hcon 0; omega
  have hsum : μ.degree ≤ (n + 1) * (N - 1) := by
    rw [Finsupp.degree_eq_sum]
    calc ∑ i, μ i ≤ ∑ _i : Fin (n + 1), (N - 1) := Finset.sum_le_sum fun i _ => by have := hcon i; omega
      _ = (n + 1) * (N - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have : (n + 1) * N ≤ (n + 1) * (N - 1) := h.trans hsum
  have := Nat.le_of_mul_le_mul_left this (by omega)
  omega

theorem mul_mem_of_saturated {J : Ideal (MvPolynomial (Fin (n + 1)) K)} (N : ℕ)
    (q : MvPolynomial (Fin (n + 1)) K) (hq : ∀ i : Fin (n + 1), X i ^ N * q ∈ J)
    {k : ℕ} (a : MvPolynomial (Fin (n + 1)) K) (ha : a.IsHomogeneous k) (hk : (n + 1) * N ≤ k) :
    a * q ∈ J := by
  classical
  rw [a.as_sum, Finset.sum_mul]
  refine J.sum_mem fun μ hμ => ?_
  have hdeg : μ.degree = k := degree_eq_of_mem_support n K ha hμ
  obtain ⟨i, hi⟩ := exists_le_of_degree_ge n N μ (hdeg ▸ hk)
  have hμ' : μ = (μ - Finsupp.single i N) + Finsupp.single i N := by
    rw [tsub_add_cancel_of_le]
    exact Finsupp.single_le_iff.2 (by simpa using hi)
  rw [hμ', monomial_add_single, mul_assoc]
  exact J.mul_mem_left _ (hq i)

theorem hc_mul_mem {J : Ideal (MvPolynomial (Fin (n + 1)) K)} (N D : ℕ)
    (t : MvPolynomial (Fin (n + 1)) K) (ht : ∀ (j : ℕ) (i : Fin (n + 1)), X i ^ N * homogeneousComponent j t ∈ J)
    (hD : t.totalDegree ≤ D) (a : MvPolynomial (Fin (n + 1)) K) (e : ℕ) (he : (n + 1) * N + D ≤ e) :
    homogeneousComponent e (a * t) ∈ J := by
  classical
  have hat : a * t = a * ∑ j ∈ Finset.range (t.totalDegree + 1), homogeneousComponent j t := by
    rw [sum_homogeneousComponent]
  rw [hat, Finset.mul_sum, map_sum]
  refine J.sum_mem fun j hj => ?_
  rw [hc_mul_right n K (homogeneousComponent_isHomogeneous j t)]
  split_ifs with hje
  · have hj' : j ≤ D := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hD
    exact mul_mem_of_saturated n K N _ (ht j) _ (homogeneousComponent_isHomogeneous (e - j) a) (by omega)
  · exact J.zero_mem

theorem eventually_mem {J : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hJh : ∀ p ∈ J, ∀ k : ℕ, homogeneousComponent k p ∈ J) :
    ∃ E : ℕ, ∀ e : ℕ, E ≤ e → ∀ G : MvPolynomial (Fin (n + 1)) K, G.IsHomogeneous e → G ∈ sat n K J → G ∈ J := by
  classical

  obtain ⟨T, hT⟩ := (inferInstance : IsNoetherianRing (MvPolynomial (Fin (n + 1)) K)).noetherian (sat n K J)

  let Nf : MvPolynomial (Fin (n + 1)) K → Fin (n + 1) → ℕ := fun t i =>
    if h : t ∈ sat n K J then (h i).choose else 0
  let N : ℕ := T.sup fun t => Finset.univ.sup fun i => Nf t i
  let D : ℕ := T.sup fun t => t.totalDegree
  have hTsat : ∀ t ∈ T, t ∈ sat n K J := fun t ht => by rw [← hT]; exact Submodule.subset_span ht
  have hN : ∀ t ∈ T, ∀ i, X i ^ N * t ∈ J := by
    intro t ht i
    have h1 : Nf t i ≤ N := (Finset.le_sup (f := fun i => Nf t i) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun t => Finset.univ.sup fun i => Nf t i) ht)
    have h2 : X i ^ Nf t i * t ∈ J := by
      simp only [Nf, dif_pos (hTsat t ht)]
      exact ((hTsat t ht) i).choose_spec
    exact pow_mul_mem_of_le n K h2 h1
  have hNc : ∀ t ∈ T, ∀ (j : ℕ) (i : Fin (n + 1)), X i ^ N * homogeneousComponent j t ∈ J := by
    intro t ht j i
    rw [← hc_mul_left n K (isHomogeneous_X_pow i N)]
    exact hJh _ (hN t ht i) _
  refine ⟨(n + 1) * N + D, fun e he G hG hGs => ?_⟩
  rw [← hT] at hGs
  obtain ⟨r, f, g, hsum⟩ := Submodule.mem_span_set'.1 hGs
  have hGe : homogeneousComponent e G = G := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule e G).2 hG), if_pos rfl]
  rw [← hGe, ← hsum, map_sum]
  refine J.sum_mem fun j _ => ?_
  rw [smul_eq_mul]
  exact hc_mul_mem n K N D (g j : MvPolynomial (Fin (n + 1)) K) (hNc _ (g j).2)
    (Finset.le_sup (f := fun t => t.totalDegree) (g j).2) (f j) e he

end Sat

end HomogeneousIdealSaturation
p2m_reactivate "FermatProofs.S_MvPolynomial_mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow.HomogeneousIdealSaturation"

open HomogeneousIdealSaturation in

theorem solution
    (n m : ℕ) (hm : 1 ≤ m) (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m)))
    (d : ℕ) (hd : m ≤ d) (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d)
    (hsat : ∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * F ∈ J) :
    F ∈ J := by
  classical
  have hJh := homogeneousComponent_mem_of_span n K m J hJ
  have hpers := MvPolynomial.forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
    n m hm K J hJ hmax
  have hJ'h := sat_homogeneous n K hJh
  have hle := le_sat n K J

  have step : ∀ e, m ≤ e → Module.finrank K (piece (sat n K J) e) < Module.finrank K (piece J e) →
      Module.finrank K (piece (sat n K J) (e + 1)) < Module.finrank K (piece J (e + 1)) := by
    intro e he hlt
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    calc Module.finrank K (piece (sat n K J) (e' + 1 + 1))
        ≤ Nat.macaulayPow (e' + 1) (Module.finrank K (piece (sat n K J) (e' + 1))) :=
          MvPolynomial.finrank_piece_succ_le_macaulayPow n (e' + 1) (by omega) K (sat n K J) hJ'h
      _ < Nat.macaulayPow (e' + 1) (Module.finrank K (piece J (e' + 1))) := macaulayPow_strictMono e' hlt
      _ = Module.finrank K (piece J (e' + 1 + 1)) := (hpers (e' + 1) he).symm
  have prop : ∀ k : ℕ, Module.finrank K (piece (sat n K J) d) < Module.finrank K (piece J d) →
      Module.finrank K (piece (sat n K J) (d + k)) < Module.finrank K (piece J (d + k)) := by
    intro k hlt
    induction k with
    | zero => exact hlt
    | succ k ih => exact step (d + k) (by omega) ih
  obtain ⟨E, hE⟩ := eventually_mem n K hJh
  have heq : Module.finrank K (piece (sat n K J) d) = Module.finrank K (piece J d) := by
    by_contra hne
    have hlt := lt_of_le_of_ne (finrank_piece_le_of_le n K hle d) hne
    have h3 := prop E hlt
    have hsub : IdealDegreePart n K (sat n K J) (d + E) ≤ IdealDegreePart n K J (d + E) := fun x hx =>
      hE (d + E) (by omega) x.1 ((mem_homogeneousSubmodule _ _).1 x.2) hx
    have h1 := finrank_piece_add n K J (d + E)
    have h2 := finrank_piece_add n K (sat n K J) (d + E)
    haveI := finite_homog n K (d + E)
    have h4 : Module.finrank K (IdealDegreePart n K (sat n K J) (d + E)) ≤ Module.finrank K (IdealDegreePart n K J (d + E)) :=
      Submodule.finrank_mono hsub
    omega
  have hI := idealDegreePart_eq_of_le_of_finrank_eq n K hle d heq
  have hFmem : (⟨F, (mem_homogeneousSubmodule d F).2 hF⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) ∈
      IdealDegreePart n K (sat n K J) d := hsat
  rw [← hI] at hFmem
  exact hFmem
end S_MvPolynomial_mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow
end FermatProofs
end
section

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor

theorem MvPolynomial.mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow
    (n m : ℕ) (hm : 1 ≤ m) (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m)))
    (d : ℕ) (hd : m ≤ d) (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d)
    (hsat : ∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * F ∈ J) :
    F ∈ J := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_mem_span_sup_linearForm_iff_forall_app_eq_zero_of_maximal_growth

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace LinearSectionMaximalGrowth

section ChartIdeal

variable {A : Type} [CommRing A] {n : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

def xpow (i : Fin (n + 1)) (d : ℕ) : ↥(homogeneousSubmodule (Fin (n + 1)) A d) :=
  ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩

def frac (i : Fin (n + 1)) (d : ℕ) (F : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) :=
  HomogeneousLocalization.mk
    { deg := d
      num := F
      den := xpow (A := A) i d
      den_mem := ⟨d, rfl⟩ }

theorem frac_zero (i : Fin (n + 1)) (d : ℕ) : frac (A := A) i d 0 = 0 := by
  apply HomogeneousLocalization.val_injective
  simp only [frac, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero, Submodule.coe_zero]
  exact Localization.mk_zero _

theorem frac_add (i : Fin (n + 1)) (d : ℕ) (F G : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    frac i d (F + G) = frac i d F + frac i d G := by
  apply HomogeneousLocalization.val_injective
  simp only [frac, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_add, Submodule.coe_add]
  rw [Localization.add_mk_self]

theorem frac_mul (i : Fin (n + 1)) (e d : ℕ) (G : ↥(homogeneousSubmodule (Fin (n + 1)) A e))
    (F : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    frac i (e + d) ⟨(G : MvPolynomial (Fin (n + 1)) A) * (F : MvPolynomial (Fin (n + 1)) A),
      SetLike.mul_mem_graded G.2 F.2⟩ = frac i e G * frac i d F := by
  apply HomogeneousLocalization.val_injective
  simp only [frac, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mul]
  rw [Localization.mk_mul]
  congr 1
  ext
  simp [xpow, pow_add]

def comp (d : ℕ) (p : MvPolynomial (Fin (n + 1)) A) : ↥(homogeneousSubmodule (Fin (n + 1)) A d) :=
  ⟨homogeneousComponent d p, homogeneousComponent_mem d p⟩

theorem comp_zero (d : ℕ) : comp (A := A) (n := n) d 0 = 0 := Subtype.ext (by simp [comp])

theorem comp_add (d : ℕ) (p q : MvPolynomial (Fin (n + 1)) A) : comp d (p + q) = comp d p + comp d q :=
  Subtype.ext (by simp [comp])

theorem coe_decompose (φ : MvPolynomial (Fin (n + 1)) A) (i : ℕ) :
    ((DirectSum.decompose 𝒜 φ) i : MvPolynomial (Fin (n + 1)) A) = homogeneousComponent i φ :=
  MvPolynomial.decomposition.decompose'_apply φ i

theorem homogeneousComponent_mul_of_mem_right {e : ℕ} (a : MvPolynomial (Fin (n + 1)) A)
    {g : MvPolynomial (Fin (n + 1)) A} (hg : g ∈ homogeneousSubmodule (Fin (n + 1)) A e) (d : ℕ) :
    homogeneousComponent d (a * g) = if e ≤ d then homogeneousComponent (d - e) a * g else 0 := by
  have h := DirectSum.coe_decompose_mul_of_right_mem 𝒜 (a := a) d hg
  simpa only [coe_decompose] using h

theorem comp_of_mem {e : ℕ} {F : MvPolynomial (Fin (n + 1)) A}
    (hF : F ∈ homogeneousSubmodule (Fin (n + 1)) A e) (d : ℕ) :
    comp d F = if h : d = e then ⟨F, h ▸ hF⟩ else 0 := by
  apply Subtype.ext
  simp only [comp, homogeneousComponent_of_mem hF]
  split_ifs <;> rfl

def homogeneousComponentFracHom (i : Fin (n + 1)) (d : ℕ) :
    MvPolynomial (Fin (n + 1)) A →+ HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) where
  toFun p := frac i d (comp d p)
  map_zero' := by simp only [comp_zero, frac_zero]
  map_add' p q := by simp only [comp_add, frac_add]

theorem homogeneousComponentFracHom_apply (i : Fin (n + 1)) (d : ℕ) (p : MvPolynomial (Fin (n + 1)) A) :
    homogeneousComponentFracHom (A := A) i d p = frac i d (comp d p) := rfl

theorem homogeneousComponentFracHom_mul_of_mem (i : Fin (n + 1)) (d e : ℕ) (a : MvPolynomial (Fin (n + 1)) A)
    {g : MvPolynomial (Fin (n + 1)) A} (hg : g ∈ homogeneousSubmodule (Fin (n + 1)) A e) :
    homogeneousComponentFracHom (A := A) i d (a * g) = if e ≤ d then homogeneousComponentFracHom (A := A) i (d - e) a * frac i e ⟨g, hg⟩ else 0 := by
  rcases Nat.lt_or_ge d e with hde | hed
  · rw [if_neg (not_le.mpr hde), homogeneousComponentFracHom_apply]
    have h0 : comp d (a * g) = 0 := Subtype.ext (by
      simp only [comp, homogeneousComponent_mul_of_mem_right a hg d, if_neg (not_le.mpr hde),
        Submodule.coe_zero])
    rw [h0, frac_zero]
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hed
    rw [if_pos hed, homogeneousComponentFracHom_apply, homogeneousComponentFracHom_apply, Nat.add_sub_cancel]
    have h1 : comp (d' + e) (a * g) =
        ⟨(comp d' a : MvPolynomial (Fin (n + 1)) A) * ((⟨g, hg⟩ : ↥(𝒜 e)) : MvPolynomial (Fin (n + 1)) A),
          SetLike.mul_mem_graded (comp d' a).2 hg⟩ := Subtype.ext (by
      simp only [comp, homogeneousComponent_mul_of_mem_right a hg (d' + e), if_pos hed,
        Nat.add_sub_cancel])
    rw [h1, frac_mul]

theorem fg_span_chart (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) (hfg : I.FG) (i : Fin (n + 1)) :
    (Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          F ∈ I ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }).FG := by
  classical
  obtain ⟨s, hs⟩ := hfg

  set aTS := (Proj.awayToSection 𝒜 (MvPolynomial.X i)).hom with haTS

  let ι := Σ g : ↥s, Fin (g.1.totalDegree + 1)
  let w : ι → HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) := fun q => frac i q.2 (comp q.2 q.1.1)
  have hsI : ∀ g ∈ s, g ∈ I := fun g hg => hs ▸ Ideal.subset_span hg

  have key : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A), F ∈ I →
      homogeneousComponentFracHom (A := A) i d F ∈ Ideal.span (Set.range w) := by
    intro d F hF
    have hF' : F ∈ Ideal.span (Set.range (Subtype.val : ↥s → MvPolynomial (Fin (n + 1)) A)) := by
      have : Set.range (Subtype.val : ↥s → MvPolynomial (Fin (n + 1)) A) = ↑s := by
        ext x; simp
      rw [this, hs]; exact hF
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hF'
    rw [map_sum]
    refine Submodule.sum_mem _ fun g _ => ?_
    have hsplit : c g * (g : MvPolynomial (Fin (n + 1)) A) =
        ∑ e ∈ Finset.range ((g : MvPolynomial (Fin (n + 1)) A).totalDegree + 1),
          c g * homogeneousComponent e (g : MvPolynomial (Fin (n + 1)) A) := by
      conv_lhs => rw [← sum_homogeneousComponent (g : MvPolynomial (Fin (n + 1)) A)]
      rw [Finset.mul_sum]
    rw [hsplit, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    rw [homogeneousComponentFracHom_mul_of_mem i d e (c g) (homogeneousComponent_mem e (g : MvPolynomial (Fin (n + 1)) A))]
    split_ifs with hed
    · apply Ideal.mul_mem_left
      refine Ideal.subset_span ⟨⟨g, ⟨e, Finset.mem_range.mp he⟩⟩, ?_⟩
      rfl
    · exact Submodule.zero_mem _

  have hEq : Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          F ∈ I ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) } = Ideal.span (Set.range (aTS ∘ w)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨d, F, hF, hFI, rfl⟩
      have hmem := key d F hFI
      have hcF : comp d F = ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ := by
        rw [comp_of_mem ((MvPolynomial.mem_homogeneousSubmodule d F).mpr hF), dif_pos rfl]
      rw [homogeneousComponentFracHom_apply, hcF] at hmem
      have := Ideal.mem_map_of_mem aTS hmem
      rw [Ideal.map_span, ← Set.range_comp] at this
      exact this
    · apply Ideal.span_mono
      rintro _ ⟨⟨⟨g, hg⟩, ⟨e, he⟩⟩, rfl⟩
      exact ⟨e, homogeneousComponent e g, homogeneousComponent_isHomogeneous e g, hI g (hsI g hg) e, rfl⟩
  rw [hEq]
  exact ⟨(Finset.univ : Finset ι).image (aTS ∘ w), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩

end ChartIdeal

section Alg

variable {K : Type} [Field K] {n : ℕ}

theorem hcomp_mem_of_homogeneousIdeal {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K)) {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p ∈ I) (e : ℕ) : homogeneousComponent e p ∈ I := by
  have h := hI e hp
  rwa [coe_decompose] at h

theorem isHomogeneous_span {s : Set (MvPolynomial (Fin (n + 1)) K)}
    (hs : ∀ p ∈ s, ∃ e : ℕ, p.IsHomogeneous e) :
    (Ideal.span s).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) :=
  Ideal.homogeneous_span _ s fun p hp => by
    obtain ⟨e, he⟩ := hs p hp
    exact ⟨e, (mem_homogeneousSubmodule e p).mpr he⟩

def ell (a : Fin (n + 1) → K) : MvPolynomial (Fin (n + 1)) K :=
  ∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j

theorem ell_isHomogeneous (a : Fin (n + 1) → K) : (ell a).IsHomogeneous 1 := by
  unfold ell
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact (isHomogeneous_C _ (a j)).mul (isHomogeneous_X K j)

theorem mem_span_monomial_of_isHomogeneous {c : MvPolynomial (Fin (n + 1)) K} {r t : ℕ}
    (hc : c.IsHomogeneous r) (ht : t ≤ r) :
    c ∈ Ideal.span ((fun μ => monomial μ (1 : K)) '' {μ : Fin (n + 1) →₀ ℕ | μ.degree = t}) := by
  rw [mem_ideal_span_monomial_image]
  intro xi hxi
  have hdeg : xi.degree = r := by
    have h := hc (mem_support_iff.mp hxi)
    rw [Finsupp.degree_eq_weight_one]
    exact h
  obtain ⟨g, hg, hgd⟩ := Finsupp.exists_le_degree_eq xi t (hdeg ▸ ht)
  exact ⟨g, hgd, hg⟩

theorem mem_span_homogPart {m : ℕ} (hm : 1 ≤ m) {s : Set (MvPolynomial (Fin (n + 1)) K)}
    (hs : ∀ p ∈ s, p.IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    {G : MvPolynomial (Fin (n + 1)) K} {e : ℕ} (hG : G.IsHomogeneous e) (he : m ≤ e)
    (hGK : G ∈ Ideal.span s ⊔ Ideal.span {ℓ}) :
    G ∈ Ideal.span {f | f ∈ Ideal.span s ⊔ Ideal.span {ℓ} ∧ f.IsHomogeneous m} := by
  classical
  have hK : Ideal.span s ⊔ Ideal.span {ℓ} = Ideal.span (s ∪ {ℓ}) := (Submodule.span_union _ _).symm
  have hgen : ∀ g ∈ s ∪ {ℓ}, ∃ e : ℕ, g.IsHomogeneous e := by
    rintro g (hg | hg)
    · exact ⟨m, hs g hg⟩
    · exact ⟨1, by rw [Set.mem_singleton_iff.mp hg]; exact hℓ⟩
  rw [hK] at hGK
  obtain ⟨t, dg, c, hts, hprop, rfl⟩ :=
    MvPolynomial.exists_finset_sum_mul_eq_of_isHomogeneous_of_mem_span (s ∪ {ℓ}) hgen hG hGK
  refine Submodule.sum_mem _ fun g hg => ?_
  obtain ⟨hdle, hghom, hchom⟩ := hprop g hg
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero]; exact Submodule.zero_mem _

  have hgK : g ∈ Ideal.span s ⊔ Ideal.span {ℓ} := by
    rw [hK]; exact Ideal.subset_span (hts hg)
  have hdgm : dg g ≤ m := by
    rcases hts hg with hgs | hgl
    · exact (hghom.inj_right (hs g hgs) hg0).le
    · rw [Set.mem_singleton_iff] at hgl
      have h1 : dg g = 1 := hghom.inj_right (hgl ▸ hℓ) hg0
      omega

  have hcmem := mem_span_monomial_of_isHomogeneous hchom (Nat.sub_le_sub_right he (dg g))

  refine Submodule.span_induction (p := fun x _ => x * g ∈ Ideal.span
      {f | f ∈ Ideal.span s ⊔ Ideal.span {ℓ} ∧ f.IsHomogeneous m}) ?_ ?_ ?_ ?_ hcmem
  · rintro _ ⟨μ, hμ, rfl⟩
    apply Ideal.subset_span
    refine ⟨Ideal.mul_mem_left _ _ hgK, ?_⟩
    have hmono : (monomial μ (1 : K)).IsHomogeneous (m - dg g) := isHomogeneous_monomial _ hμ
    have := hmono.mul hghom
    rwa [Nat.sub_add_cancel hdgm] at this
  · show (0 : MvPolynomial (Fin (n + 1)) K) * g ∈ _
    rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    show (x + y) * g ∈ _
    rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    show (r • x) * g ∈ _
    rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

end Alg

end LinearSectionMaximalGrowth

open LinearSectionMaximalGrowth in

theorem solution
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (a : Fin (n + 1) → k)
    (hgrowth' :
      let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
        Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
      Module.finrank k (piece J' (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J' m))) :
    ∀ (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData),
        (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }) →
        ∀ (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι'],
          ι'.ker = ιk.ker ⊔ 𝓘ℓ →
          let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
            Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
          (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J' ↔ ∀ i : Fin (n + 1), (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)) := by
  classical
  intro 𝓘ℓ h𝓘ℓ Z' ι' _ hker
  dsimp only
  dsimp only at hgrowth'
  obtain ⟨s, hs, rfl⟩ := hJ
  intro d hd F hF

  set ℓ : MvPolynomial (Fin (n + 1)) k := ∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j with hℓ
  have hℓ1 : ℓ.IsHomogeneous 1 := ell_isHomogeneous a
  let U : Fin (n + 1) → (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).affineOpens := fun i =>
    ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
      Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
        (ProjSpace.X_mem_one k n i) one_pos⟩
  have hJhom : (Ideal.span s).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k) :=
    isHomogeneous_span fun p hp => ⟨m, hs p hp⟩
  have hLhom : (Ideal.span {ℓ}).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k) :=
    isHomogeneous_span fun p hp => ⟨1, by rw [Set.mem_singleton_iff.mp hp]; exact hℓ1⟩

  have memker : ∀ (i : Fin (n + 1)) (x : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
      ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)) x = 0 ↔
        x ∈ ιk.ker.ideal (U i) ⊔ 𝓘ℓ.ideal (U i) := by
    intro i x
    have h1 : ι'.ker.ideal (U i) = RingHom.ker (ι'.app (U i)).hom := Scheme.Hom.ker_apply ι' (U i)
    rw [hker] at h1
    constructor
    · intro hx
      have hx' : x ∈ RingHom.ker (ι'.app (U i)).hom := hx
      rw [← h1] at hx'
      exact hx'
    · intro hx
      have hx' : x ∈ (ιk.ker ⊔ 𝓘ℓ).ideal (U i) := hx
      rw [h1] at hx'
      exact hx'
  have memkerZ : ∀ (i : Fin (n + 1)) (x : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
      ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)) x = 0 ↔
        x ∈ ιk.ker.ideal (U i) := by
    intro i x
    rw [Scheme.Hom.ker_apply ιk (U i)]
    exact Iff.rfl
  constructor
  ·
    intro hFJ' i
    have hFK : F ∈ Ideal.span s ⊔ Ideal.span {ℓ} := Ideal.span_le.mpr (fun f hf => hf.1) hFJ'
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hFK
    have hFeq : F = homogeneousComponent d p + homogeneousComponent d q := by
      rw [← map_add, hpq, homogeneousComponent_of_mem ((mem_homogeneousSubmodule d F).mpr hF), if_pos rfl]
    have hp' : homogeneousComponent d p ∈ Ideal.span s := hcomp_mem_of_homogeneousIdeal hJhom hp d
    have hq' : homogeneousComponent d q ∈ Ideal.span {ℓ} := hcomp_mem_of_homogeneousIdeal hLhom hq d
    have hsplit : (⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ :
        ↥(homogeneousSubmodule (Fin (n + 1)) k d)) =
        ⟨homogeneousComponent d p, homogeneousComponent_mem d p⟩ +
          ⟨homogeneousComponent d q, homogeneousComponent_mem d q⟩ := Subtype.ext hFeq
    show (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (frac i d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩)) = 0
    rw [hsplit, frac_add, map_add, map_add]
    have hpmem : (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (frac i d ⟨homogeneousComponent d p, homogeneousComponent_mem d p⟩) ∈
          ιk.ker.ideal (U i) ⊔ 𝓘ℓ.ideal (U i) := by
      apply Submodule.mem_sup_left
      exact (memkerZ i _).mp ((hZ d hd (homogeneousComponent d p) (homogeneousComponent_isHomogeneous d p)).mp hp' i)
    have hqmem : (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
        (frac i d ⟨homogeneousComponent d q, homogeneousComponent_mem d q⟩) ∈
          ιk.ker.ideal (U i) ⊔ 𝓘ℓ.ideal (U i) := by
      apply Submodule.mem_sup_right
      rw [h𝓘ℓ i]
      exact Ideal.subset_span ⟨d, homogeneousComponent d q, homogeneousComponent_isHomogeneous d q, hq', rfl⟩
    rw [(memker i _).mpr hpmem, (memker i _).mpr hqmem, add_zero]
  ·
    intro hvan

    obtain ⟨𝓘V, h𝓘V⟩ := AlgebraicGeometry.ProjSpace.exists_idealSheafData_ideal_basicOpen_eq_span n k
      (Ideal.span { F : MvPolynomial (Fin (n + 1)) k | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
            ∀ i : Fin (n + 1),
            ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0 })
    have hVker : 𝓘V = ιk.ker :=
      AlgebraicGeometry.ProjSpace.eq_ker_of_ideal_basicOpen_eq_span_of_isClosedImmersion n k Zk ιk inferInstance m 𝓘V h𝓘V
    have hIV_le : Ideal.span { F : MvPolynomial (Fin (n + 1)) k | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
            ∀ i : Fin (n + 1),
            ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0 } ≤ Ideal.span s ⊔ Ideal.span {ℓ} :=
      Ideal.span_le.mpr fun G ⟨e, hG, hme, hv⟩ => Submodule.mem_sup_left ((hZ e hme G hG).mpr hv)
    have comp_eq_chart : ∀ i : Fin (n + 1), ∃ N : ℕ, MvPolynomial.X i ^ N * F ∈ Ideal.span s ⊔ Ideal.span {ℓ} := by
      intro i
      apply (AlgebraicGeometry.ProjSpace.awayToSection_mk_mem_span_iff_exists_X_pow_mul_mem n k
        (Ideal.span s ⊔ Ideal.span {ℓ}) i d F hF).mp
      have hx := (memker i _).mp (hvan i)
      refine (show ιk.ker.ideal (U i) ⊔ 𝓘ℓ.ideal (U i) ≤ _ from sup_le ?_ ?_) hx
      · rw [← hVker, h𝓘V i]
        apply Ideal.span_mono
        rintro _ ⟨e, G, hG, hGV, rfl⟩
        exact ⟨e, G, hG, hIV_le hGV, rfl⟩
      · rw [h𝓘ℓ i]
        apply Ideal.span_mono
        rintro _ ⟨e, G, hG, hGL, rfl⟩
        exact ⟨e, G, hG, Submodule.mem_sup_right hGL, rfl⟩
    choose N hN using comp_eq_chart
    exact MvPolynomial.mem_of_forall_exists_X_pow_mul_mem_of_finrank_piece_succ_eq_macaulayPow n m hm k _
      ⟨{f | f ∈ Ideal.span s ⊔ Ideal.span {ℓ} ∧ f.IsHomogeneous m}, fun p hp => hp.2, rfl⟩ hgrowth' d hd F hF
      (fun i => ⟨N i, mem_span_homogPart hm hs ℓ hℓ1 ((MvPolynomial.isHomogeneous_X_pow i (N i)).mul hF)
        (le_trans hd (Nat.le_add_left d (N i))) (hN i)⟩)

end
end S_AlgebraicGeometry_ProjSpace_mem_span_sup_linearForm_iff_forall_app_eq_zero_of_maximal_growth
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.mem_span_sup_linearForm_iff_forall_app_eq_zero_of_maximal_growth
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (a : Fin (n + 1) → k)
    (hgrowth' :
      let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
        Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
      Module.finrank k (piece J' (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J' m))) :
    ∀ (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData),
        (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }) →
        ∀ (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι'],
          ι'.ker = ιk.ker ⊔ 𝓘ℓ →
          let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
            Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
          (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J' ↔ ∀ i : Fin (n + 1), (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_mem_span_sup_linearForm_iff_forall_app_eq_zero_of_maximal_growth.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_linearForm_section_maximal_growth

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k] [Infinite k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank k (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J m)))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0))) :
    ∃ a : Fin (n + 1) → k,

      (∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
        (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := 1
                num := ⟨(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j), (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                  (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j)⟩
                den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0) ∧

      (∀ (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData),
        (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }) →
        ∀ (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι'],
          ι'.ker = ιk.ker ⊔ 𝓘ℓ →
          let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
            Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
          Module.finrank k (piece J' (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J' m)) ∧
          (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J' ↔ ∀ i : Fin (n + 1), (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)) ∧
          (0 < Module.finrank k (piece J m) → Module.finrank k (piece J' m) < Module.finrank k (piece J m))) := by
  classical
  obtain ⟨G₁, hG₁0, hG₁⟩ :=
    MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow n m k J hJ hmax
  obtain ⟨G₂, hG₂0, hG₂⟩ :=
    MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_and_finrank_piece_sup_eq_macaulayPow n m k J hJ hmax

  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1) → k, MvPolynomial.eval a (G₁ * G₂) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hG₁0 hG₂0 (MvPolynomial.funext fun x => by rw [h x, map_zero])
  have ha₁ : MvPolynomial.eval a G₁ ≠ 0 := fun h0 => ha (by rw [map_mul, h0, zero_mul])
  have ha₂ : MvPolynomial.eval a G₂ ≠ 0 := fun h0 => ha (by rw [map_mul, h0, mul_zero])
  have hnzd := hG₁ a ha₁
  obtain ⟨-, hgrowth, hsum⟩ := hG₂ a ha₂
  refine ⟨a, AlgebraicGeometry.ProjSpace.app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp n m k J Zk ιk hZ a hnzd,
    fun 𝓘ℓ h𝓘 Z' ι' _ hker => ?_⟩
  obtain ⟨hii, hiv⟩ := MvPolynomial.finrank_piece_span_sup_linearForm_eq_macaulayPow_and_lt n m hm k J hJ a hgrowth hsum
  exact ⟨hii, AlgebraicGeometry.ProjSpace.mem_span_sup_linearForm_iff_forall_app_eq_zero_of_maximal_growth n m hm k J hJ Zk ιk hZ a hii
    𝓘ℓ h𝓘 Z' ι' hker, hiv⟩
end S_AlgebraicGeometry_ProjSpace_exists_linearForm_section_maximal_growth
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_linearForm_section_maximal_growth
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k] [Infinite k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank k (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J m)))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0))) :
    ∃ a : Fin (n + 1) → k,

      (∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))),
        (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := 1
                num := ⟨(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j), (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                  (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (a j) j)⟩
                den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0) ∧

      (∀ (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData),
        (∀ i : Fin (n + 1),
        𝓘ℓ.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i) (ProjSpace.X_mem_one k n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous d),
          G ∈ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧
          s = Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩
                  den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }) →
        ∀ (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι'],
          ι'.ker = ιk.ker ⊔ 𝓘ℓ →
          let J' : Ideal (MvPolynomial (Fin (n + 1)) k) :=
            Ideal.span {f | f ∈ J ⊔ Ideal.span {(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j)} ∧ f.IsHomogeneous m}
          Module.finrank k (piece J' (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J' m)) ∧
          (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J' ↔ ∀ i : Fin (n + 1), (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)) ∧
          (0 < Module.finrank k (piece J m) → Module.finrank k (piece J' m) < Module.finrank k (piece J m))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_linearForm_section_maximal_growth.solution
end
