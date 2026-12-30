import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.MacaulayPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GeneratedInOneDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.HilbertFunctionPolynomialBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.MacaulayBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GenericLinearFormRegular
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.EventualMaximalGrowth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GradedPieceBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf_field

set_option autoImplicit false
set_option maxHeartbeats 3200000
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace SatHighField

variable {n : ℕ}

theorem homogeneous_of_span {K : Type} [CommRing K] {e : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) :
    ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J := by
  obtain ⟨s, hs, rfl⟩ := hJ
  have hh : (Ideal.span s).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) := by
    apply Ideal.homogeneous_span
    intro x hx
    exact ⟨e, (mem_homogeneousSubmodule e x).mpr (hs x hx)⟩
  intro p hp i
  have := hh i hp
  rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) p i : MvPolynomial (Fin (n + 1)) K))
      = homogeneousComponent i p from decomposition.decompose'_apply p i] at this
  exact this

theorem finrank_piece_eq {K : Type} [Field K] {h : ℕ → ℕ} (p : Point K n h) (e : ℕ) :
    Module.finrank K (piece p.I e) = h e := by
  haveI := p.finite_piece e
  have h1 := p.rankAtStalk_piece e ⟨⊥, Ideal.isPrime_bot⟩
  rw [Module.rankAtStalk_eq_finrank_of_free] at h1
  exact h1

theorem mul_mem_of_forall_X_pow_mul_mem {K : Type} [CommRing K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (F : MvPolynomial (Fin (n + 1)) K) (N : ℕ) (hX : ∀ i : Fin (n + 1), X i ^ N * F ∈ J)
    (G : MvPolynomial (Fin (n + 1)) K) (hG : G.IsHomogeneous ((n + 1) * N)) : G * F ∈ J := by
  classical
  rw [G.as_sum, Finset.sum_mul]
  refine Ideal.sum_mem _ fun s hs => ?_

  have hdeg : s.degree = (n + 1) * N := by
    have := hG (mem_support_iff.mp hs)
    simp [Finsupp.weight_apply, Finsupp.degree] at this
    exact this
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), N ≤ s i := by
    by_contra hcon
    push Not at hcon
    have : s.degree < (n + 1) * N := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ i, s i < ∑ _i : Fin (n + 1), N := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hcon i)
        _ = (n + 1) * N := by simp [mul_comm]
    omega

  have hs' : s = (s - Finsupp.single i N) + Finsupp.single i N := by
    ext j
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · omega
  rw [hs', monomial_add_single, mul_assoc]
  exact Ideal.mul_mem_left _ _ (hX i)

theorem core (P : Polynomial ℚ) (m : ℕ) (hm1 : 1 ≤ m)
    (hgen : ∀ (K : Type) [Field K] (p : Point K n (hilbertFunctionOf n P m)),
      p.I = Ideal.span {f | f ∈ p.I ∧ f.IsHomogeneous m})
    (hmax : Nat.macaulayPow m (hilbertFunctionOf n P m m) = hilbertFunctionOf n P m (m + 1))
    (K : Type) [Field K] [Infinite K] (p : Point K n (hilbertFunctionOf n P m))
    (d : ℕ) (hd : m ≤ d) (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d)
    (hsat : ∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * F ∈ p.I) : F ∈ p.I := by
  classical

  choose Nf hNf using hsat
  set N : ℕ := Finset.univ.sup Nf with hN
  have hN' : ∀ i : Fin (n + 1), X i ^ N * F ∈ p.I := by
    intro i
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := Nf) (Finset.mem_univ i))
    have : (X i ^ N * F : MvPolynomial (Fin (n + 1)) K) = X i ^ c * (X i ^ Nf i * F) := by rw [hN, hc]; ring
    rw [this]; exact Ideal.mul_mem_left _ _ (hNf i)

  have hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ q ∈ s, q.IsHomogeneous m) ∧ p.I = Ideal.span s :=
    ⟨{f | f ∈ p.I ∧ f.IsHomogeneous m}, fun q hq => hq.2, hgen K p⟩
  have hmaxK : Module.finrank K (piece p.I (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece p.I m)) := by
    rw [finrank_piece_eq, finrank_piece_eq, hmax]
  obtain ⟨G, hG0, hG⟩ := MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow n m K p.I hJ hmaxK

  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1) → K, MvPolynomial.eval a G ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hG0 (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  set ℓ : MvPolynomial (Fin (n + 1)) K := ∑ i, C (a i) * X i with hℓ
  have hℓhom : ℓ.IsHomogeneous 1 := by
    rw [hℓ]
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    exact isHomogeneous_C_mul_X (a i) i

  have norms_le_uniformBound : ℓ ^ ((n + 1) * N) * F ∈ p.I := by
    refine mul_mem_of_forall_X_pow_mul_mem p.I F N hN' _ ?_
    simpa using hℓhom.pow ((n + 1) * N)

  have hpeel : ∀ j : ℕ, ℓ ^ j * F ∈ p.I → F ∈ p.I := by
    intro j
    induction j with
    | zero => intro h; simpa using h
    | succ j ih =>
      intro h
      apply ih
      refine hG a ha (j + d) (by omega) (ℓ ^ j * F) (by simpa using (hℓhom.pow j).mul hF) ?_
      rw [hℓ] at h ⊢
      rw [pow_succ'] at h
      rwa [mul_assoc] at h
  exact hpeel _ norms_le_uniformBound

end SatHighField

open SatHighField in
theorem solution
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (K : Type) [Field K] (p : Point K n (hilbertFunctionOf n P m))
      (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
        (∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * F ∈ p.I) → F ∈ p.I := by
  classical
  obtain ⟨Dg, hDg⟩ := MvPolynomial.exists_forall_finrank_piece_succ_le_eval_and_exists_eq_eval n P hP
  obtain ⟨K₀, _, I₀, hI₀, d₁, hd₁⟩ := hP

  set H : ℕ → ℕ := fun e => Int.toNat ⌊P.eval (e : ℚ)⌋ with hH
  have hHcast : ∀ e : ℕ, d₁ ≤ e → ((H e : ℕ) : ℚ) = P.eval (e : ℚ) := by
    intro e he
    rw [hH]; dsimp only
    rw [← hd₁ e he, Int.floor_natCast, Int.toNat_natCast]

  have hMac : ∀ e, max Dg (max d₁ 1) ≤ e → H (e + 1) ≤ Nat.macaulayPow e (H e) := by
    intro e he
    have heg : Dg ≤ e := le_trans (le_max_left _ _) he
    have he1 : d₁ ≤ e := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) he
    have he2 : 1 ≤ e := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) he
    obtain ⟨K₂, _, J₂, hJ₂, hJm, hJm1⟩ := (hDg e heg).2
    have hhom := homogeneous_of_span J₂ hJ₂
    have hM := MvPolynomial.finrank_piece_succ_le_macaulayPow n e he2 K₂ J₂ hhom
    have h1 : Module.finrank K₂ (piece J₂ e) = H e := by
      exact_mod_cast (hJm.trans (hHcast e he1).symm)
    have h2 : Module.finrank K₂ (piece J₂ (e + 1)) = H (e + 1) := by
      have := hHcast (e + 1) (by omega)
      push_cast at this hJm1
      exact_mod_cast (hJm1.trans this.symm)
    rw [← h1, ← h2]; exact hM
  obtain ⟨D₁, hD₁⟩ := Nat.exists_forall_eq_macaulayPow_of_forall_le_macaulayPow H (max Dg (max d₁ 1)) (le_trans (le_max_right _ _) (le_max_right _ _)) hMac
  refine ⟨max D₁ (max Dg (max d₁ 1)), fun m hm K _ p d hd F hF hsat => ?_⟩
  have hmD₁ : D₁ ≤ m := le_trans (le_max_left _ _) hm
  have hmg : Dg ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm₁ : d₁ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  have hm1 : 1 ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hm

  have hhH : ∀ e, m ≤ e → hilbertFunctionOf n P m e = H e := by
    intro e he; simp [hilbertFunctionOf, not_lt.mpr he, hH]
  have hcast : ∀ e : ℕ, m ≤ e → ((hilbertFunctionOf n P m e : ℕ) : ℚ) = P.eval (e : ℚ) := by
    intro e he; rw [hhH e he]; exact hHcast e (le_trans hm₁ he)

  have hgen : ∀ (K : Type) [Field K] (p : Point K n (hilbertFunctionOf n P m)),
      p.I = Ideal.span {f | f ∈ p.I ∧ f.IsHomogeneous m} := by
    intro K _ p
    refine AlgebraicGeometry.HilbertFunctor.Point.I_eq_span_of_forall_finrank_piece_succ_le n m (hilbertFunctionOf n P m) ?_ ?_ K p
    · intro d hd; simp [hilbertFunctionOf, hd]
    · intro e he K' _ J hJ hJe
      have he1 : m ≤ e + 1 := Nat.le_succ_of_le he
      have h1 := (hDg e (le_trans hmg he)).1 K' J hJ (by rw [hJe]; exact hcast e he)
      rw [show ((e : ℚ) + 1) = ((e + 1 : ℕ) : ℚ) by push_cast; ring, ← hcast (e + 1) he1] at h1
      exact_mod_cast h1
  have hmax : Nat.macaulayPow m (hilbertFunctionOf n P m m) = hilbertFunctionOf n P m (m + 1) := by
    rw [hhH m le_rfl, hhH (m + 1) (Nat.le_succ m)]; exact (hD₁ m hmD₁).symm

  let K' := AlgebraicClosure K
  obtain ⟨p', hp'⟩ := AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_map n (hilbertFunctionOf n P m) K K' p
  have hF' : MvPolynomial.map (algebraMap K K') F ∈ p'.I := by
    refine core P m hm1 hgen hmax K' p' d hd _ (hF.map _) fun i => ?_
    obtain ⟨Ni, hNi⟩ := hsat i
    refine ⟨Ni, ?_⟩
    rw [hp']
    have : (X i ^ Ni * MvPolynomial.map (algebraMap K K') F : MvPolynomial (Fin (n + 1)) K') =
        MvPolynomial.map (algebraMap K K') (X i ^ Ni * F) := by simp [map_mul, map_pow, map_X]
    rw [this]; exact Ideal.mem_map_of_mem _ hNi

  obtain ⟨-, hbc⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map n K K' p.I p.homogeneous
  obtain ⟨e, he⟩ := hbc d
  let G : ↥(homogeneousSubmodule (Fin (n + 1)) K d) := ⟨F, (mem_homogeneousSubmodule d F).mpr hF⟩
  have hzero' : e ((1 : K') ⊗ₜ[K] (Submodule.Quotient.mk G : piece p.I d)) = 0 := by
    rw [he F hF, Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem]
    rw [← hp']; exact hF'
  have hzero : ((1 : K') ⊗ₜ[K] (Submodule.Quotient.mk G : piece p.I d)) = 0 :=
    (LinearEquiv.map_eq_zero_iff e).mp hzero'

  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K K')
    (LinearMap.ker_eq_bot.mpr (by exact (algebraMap K K').injective))
  have hx : (Submodule.Quotient.mk G : piece p.I d) = 0 := by
    have := congrArg (fun z => TensorProduct.lid K (piece p.I d) (r.rTensor (piece p.I d) z)) hzero
    simp only [map_zero, LinearMap.rTensor_tmul] at this
    have hr1 : r (1 : K') = 1 := by
      have := LinearMap.congr_fun hr (1 : K)
      simpa using this
    rw [hr1, TensorProduct.lid_tmul, one_smul] at this
    exact this
  rw [Submodule.Quotient.mk_eq_zero] at hx
  simpa [Submodule.mem_comap] using hx
end
end S_AlgebraicGeometry_HilbertFunctor_exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf_field
end FermatProofs
end
section

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf_field
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (K : Type) [Field K] (p : Point K n (hilbertFunctionOf n P m))
      (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
        (∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * F ∈ p.I) → F ∈ p.I := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf_field.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf

set_option autoImplicit false
set_option maxHeartbeats 3200000
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace SatHighReduce

variable {A : Type} [CommRing A] {n : ℕ}

def mulX (N d : ℕ) (i : Fin (n + 1)) :
    ↥(homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A] ↥(homogeneousSubmodule (Fin (n + 1)) A (N + d)) :=
  (LinearMap.mulLeft A (X i ^ N : MvPolynomial (Fin (n + 1)) A)).restrict fun G hG => by
    rw [mem_homogeneousSubmodule] at hG ⊢
    exact (isHomogeneous_X_pow i N).mul hG

theorem mulX_apply_coe (N d : ℕ) (i : Fin (n + 1)) (G : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    ((mulX N d i G) : MvPolynomial (Fin (n + 1)) A) = X i ^ N * (G : MvPolynomial (Fin (n + 1)) A) := rfl

def phi (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (N d : ℕ) (i : Fin (n + 1)) :
    piece I d →ₗ[A] piece I (N + d) :=
  Submodule.mapQ _ _ (mulX N d i) fun G hG => by
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem] at hG ⊢
    rw [mulX_apply_coe]
    exact Ideal.mul_mem_left _ _ hG

theorem phi_mk (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (N d : ℕ) (i : Fin (n + 1))
    (G : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    phi I N d i (Submodule.Quotient.mk G) = Submodule.Quotient.mk (mulX N d i G) := rfl

theorem mk_eq_zero_iff (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (d : ℕ)
    (G : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    (Submodule.Quotient.mk G : piece I d) = 0 ↔ (G : MvPolynomial (Fin (n + 1)) A) ∈ I := by
  rw [Submodule.Quotient.mk_eq_zero]
  simp [Submodule.mem_comap]

theorem eq_zero_of_forall_field {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    [Module.Finite A M] [Module.Projective A M] [Module.Finite A M'] [Module.Flat A M']
    (Φ : M →ₗ[A] M')
    (hfield : ∀ (k : Type) [Field k] [Algebra A k] (z : k ⊗[A] M), Φ.baseChange k z = 0 → z = 0)
    (x : M) (hx : Φ x = 0) : x = 0 := by
  refine Module.eq_zero_of_localization_maximal
    (fun (P : Ideal A) (_ : P.IsMaximal) => Localization.AtPrime P ⊗[A] M)
    (fun (P : Ideal A) (_ : P.IsMaximal) => TensorProduct.mk A (Localization.AtPrime P) M 1) x ?_
  intro P hP
  haveI : Module.Free (Localization.AtPrime P) (Localization.AtPrime P ⊗[A] M) :=
    Module.free_of_flat_of_isLocalRing
  haveI : Module.Free (Localization.AtPrime P) (Localization.AtPrime P ⊗[A] M') :=
    Module.free_of_flat_of_isLocalRing
  have hl : Φ.baseChange (Localization.AtPrime P) ((1 : Localization.AtPrime P) ⊗ₜ[A] x) = 0 := by
    rw [LinearMap.baseChange_tmul, hx, TensorProduct.tmul_zero]

  have hnat : ∀ (v : IsLocalRing.ResidueField (Localization.AtPrime P) ⊗[Localization.AtPrime P]
        (Localization.AtPrime P ⊗[A] M)),
      TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime P)
          (IsLocalRing.ResidueField (Localization.AtPrime P)) (IsLocalRing.ResidueField (Localization.AtPrime P)) M'
          (((Φ.baseChange (Localization.AtPrime P)).lTensor (IsLocalRing.ResidueField (Localization.AtPrime P))) v) =
        Φ.baseChange (IsLocalRing.ResidueField (Localization.AtPrime P))
          (TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime P)
            (IsLocalRing.ResidueField (Localization.AtPrime P)) (IsLocalRing.ResidueField (Localization.AtPrime P)) M v) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero, map_zero]
    | add u u' hu hu' => rw [map_add, LinearEquiv.map_add, hu, hu', LinearEquiv.map_add, map_add]
    | tmul a y =>
      induction y using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero, map_zero]
      | add u u' hu hu' =>
        rw [TensorProduct.tmul_add, map_add, LinearEquiv.map_add, hu, hu', LinearEquiv.map_add, map_add]
      | tmul r z =>
        rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul]
  obtain ⟨l', hl'⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective
    (Φ.baseChange (Localization.AtPrime P))).mpr (by
      intro w₁ w₂ hw
      rw [← sub_eq_zero] at hw ⊢
      rw [← map_sub] at hw
      have hcw := hfield (IsLocalRing.ResidueField (Localization.AtPrime P)) _ (by
        rw [← hnat (w₁ - w₂), hw, LinearEquiv.map_zero])
      exact (LinearEquiv.map_eq_zero_iff _).mp hcw)
  have hlinj : Function.Injective (Φ.baseChange (Localization.AtPrime P)) := by
    intro a b hab
    have := congrArg l' hab
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hl', LinearMap.id_apply, LinearMap.id_apply] at this
  change ((1 : Localization.AtPrime P) ⊗ₜ[A] x) = 0
  exact hlinj (by rw [hl, map_zero])

end SatHighReduce

open SatHighReduce in
theorem solution
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m))
      (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) A), F.IsHomogeneous d →
        (∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * F ∈ p.I) → F ∈ p.I := by
  classical
  obtain ⟨D₀, hD₀⟩ := AlgebraicGeometry.HilbertFunctor.exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf_field n P hP
  refine ⟨D₀, fun m hm A _ p d hd F hF hsat => ?_⟩

  choose Nf hNf using hsat
  set N : ℕ := Finset.univ.sup Nf with hN
  have hN' : ∀ i : Fin (n + 1), X i ^ N * F ∈ p.I := by
    intro i
    have hle : Nf i ≤ N := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
    have : (X i ^ N * F : MvPolynomial (Fin (n + 1)) A) = X i ^ c * (X i ^ Nf i * F) := by rw [hc]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hNf i)

  let M := piece p.I d
  let G : ↥(homogeneousSubmodule (Fin (n + 1)) A d) := ⟨F, (mem_homogeneousSubmodule d F).mpr hF⟩
  let x : M := Submodule.Quotient.mk G
  suffices hx : x = 0 from (mk_eq_zero_iff p.I d G).mp hx
  have hφx : ∀ i, phi p.I N d i x = 0 := fun i => by
    rw [show x = Submodule.Quotient.mk G from rfl, phi_mk, mk_eq_zero_iff, mulX_apply_coe]; exact hN' i

  haveI hfin : ∀ e, Module.Finite A (piece p.I e) := p.finite_piece
  haveI hproj : ∀ e, Module.Projective A (piece p.I e) := p.projective_piece

  have hfield : ∀ (k : Type) [Field k] [Algebra A k] (z : k ⊗[A] M),
      (∀ i, (phi p.I N d i).baseChange k z = 0) → z = 0 := by
    intro k _ _ z hz

    obtain ⟨q, hq⟩ := AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_map n (hilbertFunctionOf n P m) A k p
    obtain ⟨-, hbc⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map n A k p.I p.homogeneous
    obtain ⟨e, he⟩ := hbc d
    obtain ⟨e', he'⟩ := hbc (N + d)

    have hsq : ∀ (i : Fin (n + 1)) (w : k ⊗[A] M),
        e' ((phi p.I N d i).baseChange k w) =
          phi (p.I.map (MvPolynomial.map (algebraMap A k))) N d i (e w) := by
      intro i w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp [map_add, hu, hv]
      | tmul b y =>
        obtain ⟨G', rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hG' := (mem_homogeneousSubmodule d (G' : MvPolynomial (Fin (n + 1)) A)).mp G'.2
        have h1 : (b ⊗ₜ[A] (Submodule.Quotient.mk G' : M)) = b • ((1 : k) ⊗ₜ[A] (Submodule.Quotient.mk G' : M)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, map_smul, map_smul, map_smul, LinearMap.baseChange_tmul, phi_mk]
        congr 1
        have h2 := he' (mulX N d i G' : MvPolynomial (Fin (n + 1)) A)
          ((mem_homogeneousSubmodule _ _).mp (mulX N d i G').2)
        have h3 := he (G' : MvPolynomial (Fin (n + 1)) A) hG'

        have eG' : (Submodule.Quotient.mk G' : M) = Submodule.Quotient.mk ⟨(G' : MvPolynomial (Fin (n + 1)) A), G'.2⟩ := by
          rfl
        rw [show (Submodule.Quotient.mk (mulX N d i G') : piece p.I (N + d)) =
            Submodule.Quotient.mk ⟨(mulX N d i G' : MvPolynomial (Fin (n + 1)) A),
              (mem_homogeneousSubmodule _ _).mpr ((mem_homogeneousSubmodule _ _).mp (mulX N d i G').2)⟩ from rfl]
        rw [h2]
        rw [show (Submodule.Quotient.mk G' : M) =
            Submodule.Quotient.mk ⟨(G' : MvPolynomial (Fin (n + 1)) A), (mem_homogeneousSubmodule d _).mpr hG'⟩ from rfl, h3, phi_mk]
        apply congrArg
        apply Subtype.ext
        simp [mulX_apply_coe, map_mul, map_pow, MvPolynomial.map_X]

    have hinj : Function.Injective e := e.injective
    apply hinj
    rw [map_zero]
    obtain ⟨G', hG'e⟩ := Submodule.Quotient.mk_surjective _ (e z)
    rw [← hG'e]
    refine (mk_eq_zero_iff _ d G').mpr ?_
    rw [← hq]
    have hG' := (mem_homogeneousSubmodule d (G' : MvPolynomial (Fin (n + 1)) k)).mp G'.2
    refine hD₀ m hm k q d hd (G' : MvPolynomial (Fin (n + 1)) k) hG' fun i => ⟨N, ?_⟩
    rw [hq]
    have := hsq i z
    rw [hz i, map_zero, ← hG'e, phi_mk, eq_comm, mk_eq_zero_iff, mulX_apply_coe] at this
    exact this

  haveI : Module.Flat A ((i : Fin (n + 1)) → piece p.I (N + d)) :=
    Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A (Fin (n + 1)) (fun _ => piece p.I (N + d))).symm
  refine eq_zero_of_forall_field (LinearMap.pi fun i => phi p.I N d i) ?_ x (by ext i; exact hφx i)
  intro k _ _ z hz
  refine hfield k z fun i => ?_
  have hcomp : phi p.I N d i = (LinearMap.proj i) ∘ₗ (LinearMap.pi fun j => phi p.I N d j) := by ext y; rfl
  rw [hcomp, LinearMap.baseChange_comp, LinearMap.comp_apply, hz, map_zero]
end
end S_AlgebraicGeometry_HilbertFunctor_exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf
end FermatProofs
end
section

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (A : Type) [CommRing A] (p : Point A n (hilbertFunctionOf n P m))
      (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) A), F.IsHomogeneous d →
        (∀ i : Fin (n + 1), ∃ N : ℕ, X i ^ N * F ∈ p.I) → F ∈ p.I := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_forall_mem_of_forall_X_pow_mul_mem_hilbertFunctionOf.solution
end
