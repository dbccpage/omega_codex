import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.Statements
import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.CyclotomicCharacterStatement
import Gln.Functoriality.SmallRank.PadicGroups.FintzenShin.DegreeOneReduction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionIntegersAdicComplete
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.BlockData
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace LargeUnramifiedPrimes
def UnramifiedSplitPrimeWithoutBound (l : ℕ) (F : CharactersWithLocalConditions.Fld) : Prop := ModularityOverCMFields.LargeUnramifiedSplitPrime 0 l F
def Lrg (C l : ℕ) (F : CharactersWithLocalConditions.Fld) : Prop := C < l ∧ UnramifiedSplitPrimeWithoutBound l F
theorem large_iff_largeUnramifiedSplitPrime {C l : ℕ} {F : CharactersWithLocalConditions.Fld} : Lrg C l F ↔ ModularityOverCMFields.LargeUnramifiedSplitPrime C l F :=
  ⟨fun h => ⟨h.1, h.2.unr, h.2.spl, h.2.deg, h.2.two⟩,
    fun h => ⟨h.lt, ⟨lt_of_le_of_lt (Nat.zero_le _) h.lt, h.unr, h.spl, h.deg, h.two⟩⟩⟩
end LargeUnramifiedPrimes
namespace VH
open _root_.ArithmeticGroupCohomology
variable {F : Type} [Field F] [NumberField F]
abbrev LocalIntegers (w : Pl F) : Type := w.adicCompletionIntegers F
variable (F) in
def commonResidueDegree (l : ℕ) : ℕ :=
  if h : ∃ f, 0 < f ∧ ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Nat.card (𝓞 F ⧸ w.asIdeal) = l ^ f then h.choose else 1
theorem commonResidueDegree_pos (l : ℕ) : 0 < commonResidueDegree F l := by
  unfold commonResidueDegree; split_ifs with h
  exacts [h.choose_spec.1, one_pos]
def DegOne (l : ℕ) (w : Pl F) : Prop := (l : 𝓞 F) ∈ w.asIdeal ∧ Nat.card (𝓞 F ⧸ w.asIdeal) = l ^ commonResidueDegree F l ∧
  Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)
def localNormPadicInt (l : ℕ) [Fact l.Prime] (w : Pl F) : LocalIntegers w →* ℤ_[l] :=
  if h : Nonempty (ℤ_[l] →+* LocalIntegers w) then (letI := h.some.toAlgebra; Algebra.norm ℤ_[l]) else 1
def IsNormCongruent (l : ℕ) (w : Pl F) (m : ℕ) (y : Fv w) (n : ℤ) : Prop :=
  ∃ (_ : Fact l.Prime) (y₀ : LocalIntegers w), (y₀ : Fv w) = y ∧ PadicInt.toZModPow m (localNormPadicInt l w y₀) = (n : ZMod (l ^ m))
def localZModSurjection (l : ℕ) (w : Pl F) (m : ℕ) : LocalIntegers w →+ ZMod (l ^ m) :=
  if h : ∃ t : LocalIntegers w →+ ZMod (l ^ m), Function.Surjective t then h.choose else 0
def HasZModImage (l : ℕ) (w : Pl F) (m : ℕ) (x : Fv w) (n : ℤ) : Prop :=
  ∃ x₀ : LocalIntegers w, (x₀ : Fv w) = x ∧ localZModSurjection l w m x₀ = (n : ZMod (l ^ m))
structure FintzenShinPairUnramified (w : Pl F) (l m : ℕ) (J : Subgroup (TameTaylorWilesSystems.Gv w 4)) (lam : J →* Multiplicative (ZMod (l ^ m))) : Prop where
  mem : ∀ k, k ∈ J ↔ InP w (4 * m) (k.val - 1)
  val : ∀ (k : J) (n : ℤ), HasZModImage l w m ((k.1.val 0 2 + k.1.val 2 1 + k.1.val 1 3 + k.1.val 3 0 / l) / (l : Fv w) ^ m) n →
    Multiplicative.toAdd (lam k) = n
  fs : FSPair w (l ^ m) J lam
def IsCoordinateModPower (l : ℕ) (w : Pl F) (m : ℕ) (κ : LocalIntegers w →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))) : Prop :=
  Function.Surjective κ ∧ ∀ x, κ x = 0 ↔ Valued.v (x : Fv w) ≤ WithZero.exp (-(m : ℤ))
def HasFrm (l : ℕ) (w : Pl F) (m : ℕ) (Λ : Type) [CommRing Λ] : Prop :=
  ∃ (κ : LocalIntegers w →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))) (τ : Fin (commonResidueDegree F l) → (LocalIntegers w →+* Λ))
    (b : Matrix (Fin (commonResidueDegree F l)) (Fin (commonResidueDegree F l)) Λ), IsCoordinateModPower l w m κ ∧ IsUnit b.det ∧
    (∀ x i, τ i x = ∑ j, ((κ x j).val : Λ) * b j i) ∧
    ∀ (y : LocalIntegers w) (n : ℤ), IsNormCongruent l w m y n → ∏ i, τ i y = n
def ResMap : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (l m : ℕ), l.Prime → DegOne l w →
  (∃ κ, IsCoordinateModPower l w m κ ∧ ∀ x, κ x ⟨0, commonResidueDegree_pos l⟩ = localZModSurjection l w m x) ∧ Function.Surjective (localZModSurjection l w m) ∧
  (∀ a : LocalIntegers w, (∀ x, localZModSurjection l w m (a * x) = 0) → Valued.v (a : Fv w) ≤ WithZero.exp (-(m : ℤ))) ∧
  (∀ y : Fv w, Valued.v y ≤ 1 → ∃ n : ℤ, IsNormCongruent l w m y n) ∧
  (∀ y n n', IsNormCongruent l w m y n → IsNormCongruent l w m y n' → (l : ℤ) ^ m ∣ n - n') ∧
  (∀ y y' n n', IsNormCongruent l w m y n → IsNormCongruent l w m y' n' → IsNormCongruent l w m (y * y') (n * n')) ∧ IsNormCongruent l w m 1 1 ∧
  (∀ y y' n, IsNormCongruent l w m y n → Valued.v (y' - y) ≤ WithZero.exp (-(m : ℤ)) → IsNormCongruent l w m y' n) ∧
  ∀ y n, Valued.v y = 1 → IsNormCongruent l w m y n → 0 < m → ¬ (l : ℤ) ∣ n
def NrmGl : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l m : ℕ), l.Prime →
  (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w) →
  (∀ (w : Pl F) (y : Fv w) n, (l : 𝓞 F) ∈ w.asIdeal → (IsNormCongruent l w m y n ↔ IsNormCongruent l (cP (E := F) w) m (UnitaryLift.cL (E := F) rfl y) n)) ∧
  ∀ S : Finset (Pl F), (∀ w, w ∈ S ↔ (l : 𝓞 F) ∈ w.asIdeal) →
    (∀ (a : 𝓞 F) (n : Pl F → ℤ), (∀ w ∈ S, IsNormCongruent l w m (algebraMap (𝓞 F) (Fv w) a) (n w)) →
      (l : ℤ) ^ m ∣ ∏ w ∈ S, n w - Algebra.norm ℤ a) ∧ S.card * commonResidueDegree F l = Module.finrank ℚ F
def TauEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (E₁ : LocalLiftingRing.Cf l), FiniteDimensional ℚ_[l] E₁ →
  ∃ E₂ : LocalLiftingRing.Cf l, E₁ ≤ E₂ ∧ FiniteDimensional ℚ_[l] E₂ ∧ ∀ E' : LocalLiftingRing.Cf l, E₂ ≤ E' →
    ∀ (m : ℕ) (A : Type) [CommRing A] [Algebra (LocalLiftingRing.OE E') A], (l : A) ^ m = 0 → ∀ w : Pl F, DegOne l w → HasFrm l w m A
def FintzenShinPairExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (l m : ℕ), l.Prime → 0 < m → DegOne l w →
  (∃ J lam, FintzenShinPairUnramified w l m J lam) ∧ ∃ J, IsIwahoriCongruenceSubgroup w m J ∧ IsOpen (J : Set (TameTaylorWilesSystems.Gv w 2)) ∧ J ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 ∧ (J.subgroupOf (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2)).Normal
def LargePrimePlacesUnramified : Prop := ∀ (C l : ℕ) (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F], l.Prime → LargeUnramifiedPrimes.Lrg C l F →
  ∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w
def StablePlaceSetExistsUnramified : Prop := ∀ (l : ℕ) (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (w₀ : Pl F) (n : ℕ), l.Prime →
  (∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w) → w₀ ∈ UnitaryTraceFormula.ovP F l → n ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F) →
  ∃ (Js : Finset (Pl F)) (b : ℕ), b < 4 * commonResidueDegree F l ∧ 2 * commonResidueDegree F l * Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧
    ∀ w ∈ Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ Js ∧ w ≠ w₀
end VH
end MiddleDegreeVanishing
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
namespace UnramifiedLocalFrame
variable {l : ℕ} [Fact l.Prime]
theorem phi_congr {A : Type} [CommRing A] (φ : ℤ_[l] →+* A) {m : ℕ} (hA : (l : A) ^ m = 0) {c c' : ℤ_[l]}
    (h : PadicInt.toZModPow m c = PadicInt.toZModPow m c') : φ c = φ c' := by
  have h1 : c - c' ∈ RingHom.ker (PadicInt.toZModPow (p := l) m) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨y, hy⟩ := h1
  have h2 : c = c' + (l : ℤ_[l]) ^ m * y := by rw [← hy]; ring
  rw [h2, map_add, map_mul, map_pow, map_natCast, hA, zero_mul, add_zero]
theorem phi_val {A : Type} [CommRing A] (φ : ℤ_[l] →+* A) {m : ℕ} (hA : (l : A) ^ m = 0) (c : ℤ_[l]) :
    φ c = ((PadicInt.toZModPow m c).val : A) := by
  have hn : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  rw [phi_congr φ hA (c' := (((PadicInt.toZModPow m c).val : ℕ) : ℤ_[l])), map_natCast]
  rw [map_natCast, ZMod.natCast_zmod_val]
theorem unit_sub {R : Type} [CommRing R] [IsDomain R] {n : ℕ} (hn : IsUnit (n : R)) {x y : R} (hx : x ^ n = 1)
    (hy : y ^ n = 1) (hxy : x ≠ y) : IsUnit (x - y) := by
  have h0 : ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) = 0 := by
    have h1 := geom_sum₂_mul x y n
    rw [hx, hy, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hxy)
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hd : x - y ∣ ∑ i ∈ Finset.range n, (x ^ i * y ^ (n - 1 - i) - y ^ (n - 1)) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h2 : y ^ (n - 1) = y ^ i * y ^ (n - 1 - i) := by rw [← pow_add]; congr 1; omega
    rw [h2, ← sub_mul]
    exact Dvd.dvd.mul_right (sub_dvd_pow_sub_pow x y i) _
  rw [Finset.sum_sub_distrib, h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_sub, dvd_neg] at hd
  have hyu : IsUnit y := IsUnit.of_pow_eq_one hy hn0
  exact isUnit_of_dvd_unit hd (hn.mul (hyu.pow _))
theorem frame {O R A : Type} [CommRing O] [Algebra ℤ_[l] O] [CommRing R] [IsDomain R] [Algebra ℤ_[l] R] [CommRing A]
    (g : R →+* A) (pb : PowerBasis ℤ_[l] O) {d : ℕ} (hd : pb.dim = d) (z : Fin d → R)
    (hz : ∀ i, aeval (z i) (minpoly ℤ_[l] pb.gen) = 0) (hu : ∀ i j, i ≠ j → IsUnit (z i - z j)) {m : ℕ}
    (hA : (l : A) ^ m = 0) :
    ∃ (τ : Fin d → (O →+* A)) (b : Matrix (Fin d) (Fin d) A) (B : Module.Basis (Fin d) ℤ_[l] O), IsUnit b.det ∧
      (∀ x i, τ i x = ∑ j, ((PadicInt.toZModPow m (B.repr x j)).val : A) * b j i) ∧
      ∀ y, ∏ i, τ i y = g (algebraMap ℤ_[l] R (Algebra.norm ℤ_[l] y)) := by
  subst hd
  let σ : Fin pb.dim → (O →ₐ[ℤ_[l]] R) := fun i => pb.lift (z i) (hz i)
  have hσ : ∀ i, σ i pb.gen = z i := fun i => pb.lift_gen _ _
  have hinj : Function.Injective z := fun i j h => by
    by_contra hij
    exact (hu i j hij).ne_zero (sub_eq_zero.2 h)
  have hexp : ∀ (x : O) i, σ i x = ∑ j, algebraMap ℤ_[l] R (pb.basis.repr x j) * z i ^ (j : ℕ) := fun x i => by
    conv_lhs => rw [← pb.basis.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, pb.coe_basis, map_pow, hσ, Algebra.smul_def]
  have hV : IsUnit (vandermonde z).det := by
    rw [det_vandermonde]
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ => ?_
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun j hj => ?_
    exact hu j i (ne_of_gt (Finset.mem_Ioi.1 hj))
  refine ⟨fun i => g.comp (σ i : O →+* R), ((vandermonde z).transpose).map g, pb.basis, ?_, fun x i => ?_, fun y => ?_⟩
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose]
    exact hV.map g
  · simp only [RingHom.comp_apply, RingHom.coe_coe, hexp, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_apply, transpose_apply, vandermonde_apply, ← phi_val (g.comp (algebraMap ℤ_[l] R)) (by simpa using hA)]
    rfl
  · simp only [RingHom.comp_apply, RingHom.coe_coe, ← map_prod]
    congr 1
    have hM : (vandermonde z) * (Algebra.leftMulMatrix pb.basis y).map (algebraMap ℤ_[l] R) =
        diagonal (fun i => σ i y) * vandermonde z := by
      ext i j
      rw [diagonal_mul, mul_apply]
      have h1 : σ i y * z i ^ (j : ℕ) = ∑ k, algebraMap ℤ_[l] R (pb.basis.repr (y * pb.basis j) k) * z i ^ (k : ℕ) := by
        rw [← hexp, map_mul, pb.coe_basis]
        simp only [map_pow, hσ]
      rw [vandermonde_apply, h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_apply, Algebra.leftMulMatrix_eq_repr_mul, vandermonde_apply, mul_comm]
    have h2 := congrArg det hM
    rw [det_mul, det_mul, det_diagonal, mul_comm, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← Algebra.norm_eq_matrix_det] at h2
    exact (mul_right_cancel₀ hV.ne_zero h2).symm
end UnramifiedLocalFrame
end VH
end MiddleDegreeVanishing
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
namespace IntegralRootPowerBasis
variable {l : ℕ} [Fact l.Prime]
theorem integral_root {O : Type} [CommRing O] [Nontrivial O] [Algebra ℤ_[l] O] {ζ : O} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) :
    IsIntegral ℤ_[l] ζ :=
  ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by simp [hζ]⟩
theorem adjoin_top {O : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] {ζ : O}
    (hsp : ∀ x : O, ∃ (k : ℕ) (y : O), x = ζ ^ k + (l : O) * y ∨ x = (l : O) * y) :
    Algebra.adjoin ℤ_[l] {ζ} = ⊤ := by
  have hl : (l : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  have hsm : ∀ y : O, (l : O) * y ∈ (IsLocalRing.maximalIdeal ℤ_[l]) • (⊤ : Submodule ℤ_[l] O) := fun y => by
    have h1 : (l : ℤ_[l]) • y = (l : O) * y := by rw [Algebra.smul_def, map_natCast]
    exact h1 ▸ Submodule.smul_mem_smul hl (Submodule.mem_top (x := y))
  have hpow : ∀ k : ℕ, ζ ^ k ∈ Subalgebra.toSubmodule (Algebra.adjoin ℤ_[l] {ζ}) := fun k =>
    (Subalgebra.mem_toSubmodule _).2 (pow_mem (Algebra.subset_adjoin (Set.mem_singleton ζ)) k)
  have h : (⊤ : Submodule ℤ_[l] O) ≤ Subalgebra.toSubmodule (Algebra.adjoin ℤ_[l] {ζ}) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson _) fun x _ => ?_
    obtain ⟨k, y, rfl | rfl⟩ := hsp x
    · exact Submodule.add_mem_sup (hpow k) (hsm y)
    · exact Submodule.mem_sup_right (hsm y)
  exact top_le_iff.1 fun x _ => h (Submodule.mem_top (x := x))
theorem exists_powerBasis_rootOfUnity {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Module.IsTorsionFree ℤ_[l] O]
    {ζ : O} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1)
    (hsp : ∀ x : O, ∃ (k : ℕ) (y : O), x = ζ ^ k + (l : O) * y ∨ x = (l : O) * y) :
    ∃ pb : PowerBasis ℤ_[l] O, pb.gen = ζ ∧ pb.dim = (minpoly ℤ_[l] ζ).natDegree ∧ minpoly ℤ_[l] ζ ∣ X ^ n - 1 :=
  ⟨PowerBasis.ofAdjoinEqTop' (integral_root hn hζ) (adjoin_top hsp),
    PowerBasis.ofAdjoinEqTop'_gen _ _, PowerBasis.ofAdjoinEqTop'_dim _ _,
    minpoly.isIntegrallyClosed_dvd (integral_root hn hζ) (by simp [hζ])⟩
theorem roots_ex {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (S : Subring K) [Algebra ℤ_[l] S] {P : ℤ_[l][X]}
    (hP : P.Monic) {n : ℕ} (hn : 0 < n) (hd : P ∣ X ^ n - 1) (hS : ∀ ρ : K, ρ ^ n = 1 → ρ ∈ S) :
    ∃ z : Fin P.natDegree → S, Function.Injective z ∧ (∀ i, aeval (z i) P = 0) ∧ ∀ i, z i ^ n = 1 := by
  let φ : ℤ_[l] →+* K := S.subtype.comp (algebraMap ℤ_[l] S)
  have hdK : P.map φ ∣ X ^ n - 1 := by
    have := Polynomial.map_dvd φ hd
    simpa using this
  have hsep : (P.map φ).Separable := Separable.of_dvd (X_pow_sub_one_separable_iff.2 (by exact_mod_cast hn.ne')) hdK
  have hnd := nodup_roots hsep
  have hcard : (P.map φ).roots.card = P.natDegree := by
    rw [← (hP.natDegree_map φ)]
    exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have hc2 : (P.map φ).roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have hρ : ∀ ρ ∈ (P.map φ).roots.toFinset, ρ ^ n = 1 ∧ eval₂ φ ρ P = 0 := fun ρ h => by
    have h1 := (mem_roots'.1 (Multiset.mem_toFinset.1 h)).2
    rw [IsRoot.def, eval_map] at h1
    refine ⟨?_, h1⟩
    obtain ⟨c, hc⟩ := hdK
    have h2 : eval ρ (X ^ n - 1 : K[X]) = 0 := by
      rw [hc, eval_mul, eval_map, h1, zero_mul]
    simpa [sub_eq_zero] using h2
  let e := (P.map φ).roots.toFinset.equivFinOfCardEq hc2
  refine ⟨fun i => ⟨(e.symm i : K), hS _ (hρ _ (e.symm i).2).1⟩, fun i j h => ?_, fun i => ?_, fun i => ?_⟩
  · exact e.symm.injective (Subtype.ext (congrArg (fun s : S => (s : K)) h))
  · apply Subtype.ext
    have h1 := (hρ _ (e.symm i).2).2
    rw [aeval_def]
    have h2 := hom_eval₂ P (algebraMap ℤ_[l] S) S.subtype (⟨(e.symm i : K), hS _ (hρ _ (e.symm i).2).1⟩ : S)
    exact h2.trans h1
  · exact Subtype.ext (by simpa using (hρ _ (e.symm i).2).1)
end IntegralRootPowerBasis
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
def UnramifiedUnitaryEmbedding : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l m : ℕ) (S₀ Λ T : Type) [CommRing S₀] [CommRing Λ]
  [CommRing T] [Algebra (GeometricSumRing S₀ (l ^ m)) Λ] [Algebra (GeometricSumRing S₀ (l ^ m)) T] (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4))
  (J' : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (L : Level (GeometricSumRing S₀ (l ^ m)) (UUa F)) (LM : Level (GeometricSumRing S₀ (l ^ m)) (GLa F 2))
  (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (ιP : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (w₀ : Pl F) (lam : J w₀ →* Multiplicative (ZMod (l ^ m)))
  (χ₀ : LM.K →* S₀ˣ) (Js : Finset (Pl F)) (aP : (L.res (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).Act T) (aM : LM.Act T) (b q : ℕ),
  l.Prime → 5 ≤ l → 0 < m → (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w ∧ cP (E := F) w ≠ w) →
  algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (AdjoinRoot.root _) = 1 →
  (∀ x : Λ, ∃ s : S₀, algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (AdjoinRoot.of _ s) = x) →
  (∀ γ, (ιP γ).1 = unitaryRationalToAdelic F γ.1) → IsLev J → L.K = unitaryProductLevel₃ J → LM.K = prodGL J' →
  (l : 𝓞 F) ∈ w₀.asIdeal → FintzenShinPairUnramified w₀ l m (J w₀) lam → IsIwahoriCongruenceSubgroup w₀ m (J' w₀) → IsIwahoriCongruenceSubgroup (cP (E := F) w₀) m (J' (cP (E := F) w₀)) →
  (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → w ≠ w₀ → J w = TameTaylorWilesSystems.Kx w 4 ∧ (w ≠ cP (E := F) w₀ → J' w = TameTaylorWilesSystems.Kx w 2)) →
  (∀ k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), k.1 ∈ L.K → Sa.pr k ∈ LM.K) → (∀ g ∈ LM.K, (Sa.sec g).1 ∈ L.K) →
  (∀ w, w ≠ w₀ → ∀ g ∈ TameTaylorWilesSystems.Kx w 4, ulB g.val = 1 → lowerRightBlock₂ g.val = 1 → lowerLeftBlock g.val = 0 → g ∈ J w) →
  (∀ (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (h : unitaryComponent w₀ k.1 ∈ J w₀) (h' : Sa.pr k ∈ LM.K), k.1 ∈ L.K → L.chi k.1 =
    AdjoinRoot.of _ (χ₀ ⟨_, h'⟩ : S₀) * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨_, h⟩)).val) →
  (∀ w ∈ Js, (l : 𝓞 F) ∈ w.asIdeal ∧ cP (E := F) w ∈ Js ∧ w ≠ w₀) →
  (∀ (g : LM.K) (n : Pl F → ℤ), (∀ w ∈ Js, IsNormCongruent l w m (localComponentGL w g.1).val.det (n w)) →
    algebraMap _ Λ (LM.χ g : GeometricSumRing S₀ (l ^ m)) =
      algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (AdjoinRoot.of _ (χ₀ g : S₀)) * ∏ w ∈ Js, (n w : Λ) ^ 2) →
  (∀ t, aM.op t - MonoidAlgebra.mapDomain Sa.pr (aP.op t) ∈ LM.ideal) →
  (∀ t, ∀ h ∈ (aP.op t).coeff.support, IsTrivialAbovePrime l h.1) → b < 4 * commonResidueDegree F l →
  (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → HasFrm l w m Λ) →
  ∃ α : coh aM Λ (rationalToAdelicGL₅ F 2) q →ₗ[T] coh aP (RingHom.ker (algebraMap (GeometricSumRing S₀ (l ^ m)) Λ)) ιP (2 * commonResidueDegree F l * Js.card + b + q + 1),
    Function.Injective α
def BasePlaceCoordinatesExist : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (l m : ℕ) (J : Subgroup (TameTaylorWilesSystems.Gv w 4))
  (lam : J →* Multiplicative (ZMod (l ^ m))), l.Prime → 5 ≤ l → 0 < m → DegOne l w → FintzenShinPairUnramified w l m J lam →
  ∃ c : Fin (commonResidueDegree F l) → Fin 4 → TameTaylorWilesSystems.Gv w 4 → ZMod (l ^ m),
    (∀ k (hk : k ∈ J), lowerLeftBlock k.val = 0 → c ⟨0, commonResidueDegree_pos l⟩ 0 k = Multiplicative.toAdd (lam ⟨k, hk⟩)) ∧
    (∀ i j k k', k ∈ J → k' ∈ J → lowerLeftBlock k.val = 0 → lowerLeftBlock k'.val = 0 → c i j (k * k') = c i j k + c i j k') ∧
    (∀ t : Fin (commonResidueDegree F l) → Fin 4 → ZMod (l ^ m), ∃ B, blockUnipotent B ∈ J ∧ ∀ i j, c i j (blockUnipotent B) = t i j) ∧
    (∀ B, blockUnipotent B ∈ J → ((∀ i j, c i j (blockUnipotent B) = 0) ↔ blockUnipotent (((l : Fv w) ^ m)⁻¹ • B) ∈ J)) ∧
    ∀ B, (∀ i j, Valued.v (B i j) ≤ WithZero.exp (-(2 * m + 1 : ℤ))) → blockUnipotent B ∈ J ∧ ∀ i j, c i j (blockUnipotent B) = 0
def BlocksU : Prop := ∀ (Λ R : Type) [CommRing Λ] [Group R] (k f b c : ℕ)
  (A D : R →* (Fin (k + 1) × Fin (f + 1) → GL (Fin 2) Λ)) (Js : Finset (Fin (k + 1))), IsUnit (6 : Λ) → b < 4 * (f + 1) → 0 ∉ Js →
  (∀ r i, A r (0, i) = 1 ∧ D r (0, i) = 1) → c = 4 * (f + 1) * Js.card + b →
  ∃ (B : Blocks Λ (Fin (k + 1) × Fin (f + 1) → Matrix (Fin 2) (Fin 2) Λ) R (c + 1)) (B' : Blocks Λ _ R c),
    (∀ r v i, B.ρ r v i = (A r i).val * v i * (D r i)⁻¹.val) ∧ B'.ρ = B.ρ ∧ B'.ξ = B.ξ ∧
    (∀ r, (B.ξ r : Λ) = ∏ i ∈ Js, ∏ j, ((A r (i, j)).val.det * (D r (i, j))⁻¹.val.det) ^ 2) ∧
    ∀ v, B.φ v = -(v 0 (0, 0) 0 0) * B'.φ (Fin.tail v)
def PsiEx2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (E₁ : LocalLiftingRing.Cf l) (m : ℕ)
  (X : Finset (Pl F)), FiniteDimensional ℚ_[l] E₁ → (∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w) → (∀ w ∈ X, w ∉ UnitaryTraceFormula.ovP F l) →
  (∀ u : (𝓞 F)ˣ, (∀ w ∈ X, (u : 𝓞 F) - 1 ∈ w.asIdeal) → ∃ y : (𝓞 F)ˣ, u = y ^ (l ^ m * (l - 1))) →
  ∃ E' : LocalLiftingRing.Cf l, E₁ ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧ ∀ (A : Type) [CommRing A] [Algebra (LocalLiftingRing.OE E') A], (l : A) ^ m = 0 →
    (∀ w ∈ UnitaryTraceFormula.ovP F l, HasFrm l w m A) ∧
    (∃ cyc : LocalGlobalTorsion.RC F A, (∀ a, ∃ o : LocalLiftingRing.OE E', (cyc.η a : A) = algebraMap _ _ o) ∧
      (∀ w ∉ UnitaryTraceFormula.ovP F l, cyc.Unr w ∧ ∀ ϖ, TameTaylorWilesSystems.Unif ϖ → (cyc.loc w ϖ.val : A) = LocalGlobalTorsion.qw w) ∧
      ∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ y (n : ℤ), Valued.v y = 1 → IsNormCongruent l w m y n → (cyc.loc w y : A) * n = 1) ∧
    ∀ Js : Set (Pl F), Js ⊆ UnitaryTraceFormula.ovP F l → ∃ ψ : LocalGlobalTorsion.RC F A, (∀ a, ∃ o : LocalLiftingRing.OE E', (ψ.η a : A) = algebraMap _ _ o) ∧
      (∀ w ∉ X, w ∉ Js → ψ.Unr w) ∧ (∀ w ∈ X, ∀ y, Valued.v (y - 1) < 1 → ψ.loc w y = 1) ∧
      ∀ w ∈ Js, ∀ y (n : ℤ), Valued.v y = 1 → IsNormCongruent l w m y n → (ψ.loc w y : A) * n ^ 2 = 1
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
open _root_.ArithmeticGroupCohomology.EmbeddingValuationBounds
namespace UnramifiedLocalCoordinates
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

def integralCoordsExtend (l m : ℕ) (κ : LocalIntegers w →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))) (x : Fv w) : Fin (commonResidueDegree F l) → ZMod (l ^ m) :=
  if h : Valued.v x ≤ 1 then κ ⟨x, h⟩ else 0

theorem crdW_coe_eq {l m : ℕ} (κ : LocalIntegers w →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))) (x : LocalIntegers w) :
    integralCoordsExtend l m κ (x : Fv w) = κ x := by
  have h : Valued.v (x : Fv w) ≤ 1 := x.2
  rw [integralCoordsExtend, dif_pos h]

theorem crdW_add_of_valuation_le_one {l m : ℕ} (κ : LocalIntegers w →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))) {x y : Fv w}
    (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : integralCoordsExtend l m κ (x + y) = integralCoordsExtend l m κ x + integralCoordsExtend l m κ y := by
  obtain ⟨a, rfl⟩ : ∃ a : LocalIntegers w, (a : Fv w) = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : LocalIntegers w, (b : Fv w) = y := ⟨⟨y, hy⟩, rfl⟩
  have e : (a : Fv w) + (b : Fv w) = ((a + b : LocalIntegers w) : Fv w) := rfl
  rw [e, crdW_coe_eq, crdW_coe_eq, crdW_coe_eq, map_add]

theorem crdW_eq_zero_of_valuation_le {l m : ℕ} {κ : LocalIntegers w →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))} (hκ : IsCoordinateModPower l w m κ) {x : Fv w}
    (hx : Valued.v x ≤ WithZero.exp (-(m : ℤ))) : integralCoordsExtend l m κ x = 0 := by
  have h1 : Valued.v x ≤ 1 := hx.trans (by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_le_exp.2 (by omega))
  obtain ⟨a, rfl⟩ : ∃ a : LocalIntegers w, (a : Fv w) = x := ⟨⟨x, h1⟩, rfl⟩
  rw [crdW_coe_eq]
  exact (hκ.2 a).2 hx

theorem valuation_le_of_crdW_eq_zero {l m : ℕ} {κ : LocalIntegers w →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))} (hκ : IsCoordinateModPower l w m κ) {x : Fv w}
    (hx : Valued.v x ≤ 1) (h : integralCoordsExtend l m κ x = 0) : Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
  obtain ⟨a, rfl⟩ : ∃ a : LocalIntegers w, (a : Fv w) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [crdW_coe_eq] at h
  exact (hκ.2 a).1 h

theorem mem_unip {l m : ℕ} {J : Subgroup (TameTaylorWilesSystems.Gv w 4)} {lam : J →* Multiplicative (ZMod (l ^ m))}
    (hJ : FintzenShinPairUnramified w l m J lam) (B : Matrix (Fin 2) (Fin 2) (Fv w)) : blockUnipotent B ∈ J ↔ TT w m B := by
  rw [hJ.mem, ← upperBlockNilpotent_mem_filtration_iff]
  have e : (blockUnipotent B).val - 1 = upperBlockNilpotent B := by
    show 1 + upperBlockNilpotent B - 1 = upperBlockNilpotent B
    rw [add_sub_cancel_left]
  rw [e]

theorem valuation_fj_le_one {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {B : Matrix (Fin 2) (Fin 2) (Fv w)}
    (hB : TT w m B) (j : Fin 4) : Valued.v (fj w l m B j) ≤ 1 := by
  have h : TT w (m + (0 : ℤ)) B := by simpa using hB
  simpa using valued_fj_le_exp_neg hv h j

theorem crdW_fj_eq_zero {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ))
    {κ : LocalIntegers w →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))} (hκ : IsCoordinateModPower l w m κ) {B : Matrix (Fin 2) (Fin 2) (Fv w)}
    (hB : TT w (2 * m) B) (j : Fin 4) : integralCoordsExtend l m κ (fj w l m B j) = 0 := by
  have h : TT w (m + (m : ℤ)) B := by rwa [← two_mul]
  exact crdW_eq_zero_of_valuation_le hκ (valued_fj_le_exp_neg hv h j)

theorem v_pow_mul_int {l : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (a : ℕ) (z : LocalIntegers w) :
    Valued.v ((l : Fv w) ^ a * (z : Fv w)) ≤ WithZero.exp (-(a : ℤ)) := by
  rw [map_mul, v_pow hv]
  exact mul_le_of_le_one_right' z.2

theorem exists_matrix_integral_coordinates {l m : ℕ} (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (n : Fin 4 → LocalIntegers w) :
    ∃ B, TT w m B ∧ ∀ j, fj w l m B j = (n j : Fv w) := by
  have hl0 : (l : Fv w) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  refine ⟨!![(l : Fv w) ^ m * ((n 0 - n 1 : LocalIntegers w) : Fv w), (l : Fv w) ^ m * (n 2 : Fv w);
    (l : Fv w) ^ (m + 1) * (n 3 : Fv w), (l : Fv w) ^ m * (n 1 : Fv w)], ⟨?_, ?_⟩, ?_⟩
  · simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact v_pow_mul_int hv m _
    · exact v_pow_mul_int hv m _
    · exact (v_pow_mul_int hv (m + 1) _).trans (WithZero.exp_le_exp.2 (by push_cast; omega))
    · exact v_pow_mul_int hv m _
  · exact (v_pow_mul_int hv (m + 1) _).trans (WithZero.exp_le_exp.2 (by push_cast; omega))
  · intro j
    fin_cases j
    · show ((l : Fv w) ^ m * ((n 0 - n 1 : LocalIntegers w) : Fv w) + (l : Fv w) ^ m * (n 1 : Fv w)) / (l : Fv w) ^ m = (n 0 : Fv w)
      have e : ((n 0 - n 1 : LocalIntegers w) : Fv w) = (n 0 : Fv w) - (n 1 : Fv w) := rfl
      rw [e]
      field_simp
      ring
    · show (l : Fv w) ^ m * (n 1 : Fv w) / (l : Fv w) ^ m = (n 1 : Fv w)
      field_simp
    · show (l : Fv w) ^ m * (n 2 : Fv w) / (l : Fv w) ^ m = (n 2 : Fv w)
      field_simp
    · show (l : Fv w) ^ (m + 1) * (n 3 : Fv w) / (l : Fv w) ^ (m + 1) = (n 3 : Fv w)
      field_simp

end UnramifiedLocalCoordinates
open UnramifiedLocalCoordinates

theorem basePlaceCoordinatesExist_of_resMap (hR : ResMap) : BasePlaceCoordinatesExist := by
  intro F _ _ w l m J lam hl _ _ hd hJ
  have hv := hd.2.2
  obtain ⟨⟨κ, hκ, h0⟩, -⟩ := hR F w l m hl hd
  have hT : ∀ k, k ∈ J → TT w m (upperRightBlock₂ k.val) ∧ TT w m (ulB (k.val - 1)) ∧ TT w m (lowerRightBlock₂ (k.val - 1)) := fun k hk => by
    have hp := (hJ.mem k).1 hk
    exact ⟨by simpa only [upperRightBlock_sub_one] using blockFiltration_upperRightBlock hp, blockFiltration_upperLeftBlock hp, TT_lr hp⟩
  refine ⟨fun i j k => integralCoordsExtend l m κ (fj w l m (upperRightBlock₂ k.val) j) i, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk hll
    have hi := valuation_fj_le_one hv (hT k hk).1 0
    obtain ⟨x, hx⟩ : ∃ x : LocalIntegers w, (x : Fv w) = fj w l m (upperRightBlock₂ k.val) 0 := ⟨⟨_, hi⟩, rfl⟩
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (localZModSurjection l w m x)
    have e21 : k.val 2 1 = 0 := congrFun (congrFun hll 0) 1
    have e30 : k.val 3 0 = 0 := congrFun (congrFun hll 1) 0
    have hc : HasZModImage l w m ((k.val 0 2 + k.val 2 1 + k.val 1 3 + k.val 3 0 / l) / (l : Fv w) ^ m) n := by
      rw [e21, e30, zero_div, add_zero, add_zero]
      exact ⟨x, hx, hn.symm⟩
    show integralCoordsExtend l m κ (fj w l m (upperRightBlock₂ k.val) 0) _ = _
    rw [← hx, crdW_coe_eq, h0, hJ.val ⟨k, hk⟩ n hc, hn]
  · intro i j k k' hk hk' _ _
    obtain ⟨h1, h2, -⟩ := hT k hk
    obtain ⟨h1', -, h3'⟩ := hT k' hk'
    have hE : TT w (2 * m) (ulB (k.val - 1) * upperRightBlock₂ k'.val + upperRightBlock₂ k.val * lowerRightBlock₂ (k'.val - 1)) := by
      have a := TT_mul h2 h1'
      have b := TT_mul h1 h3'
      rw [← two_mul] at a b
      exact TT_add a b
    show integralCoordsExtend l m κ (fj w l m (upperRightBlock₂ (k.val * k'.val)) j) i = _
    have hS : Valued.v (fj w l m (upperRightBlock₂ k.val) j + fj w l m (upperRightBlock₂ k'.val) j) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (valuation_fj_le_one hv h1 j) (valuation_fj_le_one hv h1' j))
    rw [upperRightBlock_mul_eq_add_add, fj_matrix_add, fj_matrix_add, crdW_add_of_valuation_le_one κ hS (valuation_fj_le_one hv (TT_anti (by omega) hE) j), crdW_fj_eq_zero hv hκ hE, add_zero,
      crdW_add_of_valuation_le_one κ (valuation_fj_le_one hv h1 j) (valuation_fj_le_one hv h1' j)]
    rfl
  · intro t
    choose n hn using fun j => hκ.1 (fun i => t i j)
    obtain ⟨B, hB, hf⟩ := exists_matrix_integral_coordinates (w := w) (l := l) (m := m) hv n
    refine ⟨B, (mem_unip hJ B).2 hB, fun i j => ?_⟩
    show integralCoordsExtend l m κ (fj w l m (upperRightBlock₂ (blockUnipotent B).val) j) i = _
    rw [upperRightBlock_blockUnipotent_val, hf, crdW_coe_eq, hn]
  · intro B hB
    have hT' := (mem_unip hJ B).1 hB
    rw [mem_unip hJ, TT_smul hv]
    constructor
    · intro h1
      refine blockFiltration_of_coordinates_le hv fun j => valuation_le_of_crdW_eq_zero hκ (valuation_fj_le_one hv hT' j) ?_
      funext i
      have := h1 i j
      rw [Pi.zero_apply]
      simpa only [upperRightBlock_blockUnipotent_val] using this
    · intro h2 i j
      show integralCoordsExtend l m κ (fj w l m (upperRightBlock₂ (blockUnipotent B).val) j) i = 0
      rw [upperRightBlock_blockUnipotent_val, crdW_fj_eq_zero hv hκ h2]
      rfl
  · intro B hB
    have h2 : TT w (2 * m) B := ⟨fun i j => (hB i j).trans (WithZero.exp_le_exp.2 (by omega)), hB 1 0⟩
    refine ⟨(mem_unip hJ B).2 (TT_anti (by omega) h2), fun i j => ?_⟩
    show integralCoordsExtend l m κ (fj w l m (upperRightBlock₂ (blockUnipotent B).val) j) i = 0
    rw [upperRightBlock_blockUnipotent_val, crdW_fj_eq_zero hv hκ h2]
    rfl

end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
open _root_.ArithmeticGroupCohomology.SiegelIntegralityBlocks
namespace UnramifiedIntegralLevel
variable {F : Type} [Field F] [NumberField F]
def toIntW {w : Pl F} (x : Fv w) : LocalIntegers w :=
  if h : Valued.v x ≤ 1 then ⟨x, mem_localIntegerSubring₂.2 h⟩ else 0
theorem toIntW_coe {w : Pl F} {x : Fv w} (h : Valued.v x ≤ 1) : (toIntW x : Fv w) = x := by
  simp [toIntW, h]
structure IsBasePlaceLevelData (w : Pl F) (l m f : ℕ) (U₀ : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv w)))
    (κ₀ : Matrix (Fin 2) (Fin 2) (Fv w) → Fin f → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))) : Prop where
  int : ∀ B ∈ U₀, ∀ i j, Valued.v (B i j) ≤ 1
  add : ∀ B ∈ U₀, ∀ B' ∈ U₀, κ₀ (B + B') = κ₀ B + κ₀ B'
  surj : ∀ t, ∃ B ∈ U₀, κ₀ B = t
  ker : ∀ B ∈ U₀, κ₀ B = 0 ↔ ((l : Fv w) ^ m)⁻¹ • B ∈ U₀
  small : ∀ B, (∀ i j, Valued.v (B i j) ≤ WithZero.exp (-(2 * m + 1 : ℤ))) → B ∈ U₀ ∧ κ₀ B = 0
variable [IsCMField F]
def skewLatticeCoords {k l m f : ℕ} (wl : Fin (k + 1) → Pl F) (κ : ∀ i, LocalIntegers (wl i) →+ (Fin f → ZMod (l ^ m)))
    (κ₀ : Matrix (Fin 2) (Fin 2) (Fv (wl 0)) → Fin f → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))) (M : GLa F 2)
    (c : Matrix (Fin 2) (Fin 2) F) : Fin (k + 1) × Fin f → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m)) := fun p =>
  if p.1 = 0 then κ₀ (localTMatrix (wl 0) M c) p.2 else Matrix.of fun a b => κ p.1 (toIntW (localTMatrix (wl p.1) M c a b)) p.2
end UnramifiedIntegralLevel
open UnramifiedIntegralLevel
def SkewLatticeUnramified : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l m k : ℕ) (wl : Fin (k + 1) → Pl F)
  (M : GLa F 2) (U₀ : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv (wl 0))))
  (κ₀ : Matrix (Fin 2) (Fin 2) (Fv (wl 0)) → Fin (commonResidueDegree F l) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m)))
  (κ : ∀ i, LocalIntegers (wl i) →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))), l.Prime → 5 ≤ l → 0 < m →
  (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w ∧ cP (E := F) w ≠ w) →
  (∀ i, (l : 𝓞 F) ∈ (wl i).asIdeal) → (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → ∃ i, w = wl i ∨ w = cP (E := F) (wl i)) →
  Function.Injective wl → (∀ i j, wl i ≠ cP (E := F) (wl j)) →
  (∀ i, IsCoordinateModPower l (wl i) m (κ i)) → IsBasePlaceLevelData (wl 0) l m (commonResidueDegree F l) U₀ κ₀ →
  AddGroup.FG (skewLatticeGroup wl M U₀) ∧ (∀ t, ∃ c ∈ skewLatticeGroup wl M U₀, skewLatticeCoords wl κ κ₀ M c = t) ∧
  (∀ c ∈ skewLatticeGroup wl M U₀, ∀ c' ∈ skewLatticeGroup wl M U₀, skewLatticeCoords wl κ κ₀ M (c + c') = skewLatticeCoords wl κ κ₀ M c + skewLatticeCoords wl κ κ₀ M c') ∧
  ∀ c ∈ skewLatticeGroup wl M U₀, skewLatticeCoords wl κ κ₀ M c = 0 ↔ ∃ h ∈ skewLatticeGroup wl M U₀, c = (l ^ m : ℕ) • h
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
namespace PadicRankOfLocalIntegers
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {l : ℕ}

theorem val_pow (h : DegOne l w) (m : ℕ) : Valued.v ((l : Fv w) ^ m) = WithZero.exp (-(m : ℤ)) := by
  rw [map_pow, h.2.2, ← WithZero.exp_nsmul]; simp

theorem prime_pow_ne_zero_local (h : DegOne l w) (m : ℕ) : (l : Fv w) ^ m ≠ 0 := by
  intro e; have := val_pow h m; rw [e, map_zero] at this; exact WithZero.exp_ne_zero this.symm

theorem mem_int {x : Fv w} (hx : Valued.v x ≤ 1) : x ∈ w.adicCompletionIntegers F :=
  (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hx

theorem int_le (x : LocalIntegers w) : Valued.v (x : Fv w) ≤ 1 :=
  (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 x.2

theorem val_le_iff (h : DegOne l w) (m : ℕ) (x : LocalIntegers w) :
    Valued.v (x : Fv w) ≤ WithZero.exp (-(m : ℤ)) ↔ (l : LocalIntegers w) ^ m ∣ x := by
  constructor
  · intro hx
    have hz : Valued.v ((x : Fv w) / (l : Fv w) ^ m) ≤ 1 := by
      rw [map_div₀, val_pow h, div_le_iff₀ (by simp), one_mul]; exact hx
    refine ⟨⟨_, mem_int hz⟩, Subtype.ext ?_⟩
    have := prime_pow_ne_zero_local h m
    push_cast
    field_simp
  · rintro ⟨z, rfl⟩
    have : (((l : LocalIntegers w) ^ m * z : LocalIntegers w) : Fv w) = (l : Fv w) ^ m * (z : Fv w) := by push_cast; rfl
    rw [this, map_mul, val_pow h]
    exact mul_le_of_le_one_right' (int_le z)

theorem small (y : Fv w) {s : Set (Fv w)} (hs : s ∈ nhds y) :
    ∃ k : ℕ, ∀ x, Valued.v (x - y) ≤ WithZero.exp (-(k : ℤ)) → x ∈ s := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hs
  have h0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
    simp
  refine ⟨(1 - WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)).toNat, fun x hx => hγ ?_⟩
  refine (Valuation.restrict_lt_iff_lt_embedding _).2 (lt_of_le_of_lt hx ?_)
  conv_rhs => rw [← WithZero.exp_log h0]
  exact WithZero.exp_lt_exp.2 (by omega)

theorem complete_int : CompleteSpace (LocalIntegers w) :=
  (Valued.isClosed_valuationSubring (Fv w)).completeSpace_coe

abbrev intIm (l : ℕ) [Fact l.Prime] : Subring ℤ_[l] := (Int.castRingHom ℤ_[l]).range

def intEq (l : ℕ) [Fact l.Prime] : ℤ ≃+* intIm l :=
  RingEquiv.ofBijective (Int.castRingHom ℤ_[l]).rangeRestrict
    ⟨fun _ _ e => Int.cast_injective (α := ℤ_[l]) (congrArg Subtype.val e), RingHom.rangeRestrict_surjective _⟩

theorem val_int (h : DegOne l w) (k : ℕ) (n : ℤ) (hn : (l : ℤ) ^ k ∣ n) :
    Valued.v (n : Fv w) ≤ WithZero.exp (-(k : ℤ)) := by
  obtain ⟨c, rfl⟩ := hn
  have := (val_le_iff h k ((((l : ℤ) ^ k * c : ℤ)) : LocalIntegers w)).2 ⟨c, by push_cast; ring⟩
  simpa using this

theorem nonempty_padicInt_ringHom [Fact l.Prime] (h : DegOne l w) : Nonempty (ℤ_[l] →+* LocalIntegers w) := by
  have := complete_int (w := w)
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  let f : intIm l →+* LocalIntegers w := (Int.castRingHom (LocalIntegers w)).comp ((intEq l).symm : intIm l →+* ℤ)
  have hf : UniformContinuous f := by
    refine uniformContinuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero, tendsto_subtype_rng]
    intro s hs
    obtain ⟨k, hk⟩ := small _ hs
    refine Filter.mem_map.2 (Filter.mem_of_superset (Metric.ball_mem_nhds 0 (ε := (l : ℝ) ^ (-(k : ℤ))) (zpow_pos hl _)) fun x hx => hk _ ?_)
    have hn : (((intEq l).symm x : ℤ) : ℤ_[l]) = x.1 := congrArg Subtype.val ((intEq l).apply_symm_apply x)
    have hx' : ‖(((intEq l).symm x : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := by
      rw [hn]; exact le_of_lt (by simpa [Subtype.dist_eq] using hx)
    have := val_int h k _ (PadicInt.norm_int_le_pow_iff_dvd.1 hx')
    simpa [f] using this
  exact ⟨IsDenseInducing.extendRingHom (i := (intIm l).subtype) (f := f)
    isUniformEmbedding_subtype_val.isUniformInducing
    (PadicInt.denseRange_intCast.mono (by rintro _ ⟨n, rfl⟩; exact ⟨⟨_, n, rfl⟩, rfl⟩)) hf⟩

def integersToLocalIntegers (w : Pl F) : 𝓞 F →+* LocalIntegers w :=
  ((algebraMap F (Fv w)).comp (algebraMap (𝓞 F) F)).codRestrict (w.adicCompletionIntegers F) fun a => mem_int (by
    rw [RingHom.comp_apply, _root_.ArithmeticGroupCohomology.FintzenShinCharacter.val_alg]; exact HeightOneSpectrum.valuation_le_one w a)

theorem emb_lt_iff (a : 𝓞 F) : Valued.v (integersToLocalIntegers w a : Fv w) < 1 ↔ a ∈ w.asIdeal := by
  change Valued.v (algebraMap F (Fv w) (algebraMap (𝓞 F) F a)) < 1 ↔ _
  rw [_root_.ArithmeticGroupCohomology.FintzenShinCharacter.val_alg, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_lt_one_iff_mem w a

theorem emb_dvd_iff (h : DegOne l w) (a : 𝓞 F) : (l : LocalIntegers w) ∣ integersToLocalIntegers w a ↔ a ∈ w.asIdeal := by
  rw [← emb_lt_iff, ← pow_one (l : LocalIntegers w), ← val_le_iff h]
  refine ⟨fun e => lt_of_le_of_lt e ?_, fun e => by simpa using _root_.ArithmeticGroupCohomology.FintzenShinCharacter.lt_one_le e⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem step (h : DegOne l w) (y : LocalIntegers w) : ∃ a : 𝓞 F, (l : LocalIntegers w) ∣ y - integersToLocalIntegers w a := by
  obtain ⟨a, ha⟩ := _root_.ArithmeticGroupCohomology.FintzenShinCharacter.ex_glob (y : Fv w) (int_le y)
  refine ⟨a, ?_⟩
  rw [← pow_one (l : LocalIntegers w), ← val_le_iff h]
  change Valued.v ((y : Fv w) - algebraMap F (Fv w) (algebraMap (𝓞 F) F a)) ≤ _
  simpa using _root_.ArithmeticGroupCohomology.FintzenShinCharacter.lt_one_le ha

theorem step_q (h : DegOne l w) (y : LocalIntegers w) : ∃ q : 𝓞 F ⧸ w.asIdeal, (l : LocalIntegers w) ∣ y - integersToLocalIntegers w q.out := by
  obtain ⟨a, ha⟩ := step h y
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  have e : (Ideal.Quotient.mk w.asIdeal a).out - a ∈ w.asIdeal :=
    Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _)
  have := (emb_dvd_iff h _).2 e
  have e2 : y - integersToLocalIntegers w (Ideal.Quotient.mk w.asIdeal a).out = (y - integersToLocalIntegers w a) - integersToLocalIntegers w ((Ideal.Quotient.mk w.asIdeal a).out - a) := by
    simp
  rw [e2]; exact dvd_sub ha this

theorem fin_res (h : DegOne l w) (hl : l.Prime) : Finite (𝓞 F ⧸ w.asIdeal) :=
  Nat.finite_of_card_ne_zero (by rw [h.2.1]; exact pow_ne_zero _ hl.ne_zero)

variable [Fact l.Prime] [Algebra ℤ_[l] (LocalIntegers w)]

theorem alg_val (h : DegOne l w) {x : ℤ_[l]} {k : ℕ} (hx : ‖x‖ ≤ (l : ℝ) ^ (-(k : ℤ))) :
    Valued.v (algebraMap ℤ_[l] (LocalIntegers w) x : Fv w) ≤ WithZero.exp (-(k : ℤ)) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow x k).1 hx)
  rw [val_le_iff h]
  exact ⟨algebraMap _ _ y, by simp [mul_comm]⟩

theorem alg_cont (h : DegOne l w) : Continuous fun x : ℤ_[l] => (algebraMap ℤ_[l] (LocalIntegers w) x : Fv w) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  let g : ℤ_[l] →+ Fv w := (w.adicCompletionIntegers F).subtype.toAddMonoidHom.comp (algebraMap ℤ_[l] (LocalIntegers w)).toAddMonoidHom
  refine continuous_of_continuousAt_zero g ?_
  rw [ContinuousAt, map_zero]
  intro s hs
  obtain ⟨k, hk⟩ := small _ hs
  refine Filter.mem_map.2 (Filter.mem_of_superset (Metric.ball_mem_nhds 0 (ε := (l : ℝ) ^ (-(k : ℤ))) (zpow_pos hl _)) fun x hx => hk _ ?_)
  have hx' : ‖x‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := le_of_lt (by simpa using hx)
  simpa [g] using alg_val h hx'

theorem smul_coe (c : ℤ_[l]) (b : LocalIntegers w) : ((c • b : LocalIntegers w) : Fv w) = (algebraMap ℤ_[l] (LocalIntegers w) c : Fv w) * (b : Fv w) := by
  rw [Algebra.smul_def]; rfl

theorem finite_localIntegers (h : DegOne l w) : Module.Finite ℤ_[l] (LocalIntegers w) := by
  have := fin_res h (Fact.out : l.Prime)
  have := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)
  let b : (𝓞 F ⧸ w.asIdeal) → LocalIntegers w := fun q => integersToLocalIntegers w q.out
  let N := Submodule.span ℤ_[l] (Set.range b)
  have hs : ∀ y, ∃ q, (l : LocalIntegers w) ∣ y - b q := step_q h
  have hk : ∀ (k : ℕ) y, ∃ n ∈ N, (l : LocalIntegers w) ^ k ∣ y - n := fun k y => by
    induction k with
    | zero => exact ⟨0, N.zero_mem, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn, z, hz⟩ := ih
      obtain ⟨q, c, hc⟩ := hs z
      refine ⟨n + (l : ℤ_[l]) ^ k • b q, N.add_mem hn (N.smul_mem _ (Submodule.subset_span ⟨q, rfl⟩)), c, ?_⟩
      have e : z = b q + l * c := by rw [← hc]; ring
      have e2 : y = n + (l : LocalIntegers w) ^ k * z := by rw [← hz]; ring
      rw [Algebra.smul_def, map_pow, map_natCast, e2, e]; ring
  let Ψ : ((𝓞 F ⧸ w.asIdeal) → ℤ_[l]) → Fv w := fun c => ((∑ q, c q • b q : LocalIntegers w) : Fv w)
  have hΨ : Continuous Ψ := by
    have e : Ψ = fun c => ∑ q, (algebraMap ℤ_[l] (LocalIntegers w) (c q) : Fv w) * (b q : Fv w) := by
      funext c; simp only [Ψ, AddSubmonoidClass.coe_finsetSum, smul_coe]
    rw [e]
    exact continuous_finsetSum _ fun q _ => ((alg_cont h).comp (continuous_apply q)).mul continuous_const
  have hcl : IsClosed (Set.range Ψ) := (isCompact_range hΨ).isClosed
  have top : N = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : (y : Fv w) ∈ closure (Set.range Ψ) := by
      refine mem_closure_iff_nhds.2 fun t ht => ?_
      obtain ⟨k, hkt⟩ := small _ ht
      obtain ⟨n, hn, d⟩ := hk k y
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).1 hn
      refine ⟨Ψ c, hkt _ ?_, c, rfl⟩
      have := (val_le_iff h k _).2 ((dvd_sub_comm).1 d)
      simpa [Ψ] using this
    obtain ⟨c, hc⟩ := hcl.closure_eq ▸ hy
    have : ∑ q, c q • b q = y := Subtype.ext hc
    exact (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).2 ⟨c, this⟩
  exact ⟨top ▸ Submodule.fg_span (Set.finite_range b)⟩

theorem algebraMap_padicInt_injective (h : DegOne l w) : Function.Injective (algebraMap ℤ_[l] (LocalIntegers w)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hx0
  have e := PadicInt.unitCoeff_spec hx0
  have e2 : algebraMap ℤ_[l] (LocalIntegers w) (PadicInt.unitCoeff hx0 : ℤ_[l]) * (l : LocalIntegers w) ^ x.valuation = 0 := by
    rw [← hx]; conv_rhs => rw [e]
    simp
  have hu : IsUnit (algebraMap ℤ_[l] (LocalIntegers w) (PadicInt.unitCoeff hx0 : ℤ_[l])) := (Units.isUnit _).map _
  have e3 : (l : LocalIntegers w) ^ x.valuation = 0 := (hu.mul_right_eq_zero).1 e2
  exact prime_pow_ne_zero_local h x.valuation (by simpa using congrArg (Subtype.val) e3)

theorem isTorsionFree_localIntegers (h : DegOne l w) : Module.IsTorsionFree ℤ_[l] (LocalIntegers w) :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_padicInt_injective h)

theorem free_localIntegers (h : DegOne l w) : Module.Free ℤ_[l] (LocalIntegers w) :=
  have := finite_localIntegers h
  have := isTorsionFree_localIntegers h
  Module.free_of_finite_type_torsion_free'

theorem toZ_pow (m : ℕ) : PadicInt.toZModPow (p := l) m ((l : ℤ_[l]) ^ m) = 0 := by
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]

theorem ne_zero_pow (m : ℕ) : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

theorem toZ_surj (m : ℕ) : Function.Surjective (PadicInt.toZModPow (p := l) m) := fun z => by
  have := ne_zero_pow (l := l) m
  exact ⟨(z.val : ℤ_[l]), by simp⟩

variable {ι : Type} (b : Module.Basis ι ℤ_[l] (LocalIntegers w))

def integralCoordsMod (m : ℕ) : LocalIntegers w →+ (ι → ZMod (l ^ m)) where
  toFun x i := PadicInt.toZModPow m (b.repr x i)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem integralCoordsMod_apply (m : ℕ) (x : LocalIntegers w) (i : ι) : integralCoordsMod b m x i = PadicInt.toZModPow m (b.repr x i) := rfl

theorem integralCoordsMod_surjective [Fintype ι] (m : ℕ) : Function.Surjective (integralCoordsMod b m) := fun u => by
  choose c hc using fun i => toZ_surj (l := l) m (u i)
  refine ⟨∑ i, c i • b i, funext fun i => ?_⟩
  rw [integralCoordsMod_apply, b.repr_sum_self, hc]

theorem integralCoordsMod_eq_zero_iff [Fintype ι] (h : DegOne l w) (m : ℕ) (x : LocalIntegers w) :
    integralCoordsMod b m x = 0 ↔ Valued.v (x : Fv w) ≤ WithZero.exp (-(m : ℤ)) := by
  rw [val_le_iff h]
  constructor
  · intro e
    have e2 : ∀ i, ∃ c, c * (l : ℤ_[l]) ^ m = b.repr x i := fun i => by
      have : b.repr x i ∈ RingHom.ker (PadicInt.toZModPow (p := l) m) := congrFun e i
      rw [PadicInt.ker_toZModPow] at this
      exact Ideal.mem_span_singleton'.1 this
    choose c hc using e2
    refine ⟨∑ i, c i • b i, ?_⟩
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_natCast]; ring
  · rintro ⟨z, rfl⟩
    funext i
    have e : (l : LocalIntegers w) ^ m * z = ((l : ℤ_[l]) ^ m) • z := by
      rw [Algebra.smul_def, map_pow, map_natCast]
    rw [integralCoordsMod_apply, e, map_smul]
    simp [toZ_pow]

theorem finrank_localIntegers (h : DegOne l w) : Module.finrank ℤ_[l] (LocalIntegers w) = commonResidueDegree F l := by
  have hl : l.Prime := Fact.out
  have := finite_localIntegers h
  have := free_localIntegers h
  have := fin_res h hl
  let b := Module.finBasis ℤ_[l] (LocalIntegers w)
  have hz : ∀ x, integralCoordsMod b 1 x = 0 ↔ (l : LocalIntegers w) ∣ x := fun x => by
    rw [integralCoordsMod_eq_zero_iff b h, val_le_iff h, pow_one]
  let g : (𝓞 F ⧸ w.asIdeal) → (Fin (Module.finrank ℤ_[l] (LocalIntegers w)) → ZMod (l ^ 1)) := fun q => integralCoordsMod b 1 (integersToLocalIntegers w q.out)
  have hg : Function.Bijective g := by
    constructor
    · intro q q' e
      have e1 : integralCoordsMod b 1 (integersToLocalIntegers w (q.out - q'.out)) = 0 := by
        rw [map_sub, map_sub]; exact sub_eq_zero.2 e
      rw [← q.out_eq', ← q'.out_eq']
      exact Ideal.Quotient.eq.2 ((emb_dvd_iff h _).1 ((hz _).1 e1))
    · intro u
      obtain ⟨x, rfl⟩ := integralCoordsMod_surjective b 1 u
      obtain ⟨q, hq⟩ := step_q h x
      exact ⟨q, (sub_eq_zero.1 (by rw [← map_sub]; exact (hz _).2 ((dvd_sub_comm).1 hq)))⟩
  have e := Nat.card_eq_of_bijective g hg
  rw [h.2.1, Nat.card_fun, Nat.card_zmod, pow_one] at e
  simpa using (Nat.pow_right_injective hl.two_le e).symm

end PadicRankOfLocalIntegers
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
namespace AdditiveSurjectionZMod
open PadicRankOfLocalIntegers
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {l m : ℕ}

theorem t_kill (t : LocalIntegers w →+ ZMod (l ^ m)) (z : LocalIntegers w) : t ((l : LocalIntegers w) ^ m * z) = 0 := by
  have e : (l : LocalIntegers w) ^ m * z = (l ^ m) • z := by simp [nsmul_eq_mul]
  have e0 : ((l ^ m : ℕ) : ZMod (l ^ m)) = 0 := ZMod.natCast_self _
  rw [e, map_nsmul, nsmul_eq_mul, e0, zero_mul]

section
variable [Fact l.Prime] [Algebra ℤ_[l] (LocalIntegers w)]

theorem t_smul (t : LocalIntegers w →+ ZMod (l ^ m)) (c : ℤ_[l]) (x : LocalIntegers w) :
    t (c • x) = PadicInt.toZModPow m c * t x := by
  have := ne_zero_pow (l := l) m
  set n := (PadicInt.toZModPow m c).val with hn
  have e0 : c - (n : ℤ_[l]) ∈ RingHom.ker (PadicInt.toZModPow (p := l) m) := by
    simp [RingHom.mem_ker, hn]
  rw [PadicInt.ker_toZModPow] at e0
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 e0
  have e : c • x = n • x + (l : LocalIntegers w) ^ m * (d • x) := by
    have : c = n + (l : ℤ_[l]) ^ m * d := by rw [mul_comm, hd]; ring
    rw [this, Algebra.smul_def ((n : ℤ_[l]) + (l : ℤ_[l]) ^ m * d) x, Algebra.smul_def d x, nsmul_eq_mul]
    simp only [map_add, map_mul, map_pow, map_natCast]; ring
  rw [e, map_add, t_kill, add_zero, map_nsmul, nsmul_eq_mul, hn]
  simp

variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[l] (LocalIntegers w))

theorem addMonoidHom_apply_eq_sum_crdW_mul (t : LocalIntegers w →+ ZMod (l ^ m)) (x : LocalIntegers w) : t x = ∑ i, integralCoordsMod b m x i * t (b i) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [t_smul, integralCoordsMod_apply]

theorem unit_of_cast (hm : 0 < m) (a : ZMod (l ^ m))
    (ha : ZMod.castHom (dvd_pow_self l hm.ne') (ZMod l) a ≠ 0) : IsUnit a := by
  have := ne_zero_pow (l := l) m
  have hl : l.Prime := Fact.out
  rw [← ZMod.natCast_zmod_val a]
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hl).2 fun hd => ha ?_).symm)
  rw [← ZMod.natCast_zmod_val a, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hd

theorem ex_unit [Nonempty ι] (t : LocalIntegers w →+ ZMod (l ^ m)) (ht : Function.Surjective t) : ∃ i, IsUnit (t (b i)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (ZMod (l ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero l)
    exact ⟨Classical.arbitrary ι, isUnit_of_subsingleton _⟩
  by_contra hc
  push Not at hc
  obtain ⟨y, hy⟩ := ht 1
  have e := congrArg (ZMod.castHom (dvd_pow_self l hm.ne') (ZMod l)) ((addMonoidHom_apply_eq_sum_crdW_mul b t y).symm.trans hy)
  rw [map_sum, map_one, Finset.sum_eq_zero] at e
  · exact zero_ne_one e
  · intro i _
    rw [map_mul, not_not.1 (fun hn => hc i (unit_of_cast hm _ hn)), mul_zero]

end

def swapCoordinateForm {A ι : Type} [CommRing A] [Fintype ι] (a : ι → A) (i₀ i₁ : ι) : (ι → A) →+ (ι → A) where
  toFun z j := if j = i₁ then ∑ i, a i * z i else z (Equiv.swap i₁ i₀ j)
  map_zero' := by funext j; simp
  map_add' x y := by
    funext j
    by_cases hj : j = i₁
    · simp [hj, mul_add, Finset.sum_add_distrib]
    · simp [hj]

theorem swapCoordinateForm_injective {A ι : Type} [CommRing A] [Fintype ι] (a : ι → A) (i₀ i₁ : ι) (hu : IsUnit (a i₀)) :
    Function.Injective (swapCoordinateForm a i₀ i₁) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h1 : ∀ i, i ≠ i₀ → z i = 0 := fun i hi => by
    have hs : Equiv.swap i₁ i₀ i ≠ i₁ := fun e => hi (by
      simpa using congrArg (Equiv.swap i₁ i₀) e)
    have := congrFun hz (Equiv.swap i₁ i₀ i)
    simpa [swapCoordinateForm, hs] using this
  have h2 : a i₀ * z i₀ = 0 := by
    have := congrFun hz i₁
    simp only [swapCoordinateForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_true, Pi.zero_apply] at this
    rwa [Finset.sum_eq_single i₀ (fun i _ hi => by rw [h1 i hi, mul_zero]) (by simp)] at this
  funext i
  by_cases hi : i = i₀
  · rw [hi]; exact hu.mul_right_eq_zero.1 h2
  · exact h1 i hi

variable [Fact l.Prime] [Algebra ℤ_[l] (LocalIntegers w)]

theorem exists_isCoordinateModPower_first_eq (h : DegOne l w) (t : LocalIntegers w →+ ZMod (l ^ m)) (ht : Function.Surjective t) :
    ∃ κ, IsCoordinateModPower l w m κ ∧ ∀ x, κ x ⟨0, commonResidueDegree_pos l⟩ = t x := by
  have := finite_localIntegers h
  have := free_localIntegers h
  have := ne_zero_pow (l := l) m
  have : Nonempty (Fin (commonResidueDegree F l)) := ⟨⟨0, commonResidueDegree_pos l⟩⟩
  let b : Module.Basis (Fin (commonResidueDegree F l)) ℤ_[l] (LocalIntegers w) := Module.finBasisOfFinrankEq _ _ (finrank_localIntegers h)
  obtain ⟨i₀, hi⟩ := ex_unit b t ht
  have hinj := swapCoordinateForm_injective (fun i => t (b i)) i₀ ⟨0, commonResidueDegree_pos l⟩ hi
  refine ⟨(swapCoordinateForm (fun i => t (b i)) i₀ ⟨0, commonResidueDegree_pos l⟩).comp (integralCoordsMod b m), ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · exact (Finite.injective_iff_surjective.1 hinj).comp (integralCoordsMod_surjective b m)
  · rw [AddMonoidHom.comp_apply, map_eq_zero_iff _ hinj, integralCoordsMod_eq_zero_iff b h]
  · rw [addMonoidHom_apply_eq_sum_crdW_mul b t x, AddMonoidHom.comp_apply]
    simp [swapCoordinateForm, mul_comm]

theorem ex_surj (h : DegOne l w) : ∃ t : LocalIntegers w →+ ZMod (l ^ m), Function.Surjective t := by
  have := finite_localIntegers h
  have := free_localIntegers h
  let b : Module.Basis (Fin (commonResidueDegree F l)) ℤ_[l] (LocalIntegers w) := Module.finBasisOfFinrankEq _ _ (finrank_localIntegers h)
  refine ⟨(Pi.evalAddMonoidHom _ ⟨0, commonResidueDegree_pos l⟩).comp (integralCoordsMod b m), fun u => ?_⟩
  obtain ⟨x, hx⟩ := integralCoordsMod_surjective b m (fun _ => u)
  exact ⟨x, congrFun hx _⟩

theorem localZModSurjection_surjective (h : DegOne l w) : Function.Surjective (localZModSurjection l w m) := by
  have e := ex_surj (m := m) h
  unfold localZModSurjection
  rw [dif_pos e]
  exact e.choose_spec

end AdditiveSurjectionZMod
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
namespace LocalNormCongruence
open PadicRankOfLocalIntegers AdditiveSurjectionZMod
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {l m : ℕ}

theorem nondeg (h : DegOne l w) (hl : l.Prime) (t : LocalIntegers w →+ ZMod (l ^ m)) (ht : Function.Surjective t) (a : LocalIntegers w)
    (ha : ∀ x, t (a * x) = 0) : Valued.v (a : Fv w) ≤ WithZero.exp (-(m : ℤ)) := by
  by_contra hc
  have ha0 : Valued.v (a : Fv w) ≠ 0 := fun e => hc (by rw [e]; exact zero_le)
  obtain ⟨c, hv⟩ : ∃ c : ℤ, Valued.v (a : Fv w) = WithZero.exp c := ⟨_, (WithZero.exp_log ha0).symm⟩
  have c0 : c ≤ 0 := by
    have := int_le a
    rwa [hv, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
  have cm : -(m : ℤ) < c := by
    rw [hv, WithZero.exp_le_exp] at hc; omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -c := ⟨(-c).toNat, Int.toNat_of_nonneg (by omega)⟩
  have ha1 : (a : Fv w) ≠ 0 := fun e => ha0 (by rw [e, map_zero])
  have hz : Valued.v ((l : Fv w) ^ j / (a : Fv w)) ≤ 1 := by
    rw [map_div₀, val_pow h, hv, hj, neg_neg, div_self (WithZero.exp_ne_zero)]
  have e : a * ⟨_, mem_int hz⟩ = (l : LocalIntegers w) ^ j := Subtype.ext (by
    push_cast
    exact mul_div_cancel₀ _ ha1)
  obtain ⟨y, hy⟩ := ht 1
  have e2 : t ((l : LocalIntegers w) ^ j * y) = 0 := by rw [← e, mul_assoc]; exact ha _
  have e3 : (l : LocalIntegers w) ^ j * y = (l ^ j) • y := by simp [nsmul_eq_mul]
  rw [e3, map_nsmul, nsmul_eq_mul, hy, mul_one] at e2
  have := (Nat.pow_dvd_pow_iff_le_right hl.one_lt).1 ((ZMod.natCast_eq_zero_iff _ _).1 e2)
  omega

theorem nrm_aux [Fact l.Prime] [Algebra ℤ_[l] (LocalIntegers w)] (h : DegOne l w) {x y : LocalIntegers w} (hd : (l : LocalIntegers w) ^ m ∣ x - y) :
    PadicInt.toZModPow m (Algebra.norm ℤ_[l] x) = PadicInt.toZModPow m (Algebra.norm ℤ_[l] y) := by
  have := finite_localIntegers h
  have := free_localIntegers h
  obtain ⟨z, hz⟩ := hd
  have hx : x = y + ((l : ℤ_[l]) ^ m) • z := by
    rw [Algebra.smul_def, map_pow, map_natCast, ← hz]; ring
  let b := Module.finBasis ℤ_[l] (LocalIntegers w)
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [hx, map_add, map_smul, toZ_pow]

theorem nrm_congr [Fact l.Prime] (h : DegOne l w) {x y : LocalIntegers w} (hd : (l : LocalIntegers w) ^ m ∣ x - y) :
    PadicInt.toZModPow m (localNormPadicInt l w x) = PadicInt.toZModPow m (localNormPadicInt l w y) := by
  have hn : Nonempty (ℤ_[l] →+* LocalIntegers w) := nonempty_padicInt_ringHom h
  unfold localNormPadicInt
  rw [dif_pos hn]
  let _ := hn.some.toAlgebra
  exact nrm_aux h hd

theorem unit_of_val {y : Fv w} (hy : Valued.v y = 1) (y₀ : LocalIntegers w) (e : (y₀ : Fv w) = y) : IsUnit y₀ := by
  have hy0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
  have hi : Valued.v y⁻¹ ≤ 1 := by rw [map_inv₀, hy, inv_one]
  refine IsUnit.of_mul_eq_one ⟨_, mem_int hi⟩ (Subtype.ext ?_)
  push_cast
  rw [e]
  exact mul_inv_cancel₀ hy0

end LocalNormCongruence

open PadicRankOfLocalIntegers AdditiveSurjectionZMod LocalNormCongruence in
theorem resMap : ResMap := fun F _ _ w l m hl h => by
  have hf := Fact.mk hl
  have := ne_zero_pow (l := l) m
  obtain ⟨φ⟩ := nonempty_padicInt_ringHom h
  let _ := φ.toAlgebra
  have hts := localZModSurjection_surjective (m := m) h
  refine ⟨exists_isCoordinateModPower_first_eq h _ hts, hts, fun a ha => nondeg h hl _ hts a ha, fun y hy => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨((PadicInt.toZModPow m (localNormPadicInt l w ⟨y, mem_int hy⟩)).val : ℤ), hf, ⟨y, mem_int hy⟩, rfl, ?_⟩
    simp
  · rintro y n n' ⟨_, y₀, rfl, e⟩ ⟨_, y₁, hy, e'⟩
    obtain rfl : y₀ = y₁ := Subtype.ext hy.symm
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub n' n (l ^ m)).1 (e'.symm.trans e)
    simpa using this
  · rintro y y' n n' ⟨_, y₀, rfl, e⟩ ⟨_, y₁, rfl, e'⟩
    exact ⟨hf, y₀ * y₁, by push_cast; rfl, by rw [map_mul, map_mul, e, e']; push_cast; rfl⟩
  · exact ⟨hf, 1, rfl, by simp⟩
  · rintro y y' n ⟨_, y₀, rfl, e⟩ hv
    have hle : Valued.v (y' - y₀ : Fv w) ≤ 1 := hv.trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
    have hy' : Valued.v y' ≤ 1 := by
      have e2 : y' = (y' - y₀) + y₀ := by ring
      rw [e2]
      exact Valuation.map_add_le _ hle (int_le y₀)
    refine ⟨hf, ⟨y', mem_int hy'⟩, rfl, ?_⟩
    rw [← e]
    exact nrm_congr h ((val_le_iff h m _).1 hv)
  · rintro y n hy ⟨_, y₀, e0, e⟩ hm hd
    have hu : IsUnit (PadicInt.toZModPow m (localNormPadicInt l w y₀)) := ((unit_of_val hy y₀ e0).map _).map _
    rw [e] at hu
    have h2 := hu.map (ZMod.castHom (dvd_pow_self l hm.ne') (ZMod l))
    rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd n l).2 hd] at h2
    exact not_isUnit_zero h2

end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Polynomial IsLocalRing
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
namespace CoordinateBasisModPower
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {l : ℕ}
theorem unit_nat {R : Type} [CommRing R] [IsLocalRing R] {l f : ℕ} (hl : (l : R) ∈ maximalIdeal R) (hf : 0 < f) (hq : 0 < l ^ f) :
    IsUnit ((l ^ f - 1 : ℕ) : R) := by
  by_contra h
  have h1 : ((l ^ f - 1 : ℕ) : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 h
  have h2 : (1 : R) = (l : R) ^ f - ((l ^ f - 1 : ℕ) : R) := by
    rw [Nat.cast_sub hq]; push_cast; ring
  have h3 : (l : R) ^ f ∈ maximalIdeal R := Ideal.pow_mem_of_mem _ hl f hf
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal R).ne_top (h2 ▸ Ideal.sub_mem _ h3 h1)
theorem val_pow (h : DegOne l w) (m : ℕ) : Valued.v ((l : Fv w) ^ m) = WithZero.exp (-(m : ℤ)) := by
  rw [map_pow, h.2.2, ← WithZero.exp_nsmul]; simp
theorem natCast_pow_ne_zero_local (h : DegOne l w) (m : ℕ) : (l : Fv w) ^ m ≠ 0 := by
  intro e; have := val_pow h m; rw [e, map_zero] at this; exact WithZero.exp_ne_zero this.symm
theorem mem_int {x : Fv w} (hx : Valued.v x ≤ 1) : x ∈ w.adicCompletionIntegers F :=
  (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hx
theorem int_le (x : LocalIntegers w) : Valued.v (x : Fv w) ≤ 1 :=
  (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 x.2
theorem val_le_iff (h : DegOne l w) (m : ℕ) (x : LocalIntegers w) :
    Valued.v (x : Fv w) ≤ WithZero.exp (-(m : ℤ)) ↔ (l : LocalIntegers w) ^ m ∣ x := by
  constructor
  · intro hx
    have hz : Valued.v ((x : Fv w) / (l : Fv w) ^ m) ≤ 1 := by
      rw [map_div₀, val_pow h, div_le_iff₀ (by simp), one_mul]; exact hx
    refine ⟨⟨_, mem_int hz⟩, Subtype.ext ?_⟩
    have := natCast_pow_ne_zero_local h m
    push_cast
    field_simp
  · rintro ⟨z, rfl⟩
    have : (((l : LocalIntegers w) ^ m * z : LocalIntegers w) : Fv w) = (l : Fv w) ^ m * (z : Fv w) := by push_cast; rfl
    rw [this, map_mul, val_pow h]
    exact mul_le_of_le_one_right' (int_le z)
theorem max_dvd (h : DegOne l w) {x : LocalIntegers w} (hx : residue _ x = 0) : ∃ y, x = (l : LocalIntegers w) * y := by
  have h1 := (AutomorphyLiftingStatement.nonunit_iff w x).1 hx
  have h2 : Valued.v (x : Fv w) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    by_cases x0 : Valued.v (x : Fv w) = 0
    · rw [x0]; exact zero_le
    · rw [← WithZero.exp_log x0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
      rw [← WithZero.exp_log x0, WithZero.exp_le_exp]
      push_cast
      omega
  obtain ⟨y, hy⟩ := (val_le_iff h 1 x).1 h2
  exact ⟨y, by rw [hy, pow_one]⟩
theorem l_mem (h : DegOne l w) : (l : LocalIntegers w) ∈ maximalIdeal (LocalIntegers w) := by
  rw [← residue_eq_zero_iff, AutomorphyLiftingStatement.nonunit_iff w]
  have : (((l : LocalIntegers w)) : Fv w) = (l : Fv w) := by push_cast; rfl
  rw [this, h.2.2, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega
theorem zeta_ex (hl : l.Prime) (h : DegOne l w) : ∃ ζ : LocalIntegers w, ζ ^ (l ^ commonResidueDegree F l - 1) = 1 ∧
    ∀ x : LocalIntegers w, ∃ (k : ℕ) (y : LocalIntegers w), x = ζ ^ k + (l : LocalIntegers w) * y ∨ x = (l : LocalIntegers w) * y := by
  have hf := commonResidueDegree_pos (F := F) l
  have hq : 0 < l ^ commonResidueDegree F l := pow_pos hl.pos _
  have hq2 : 1 < l ^ commonResidueDegree F l := Nat.one_lt_pow hf.ne' hl.one_lt
  have hc : Nat.card (ResidueField (LocalIntegers w)) = l ^ commonResidueDegree F l := by
    rw [AutomorphyLiftingStatement.card_res, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact h.2.1
  have : Finite (ResidueField (LocalIntegers w)) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (ResidueField (LocalIntegers w))
  have hcn : Fintype.card (ResidueField (LocalIntegers w)) = l ^ commonResidueDegree F l := by rw [← Nat.card_eq_fintype_card, hc]
  have hcompl := IsDedekindDomain.HeightOneSpectrum.isAdicComplete_adicCompletionIntegers (R := 𝓞 F) F w
  have hh := IsAdicComplete.henselianRing (LocalIntegers w) (maximalIdeal (LocalIntegers w))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ResidueField (LocalIntegers w))ˣ)
  obtain ⟨a, ha⟩ := residue_surjective (g : ResidueField (LocalIntegers w))
  have hgn : (g : ResidueField (LocalIntegers w)) ^ (l ^ commonResidueDegree F l - 1) = 1 := by
    rw [← hcn]; exact FiniteField.pow_card_sub_one_eq_one _ g.ne_zero
  have hau : IsUnit a := isUnit_of_map_unit (residue (LocalIntegers w)) a (ha ▸ g.isUnit)
  obtain ⟨ζ, hζ, hζa⟩ := hh.is_henselian (X ^ (l ^ commonResidueDegree F l - 1) - 1 : (LocalIntegers w)[X])
    (monic_X_pow_sub_C 1 (by omega)) a (by
      rw [← residue_eq_zero_iff]
      simp [ha, hgn]) (by
      simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_pow, eval_X, map_natCast]
      exact IsUnit.map _ (by simpa using (unit_nat (l_mem h) hf hq).mul (hau.pow _)))
  have hz : ζ ^ (l ^ commonResidueDegree F l - 1) = 1 := by
    simpa [IsRoot.def, sub_eq_zero] using hζ
  have hzr : residue _ ζ = g := by
    rw [← ha, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact hζa
  refine ⟨ζ, hz, fun x => ?_⟩
  by_cases hx : residue _ x = 0
  · obtain ⟨y, hy⟩ := max_dvd h hx
    exact ⟨0, y, Or.inr hy⟩
  · obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 _ hx)))
    have h1 : residue _ (x - ζ ^ k) = 0 := by
      rw [map_sub, map_pow, hzr, sub_eq_zero]
      have := congrArg Units.val hk
      simpa using this.symm
    obtain ⟨y, hy⟩ := max_dvd h h1
    exact ⟨k, y, Or.inl (by rw [← hy]; ring)⟩
variable [Fact l.Prime] [Algebra ℤ_[l] (LocalIntegers w)]
def basisCoordsModPow {f : ℕ} (B : Module.Basis (Fin f) ℤ_[l] (LocalIntegers w)) (m : ℕ) : LocalIntegers w →+ (Fin f → ZMod (l ^ m)) where
  toFun x j := PadicInt.toZModPow m (B.repr x j)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
theorem isCoordinateModPower_basisCoordsModPow (h : DegOne l w) (B : Module.Basis (Fin (commonResidueDegree F l)) ℤ_[l] (LocalIntegers w)) (m : ℕ) : IsCoordinateModPower l w m (basisCoordsModPow B m) := by
  have hs : ∀ (c : ℤ_[l]) (x : LocalIntegers w), ((l : ℤ_[l]) ^ m * c) • x = (l : LocalIntegers w) ^ m * (c • x) := fun c x => by
    rw [mul_smul, Algebra.smul_def ((l : ℤ_[l]) ^ m), map_pow, map_natCast]
  refine ⟨fun t => ?_, fun x => ?_⟩
  · choose c hc using fun j => ZMod.ringHom_surjective (PadicInt.toZModPow (p := l) m) (t j)
    refine ⟨∑ j, c j • B j, funext fun j => ?_⟩
    change PadicInt.toZModPow m (B.repr _ j) = _
    rw [B.repr_sum_self, hc]
  · rw [val_le_iff h]
    constructor
    · intro hx
      have h1 : ∀ j, ∃ c, B.repr x j = (l : ℤ_[l]) ^ m * c := fun j => by
        have h2 : B.repr x j ∈ RingHom.ker (PadicInt.toZModPow (p := l) m) := congrFun hx j
        rw [PadicInt.ker_toZModPow] at h2
        exact Ideal.mem_span_singleton.1 h2
      choose c hc using h1
      refine ⟨∑ j, c j • B j, ?_⟩
      conv_lhs => rw [← B.sum_repr x]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hc, hs]
    · rintro ⟨y, rfl⟩
      refine funext fun j => ?_
      change PadicInt.toZModPow m (B.repr _ j) = 0
      have h1 : (l : LocalIntegers w) ^ m * y = ((l : ℤ_[l]) ^ m) • y := by
        rw [Algebra.smul_def, map_pow, map_natCast]
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
      have h2 : (l : ZMod (l ^ m)) ^ m = 0 := by
        have := ZMod.natCast_self (l ^ m)
        rwa [Nat.cast_pow] at this
      rw [h2, zero_mul]
end CoordinateBasisModPower
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Polynomial IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
namespace PadicIntegersEmbedding
variable {l : ℕ} [Fact l.Prime]
theorem mem_integers (x : Ql l) (h : ‖x‖ ≤ 1) : x ∈ Ol l := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simpa using h
def padicIntToCoefficientIntegers (E : LocalLiftingRing.Cf l) : ℤ_[l] →+* LocalLiftingRing.OE E :=
  ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict (LocalLiftingRing.OE E) fun x =>
    Subring.mem_inf.2 ⟨E.algebraMap_mem _, mem_integers _ (by
      change ‖algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])‖ ≤ 1
      rw [show ‖algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])‖ = ‖(x : ℚ_[l])‖ from PadicAlgCl.norm_extends l _]
      exact x.2)⟩
theorem root_mem {E : LocalLiftingRing.Cf l} {n : ℕ} (hn : 0 < n) {ρ : Ql l} (h : ρ ^ n = 1) (hE : ρ ∈ E) : ρ ∈ LocalLiftingRing.OE E := by
  refine Subring.mem_inf.2 ⟨hE, mem_integers _ ?_⟩
  have h1 : ‖ρ‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h1).le
end PadicIntegersEmbedding
open PadicIntegersEmbedding in
theorem tauEx (_hR : ResMap) : TauEx := by
  intro l _ F _ _ E₁ hE₁
  have hl : l.Prime := Fact.out
  have hf := commonResidueDegree_pos (F := F) l
  have hq2 : 1 < l ^ commonResidueDegree F l := Nat.one_lt_pow hf.ne' hl.one_lt
  obtain ⟨n, hn⟩ : ∃ n, n = l ^ commonResidueDegree F l - 1 := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  have : IsAlgClosed (Ql l) := inferInstanceAs (IsAlgClosed (AlgebraicClosure ℚ_[l]))
  have hfin : {ρ : Ql l | ρ ^ n = 1}.Finite :=
    ((nthRoots n (1 : Ql l)).toFinset.finite_toSet).subset fun ρ h => by
      simpa [mem_nthRoots hn0] using h
  have fdA : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {ρ : Ql l | ρ ^ n = 1}) :=
    have : Finite {ρ : Ql l | ρ ^ n = 1} := hfin
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E₁ ⊔ IntermediateField.adjoin ℚ_[l] {ρ : Ql l | ρ ^ n = 1}, le_sup_left, inferInstance,
    fun E' hE' m A _ _ hA w hw => ?_⟩
  have hne : Nonempty (ℤ_[l] →+* LocalIntegers w) := PadicRankOfLocalIntegers.nonempty_padicInt_ringHom hw
  let _ : Algebra ℤ_[l] (LocalIntegers w) := hne.some.toAlgebra
  have hnrm : ∀ y : LocalIntegers w, localNormPadicInt l w y = Algebra.norm ℤ_[l] y := fun y => by
    unfold localNormPadicInt; rw [dif_pos hne]
  have := PadicRankOfLocalIntegers.finite_localIntegers hw
  have := PadicRankOfLocalIntegers.isTorsionFree_localIntegers hw
  let _ : Algebra ℤ_[l] (LocalLiftingRing.OE E') := (padicIntToCoefficientIntegers E').toAlgebra
  obtain ⟨ζ, hζ, hsp⟩ := CoordinateBasisModPower.zeta_ex hl hw
  rw [← hn] at hζ
  obtain ⟨pb, hg, hdim, hdvd⟩ := IntegralRootPowerBasis.exists_powerBasis_rootOfUnity hn0 hζ hsp
  have hd : pb.dim = commonResidueDegree F l := by rw [← pb.finrank, PadicRankOfLocalIntegers.finrank_localIntegers hw]
  have hS : ∀ ρ : Ql l, ρ ^ n = 1 → ρ ∈ LocalLiftingRing.OE E' := fun ρ h =>
    root_mem hn0 h (hE' ((le_sup_right : IntermediateField.adjoin ℚ_[l] _ ≤ _)
      (IntermediateField.subset_adjoin _ _ h)))
  obtain ⟨z, hinj, hz, hzn⟩ := IntegralRootPowerBasis.roots_ex (LocalLiftingRing.OE E') (minpoly.monic (IntegralRootPowerBasis.integral_root hn0 hζ)) hn0 hdvd hS
  have hdd : commonResidueDegree F l = (minpoly ℤ_[l] ζ).natDegree := hd.symm.trans hdim
  have hnu : IsUnit (n : LocalLiftingRing.OE E') := by
    have h1 : IsUnit ((l ^ commonResidueDegree F l - 1 : ℕ) : ℤ_[l]) := CoordinateBasisModPower.unit_nat (by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _) hf (by omega)
    have h2 := h1.map (padicIntToCoefficientIntegers E')
    rwa [map_natCast, ← hn] at h2
  obtain ⟨τ, b, B, hb, hτ, hN⟩ := UnramifiedLocalFrame.frame (algebraMap (LocalLiftingRing.OE E') A) pb hd (fun i => z (Fin.cast hdd i))
    (fun i => by rw [hg]; exact hz _)
    (fun i j hij => UnramifiedLocalFrame.unit_sub hnu (hzn _) (hzn _) fun h => hij (by
      have := hinj h
      simpa [Fin.ext_iff] using this)) hA
  refine ⟨CoordinateBasisModPower.basisCoordsModPow B m, τ, b, CoordinateBasisModPower.isCoordinateModPower_basisCoordsModPow hw B m, hb, hτ, fun y n' hy => ?_⟩
  obtain ⟨_, y₀, hy₀, hn'⟩ := hy
  obtain rfl : y₀ = y := Subtype.ext hy₀
  rw [hN, hnrm] at *
  have h1 := UnramifiedLocalFrame.phi_congr ((algebraMap (LocalLiftingRing.OE E') A).comp (algebraMap ℤ_[l] (LocalLiftingRing.OE E'))) hA
    (c := Algebra.norm ℤ_[l] y₀) (c' := (n' : ℤ_[l])) (by rw [hn', map_intCast])
  simpa using h1
end VH
end MiddleDegreeVanishing
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
namespace ComponentBlockSegments
open _root_.ArithmeticGroupCohomology.BlockSegmentData
variable {Λ R I : Type} [CommRing Λ] [Group R] [DecidableEq I] {σ : ℕ}
abbrev MatrixTuple₂ (Λ I : Type) [CommRing Λ] : Type := I → Matrix (Fin 2) (Fin 2) Λ
def sPrj (blk : I → Fin 2 → Fin 2 → Fin σ) (t : Fin σ) : Module.End Λ (MatrixTuple₂ Λ I) where
  toFun v := fun i => Matrix.of fun a b => if blk i a b = t then v i a b else 0
  map_add' v w := by
    funext i
    ext a b
    by_cases h : blk i a b = t <;> simp [h]
  map_smul' c v := by
    funext i
    ext a b
    by_cases h : blk i a b = t <;> simp [h]
theorem sPrj_apply (blk : I → Fin 2 → Fin 2 → Fin σ) (t : Fin σ) (v : MatrixTuple₂ Λ I) (i : I) (a b : Fin 2) :
    sPrj blk t v i a b = if blk i a b = t then v i a b else 0 := rfl
theorem sPrj_orth (blk : I → Fin 2 → Fin 2 → Fin σ) : CompleteOrthogonalIdempotents (sPrj (Λ := Λ) blk) where
  idem t := by
    refine LinearMap.ext fun v => funext fun i => Matrix.ext fun a b => ?_
    simp only [Module.End.mul_apply, sPrj_apply]
    by_cases h : blk i a b = t <;> simp [h]
  ortho t u ne := by
    refine LinearMap.ext fun v => funext fun i => Matrix.ext fun a b => ?_
    simp only [Module.End.mul_apply, sPrj_apply]
    by_cases h : blk i a b = t
    · simp [h]
      intro q; exact absurd q ne
    · simp [h]
  complete := by
    refine LinearMap.ext fun v => funext fun i => Matrix.ext fun a b => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply, Matrix.sum_apply, sPrj_apply]
theorem sPrj_all {blk : I → Fin 2 → Fin 2 → Fin σ} {t : Fin σ} {i : I} (h : ∀ a b, blk i a b = t) (v : MatrixTuple₂ Λ I) :
    sPrj blk t v i = v i := by
  ext a b
  simp [sPrj_apply, h]
theorem sPrj_none {blk : I → Fin 2 → Fin 2 → Fin σ} {t : Fin σ} {i : I} (h : ∀ a b, blk i a b ≠ t) (v : MatrixTuple₂ Λ I) :
    sPrj blk t v i = 0 := by
  ext a b
  simp [sPrj_apply, h]
def matrixTupleRep (A D : R →* (I → GL (Fin 2) Λ)) : Representation Λ R (MatrixTuple₂ Λ I) where
  toFun r :=
    { toFun := fun v i => fLin (A r i).val (D r i)⁻¹.val (v i)
      map_add' := fun v w => by funext i; simp
      map_smul' := fun c v => by funext i; simp }
  map_one' := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [fLin_apply]
  map_mul' := fun r r' => by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [fLin_apply, Matrix.mul_assoc]
theorem matrixTupleRep_apply (A D : R →* (I → GL (Fin 2) Λ)) (r : R) (v : MatrixTuple₂ Λ I) (i : I) :
    matrixTupleRep A D r v i = (A r i).val * v i * (D r i)⁻¹.val := rfl
theorem matrixTupleRep_apply_of_eq_one (A D : R →* (I → GL (Fin 2) Λ)) {i : I} (h : ∀ r, A r i = 1 ∧ D r i = 1) (r : R) (v : MatrixTuple₂ Λ I) :
    matrixTupleRep A D r v i = v i := by
  simp [matrixTupleRep_apply, (h r).1, (h r).2]
theorem sPrj_comm (A D : R →* (I → GL (Fin 2) Λ)) (blk : I → Fin 2 → Fin 2 → Fin σ)
    (h : ∀ i, (∀ r, A r i = 1 ∧ D r i = 1) ∨ ∀ a b, blk i a b = blk i 0 0) (t : Fin σ) (r : R) :
    sPrj blk t * matrixTupleRep A D r = matrixTupleRep A D r * sPrj blk t := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [Module.End.mul_apply]
  rcases h i with hi | hi
  · rw [matrixTupleRep_apply_of_eq_one A D hi]
    ext a b
    rw [sPrj_apply, sPrj_apply, matrixTupleRep_apply_of_eq_one A D hi]
  · by_cases ht : blk i 0 0 = t
    · have e : ∀ a b, blk i a b = t := fun a b => (hi a b).trans ht
      rw [sPrj_all e, matrixTupleRep_apply, matrixTupleRep_apply, sPrj_all e]
    · have e : ∀ a b, blk i a b ≠ t := fun a b q => ht ((hi a b).symm.trans q)
      rw [sPrj_none e, matrixTupleRep_apply, sPrj_none e]
      simp
theorem sPrj_four (blk : I → Fin 2 → Fin 2 → Fin σ) (itc : Fin σ → I) (hitc : ∀ i a b, i = itc (blk i a b)) (t : Fin σ) :
    ∃ e : Fin 4 → MatrixTuple₂ Λ I, LinearMap.range (sPrj blk t) = Submodule.span Λ (Set.range e) := by
  classical
  let L : TwoByTwoMatrix Λ →ₗ[Λ] MatrixTuple₂ Λ I := (sPrj blk t).comp (LinearMap.single Λ (fun _ => TwoByTwoMatrix Λ) (itc t))
  refine ⟨fun q => L (bsE q), le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, rfl⟩
    have e1 : sPrj blk t v = L (v (itc t)) := by
      refine funext fun i => Matrix.ext fun a b => ?_
      simp only [L, LinearMap.comp_apply, sPrj_apply, LinearMap.single_apply]
      by_cases h : blk i a b = t
      · have := hitc i a b
        rw [h] at this
        subst this
        simp
      · simp [h]
    rw [e1, ← bsE.sum_repr (v (itc t)), map_sum]
    exact Submodule.sum_mem _ fun q _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
def componentDet (A : R →* (I → GL (Fin 2) Λ)) (i : I) : R →* Λˣ :=
  Matrix.GeneralLinearGroup.det.comp ((Pi.evalMonoidHom _ i).comp A)
def componentDetChar (A D : R →* (I → GL (Fin 2) Λ)) (i : I) : R →* Λˣ :=
  (componentDet A i * (componentDet D i)⁻¹) * (componentDet A i * (componentDet D i)⁻¹)
theorem componentDetChar_val (A D : R →* (I → GL (Fin 2) Λ)) (i : I) (r : R) :
    (componentDetChar A D i r : Λ) = ((A r i).val.det * (D r i)⁻¹.val.det) ^ 2 := by
  have h : ((componentDet D i r)⁻¹ : Λˣ) = Matrix.GeneralLinearGroup.det (D r i)⁻¹ := by simp [componentDet, map_inv]
  have h2 : componentDet A i r = Matrix.GeneralLinearGroup.det (A r i) := rfl
  simp only [componentDetChar, MonoidHom.mul_apply, MonoidHom.inv_apply, h, h2, Units.val_mul,
    Matrix.GeneralLinearGroup.val_det_apply]
  ring
theorem det_eq_componentDetChar (A D : R →* (I → GL (Fin 2) Λ)) (i : I) (r : R) :
    LinearMap.det (fLin (A r i).val (D r i)⁻¹.val) = (componentDetChar A D i r : Λ) := by
  rw [det_leftRightMul, componentDetChar_val, mul_pow]
theorem matrixTupleRep_single (A D : R →* (I → GL (Fin 2) Λ)) (r : R) (i : I) (X : TwoByTwoMatrix Λ) :
    matrixTupleRep A D r (Pi.single i X) = Pi.single i (fLin (A r i).val (D r i)⁻¹.val X) := by
  funext j
  by_cases e : j = i
  · subst e
    simp [matrixTupleRep_apply, fLin_apply]
  · simp [matrixTupleRep_apply, Pi.single_eq_of_ne e]
def determinantBlock (A D : R →* (I → GL (Fin 2) Λ)) (blk : I → Fin 2 → Fin 2 → Fin σ) (t : Fin σ) (i : I)
    (hi : ∀ a b, blk i a b = t) (hj : ∀ j a b, blk j a b = t → j = i) :
    BlockSegment (matrixTupleRep A D) (sPrj (Λ := Λ) blk) 4 t where
  D := (bsE (Λ := Λ)).det.compLinearMap (LinearMap.proj i)
  χ := componentDetChar A D i
  w := fun q => Pi.single i (bsE q)
  proj := fun v => by simp [sPrj_all hi]
  eqv := fun r v => by
    have := (bsE (Λ := Λ)).det_comp (fLin (A r i).val (D r i)⁻¹.val) (fun j => v j i)
    rw [det_eq_componentDetChar] at this
    exact this
  mem := fun q => by
    funext j
    by_cases e : j = i
    · subst e
      exact sPrj_all hi _
    · ext a b
      rw [sPrj_apply]
      simp [Pi.single_eq_of_ne e]
  one := by
    simp
    exact (bsE (Λ := Λ)).det_self
  eig := fun ψ r => by
    have e1 := AlternatingMap.eq_smul_basis_det (bsE (Λ := Λ)) (ψ.compLinearMap (LinearMap.single Λ (fun _ => TwoByTwoMatrix Λ) i))
    have e2 : ψ (fun q => Pi.single i (fLin (A r i).val (D r i)⁻¹.val (bsE q))) = ψ (fun q => Pi.single i (bsE q)) *
        (bsE (Λ := Λ)).det (fun q => fLin (A r i).val (D r i)⁻¹.val (bsE q)) :=
      DFunLike.congr_fun e1 (fun q => fLin (A r i).val (D r i)⁻¹.val (bsE q))
    have e3 : (bsE (Λ := Λ)).det (fun q => fLin (A r i).val (D r i)⁻¹.val (bsE q)) = (componentDetChar A D i r : Λ) := by
      have := (bsE (Λ := Λ)).det_comp (fLin (A r i).val (D r i)⁻¹.val) bsE
      rw [det_eq_componentDetChar, (bsE (Λ := Λ)).det_self, mul_one] at this
      simpa [Function.comp_def] using this
    simp only [matrixTupleRep_single]
    rw [e2, e3, mul_comm]
end ComponentBlockSegments
end VH
end MiddleDegreeVanishing
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
namespace BlockComponentInjective
open _root_.ArithmeticGroupCohomology.BlockSegmentData ComponentBlockSegments
variable {Λ R I : Type} [CommRing Λ] [Group R] [DecidableEq I] {σ : ℕ}
def entryFunctional (i : I) (a b : Fin 2) (c : Λ) : MatrixTuple₂ Λ I →ₗ[Λ] Λ where
  toFun v := c * v i a b
  map_add' v w := by simp [mul_add]
  map_smul' e v := by simp; ring
theorem entryFunctional_apply (i : I) (a b : Fin 2) (c : Λ) (v : MatrixTuple₂ Λ I) : entryFunctional i a b c v = c * v i a b := rfl
def coordinateBlock (A D : R →* (I → GL (Fin 2) Λ)) (blk : I → Fin 2 → Fin 2 → Fin σ) (i : I) (a b : Fin 2)
    (hAD : ∀ r, A r i = 1 ∧ D r i = 1) (hin : ∀ j a' b', blk j a' b' = blk i a b → j = i ∧ a' = a ∧ b' = b)
    (c : Λ) (hc : c * c = 1) : BlockSegment (matrixTupleRep A D) (sPrj (Λ := Λ) blk) 1 (blk i a b) where
  D := AlternatingMap.ofSubsingleton Λ (MatrixTuple₂ Λ I) Λ 0 (entryFunctional i a b c)
  χ := 1
  w := fun _ => Pi.single i (Matrix.single a b c)
  proj := fun v => by simp [entryFunctional_apply, sPrj_apply]
  eqv := fun r v => by simp [entryFunctional_apply, matrixTupleRep_apply_of_eq_one A D hAD]
  mem := fun _ => by
    funext j
    ext a' b'
    rw [sPrj_apply]
    by_cases h : blk j a' b' = blk i a b
    · simp [h]
    · by_cases e : j = i
      · subst e
        have : ¬ (a = a' ∧ b = b') := by
          rintro ⟨rfl, rfl⟩
          exact h rfl
        simp [h, this]
      · simp [h, Pi.single_eq_of_ne e]
  one := by simp [entryFunctional_apply, hc]
  eig := fun ψ r => by
    have : (fun _ : Fin 1 => matrixTupleRep A D r (Pi.single i (Matrix.single a b c) : MatrixTuple₂ Λ I)) =
        fun _ => (Pi.single i (Matrix.single a b c) : MatrixTuple₂ Λ I) := by
      funext _
      rw [matrixTupleRep_single]
      simp [fLin_apply, (hAD r).1, (hAD r).2]
    rw [this]
    simp
theorem exT (A D : R →* (I → GL (Fin 2) Λ)) (blk : I → Fin 2 → Fin 2 → Fin σ) (itc : Fin σ → I)
    (hitc : ∀ i a b, i = itc (blk i a b)) (T : Finset (Fin σ)) :
    (∀ t ∈ T, ∀ a b, blk (itc t) a b = t) → ∀ m, m = 4 * T.card →
      ∃ P : PartialBlockData (matrixTupleRep A D) (sPrj (Λ := Λ) blk) m, (∀ j, P.bl j ∈ T) ∧
        ∀ r, (P.ξ r : Λ) = ∏ t ∈ T, ((A r (itc t)).val.det * (D r (itc t))⁻¹.val.det) ^ 2 := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro _ m hm
    simp only [Finset.card_empty, mul_zero] at hm
    subst hm
    exact ⟨PartialBlockData.emptyBlocks, fun j => j.elim0, fun r => by simp [PartialBlockData.emptyBlocks]⟩
  | insert a s ha ih =>
    intro hT m hm
    have has : a ∉ s := fun q => lt_irrefl a (ha a q)
    obtain ⟨P, hP, hξ⟩ := ih (fun t ht => hT t (Finset.mem_insert_of_mem ht)) _ rfl
    have hx : ∀ j, a < P.bl j := fun j => ha _ (hP j)
    have hm' : m = 4 + 4 * s.card := by rw [hm, Finset.card_insert_of_notMem has]; ring
    let G := determinantBlock A D blk a (itc a) (hT a (Finset.mem_insert_self _ _)) (fun j a' b' e => by rw [hitc j a' b', e])
    refine ⟨PartialBlockData.cons G P hx hm', fun j => ?_, fun r => ?_⟩
    · rcases PartialBlockData.cons_block_eq_or_exists G P hx hm' j with e | ⟨i, e⟩
      · rw [e]
        exact Finset.mem_insert_self _ _
      · rw [e]
        exact Finset.mem_insert_of_mem (hP i)
    · rw [PartialBlockData.cons_ξ, MonoidHom.mul_apply, Units.val_mul, hξ, Finset.prod_insert has]
      congr 1
      exact componentDetChar_val A D _ r
theorem exC (A D : R →* (I → GL (Fin 2) Λ)) (blk : I → Fin 2 → Fin 2 → Fin σ) (ci : ℕ → I) (ca cb : ℕ → Fin 2) (n₀ : ℕ)
    (hv : ∀ a < n₀, (blk (ci a) (ca a) (cb a)).val = a) (htr : ∀ a < n₀, ∀ r, A r (ci a) = 1 ∧ D r (ci a) = 1)
    (hin : ∀ a < n₀, ∀ j a' b', blk j a' b' = blk (ci a) (ca a) (cb a) → j = ci a ∧ a' = ca a ∧ b' = cb a) {m₀ : ℕ}
    (P₀ : PartialBlockData (matrixTupleRep A D) (sPrj (Λ := Λ) blk) m₀) (hP : ∀ j, n₀ ≤ (P₀.bl j).val) :
    ∀ t a : ℕ, a + t ≤ n₀ → ∃ P : PartialBlockData (matrixTupleRep A D) (sPrj (Λ := Λ) blk) (m₀ + t), (∀ j, a ≤ (P.bl j).val) ∧ P.ξ = P₀.ξ := by
  intro t
  induction t with
  | zero => exact fun a ha => ⟨P₀, fun j => by have := hP j; omega, rfl⟩
  | succ t ih =>
    intro a ha
    obtain ⟨P, hlo, hξ⟩ := ih (a + 1) (by omega)
    have ha' : a < n₀ := by omega
    have hva := hv a ha'
    have hx : ∀ j, blk (ci a) (ca a) (cb a) < P.bl j := fun j => by
      rw [Fin.lt_def, hva]
      exact hlo j
    have hn : m₀ + (t + 1) = 1 + (m₀ + t) := by omega
    let G := coordinateBlock A D blk (ci a) (ca a) (cb a) (htr a ha') (hin a ha') 1 (by simp)
    refine ⟨PartialBlockData.cons G P hx hn, fun j => ?_, ?_⟩
    · rcases PartialBlockData.cons_block_eq_or_exists G P hx hn j with e | ⟨i, e⟩
      · rw [e, hva]
      · rw [e]
        have := hlo i
        omega
    · rw [PartialBlockData.cons_ξ, hξ]
      exact one_mul P₀.ξ
def blockIndex₄ (k f : ℕ) (i : Fin (k + 1) × Fin (f + 1)) (a b : Fin 2) : Fin (4 * (f + 1) + k * (f + 1)) :=
  if h : i.1.val = 0 then ⟨4 * i.2.val + 2 * a.val + b.val, by have := i.2.2; have := a.2; have := b.2; omega⟩
  else ⟨4 * (f + 1) + ((i.1.val - 1) * (f + 1) + i.2.val), by
    have h1 : (i.1.val - 1) * (f + 1) + (f + 1) ≤ k * (f + 1) := by
      have : (i.1.val - 1 + 1) * (f + 1) ≤ k * (f + 1) := Nat.mul_le_mul_right _ (by have := i.1.2; omega)
      simpa [Nat.add_mul] using this
    have := i.2.2
    omega⟩
def blockComponentUnramified (k f : ℕ) (t : Fin (4 * (f + 1) + k * (f + 1))) : Fin (k + 1) × Fin (f + 1) :=
  if h : t.val < 4 * (f + 1) then (0, ⟨t.val / 4, by omega⟩)
  else (⟨(t.val - 4 * (f + 1)) / (f + 1) + 1, by
      have : (t.val - 4 * (f + 1)) / (f + 1) < k := Nat.div_lt_of_lt_mul (by
        have := t.2
        have := Nat.mul_comm (f + 1) k
        omega)
      omega⟩, ⟨(t.val - 4 * (f + 1)) % (f + 1), Nat.mod_lt _ (by omega)⟩)
theorem blockIndex_val_of_eq_zero {k f : ℕ} {i : Fin (k + 1) × Fin (f + 1)} (h : i.1.val = 0) (a b : Fin 2) :
    (blockIndex₄ k f i a b).val = 4 * i.2.val + 2 * a.val + b.val := by simp [blockIndex₄, h]
theorem blockIndex_val_of_ne_zero {k f : ℕ} {i : Fin (k + 1) × Fin (f + 1)} (h : i.1.val ≠ 0) (a b : Fin 2) :
    (blockIndex₄ k f i a b).val = 4 * (f + 1) + ((i.1.val - 1) * (f + 1) + i.2.val) := by simp [blockIndex₄, h]
theorem blockComponentUnramified_blk (k f : ℕ) (i : Fin (k + 1) × Fin (f + 1)) (a b : Fin 2) : i = blockComponentUnramified k f (blockIndex₄ k f i a b) := by
  have := a.2
  have := b.2
  have hy := i.2.2
  by_cases h : i.1.val = 0
  · have e := blockIndex_val_of_eq_zero h a b
    have hl : (blockIndex₄ k f i a b).val < 4 * (f + 1) := by omega
    simp only [blockComponentUnramified, hl, dite_true]
    refine Prod.ext (Fin.ext (by simpa using h)) (Fin.ext ?_)
    simp only [e]
    omega
  · have e := blockIndex_val_of_ne_zero h a b
    have hl : ¬ (blockIndex₄ k f i a b).val < 4 * (f + 1) := by omega
    have e2 : (blockIndex₄ k f i a b).val - 4 * (f + 1) = (i.1.val - 1) * (f + 1) + i.2.val := by omega
    have hd : ((i.1.val - 1) * (f + 1) + i.2.val) / (f + 1) = i.1.val - 1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]
    have hm : ((i.1.val - 1) * (f + 1) + i.2.val) % (f + 1) = i.2.val := by
      rw [Nat.mul_add_mod_of_lt hy]
    simp only [blockComponentUnramified, hl, dite_false, e2, hd, hm]
    exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext rfl)
theorem blockIndex_inj {k f : ℕ} {y : Fin (f + 1)} {a b : Fin 2} (j : Fin (k + 1) × Fin (f + 1)) (a' b' : Fin 2)
    (h : blockIndex₄ k f j a' b' = blockIndex₄ k f (0, y) a b) : j = (0, y) ∧ a' = a ∧ b' = b := by
  have e0 := blockIndex_val_of_eq_zero (k := k) (i := (0, y)) rfl a b
  have hv := congrArg Fin.val h
  have := a.2; have := b.2; have := a'.2; have := b'.2; have := y.2
  simp only at e0
  by_cases hj : j.1.val = 0
  · rw [blockIndex_val_of_eq_zero hj, e0] at hv
    exact ⟨Prod.ext (Fin.ext hj) (Fin.ext (by simp; omega)), Fin.ext (by omega), Fin.ext (by omega)⟩
  · rw [blockIndex_val_of_ne_zero hj, e0] at hv
    omega
end BlockComponentInjective
open BlockComponentInjective ComponentBlockSegments _root_.ArithmeticGroupCohomology.BlockSegmentData in
theorem blocksU : BlocksU := by
  intro Λ R _ _ k f b c A D Js h6 hb h0 hAD hc
  subst hc
  let blk := blockIndex₄ k f
  let itc := blockComponentUnramified k f
  have hitc : ∀ i a b, i = itc (blk i a b) := blockComponentUnramified_blk k f
  have hJ : ∀ p ∈ Js ×ˢ (Finset.univ : Finset (Fin (f + 1))), p.1.val ≠ 0 := fun p hp q => h0 (by
    have : p.1 = 0 := Fin.ext q
    rw [← this]
    exact (Finset.mem_product.1 hp).1)
  have hconst : ∀ (p : Fin (k + 1) × Fin (f + 1)), p.1.val ≠ 0 → ∀ a b, blk p a b = blk p 0 0 := fun p hp a b =>
    Fin.ext (by simp only [blk]; rw [blockIndex_val_of_ne_zero hp, blockIndex_val_of_ne_zero hp])
  let g : Fin (k + 1) × Fin (f + 1) → Fin (4 * (f + 1) + k * (f + 1)) := fun p => blk p 0 0
  have hg : Function.Injective g := fun p q e => by rw [hitc p 0 0, hitc q 0 0]; exact congrArg itc e
  let T := (Js ×ˢ (Finset.univ : Finset (Fin (f + 1)))).image g
  have hTc : T.card = (f + 1) * Js.card := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have hT : ∀ t ∈ T, ∀ a b, blk (itc t) a b = t := fun t ht a b => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
    rw [show itc (g p) = p from (hitc p 0 0).symm]
    exact hconst p (hJ p hp) a b
  obtain ⟨P₀, hbl, hξ⟩ := exT A D blk itc hitc T hT (4 * (f + 1) * Js.card) (by rw [hTc]; ring)
  have hP₀ : ∀ j, 4 * (f + 1) ≤ (P₀.bl j).val := fun j => by
    obtain ⟨p, hp, e⟩ := Finset.mem_image.1 (hbl j)
    rw [← e]
    show _ ≤ (blockIndex₄ k f p 0 0).val
    rw [blockIndex_val_of_ne_zero (hJ p hp)]
    omega
  let ci : ℕ → Fin (k + 1) × Fin (f + 1) := fun a => (0, Fin.ofNat (f + 1) (a / 4))
  let ca : ℕ → Fin 2 := fun a => ⟨a % 4 / 2, by omega⟩
  let cb : ℕ → Fin 2 := fun a => ⟨a % 2, by omega⟩
  have hv : ∀ a < 4 * (f + 1), (blk (ci a) (ca a) (cb a)).val = a := fun a ha => by
    have e : (ci a).2.val = a / 4 := Nat.mod_eq_of_lt (by omega)
    show (blockIndex₄ k f (ci a) (ca a) (cb a)).val = a
    rw [blockIndex_val_of_eq_zero (i := ci a) rfl, e]
    simp only [ca, cb]
    omega
  obtain ⟨P', hlo, hξ'⟩ := exC A D blk ci ca cb (4 * (f + 1)) hv (fun a _ r => hAD r _)
    (fun a _ j a' b' e => blockIndex_inj j a' b' e) P₀ hP₀ b 1 (by omega)
  have hc1 : (-1 : Λ) * -1 = 1 := by simp
  have hx : ∀ j, blk (0, 0) 0 0 < P'.bl j := fun j => by
    have := hlo j
    rw [Fin.lt_def]
    show (blockIndex₄ k f (0, 0) 0 0).val < _
    rw [blockIndex_val_of_eq_zero (i := (0, 0)) rfl]
    simp only [Fin.val_zero]
    omega
  have hn : 4 * (f + 1) * Js.card + b + 1 = 1 + (4 * (f + 1) * Js.card + b) := Nat.add_comm _ _
  let G := coordinateBlock A D blk (0, 0) 0 0 (fun r => hAD r 0) (fun j a' b' e => blockIndex_inj j a' b' e) (-1) hc1
  have hG : G.χ = 1 := rfl
  have hPξ : (PartialBlockData.cons G P' hx hn).ξ = P'.ξ := by
    rw [PartialBlockData.cons_ξ, hG]
    exact one_mul P'.ξ
  have hcm : ∀ t r, sPrj (Λ := Λ) blk t * matrixTupleRep A D r = matrixTupleRep A D r * sPrj blk t := fun t r =>
    sPrj_comm A D blk (fun p => by
      by_cases hp : p.1.val = 0
      · left
        have : p = (0, p.2) := Prod.ext (Fin.ext hp) rfl
        rw [this]
        exact fun r => hAD r _
      · exact Or.inr (hconst p hp)) t r
  refine ⟨(PartialBlockData.cons G P' hx hn).toBlocks (sPrj_orth blk) hcm (sPrj_four blk itc hitc) h6,
    P'.toBlocks (sPrj_orth blk) hcm (sPrj_four blk itc hitc) h6, fun r v i => rfl, rfl, hPξ.symm, ?_, ?_⟩
  · intro r
    show ((PartialBlockData.cons G P' hx hn).ξ r : Λ) = _
    rw [hPξ, hξ', hξ, Finset.prod_image (fun p _ q _ e => hg e), Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [show itc (g (i, j)) = (i, j) from (hitc (i, j) 0 0).symm]
  · intro v
    show (PartialBlockData.cons G P' hx hn).φ v = _ * P'.φ (Fin.tail v)
    rw [PartialBlockData.cons_φ]
    have e1 : embSl hn (Sum.inl 0) = 0 := Fin.ext (embSl_inl hn 0)
    have e2 : (fun i => v (embSl hn (Sum.inr i))) = Fin.tail v := by
      funext i
      have : embSl hn (Sum.inr i) = i.succ := Fin.ext (by rw [embSl_inr]; simp; omega)
      rw [this]
      rfl
    rw [e2]
    congr 1
    show (-1 : Λ) * v (embSl hn (Sum.inl 0)) (0, 0) 0 0 = _
    rw [e1]
    ring
end VH
end MiddleDegreeVanishing
end
end
