import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.AuxiliaryOperators
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.ScalarOperators.CoefficientRings
set_option autoImplicit false
open Filter Topology Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_one
open ArtinGalois.Fam ArtinSoluble
open DworkFamily.St (Ql)
set_option linter.unusedSectionVars false

theorem isRoot_charpoly {K : Type} [Field K] {a r : ℕ} (M : Matrix (Fin r) (Fin r) K) (d : Matrix (Fin r) (Fin a) K)
    (u0 : Matrix (Fin a) (Fin a) K) (hd : M * d = d * u0) (x : Fin r → K) (z : K) (hx : ∀ y, x ≠ d *ᵥ y)
    (hy : ∃ y, M *ᵥ x - z • x = d *ᵥ y) : M.charpoly.IsRoot z := by
  let L : (Fin r → K) →ₗ[K] Fin r → K := M.mulVecLin - z • LinearMap.id
  have hL : ¬ Function.Injective L := by
    intro hi
    have hmaps : ∀ w ∈ LinearMap.range d.mulVecLin, L w ∈ LinearMap.range d.mulVecLin := by
      rintro _ ⟨y, rfl⟩
      refine ⟨u0 *ᵥ y - z • y, ?_⟩
      simp [L, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hd]
    have hinj : Function.Injective (L.restrict hmaps) := fun w w' h => Subtype.ext (hi (congrArg Subtype.val h))
    obtain ⟨y, hy⟩ := hy
    obtain ⟨⟨w, yw, hyw⟩, hw⟩ := (LinearMap.injective_iff_surjective (f := L.restrict hmaps)).1 hinj ⟨L x, y, by simpa [L] using hy.symm⟩
    have : x = w := hi (congrArg Subtype.val hw).symm
    exact hx yw (by rw [this]; exact hyw.symm)
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hL
  obtain ⟨v, hv, hv0⟩ := hL
  refine ⟨v, hv0, ?_⟩
  have : M *ᵥ v - z • v = 0 := by simpa [L] using hv
  rw [Matrix.sub_mulVec, sub_eq_zero] at *
  rw [this]
  ext i
  simp [Matrix.mulVec_diagonal]

theorem eventually_const {U : Ultrafilter ℕ} (r : ℕ → ℕ) (R : ℕ) (h : ∀ n, r n ≤ R) :
    ∃ k, ∀ᶠ n in (U : Filter ℕ), r n = k := by
  have : ∀ᶠ n in (U : Filter ℕ), ∃ k ∈ Finset.range (R + 1), r n = k :=
    Eventually.of_forall fun n => ⟨r n, Finset.mem_range.2 (Nat.lt_succ_of_le (h n)), rfl⟩
  by_contra hc
  have h2 : ∀ᶠ n in (U : Filter ℕ), ∀ k ∈ Finset.range (R + 1), r n ≠ k :=
    (eventually_all_finset _).2 fun k _ => Ultrafilter.eventually_not.2 fun h => hc ⟨k, h⟩
  obtain ⟨n, ⟨k, hk, e⟩, h3⟩ := (this.and h2).exists
  exact h3 k hk e

theorem eventually_ge (k : ℕ) : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, k ≤ n :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop k)

variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

local instance : Fact B.p.Prime := B.fp

theorem delta_pow (χ : Arith D) (n : ℕ) (h : χ.Lev n) : χ.δ ^ (B.p ^ n) = 1 := by
  refine MonoidHom.ext fun d => ?_
  show χ.δ d ^ (B.p ^ n) = 1
  rw [← map_pow, ← h (Multiplicative.toAdd d)]
  congr 1
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd]
  ext i
  simp

theorem mu_pow (hS : WeightRingProperties) (c : Coef B) (χ : Arith D) (h : IsOfFinOrder χ.μ) :
    ∃ k : ℕ, ∀ n, k ≤ n → χ.μ ^ (B.p ^ n) = 1 := by
  obtain ⟨⟨m, ⟨e⟩⟩, -⟩ := hS B D c
  obtain ⟨N, hN, hμ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨k, N', hN', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' B.p (Fact.out : B.p.Prime).ne_one
  refine ⟨k, fun n hn => MonoidHom.ext fun w => ?_⟩
  have hu : IsUnit ((N' : ℕ) : ℤ_[B.p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    simp only [PadicInt.coe_natCast]
    exact Padic.norm_natCast_eq_one_iff.2 ((Fact.out : B.p.Prime).coprime_iff_not_dvd.2 hN')
  obtain ⟨v, hv⟩ := hu
  let y : WeightGroup D := e.symm (Multiplicative.ofAdd fun i => (v⁻¹ : ℤ_[B.p]ˣ).val * Multiplicative.toAdd (e w) i)
  have hy : y ^ N' = w := by
    apply e.injective
    rw [map_pow]
    simp only [y, ContinuousMulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    ext i
    simp [← hv, ← mul_assoc]
  show χ.μ w ^ (B.p ^ n) = 1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := congrArg (fun f : WeightGroup D →* (Ql B.p)ˣ => f y) hμ
  simp only [MonoidHom.pow_apply, MonoidHom.one_apply] at this
  rw [← hy, map_pow, ← pow_mul, show N' * B.p ^ (k + j) = (B.p ^ k * N') * B.p ^ j by ring, pow_mul, this, one_pow]

def chi (χ : Arith D) : WeightGroup D × Dg D →* (Ql B.p)ˣ :=
  χ.μ.comp (MonoidHom.fst _ _) * χ.δ.comp (MonoidHom.snd _ _)

theorem chi_val (χ : Arith D) (g : WeightGroup D × Dg D) : ((chi χ g : (Ql B.p)ˣ) : Ql B.p) = (χ.μ g.1 : Ql B.p) * χ.δ g.2 :=
  rfl

theorem chi_level (χ : Arith D) (h : IsOfFinOrder χ.μ) :
    ∃ U : OpenSubgroup (WeightGroup D × Dg D), ∀ g ∈ U, chi χ g = 1 := by
  obtain ⟨a, ha, hμ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨b, hb, hδ⟩ := isOfFinOrder_iff_pow_eq_one.1 χ.fδ
  have hpow : ∀ g, ((chi χ g : (Ql B.p)ˣ) : Ql B.p) ^ (a * b) = 1 := by
    intro g
    rw [← Units.val_pow_eq_pow_val]
    have h1 : χ.μ g.1 ^ a = 1 := congrArg (fun f : WeightGroup D →* (Ql B.p)ˣ => f g.1) hμ
    have h2 : χ.δ g.2 ^ b = 1 := congrArg (fun f : Dg D →* (Ql B.p)ˣ => f g.2) hδ
    show ((((χ.μ g.1 * χ.δ g.2) ^ (a * b)) : (Ql B.p)ˣ) : Ql B.p) = 1
    rw [mul_pow, pow_mul, h1, mul_comm a b, pow_mul, h2]
    simp
  let s : Set (Ql B.p) := {z | z ∈ (Polynomial.nthRoots (a * b) (1 : Ql B.p)).toFinset ∧ z ≠ 1}
  have hs : s.Finite := ((Polynomial.nthRoots (a * b) (1 : Ql B.p)).toFinset.finite_toSet).subset fun z hz => hz.1
  have hcont : Continuous fun g : WeightGroup D × Dg D => ((chi χ g : (Ql B.p)ˣ) : Ql B.p) :=
    (χ.cμ.comp continuous_fst).mul (χ.cδ.comp continuous_snd)
  have hker : ((chi χ).ker : Set (WeightGroup D × Dg D)) = (fun g => ((chi χ g : (Ql B.p)ˣ) : Ql B.p)) ⁻¹' sᶜ := by
    ext g
    simp [s, MonoidHom.mem_ker, Polynomial.mem_nthRoots (Nat.mul_pos ha hb), hpow g]
  refine ⟨⟨(chi χ).ker, ?_⟩, fun g hg => hg⟩
  show IsOpen ((chi χ).ker : Set (WeightGroup D × Dg D))
  rw [hker]
  exact hs.isClosed.isOpen_compl.preimage hcont

variable {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

theorem sW_algebraMap_eq_toW_algebraMap (s : WeightDiamondIwasawaAlgebra D c) :
    𝓕.sW (algebraMap (WeightDiamondIwasawaAlgebra D c) (SrW D c) s) = 𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT s) :=
  ((Algebra.TensorProduct.includeRight (R := WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT) (B := SrW D c)).commutes s).trans
    ((Algebra.TensorProduct.includeLeft (R := WeightDiamondIwasawaAlgebra D c) (S := WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT) (B := SrW D c)).commutes s).symm

theorem extendedPoint_iwasawa_of {χ : Arith D} {x : 𝓕.TT →+* Ql B.p} {X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p} (hx : 𝓕.Cl χ x) (hX : 𝓕.Ext x X)
    (g : WeightGroup D × Dg D) : X (𝓕.sW (Iwasawa.of c.WW g)) = cstQ B.p (chi χ g : Ql B.p) := by
  rw [show Iwasawa.of c.WW g = algebraMap (WeightDiamondIwasawaAlgebra D c) (SrW D c) (Iwasawa.of c.O g) from (Iwasawa.mapCoeff_of _ _).symm,
    sW_algebraMap_eq_toW_algebraMap 𝓕, hX.1]
  exact congrArg _ (hx.2.2.2.1 g)

end ArtinGaloisProofs.F8_one
