import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.KummerCoverData

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

def CharacterProjectionTrace : Prop :=
  ∀ (R : Type) [Field R] (V : Type) [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    (G : Type) [Group G] [Fintype G] (ρ : G →* Module.End R V) (ch : G →* Rˣ),
    (Fintype.card G : R) ≠ 0 → ∀ A : Module.End R V, (∀ g, A * ρ g = ρ g * A) →
    ∀ (U : Submodule R V), (U : Set V) = {x | ∀ g, ρ g x = (ch g : R) • x} →
    ∀ hA : ∀ x ∈ U, A x ∈ U,
      ∑ g, (ch g : R) * LinearMap.trace R V (A * ρ g⁻¹) =
        (Fintype.card G : R) * LinearMap.trace R U (A.restrict hA)

def NewtonPowerSumRecurrence : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (M W : Type) [AddCommGroup M] [Module (ZMod l) M]
    [FiniteDimensional (ZMod l) M] [AddCommGroup W] [Module (ZMod l) W] [FiniteDimensional (ZMod l) W]
    (T : Module.End (ZMod l) M) (Ps : Module.End (ZMod l) W) (N : ℕ), 1 ≤ N → Ps ^ N = 1 →
    ∀ P : (ZMod l)[X], P.coeff 0 = 1 → P.natDegree < l →
      Module.finrank (ZMod l) M + Module.finrank (ZMod l) W < l →
      (∀ n : ℕ, 1 ≤ n → (n : ZMod l) * P.coeff n = ∑ m ∈ Finset.Icc 1 n,
        -(LinearMap.trace (ZMod l) M (T ^ m) + LinearMap.trace (ZMod l) W (Ps ^ m)) * P.coeff (n - m)) →
      ∃ (d₀ : ℕ) (bs : Module.Basis (Fin d₀) (ZMod l) M) (E : (ZMod l)[X]),
        P = (LinearMap.toMatrix bs bs T).charpolyRev * E ∧ E.reverse ∣ (X ^ N - 1) ^ P.natDegree

def GeometricTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [Finite kk] [CharP kk p] [Field K] [Algebra kk K],
    B.IsFunField kk K → ∀ S : Set (ValuationSubring K), S.Finite → S.Nonempty →
      S ⊆ PlacesOverSubfield (K := K) kk → ∀ (om : TeichmullerMapData kk p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) kk, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card kk ^ n - 1)) →
          ∀ L : (PadicAlgCl p)[X], Belongs (K := K) kk om S (Nat.card kk ^ n) b L →
          ∀ (L1 : Type) [Field L1] [Algebra (AlgebraicClosure kk) L1] (ι : K →+* L1) (y : L1)
            (s : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1), OneData kk K (Nat.card kk ^ n) b L1 ι y s →
          ∀ hd : B.PlaceDegreeAutInvariant.{0},
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ c l₀ : ℕ, ∀ l : ℕ, l.Prime → l₀ ≤ l →
            l ≡ 1 [MOD (Nat.card kk ^ n - 1)] →
            ∀ (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) →+* ZMod l),
            ∀ (M : Type) [AddCommGroup M] [Module (ZMod l) M]
              (e : M →+ B.Pic0Tors (AlgebraicClosure kk) L1 l), Function.Injective e →
              Set.range e = Jch hd om io ι y → ∀ T : Module.End (ZMod l) M,
              (∀ x, e (T x) = PhJ hd om io y s (e x)) →
              (∀ x, T x = 0 → x = 0) ∧ Module.Finite (ZMod l) M ∧
              Module.finrank (ZMod l) M ≤ c ∧
              ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod l) W)
                (_ : Module.Finite (ZMod l) W) (Ps : Module.End (ZMod l) W),
                Module.finrank (ZMod l) W ≤ c ∧ Ps ^ N₀ = 1 ∧
                ∀ m : ℕ, 1 ≤ m → ∃ h : sm (K := K) kk om S (Nat.card kk ^ n) m b ∈
                    Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)),
                  io ⟨_, h⟩ = -(LinearMap.trace (ZMod l) M (T ^ m) + LinearMap.trace (ZMod l) W (Ps ^ m))

end LFunctionModPrime
end G
end PadicSections

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

theorem one_of_cut (ha : NewtonPowerSumRecurrence) (ht : GeometricTraceStatement) : LPolynomialDeterminantFormulaModPrime := by
  intro p _ kk K _ _ _ _ _ hK S hSf hSn hSP om n hn b hb hbS hram L hBL hL L1 _ _ ι y s hOD hd
  obtain ⟨N₀, hN₀, c, l₀, hl₀⟩ :=
    ht p kk K hK S hSf hSn hSP om n hn b hb hbS hram L hBL L1 ι y s hOD hd
  refine ⟨N₀, hN₀, fun N hN => ⟨max l₀ (L.natDegree + 2 * c + 1),
    fun l hl hll hl1 io M _ _ e he hre T hT => ?_⟩⟩
  obtain ⟨hinj, hfin, hdimM, W, _, _, _, Ps, hdimW, hPs, htr⟩ :=
    hl₀ l hl (le_of_max_le_left hll) hl1 io M e he hre T hT
  have : Fact l.Prime := ⟨hl⟩
  have := hfin
  refine ⟨hinj, ?_⟩
  have hm : ∀ i, L.coeff i ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) := by
    intro i
    by_cases h : L.coeff i = 0
    · rw [h]; exact Subring.zero_mem _
    · exact hL (coeff_mem_coeffs h)
  set P := ioP io L hL with hPdef
  have hcoef : ∀ i, P.coeff i = io ⟨L.coeff i, hm i⟩ := by
    intro i
    simp only [hPdef, ioP, coeff_map]
    congr 1
    apply Subtype.ext
    simp
  classical
  let sm' : ℕ → Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) := fun m =>
    if h : sm (K := K) kk om S (Nat.card kk ^ n) m b ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) then ⟨_, h⟩ else 0
  have hsm' : ∀ m, 1 ≤ m → (sm' m : PadicAlgCl p) = sm (K := K) kk om S (Nat.card kk ^ n) m b := by
    intro m hm1
    obtain ⟨h, -⟩ := htr m hm1
    simp only [sm']
    rw [dif_pos h]
  have hio : ∀ m, 1 ≤ m → io (sm' m) =
      -(LinearMap.trace (ZMod l) M (T ^ m) + LinearMap.trace (ZMod l) W (Ps ^ m)) := by
    intro m hm1
    obtain ⟨h, hh⟩ := htr m hm1
    simp only [sm']
    rw [dif_pos h]
    exact hh
  have hP0 : P.coeff 0 = 1 := by
    rw [hcoef]
    have : (⟨L.coeff 0, hm 0⟩ : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n))) = 1 := Subtype.ext hBL.2.1
    rw [this, map_one]
  have hPdeg : P.natDegree ≤ L.natDegree := by
    simp only [hPdef, ioP]
    exact (natDegree_map_le).trans (natDegree_toSubring _ _ _).le
  have hrec : ∀ k : ℕ, 1 ≤ k → (k : ZMod l) * P.coeff k = ∑ m ∈ Finset.Icc 1 k,
      -(LinearMap.trace (ZMod l) M (T ^ m) + LinearMap.trace (ZMod l) W (Ps ^ m)) *
        P.coeff (k - m) := by
    intro k hk
    have key : ((k : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n))) * ⟨L.coeff k, hm k⟩ : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n))) =
        ∑ m ∈ Finset.Icc 1 k, sm' m * ⟨L.coeff (k - m), hm (k - m)⟩ := by
      apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_natCast, AddSubmonoidClass.coe_finsetSum]
      rw [hBL.2.2 k hk]
      refine Finset.sum_congr rfl fun m hmk => ?_
      rw [hsm' m (Finset.mem_Icc.1 hmk).1]
    have := congrArg io key
    rw [map_mul, map_natCast, map_sum] at this
    rw [hcoef, this]
    refine Finset.sum_congr rfl fun m hmk => ?_
    rw [map_mul, hio m (Finset.mem_Icc.1 hmk).1, hcoef]
  have hlt : P.natDegree < l := by
    have := le_of_max_le_right hll; omega
  have hdim : Module.finrank (ZMod l) M + Module.finrank (ZMod l) W < l := by
    have := le_of_max_le_right hll; omega
  by_cases hN0 : N = 0
  · obtain ⟨d₀, bs, E, hE, hEd⟩ := ha l M W T Ps N₀ hN₀ hPs P hP0 hlt hdim hrec
    refine ⟨d₀, bs, E, hE, ?_⟩
    by_cases hd0 : P.natDegree = 0
    · rw [hd0, pow_zero] at hEd
      exact hEd.trans (one_dvd _)
    · rw [hN0, pow_zero, sub_self, zero_pow (by omega)]
      exact dvd_zero _
  · have hPsN : Ps ^ N = 1 := by
      obtain ⟨k, rfl⟩ := hN; rw [pow_mul, hPs, one_pow]
    obtain ⟨d₀, bs, E, hE, hEd⟩ := ha l M W T Ps N (by omega) hPsN P hP0 hlt hdim hrec
    exact ⟨d₀, bs, E, hE, hEd.trans (pow_dvd_pow _ hPdeg)⟩

end LFunctionModPrime
end G
end PadicSections
