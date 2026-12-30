import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.FiniteLevel
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Main

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData
open Classical

theorem core_cl (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [Finite kk] [CharP kk p] [Field K]
    [Algebra kk K] (hK : B.IsFunField kk K) (om : TeichmullerMapData kk p) (n : ℕ) (hn : 1 ≤ n) (b : K)
    (hb : b ≠ 0) (ep : Cl K → AlgebraicClosure kk) (y : Cl K) (ga : GK K)
    (hG : CompatibleKummerGaloisData p kk K (Cl K) (Nat.card kk ^ n) b ep y ga) :
    ∃ (L1 : Type) (_ : Field L1) (_ : Algebra (AlgebraicClosure kk) L1) (ι : K →+* L1) (y' : L1)
      (s : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1), OneData kk K (Nat.card kk ^ n) b L1 ι y' s ∧
      ∀ hd : B.PlaceDegreeAutInvariant.{0}, ∃ l₀ : ℕ, ∀ l : ℕ, l.Prime → l₀ ≤ l →
        l ≡ 1 [MOD (Nat.card kk ^ n - 1)] →
        ∀ (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) →+* ZMod l),
        ∃ (M0 : Submodule (ZMod l) ((Cl K ≃ₐ[K] Cl K) → ZMod l))
          (h0 : ∀ x ∈ M0, TwistedConjugationOperator om io ep y ga x ∈ M0),
          (M0 : Set ((Cl K ≃ₐ[K] Cl K) → ZMod l)) = ContinuousModLCharacterSet om io ep y ∅ ∧
          ∃ e : M0 →+ B.Pic0Tors (AlgebraicClosure kk) L1 l, Function.Injective e ∧
            Set.range e = Jch hd om io ι y' ∧
            ∀ x, e ((TwistedConjugationOperator om io ep y ga).restrict h0 x) = PhJ hd om io y' s (e x) := by
  haveI : CharP (Cl K) p := charP_cl p kk
  obtain ⟨m, hm, hQm⟩ := card_pow p kk n hn
  have hp2 := (Fact.out : p.Prime).two_le
  have hQ : 2 ≤ Nat.card kk ^ n := by
    rw [hQm]; exact le_trans hp2 (Nat.le_self_pow (by omega) p)
  obtain ⟨⟨_, _, hE, hy, hga⟩, hep⟩ := hG
  have hY : IsKummerRootData p (Nat.card kk ^ n) b y := ⟨⟨m, hm, hQm⟩, hQ, hb, hy⟩
  have hB := kummerPicardCorrespondence_of_functionField functionFieldOverClosureConstants_holds kummerPicardMapExists_holds
  obtain ⟨_, hFun, Φ, hΦn, _, hΦs⟩ := hB p Fact.out kk K hK (ConstantsAndKummerRootField p y) (closureConstantField_le₂ p y) (K_mem p y)
    ⟨{y}, Set.finite_singleton y, rfl⟩
  obtain ⟨σga, hσga, -⟩ := hΦs ga (keeps_of hY ga)
  letI := kummerFieldConstantsAlgebra hE y
  refine ⟨ConstantsAndKummerRootField p y, inferInstance, kummerFieldConstantsAlgebra hE y, ιL p y, ⟨y, y_mem p y⟩,
    ConstantFieldTransport.kautTransport (epR Fact.out hE) (hψA hE y) σga,
    oneData_cl hE hep hY ga hga hFun σga hσga, fun hd => ⟨p + 1, fun l hl hpl _ io => ?_⟩⟩
  haveI : Fact l.Prime := ⟨hl⟩
  have hpl' : ¬ p ∣ l := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h
    omega
  have hl1 : 1 ≤ l := hl.one_lt.le
  have hlK : ((l : ℕ) : Cl K) ≠ 0 := fun h => hpl' ((CharP.cast_eq_zero_iff (Cl K) p l).1 h)
  haveI : NeZero ((l : ℕ) : Cl K) := ⟨hlK⟩
  obtain ⟨ze, hze⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cl K) l
  obtain ⟨htor, hadd, hinj, hsurj⟩ := hΦn l hl1 hpl'
  have hΦ : KummerTorsionEquivalence l y (Φ l) := ⟨htor, hadd, hinj, hsurj, fun s hs => by
    obtain ⟨σ, h1, h2⟩ := hΦs s hs
    exact ⟨σ, h1, h2 l hl1 hpl'⟩⟩
  exact level_cl hE hY ga hga σga hσga hd om io hze hΦ

end KummerConstantField
end G
end PadicSections
