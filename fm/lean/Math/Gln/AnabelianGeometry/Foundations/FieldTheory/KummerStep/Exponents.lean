import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.ProductFormula
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.Statement

noncomputable section

namespace PadicSections
namespace G
namespace TowerCharacterKummerExponents

open GenusZeroSpecialisation HR PrimeIndexKummerExtension ReducedKummerIrreducibility MoebiusChainField ChainFixerTower Polynomial

variable {K : Type} [Field K]

open Classical in
def mOf {n : ℕ} (a : Fin n → Option (HE.Cl K)) (s : Finset (HE.Cl K)) (m' : HE.Cl K → ℕ) (i : Fin n) : ℕ :=
  match a i with
  | some c => if c ∈ s then m' c else 0
  | none => 0

theorem fP_mOf {n : ℕ} (a : Fin n → Option (HE.Cl K)) (ha : Function.Injective a) (s : Finset (HE.Cl K))
    (hs : ∀ c ∈ s, some c ∈ Set.range a) (m' : HE.Cl K → ℕ) :
    fP a (mOf a s m') = ∏ c ∈ s, (RatFunc.X - algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c) ^ m' c := by
  classical
  set T := Finset.univ.filter (fun i => ∃ c ∈ s, a i = some c)
  have hsT : s = T.image (xv a) := by
    ext c
    simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc
      obtain ⟨i, hi⟩ := hs c hc
      exact ⟨i, ⟨c, hc, hi⟩, by unfold xv; rw [hi]; rfl⟩
    · rintro ⟨i, ⟨c', hc', hi⟩, rfl⟩
      unfold xv; rw [hi]; exact hc'
  have hinj : Set.InjOn (xv a) (T : Set (Fin n)) := by
    intro i hi j hj h
    simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hj
    obtain ⟨c, -, hc⟩ := hi
    obtain ⟨d, -, hd⟩ := hj
    apply ha
    rw [hc, hd]
    unfold xv at h; rw [hc, hd] at h
    exact congrArg some h
  have hre : ∏ c ∈ s, (RatFunc.X - algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c) ^ m' c =
      ∏ i ∈ T, (RatFunc.X - algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) (xv a i)) ^ m' (xv a i) := by
    rw [hsT, Finset.prod_image hinj]
  rw [hre, Finset.prod_filter, fP]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold mOf lin
  cases hai : a i with
  | none => simp
  | some c =>
    by_cases hc : c ∈ s
    · simp [hc, xv, hai]
    · simp [hc]

end TowerCharacterKummerExponents
end G
end PadicSections
