import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE KummerConstantField

theorem resOrbB_cl (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (hK : B.IsFunField ka K) (S : Set (ValuationSubring K)) (hSf : S.Finite)
    (hSP : S ⊆ PlacesOverSubfield (K := K) ka) {Q m : ℕ} (hm : 1 ≤ m) (hQm : Q = p ^ m) (hQ : 2 ≤ Q) {b : K}
    (hb : b ≠ 0) {y : Cl K} (hy : y ^ (Q - 1) = algebraMap K (Cl K) b) (ga : GK K) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → w.comap (algebraMap K (Cl K)) ∈ S →
      ∀ c ∈ ConstantsAndKummerRootField p y, (ga ^ N₁)⁻¹ c ∈ w ↔ c ∈ w := by
  have hp : p.Prime := Fact.out
  have : CharP (Cl K) p := charP_cl p ka
  have hAC : IsAlgClosed (ClosureConstantField (K := K) p) := isAlgClosed_closureConstantField hp
  have hF : B.IsFunField (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) :=
    functionFieldOverClosureConstants_holds p hp ka K hK (ConstantsAndKummerRootField p y) (closureConstantField_le₂ p y) (K_mem p y) ⟨{y}, Set.finite_singleton y, rfl⟩ hAC
  have hLk : ∀ g : GK K, ∀ x, g x ∈ (ConstantsAndKummerRootField p y : Set (Cl K)) ↔ x ∈ (ConstantsAndKummerRootField p y : Set (Cl K)) :=
    fun g x => keepsL hp m hm hQm hQ hb hy g x
  have ht : ∀ v ∈ S, ∃ t : K, t ≠ 0 ∧ t⁻¹ ∉ v := by
    intro v hv
    by_contra h
    push_neg at h
    apply (hSP hv).1
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact v.zero_mem
    · have := h x⁻¹ (inv_ne_zero hx)
      rwa [inv_inv] at this
  choose! tv htv0 htvv using ht
  let ι : ValuationSubring K → ConstantsAndKummerRootField p y := fun v => ⟨algebraMap K (Cl K) (tv v), K_mem p y (tv v)⟩
  let Z : Set (B.HPlace (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)) :=
    ⋃ v ∈ S, {x | x.1.valuation (ι v) ≠ 1}
  have hZ : Z.Finite := hSf.biUnion fun v hv => finite_places_valuation_ne_one₄ hF (f := ι v) (by
    intro h
    apply htv0 v hv
    have := congrArg (fun z : ConstantsAndKummerRootField p y => (z : Cl K)) h
    exact (map_eq_zero_iff _ (algebraMap K (Cl K)).injective).1 this)
  refine ⟨(hZ.toFinset.card).factorial, Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _),
    fun w hw hS => ?_⟩
  set v := w.comap (algebraMap K (Cl K)) with hv
  have hnot : ∀ k : ℕ, (algebraMap K (Cl K) (tv v))⁻¹ ∉ resBas4_push (ga ^ k) w := by
    intro k h
    have hc := resBas4_comap (ga ^ k) w
    have h2 : (tv v)⁻¹ ∈ (resBas4_push (ga ^ k) w).comap (algebraMap K (Cl K)) := by
      rw [ValuationSubring.mem_comap, map_inv₀]; exact h
    rw [hc] at h2
    exact htvv v hS h2
  let u : ℕ → B.HPlace (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) := fun k =>
    resOrbA_res p y (resBas4_push (ga ^ k) w) (tv v) (hnot k)
  have huZ : ∀ k, u k ∈ Z := fun k => Set.mem_biUnion hS (resOrbA_res_val p y _ (tv v) (hnot k))
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (hZ.toFinset.card + 1)) (t := hZ.toFinset)
    (by rw [Finset.card_range]; omega) (f := u) (fun k _ => hZ.mem_toFinset.2 (huZ k))
  rw [Finset.mem_range] at hi hj
  have hmem : ∀ c ∈ (ConstantsAndKummerRootField p y : Set (Cl K)), (ga ^ i)⁻¹ c ∈ w ↔ (ga ^ j)⁻¹ c ∈ w := by
    intro c hc
    have h1 := congrArg (fun U : B.HPlace (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) => (⟨c, hc⟩ : ConstantsAndKummerRootField p y) ∈ U.1) heq
    simp only [u] at h1
    rw [eq_iff_iff, resOrbA_res_mem, resOrbA_res_mem, resBas4_mem, resBas4_mem] at h1
    exact h1
  have key : ∃ d : ℕ, 1 ≤ d ∧ d ≤ hZ.toFinset.card ∧
      ∀ c ∈ (ConstantsAndKummerRootField p y : Set (Cl K)), (ga ^ d)⁻¹ c ∈ w ↔ c ∈ w := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i, by omega, by omega, resOrbA_period hLk ga w h hmem⟩
    · exact ⟨i - j, by omega, by omega,
        resOrbA_period hLk ga w h (fun c hc => (hmem c hc).symm)⟩
  obtain ⟨d, hd1, hdz, hd⟩ := key
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hd1 hdz
  intro c hc
  rw [hk]
  exact resOrbA_mult hLk ga w hd k c hc

end LFunctionModPrime
end G
end PadicSections
