import Gln.ArtinConjecture.AllFields.EveryField.Operators.FourierTransform.TestSet
import Gln.ArtinConjecture.AllFields.EveryField.Operators.FourierTransform.RadicalIntegral
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.FourierTransform₂
open Filter Topology Function Tm
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsTest)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem ev_ext)
open ArtinSoluble.L.Op (away)
variable {K C : Type} [Field K] [NumberField K] [Field C] [CharZero C] {p j a b N n m : ℕ} [hp : Fact p.Prime] [hj : Fact j.Prime] {T T' : Set (Pl K)} {r : ℚ}
open ArtinSoluble.L.Op (Good Miss Kill IsTame)
variable {e : AddChar ℚ C} {Y : Set (Mat K N N)} {k : Type} [Field k] [NumberField k] [Algebra k K]

variable (p j e Y) in
def fou (l : SquareMatrix₁₃ N K) : C := ft j e (den C p j Y l) l

variable (p j n e Y) in
structure Big : Prop extends Lev p j n Y where
  cop : ¬ p ∣ j
  he : ∀ x, e x = 1 ↔ x ∈ IntegralAtPrimeSubring j
  sch : ∀ l, IsSchwartzOfLevel j (dirs K N N) n (den C p j Y l)
  isSchwartz_ft' : ∀ l, IsSchwartzOfLevel j (dirs K N N) n (ft j e (den C p j Y l))

theorem big_big (cop : ¬ p ∣ j) (he : ∀ x, e x = 1 ↔ x ∈ IntegralAtPrimeSubring j) (t : IsTest (dom p j K N) Y) : ∀ᶠ n in big p, Big p j n e Y := by
  have := big_neBot p
  obtain ⟨m, h⟩ := (big_lev cop t).exists
  obtain ⟨M, s⟩ := exists_sch_ft_of_sch K N he (m ^ 3 * j)
  filter_upwards [big_lev cop t, eventually_big_sch_mono K C N cop (m ^ 3 * j), eventually_big_sch_mono K C N cop M] with n l x y
  exact ⟨l, cop, he, fun l => x _ (h.sch_den_of_lev l), fun l => y _ (s _ (h.sch_den_of_lev l))⟩

namespace Big
variable (h : Big p j n e Y)
include h

theorem periodic {z} (m : z ∈ ball (wild p K)ᶜ n) : Periodic (fou p j e Y) z := fun l => by
  rw [fou, h.den_add (ball_sub m compl_wild_mul_subset_left), (h.isSchwartz_ft' l).per' (ball_sub m (sub_J h.cop)), fou]

theorem tame : IsTame p (fou p j e Y) :=
  ⟨(exists_lattice p (inv_ne_zero (Nat.cast_ne_zero.2 h.ne))).imp fun _ => .imp_right fun m l z => m l <| (ball_split h.cop).ge
    ⟨(exists_ne_zero_of_fourierTransform_ne_zero z).elim fun _ z => h.bT (den_ne z), (h.isSchwartz_ft' l).bdd' z⟩, _, lattice_lt K N N h.ne, fun _ m => h.periodic ((away_eq p h.ne).le m)⟩

theorem miss {U : Submodule k (SquareMatrix₁₃ N K)} (g : ∀ y ∈ Y, ¬ Has p j U y) : Miss j U (fou p j e Y) := ⟨_, lattice_lt K N N h.ne, fun u hu _ m => by
  by_contra z
  obtain ⟨ξ, z⟩ := exists_ne_zero_of_fourierTransform_ne_zero z
  exact g _ ((h.pT (ball_sub ((away_eq j h.ne).le m) compl_wild_mul_subset_right) _ _).1 (den_ne z)) (subset_closure ⟨u, hu, (idem_smul_qt_eq_idem_smul_al h.cop).2.symm⟩)⟩

theorem kill {U : Submodule ℚ (SquareMatrix₁₃ N K)} (g : ∀ l x, qt p j l x ∈ Y → ¬ ∀ u ∈ U, pr x⁻¹ u = 0) : Kill j U (fou p j e Y) := by
  obtain ⟨d, u, hu, lu, sp⟩ : ∃ (d : ℕ) (u : Fin d → SquareMatrix₁₃ N K), (∀ i, u i ∈ U) ∧ (∀ i, u i ∈ lt K N N n) ∧ ∀ ξ, (∀ i, pr ξ (u i) = 0) → U ≤ LinearMap.ker (pr ξ) := by
    obtain ⟨d, u, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian U)
    choose c c0 m using fun i => (lattice_lt K N N h.ne).full (u i)
    refine ⟨d, _, fun i => nsmul_mem (Submodule.subset_span (Set.mem_range_self (f := u) i)) (c i), m, fun ξ z => Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)⟩
    have := z i
    rw [map_nsmul] at this; simpa [c0] using this
  let L : SquareMatrix₁₃ N K →ₗ[ℚ] Fin d → ℚ := .pi fun i => pr.flip (u i)
  obtain ⟨G, inv⟩ : ∃ G : _ →ₗ[ℚ] SquareMatrix₁₃ N K, ∀ ξ, L (G (L ξ)) = L ξ := by
    obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
    obtain ⟨G, rfl⟩ := s.exists_extend
    exact ⟨G, fun ξ => congr(($hs (L.rangeRestrict ξ)).1)⟩
  obtain ⟨m, sm⟩ := ((small_pow j).eventually (small_map j (Pi.basisFun ℚ (Fin d)) (dirs K N N) ((n : ℚ)⁻¹ • G))).exists
  have q0 := NeZero.ne ((j : ℚ) ^ m)
  have n0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne
  obtain ⟨w, hw⟩ : ∃ w : Fin d → SquareMatrix₁₃ N K, ∀ i, w i = ((j : ℚ) ^ m)⁻¹ • u i := ⟨_, fun _ => rfl⟩
  have up i : j ^ m • w i = u i := by rw [hw, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, smul_inv_smul₀ q0]
  have bu i := (away_eq p h.ne).le (ArtinSoluble.L.Op.Tm.le_away (lu i))
  refine ⟨m, d, w, fun i => ⟨hw i ▸ U.smul_mem _ (hu i), up i ▸ h.periodic (bu i)⟩, fun l => ?_⟩
  have de (c : Fin d → Fin (j ^ m)) := h.den_add (C := C) (z := ∑ i, (c i : ℕ) • w i)
    (sum_mem fun i _ => nsmul_mem (ball_sub ((away_eq j h.ne).le ⟨m, by rw [up]; exact lu i⟩) compl_wild_mul_subset_right) _) l
  obtain ⟨M, eq⟩ := (eventually_all.2 fun c : Fin d → Fin (j ^ m) => (h.sch l).eventually_ft_eq_rs h.he (l + ∑ i, (c i : ℕ) • w i)).exists
  simp only [fou, de, eq, ← riemannSum_sum₂]
  refine (congrArg _ (funext fun ξ => ?_)).trans (show rs j (dirs K N N) M (fun _ => (0 : C)) = 0 by simp [rs])
  simp only [map_add, map_sum, map_nsmul, e.map_add_eq_mul, ← Finset.mul_sum]
  by_cases z : den C p j Y l ξ = 0; · rw [z, zero_mul]
  simp only [nsmul_eq_mul]
  rw [sum_chars e fun i => ?_, if_neg fun one => ?_, mul_zero, mul_zero]
  · have per := (h.sch l).per _ (sm (((j : ℚ) ^ m)⁻¹ • L ξ) (mem_O.2 fun i => by simpa [hw, L] using (h.he _).1 (one i)))
    rw [map_smul, smul_inv_smul₀ q0, LinearMap.smul_apply, smul_inv_smul₀ n0] at per
    have y := den_ne ((per.sub_eq ξ).trans_ne z)
    refine g _ _ y (sp _ fun i => ?_)
    rw [Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_nonsing_inv_det_iff.1 (h.det y).isUnit), LinearMap.map_sub₂, sub_eq_zero]
    exact (congrFun (inv ξ) i).symm
  · rw [h.he, ← nsmul_eq_mul, ← map_nsmul, up]
    exact proj_mem₂ ((h.sch l).bdd' z) (ball_sub (bu i) (sub_J h.cop)) (inv_mul_cancel₀ n0)

theorem good [NeZero N] (sub : Y ⊆ dom p j K N) {𝒰 : Set (Submodule k (SquareMatrix₁₃ N K))} (ch : IsChain (· ≤ ·) 𝒰) (g : ∀ U ∈ 𝒰, U = ⊥ ∨ GoodOn p j U Y) :
    Good ⟨j, j, dvd_rfl, h.cop⟩ 𝒰 (fou p j e Y) := by
  have o : Miss j (⊥ : Submodule k _) (fou p j e Y) := h.miss fun _ m => MayerVietoris₅.not_has_bot (sub m)
  refine ⟨h.tame, o, fun U m => (g U m).elim (· ▸ o) fun g => h.miss fun y m => (g y m).1, fun 𝒯 le ne => h.kill (U := (sInf 𝒯).restrictScalars ℚ) fun l x m z => ?_⟩
  rcases 𝒯.eq_empty_or_nonempty with rfl | nn
  · have := z x (by simp)
    rw [tracePairing_eq, x.nonsing_inv_mul (h.det m).isUnit, Matrix.trace_one, ← map_natCast (algebraMap ℚ K), Algebra.trace_algebraMap] at this
    simp [Module.finrank_pos.ne', NeZero.ne N] at this
  have : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  obtain ⟨U, hU, min⟩ := IsArtinian.set_has_minimal 𝒯 nn
  obtain rfl : sInf 𝒯 = U := (sInf_le hU).antisymm (le_sInf fun V hV => (ch.total (le hU) (le hV)).elim id fun l => (l.eq_of_not_lt (min V hV)).ge)
  exact ((g _ (le hU)).resolve_left ne _ m).2 (subset_closure ⟨x⁻¹, z, (idem_smul_inv_qt_eq_al_inv h.cop (h.det m)).symm⟩)

end ArtinAllFields.EF.Op.FourierTransform₂.Big
