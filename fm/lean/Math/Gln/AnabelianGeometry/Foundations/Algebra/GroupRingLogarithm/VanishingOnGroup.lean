import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.TruncatedLogarithm
import Gln.AnabelianGeometry.Foundations.Combinatorics.Necklaces.Main
noncomputable section
open Classical
namespace PadicSections.G.VanishingOnGroup
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences PadicSections.G.FiniteDifferences PadicSections.G.AugmentationDecomposition PadicSections.G.IntegralLogarithm PadicSections.G.AugmentationPowerNakayama PadicSections.G.TruncatedLogarithm Nat
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O} {Γ T : Type} [Group Γ] [Ring T] [Algebra O T] {m : Γ →* Tˣ} {n : ℕ} {Φ : T →+ T}
  {γ : T → T ⧸ CommutatorSubmodule O T}
theorem cz (hU : IsUnramifiedWithFrobenius l O si) : CharZero O := charZero_of_injective_algebraMap (algebraMap_injective_of_unramified hU)
theorem sat (hT : IsTruncatedGroupRing O m n) {k : ℕ} {a : O} (ha : a ≠ 0) {z : T ⧸ CommutatorSubmodule O T} (h : a • z ∈ (AugmentationPower O m k).map (CommutatorSubmodule O T).mkQ) : z ∈ (AugmentationPower O m k).map (CommutatorSubmodule O T).mkQ := by
  obtain ⟨z, rfl⟩ := (CommutatorSubmodule O T).mkQ_surjective z
  rw [← map_smul, mem_map] at h
  exact mem_map.2 (hT.2.2.2.2.1 k a z ha h)
theorem tf (hT : IsTruncatedGroupRing O m n) {a : O} (ha : a ≠ 0) {z w : T ⧸ CommutatorSubmodule O T} (h : a • z = a • w) : z = w := by
  have := sat hT (k := n) ha (z := z - w) (by rw [smul_sub, h, sub_self]; exact zero_mem _)
  rwa [ik_eq_bot_of_tg hT, Submodule.map_bot, Submodule.mem_bot, sub_eq_zero] at this
theorem krull (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) {z : T ⧸ CommutatorSubmodule O T} (h : ∀ c : ℕ, ∃ y, z = (l : O) ^ c • y) : z = 0 := by
  have := hT.2.1
  let K : Submodule O (T ⧸ CommutatorSubmodule O T) := ⨅ c : ℕ, LinearMap.range (LinearMap.lsmul O _ ((l : O) ^ c))
  have hK : ∀ z, z ∈ K.toAddSubgroup ↔ ∀ c : ℕ, ∃ y, (l : O) ^ c • y = z := fun z => by simp [K]
  refine le_of_nakayama_approximation hU K.toAddSubgroup ⊥ (fun a x hx => K.smul_mem _ hx) (by simp) (fun x hx => ?_) ((hK z).2 fun c => (h c).imp fun _ => Eq.symm)
  rw [hK] at hx
  obtain ⟨y, hy⟩ := hx 1
  refine ⟨y, (hK y).2 fun c => (hx (c + 1)).imp fun w hw => tf hT (natCast_ne_zero_of_unramified hU) ?_, by simp [← hy]⟩
  rw [smul_smul, ← _root_.pow_succ', hw, ← hy, pow_one]
theorem dvd_pow_l (O : Type) [CommRing O] [Algebra ℤ_[l] O] {r : ℤ_[l]} (hr : r ≠ 0) : ∃ e : ℕ, algebraMap _ O r ∣ (l : O) ^ e := by
  refine ⟨r.valuation, ?_⟩
  have : r ∣ (l : ℤ_[l]) ^ r.valuation := by
    conv_lhs => rw [PadicInt.unitCoeff_spec hr]
    exact Units.mul_left_dvd.2 dvd_rfl
  simpa using map_dvd (algebraMap ℤ_[l] O) this
theorem M_dvd (O : Type) [CommRing O] [Algebra ℤ_[l] O] (n : ℕ) : ∃ (e : ℕ) (d : O), (l : O) ^ e = (n ! * l) * d := by
  obtain ⟨e, d, h⟩ := dvd_pow_l O (r := ((n ! * l : ℕ) : ℤ_[l])) (Nat.cast_ne_zero.2 (mul_ne_zero n.factorial_ne_zero (Fact.out : l.Prime).ne_zero))
  exact ⟨e, d, by simpa using h⟩
theorem M_ne (hU : IsUnramifiedWithFrobenius l O si) (n : ℕ) : (n ! : O) ≠ 0 ∧ (n ! * l : O) ≠ 0 := by
  have := cz hU
  exact ⟨by exact_mod_cast n.factorial_ne_zero, by exact_mod_cast mul_ne_zero n.factorial_ne_zero (Fact.out : l.Prime).ne_zero⟩
variable (l O n Φ) in
def OliverLogarithm (u : T) : T ⧸ CommutatorSubmodule O T := (CommutatorSubmodule O T).mkQ ((l : O) • FactorialTruncatedLogarithm O n u - Φ (FactorialTruncatedLogarithm O n u))
theorem am (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hΦ : IsSemilinearPowerMap m si l Φ) {j : ℕ} {u a : MonoidAlgebra O Γ} (hu : mp O m u - 1 ∈ AugmentationPower O m 1) (ha : IsFrobeniusPowerQuotient O si l j u a) :
    ∃ z, OliverLogarithm l O n Φ (mp O m u) - (n ! * l : O) • (CommutatorSubmodule O T).mkQ (mp O m a) = (l : O) ^ j • z := by
  have := hU.1
  have h1 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem _ (n ! : O) (Cm_map (monoidAlgebraLiftUnits O m) ha))
  rw [map_sub, map_sub, ← hΦ.mp, map_pow, map_pow, map_smul, ← mp_eq, ← mp_eq] at h1
  obtain ⟨y, hy⟩ := approx (O := O) (nilp hT hu) (l ^ (j + 1))
  obtain ⟨y', hy'⟩ := approx (O := O) (nilp hT hu) (l ^ j)
  have h2 := congrArg Φ hy'
  simp only [map_add, hΦ.smul hT, map_sub, hΦ.one, map_pow, map_natCast] at h2
  refine ⟨(CommutatorSubmodule O T).mkQ (Φ y' - (l : O) ^ 2 • y), tf hT (pow_ne_zero j (natCast_ne_zero_of_unramified hU)) ?_⟩
  rw [← sub_eq_zero, ← h1, OliverLogarithm]
  simp only [← map_smul, ← map_sub]
  refine congrArg (CommutatorSubmodule O T).mkQ ?_
  push_cast at hy h2
  linear_combination (norm := module) h2 - hy
theorem char (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hΦ : IsSemilinearPowerMap m si l Φ) (hγ : Gam O si l m γ) {u : T} (hu : u - 1 ∈ AugmentationPower O m 1) : (n ! * l : O) • γ u = OliverLogarithm l O n Φ u := by
  obtain ⟨u, rfl⟩ := hT.2.2.1 u
  rw [← sub_eq_zero]
  refine krull hU hT fun c => ?_
  obtain ⟨j, hj⟩ := hγ c
  obtain ⟨a, ha⟩ := necklaceCongruence_holds l O si hU Γ (c + j) u
  obtain ⟨z, hz⟩ := hj _ (Nat.le_add_left j c) u a hu ha
  obtain ⟨w, hw⟩ := am hU hT hΦ hu ha
  exact ⟨(n ! * l : O) • z - (l : O) ^ j • w, by linear_combination (norm := module) (n ! * l : O) • hz - hw⟩
theorem exG (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) : ∃ γ, Gam O si l m γ := by
  obtain ⟨Φ, hΦ⟩ := exists_semilinearPowerMap hT si l
  obtain ⟨e, d, hd⟩ := M_dvd (l := l) O n
  have : ∀ u : T, u - 1 ∈ AugmentationPower O m 1 → ∃ g, (n ! * l : O) • g = OliverLogarithm l O n Φ u := by
    intro u hu
    obtain ⟨u, rfl⟩ := hT.2.2.1 u
    obtain ⟨a, ha⟩ := necklaceCongruence_holds l O si hU Γ e u
    obtain ⟨w, hw⟩ := am hU hT hΦ hu ha
    rw [hd] at hw
    exact ⟨(CommutatorSubmodule O T).mkQ (mp O m a) + d • w, by linear_combination (norm := module) - hw⟩
  choose! γ hγ using this
  refine ⟨γ, fun c => ⟨e + c, fun j hj u a hu ha => ?_⟩⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨w, hw⟩ := am hU hT hΦ hu ha
  rw [pow_add, pow_add, hd, ← hγ _ hu] at hw
  exact ⟨(d * (l : O) ^ i) • w, tf hT (M_ne hU n).2 (by linear_combination (norm := module) hw)⟩
theorem g_mul (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hγ : Gam O si l m γ) {u v : T} (hu : u - 1 ∈ AugmentationPower O m 1) (hv : v - 1 ∈ AugmentationPower O m 1) : γ (u * v) = γ u + γ v := by
  obtain ⟨Φ, hΦ⟩ := exists_semilinearPowerMap hT si l
  have := cz hU
  apply tf hT (M_ne hU n).2
  rw [smul_add, char hU hT hΦ hγ hu, char hU hT hΦ hγ hv, char hU hT hΦ hγ (one_mul_mem hT hu hv), OliverLogarithm, OliverLogarithm, OliverLogarithm, ← map_add]
  apply (Submodule.Quotient.eq _).2
  have h := truncatedLog_mul_sub_mem_commutator hT hu hv
  convert sub_mem (Submodule.smul_mem _ (l : O) h) (hΦ.cm hT h) using 1
  simp only [map_sub]; module
theorem g_mem (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hγ : Gam O si l m γ) {u : T} (hu : u - 1 ∈ AugmentationPower O m 1) : γ u ∈ (AugmentationPower O m 1).map (CommutatorSubmodule O T).mkQ := by
  obtain ⟨Φ, hΦ⟩ := exists_semilinearPowerMap hT si l
  apply sat hT (M_ne hU n).2
  rw [char hU hT hΦ hγ hu]
  exact Submodule.mem_map_of_mem (sub_mem (Submodule.smul_mem _ _ (truncatedLog_mem_augmentationIdeal hu)) (hΦ.mem le_rfl (truncatedLog_mem_augmentationIdeal hu)))
theorem g_lead (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hΦ : IsSemilinearPowerMap m si l Φ) (hγ : Gam O si l m γ) {k : ℕ} (hk : 1 ≤ k) {x : T} (hx : x ∈ AugmentationPower O m k) :
    (l : O) • γ (1 + x) - (CommutatorSubmodule O T).mkQ ((l : O) • x - Φ x) ∈ (AugmentationPower O m (k + 1)).map (CommutatorSubmodule O T).mkQ := by
  have hu : 1 + x - 1 ∈ AugmentationPower O m k := by simpa using hx
  apply sat hT (M_ne hU n).1
  rw [smul_sub, smul_smul, char hU hT hΦ hγ (anti le_rfl hk hu), OliverLogarithm, ← map_smul, ← map_sub]
  apply Submodule.mem_map_of_mem
  have h := lg_sub_factorial_smul_mem_ik_succ (n := n) (by have := hT.1; omega) hk hu
  convert sub_mem (Submodule.smul_mem _ (l : O) h) (hΦ.mem (by omega) h) using 1
  simp only [map_sub, add_sub_cancel_left, hΦ.smul hT, map_natCast]; module
theorem g_dvd (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hγ : Gam O si l m γ) : ∃ e : ℕ, ∀ c : ℕ, ∀ x ∈ AugmentationPower O m 1, ∃ z, γ (1 + (l : O) ^ (e + c) • x) = (l : O) ^ c • z := by
  obtain ⟨Φ, hΦ⟩ := exists_semilinearPowerMap hT si l
  obtain ⟨e, d, hd⟩ := M_dvd (l := l) O n
  refine ⟨e, fun c x hx => ?_⟩
  obtain ⟨y, hy⟩ := exists_lg_one_add_smul_eq_smul (n := n) ((l : O) ^ (e + c)) x
  refine ⟨d • (CommutatorSubmodule O T).mkQ ((l : O) • y - Φ y), tf hT (M_ne hU n).2 ?_⟩
  rw [char hU hT hΦ hγ (by simpa using Submodule.smul_mem _ _ hx), OliverLogarithm, hy, hΦ.smul hT, map_pow, map_natCast, pow_add, hd]
  simp only [map_sub, map_smul]; module
theorem g_gen (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hγ : Gam O si l m γ) (g : Γ) : γ (m g) = 0 := by
  refine krull hU hT fun c => ?_
  obtain ⟨j, hj⟩ := hγ c
  have := hj j le_rfl (MonoidAlgebra.single g 1) 0 (by simpa [mp_eq] using gen O m g) (by
    simp [IsFrobeniusPowerQuotient, MonoidAlgebra.single_pow, groupRingFrobenius_single, ← pow_mul, ← _root_.pow_succ])
  simpa [mp_eq] using this
end PadicSections.G.VanishingOnGroup
