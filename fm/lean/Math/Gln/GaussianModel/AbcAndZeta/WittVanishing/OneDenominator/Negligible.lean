import Gln.GaussianModel.AbcAndZeta.WittVanishing.FiltrationLiouville.LiouvilleModPrimes
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Discrete NumberField DigitHeight WittJet Finset RealFiltration MetricLattice MvPolynomial
open scoped NNReal

noncomputable section

namespace WittVanishing

variable {C : Type} {dep : C → ℕ}

variable (dep) in
abbrev JetSubmodule (p : ℕ) [Fact p.Prime] : Type :=
  Submodule (AlgebraicClosure (ZMod p)) (JetRing (AlgebraicClosure (ZMod p)) dep)

abbrev orderGEAt (p : ℕ) [Fact p.Prime] (z : C → ℤ_[p]) (T : Finset (WittIndex dep)) (t : ℝ) :
    JetSubmodule dep p :=
  vanishingOrderGE (.ofPadicInt _ _ ∘ z)
    ((T : Set (WittIndex dep)).indicator (normalizedWeight p)) t

namespace DualityLevels

open FiltrationCone JetScales

variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} [Fintype C]
  [DecidableEq C] {X : JetScales R n dep}

abbrev lowDegree {c o} (Y : DualityLevels X c o) : JetSubmodule dep Y.stage.2.p :=
  normalizedWeightLE Y.stage.2.p _ dep 1 ((X.N - Fintype.card (WittIndex dep)) * Y.unit)

variable {c : X.Corner} {z : ∀ k : Stage F, C → ℤ_[k.2.p]} {I : Type*} (Y : I → DualityLevels X c z)
  (T T' : Finset (WittIndex dep)) (m m' : ℕ) (U U' : X.FiltrationsModP)
  (𝒦 𝒦' : ∀ w, JetSubmodule dep (Y w).stage.2.p)

local notation "𝒰" => stageUltrafilter F
local notation "P" => X.window c
local notation "b" => Fintype.card (WittIndex dep)

structure SmallHeightAnnihilator : Prop where
  hasSmallHeight : X.HasSmallHeight m U
  le w : 𝒦 w ≤ (Y w).jetDuality.annihilator (U (Y w).stage)

def IsNegligible (j : ℕ) (𝒦 : ∀ w, JetSubmodule dep (Y w).stage.2.p) : Prop :=
  ∃ U, SmallHeightAnnihilator Y (X.errorRatio ^ j * X.baseError) U 𝒦 ∧ ∀ᶠ k in 𝒰,
    X.Q * relVal ((P k).distributionsAt (z k) T 0) (U k) ≤ (X.errorRatio ^ j * X.baseError : ℕ)

variable {Y T T' m m' U U' 𝒦 𝒦'} {j : ℕ}

namespace SmallHeightAnnihilator

theorem mono (h : SmallHeightAnnihilator Y m U 𝒦) (hm : m ≤ m') (le : ∀ k, 𝒦' k ≤ 𝒦 k) :
    SmallHeightAnnihilator Y m' U 𝒦' :=
  ⟨h.hasSmallHeight.mono hm, fun k => (le k).trans (h.le k)⟩

theorem sup (h : SmallHeightAnnihilator Y m U 𝒦) (h' : SmallHeightAnnihilator Y m' U' 𝒦') :
    SmallHeightAnnihilator Y (m + m') (U ⊔ U') (𝒦 ⊓ 𝒦') :=
  ⟨(h.hasSmallHeight.sup_and_inf h'.hasSmallHeight).1,
    fun k => (inf_le_inf (h.le k) (h'.le k)).trans_eq (JetDuality.annihilator_sup ..).symm⟩

theorem exists_ge (h : SmallHeightAnnihilator Y m U 𝒦) {α : Type} {V : α → X.FiltrationsModP}
    (hV : ∀ a, SmallHeightAnnihilator Y m (V a) 𝒦) (s : Finset α) :
    ∃ W, SmallHeightAnnihilator Y ((#s + 1) * m) W 𝒦 ∧ U ≤ W ∧ ∀ a ∈ s, V a ≤ W := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨U, by simpa⟩
  | cons a s _ ih =>
    obtain ⟨W, kills, le, le'⟩ := ih
    refine ⟨W ⊔ V a, (kills.sup (hV a)).mono (by simp [add_one_mul]) (inf_idem 𝒦).ge,
      le_sup_of_le_left le, ?_⟩
    rw [forall_mem_cons]
    exact ⟨le_sup_right, fun a' ha' ↦ le_sup_of_le_left (le' a' ha')⟩

theorem inf (h : SmallHeightAnnihilator Y m U 𝒦) (h' : SmallHeightAnnihilator Y m' U' 𝒦') :
    SmallHeightAnnihilator Y (m + m') (U ⊓ U') (𝒦 ⊔ 𝒦') :=
  ⟨(h.hasSmallHeight.sup_and_inf h'.hasSmallHeight).2,
    fun k => (sup_le_sup (h.le k) (h'.le k)).trans ((JetDuality.annihilator_anti _).le_map_inf ..)⟩

variable {t : ℝ} (ht : t ∈ Set.Icc 0 X.N)
include ht

theorem weightGE {τ : C → ℝ≥0} (hτ : τ ≤ 1) :
    SmallHeightAnnihilator Y X.baseError (fun k => (P k).weightGE (τ ·.1) t) fun w =>
      normalizedWeightLE (Y w).stage.2.p _ dep (τ ·) ((t - b) * (Y w).unit) ⊓ (Y w).lowDegree :=
  ⟨hasSmallHeight_weightGE (hτ ·.1) ht, fun _ => JetDuality.le_annihilator_weightGE _ hτ _⟩

theorem distributionsAt (lower : IsLowerSet (T : Set (WittIndex dep)))
    {y : ∀ k : Stage F, C → ℤ_[k.2.p]} (small : ∀ c, X.HasPoleOrderLE (y · c) 0) :
    SmallHeightAnnihilator Y X.baseError (fun k => (P k).distributionsAt (y k) T t) fun w =>
      orderGEAt _ (y (Y w).stage) T ((#T * t + 2 * b) * (Y w).unit) ⊓ (Y w).lowDegree :=
  ⟨hasSmallHeight_distributionsAt (fun β _ => small β.1) ht,
    fun _ => JetDuality.le_annihilator_distributionsAt _ _ _ lower⟩

end SmallHeightAnnihilator

namespace IsNegligible

theorem add_two_of_weightLE_of_orderGEAt (h : IsNegligible Y T j 𝒦)
    (windows : ∀ᶠ k in 𝒰, ∃ w, (Y w).stage = k) {τ : C → ℝ≥0} {c₀ : C} {g : ℝ}
    (x : X.HasPolesAndNumerator z T τ c₀) (low : ∀ w, 𝒦 w ≤ (Y w).lowDegree) (hg : g ≤ X.N)
    (large : 5 * b ≤ g * τ c₀) :
    IsNegligible Y T (j + 2) fun w =>
      (𝒦 w ⊔ normalizedWeightLE (Y w).stage.2.p _ dep (τ ·) ((g * τ c₀ - 5 * b) * (Y w).unit)) ⊓
        (𝒦 w ⊔ orderGEAt _ 0 {X.firstWittCoord c₀} (g * (Y w).unit)) ⊓ (Y w).lowDegree := by
  obtain ⟨U, kills, rel_le⟩ := h
  have le_ρ := X.thousand_le_errorRatio
  rw [IsNegligible, pow_add, mul_right_comm]
  set m := X.errorRatio ^ j * X.baseError
  have hm : X.baseError ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  let γ' := g * τ c₀ - 5 * b + b
  let g' := g - 2 * b
  have pos : (0 : ℝ) < b := mod_cast @Fintype.card_pos _ _ X.nonempty_wittIndex
  have τ_le : (τ c₀ : ℝ) ≤ 1 := x.τ_le c₀
  have gap : γ' + 2 * b ≤ g' * τ c₀ := by nlinarith only [pos, τ_le]
  have γ'_pos : 0 < γ' := by linarith only [large, pos]
  have g'_pos : 0 < g' :=
    pos_of_mul_pos_left (by linarith only [gap, γ'_pos, pos]) (τ c₀).coe_nonneg
  have γ'_le : γ' ≤ g' := by linarith only [gap, pos, mul_le_of_le_one_right g'_pos.le τ_le]
  have g'_mem : g' ∈ Set.Icc 0 X.N := ⟨g'_pos.le, by linarith only [hg, pos]⟩
  have γ'_mem : γ' ∈ Set.Icc 0 X.N := ⟨γ'_pos.le, γ'_le.trans g'_mem.2⟩
  let heavy (t : ℝ) (k) := (P k).weightGE (τ ·.1) t
  let atom (T k) := (P k).distributionsAt 0 T g'
  let W := (U ⊔ heavy X.N) ⊓ atom ∅
  let K := W ⊓ heavy γ' ⊔ W ⊓ atom {X.firstWittCoord c₀}
  have small (c) : X.HasPoleOrderLE (fun k => (0 : C → ℤ_[k.2.p]) c) 0 :=
    ⟨0, by simp, 0, R.zero_mem_logHouseBall (by positivity [X.J_pos]), by simp⟩
  have W_kills : SmallHeightAnnihilator Y (3 * m) W 𝒦 := by
    have heavy_kills : SmallHeightAnnihilator Y X.baseError (heavy X.N) 𝒦 :=
      (SmallHeightAnnihilator.weightGE N_mem x.τ_le).mono le_rfl fun w =>
        le_inf ((low w).trans (normalizedWeightLE_mono x.τ_le le_rfl)) (low w)
    exact ((kills.sup heavy_kills).inf
      (.distributionsAt g'_mem (mod_cast isLowerSet_empty) small)).mono (by omega)
      fun _ => le_sup_of_le_left (le_inf le_rfl le_rfl)
  let A (w) : JetSubmodule dep (Y w).stage.2.p :=
    normalizedWeightLE (Y w).stage.2.p _ dep (τ ·) ((g * τ c₀ - 5 * b) * (Y w).unit)
  let B (w) : JetSubmodule dep (Y w).stage.2.p :=
    orderGEAt _ 0 {X.firstWittCoord c₀} (g * (Y w).unit)
  let L (w) := (Y w).lowDegree
  have lower : IsLowerSet (({X.firstWittCoord c₀} : Finset _) : Set (WittIndex dep)) := by
    rw [coe_singleton]
    rintro _ _ ⟨_, _, _, le⟩ ⟨⟩
    exact congrArg _ (Fin.ext (Nat.le_zero.1 le))
  have kills_A : SmallHeightAnnihilator Y X.baseError (heavy γ') (A ⊓ L) :=
    (SmallHeightAnnihilator.weightGE γ'_mem x.τ_le).mono le_rfl fun w => by simp [A, L, γ']
  have kills_B : SmallHeightAnnihilator Y X.baseError (atom {X.firstWittCoord c₀}) (B ⊓ L) :=
    (SmallHeightAnnihilator.distributionsAt g'_mem lower small).mono le_rfl
      fun w => by simp [B, L, g']
  have modular (w) : (𝒦 w ⊔ A w) ⊓ (𝒦 w ⊔ B w) ⊓ L w = (𝒦 w ⊔ A w ⊓ L w) ⊓ (𝒦 w ⊔ B w ⊓ L w) := by
    rw [inf_inf_distrib_right, sup_inf_assoc_of_le _ (low w), sup_inf_assoc_of_le _ (low w)]
  have K_kills : SmallHeightAnnihilator Y (8 * m) K fun w => (𝒦 w ⊔ A w) ⊓ (𝒦 w ⊔ B w) ⊓ L w :=
    ((W_kills.inf kills_A).sup (W_kills.inf kills_B)).mono (by omega) fun w => (modular w).le
  have budget : 8 * m ≤ m * X.errorRatio ^ 2 := by nlinarith only [Nat.pow_le_pow_left le_ρ 2]
  refine ⟨K, K_kills.mono budget fun _ => le_rfl, ?_⟩
  let source (k : Stage F) := (P k).distributionsAt (z k) T 0
  have inside : ∀ᶠ k in 𝒰, (P k).ambient ≤ heavy 0 k :=
    windows.mono fun _ ⟨w, eq⟩ => eq ▸ (Y w).jetDuality.ambient_le (x.τ_le ·.1)
  have W_mem (k) : W k ∈ Set.Icc (heavy X.N k ⊓ (P k).ambient) (P k).ambient :=
    ⟨inf_le_inf_right _ le_sup_right, inf_le_right⟩
  have W_low : X.HasSmallHeight (8 * m) W := W_kills.hasSmallHeight.mono (by omega)
  have liouville : ∀ᶠ k in 𝒰, X.Q * relVal (source k) (K k) ≤
      X.errorRatio * (X.Q * relVal (source k) (W k) + 8 * (8 * m : ℕ)) :=
    mul_relVal_distributionsAt_le x g'_mem gap (by omega) W_low K_kills.hasSmallHeight inside W_mem
  filter_upwards [rel_le, liouville] with k rel_le liouville
  have source_le : source k ≤ (P k).ambient :=
    (DistributionFiltrations.le_distributionsAt_iff.1 le_rfl).1
  have rel_W : relVal (source k) (W k) ≤ relVal (source k) (U k) :=
    (relVal_inf_eq_of_le source_le _).trans_le (relVal_mono le_rfl le_sup_left)
  calc X.Q * relVal (source k) (K k) ≤ X.errorRatio * (m + 8 * (8 * m : ℕ)) := by
        grw [liouville, rel_W, ← rel_le]
    _ ≤ (m * X.errorRatio ^ 2 : ℕ) :=
        mod_cast by nlinarith only [Nat.mul_le_mul_left (X.errorRatio * m) le_ρ]

variable (h : IsNegligible Y T j 𝒦)
include h

theorem mono (subset : T ⊆ T') (le : ∀ k, 𝒦' k ≤ 𝒦 k) : IsNegligible Y T' j 𝒦' := by
  obtain ⟨U, kills, rel_le⟩ := h
  refine ⟨U, kills.mono le_rfl le, rel_le.mono fun k rel_le => ?_⟩
  grw [relVal_mono (DistributionFiltrations.distributionsAt_anti subset) le_rfl, rel_le]

theorem sup (h' : IsNegligible Y T j 𝒦') : IsNegligible Y T (j + 1) (𝒦 ⊔ 𝒦') := by
  obtain ⟨⟨U, kills, rel_le⟩, U', kills', rel_le'⟩ := And.intro h h'
  set m := X.errorRatio ^ j * X.baseError
  have sum_le : m + m ≤ X.errorRatio ^ (j + 1) * X.baseError := by
    rw [pow_succ, mul_right_comm, ← mul_two]
    exact Nat.mul_le_mul_left m (by linarith [X.thousand_le_errorRatio])
  refine ⟨U ⊓ U', (kills.inf kills').mono sum_le fun _ => le_rfl,
    (rel_le.and rel_le').mono fun k rel_le => ?_⟩
  grw [Pi.inf_apply, relVal_inf_le, mul_add, rel_le.1, rel_le.2, ← sum_le, Nat.cast_add]

theorem padicEval_eq_zero (hj : j ≤ 5 * b) :
    ∀ᶠ k in 𝒰, ∀ w, (Y w).stage = k → ∀ f ∈ 𝒦 w, padicEval _ dep (z _) f = 0 := by
  obtain ⟨U, kills, rel_le⟩ := h
  filter_upwards [rel_le] with k rel_le w eq f mem
  subst eq
  by_contra ne_zero
  have le_ρ := X.thousand_le_errorRatio
  have le_Q : X.errorRatio ^ (j + 3 * b + (10 * b + 2)) ≤ X.Q :=
    X.errorRatio_pow_le (by lia [@Fintype.card_pos _ _ X.nonempty_wittIndex])
  refine rel_le.not_gt ?_
  calc _ = (X.errorRatio ^ (j + 3 * b) * 1 : ℝ) := by
        simp only [pow_add, mul_one, Nat.cast_mul, Nat.cast_pow]
    _ < X.errorRatio ^ (j + 3 * b) * (X.errorRatio / 40) := by
        gcongr
        linarith [show (1000 : ℝ) ≤ X.errorRatio from mod_cast le_ρ]
    _ = (X.errorRatio ^ (j + 3 * b + (10 * b + 2)) : ℕ) *
        (1 / (40 * X.errorRatio ^ (10 * b + 1))) := by
        push_cast
        field
    _ ≤ _ := by grw [le_Q, (Y w).jetDuality.le_relVal T ne_zero (kills.le w mem)]

end IsNegligible

end DualityLevels

end WittVanishing
