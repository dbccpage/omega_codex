import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.RiemannSums
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.ReciprocityContinuity
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.AddingPlace
import Gln.ArtinConjecture.AllFieldsProofs.HarmonicAnalysis.LocalFourierInversion.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

noncomputable section

open ArtinSoluble ArtinSoluble.Z Filter Topology IsDedekindDomain ArtinAllFieldsLemmas.TateLocalFunctionalEquation
open ArtinAllFieldsProofs.Z (localAdditiveCharacter)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
open scoped Classical

namespace ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.RayClassOperator

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K]

def lift (v : QPlace) (y : AdelicSymplecticBasics.Fv K (C.Zeta.pl K v)) : GQ :=
  if h : y ≠ 0 then (Function.surjInv (f := ⇑(Z.PadicHeckeCharacter.recip K v)) Z.PadicHeckeCharacter.recip_surj (Units.mk0 y h) : (Z.PadicHeckeCharacter.pt K v).W).1 else 1

theorem lift_mem (v : QPlace) (y : AdelicSymplecticBasics.Fv K (C.Zeta.pl K v)) : lift v y ∈ C.Zeta.grp K := by
  unfold lift; split_ifs
  · exact Z.PadicHeckeCharacter.mem_grp _
  · exact one_mem _

theorem lift_eq (v : QPlace) (u : (AdelicSymplecticBasics.Fv K (C.Zeta.pl K v))ˣ) :
    ∃ z, Z.PadicHeckeCharacter.recip K v z = u ∧ lift v (u : AdelicSymplecticBasics.Fv K (C.Zeta.pl K v)) = z :=
  ⟨Function.surjInv (f := ⇑(Z.PadicHeckeCharacter.recip K v)) Z.PadicHeckeCharacter.recip_surj u, Function.surjInv_eq _ _, by simp [lift]⟩

theorem units_nhds {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {U : Set (w.adicCompletion K)ˣ} (hU : U ∈ 𝓝 1) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ u : (w.adicCompletion K)ˣ, (u : w.adicCompletion K) - 1 ∈ B w n → u ∈ U := by
  rw [(Units.isEmbedding_val₀ (G₀ := w.adicCompletion K)).nhds_eq_comap, mem_comap] at hU
  obtain ⟨t, ht, hs⟩ := hU
  obtain ⟨n, hn⟩ := exists_B_subset (U := (fun x => 1 + x) ⁻¹' t) ((continuous_const_add 1).continuousAt.preimage_mem_nhds (by simpa using ht))
  exact ⟨n.toNat + 1, by omega, fun u hu => hs (by simpa using hn (B_mono (by push_cast; omega) hu))⟩

variable {S : Set QPlace} {f f' : GQ → ℂ_[p]}

theorem lift_congr (hf : IsFn (C.Zeta.grp K) S f) (v : QPlace) {z z' : (Z.PadicHeckeCharacter.pt K v).W}
    (h : Z.PadicHeckeCharacter.recip K v z = Z.PadicHeckeCharacter.recip K v z') {g : GQ} (hg : g ∈ C.Zeta.grp K) : f (g * z) = f (g * z') := by
  refine eq_of_forall_dist_le fun ε e0 => ?_
  obtain ⟨U, hU, hh⟩ := ReciprocityContinuity.recip_cont hf v e0
  rw [dist_comm, dist_eq_norm]
  exact hh z z' (by rw [h, inv_mul_cancel]; exact mem_of_mem_nhds hU) g hg

theorem lift_oscillation_le (hf : IsFn (C.Zeta.grp K) S f) (v : QPlace) {ε : ℝ} (e0 : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ g ∈ C.Zeta.grp K, ∀ (y : AdelicSymplecticBasics.Fv K (C.Zeta.pl K v)), y ≠ 0 →
      ∀ z ∈ B (C.Zeta.pl K v) n, ‖f (g * lift v (y * (1 + z))) - f (g * lift v y)‖ ≤ ε := by
  obtain ⟨U, hU, hh⟩ := ReciprocityContinuity.recip_cont hf v e0
  obtain ⟨n, n1, hn⟩ := units_nhds hU
  refine ⟨n, n1, fun g hg y y0 z hz => ?_⟩
  have v1 := Tate.v_one_add (M := n) (by exact_mod_cast n1) hz
  have z0 : 1 + z ≠ 0 := fun e => by simp [e] at v1
  obtain ⟨a, ea, la⟩ := lift_eq v (Units.mk0 y y0)
  obtain ⟨b, eb, lb⟩ := lift_eq v (Units.mk0 (y * (1 + z)) (mul_ne_zero y0 z0))
  rw [Units.val_mk0] at la lb
  rw [la, lb]
  refine hh a b (hn _ ?_) g hg
  rw [ea, eb]
  simpa [y0] using hz

variable (ι : ℂ →+* ℂ_[p]) (v : QPlace) (ϖ : AdelicSymplecticBasics.Fv K (C.Zeta.pl K v))

def hN (f : GQ → ℂ_[p]) (N : ℤ) (g : GQ) : AdelicSymplecticBasics.Fv K (C.Zeta.pl K v) → ℂ_[p] :=
  fun x => if Valued.v x = 1 then f (g * lift v (ϖ ^ N * x)) else 0

def ker (f : GQ → ℂ_[p]) (N : ℤ) (g : GQ) : AdelicSymplecticBasics.Fv K (C.Zeta.pl K v) → ℂ_[p] :=
  fun x => hN v ϖ f N g x * ι (localAdditiveCharacter (C.Zeta.pl K v) (-ϖ ^ N * x))

def A (N : ℤ) (f : GQ → ℂ_[p]) (g : GQ) : ℂ_[p] :=
  if g ∈ C.Zeta.grp K then Int.I ι (C.Zeta.pl K v) (ker ι v ϖ f N g) else 0

variable {ι v ϖ} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ))
include hϖ

theorem pow_ne (N : ℤ) : ϖ ^ N ≠ 0 :=
  zpow_ne_zero N fun h => WithZero.exp_ne_zero ((hϖ.symm.trans (by rw [h, map_zero])) : WithZero.exp (-1 : ℤ) = 0)

theorem exists_oscillation_hN_le (hf : IsFn (C.Zeta.grp K) S f) {ε : ℝ} (e0 : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ N, ∀ g ∈ C.Zeta.grp K, ∀ x, ∀ y ∈ B (C.Zeta.pl K v) n,
      ‖hN v ϖ f N g (x + y) - hN v ϖ f N g x‖ ≤ ε := by
  obtain ⟨n, n1, hn⟩ := lift_oscillation_le hf v e0
  refine ⟨n, n1, fun N g hg x y hy => ?_⟩
  have yv : Valued.v y < 1 :=
    lt_of_le_of_lt (mem_B.1 hy) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  by_cases hx : Valued.v x = 1
  · have x0 : x ≠ 0 := fun k => by simp [k] at hx
    have hxy : Valued.v (x + y) = 1 := by rw [Valuation.map_add_eq_of_lt_left _ (by rwa [hx]), hx]
    simp only [hN, if_pos hx, if_pos hxy]
    have e : ϖ ^ N * (x + y) = ϖ ^ N * x * (1 + x⁻¹ * y) := by field_simp
    rw [e]
    exact hn g hg _ (mul_ne_zero (pow_ne hϖ N) x0) _ ((Int.mem_mul (by simp [hx])).2 hy)
  · have hxy : ¬ Valued.v (x + y) = 1 := fun k => hx (by
      have := Valuation.map_sub_eq_of_lt_left Valued.v (x := x + y) (y := y) (by rwa [k])
      rwa [add_sub_cancel_right, k] at this)
    simp [hN, hx, hxy, e0.le]

theorem good_rayClassIntegrand (hf : IsFn (C.Zeta.grp K) S f) (N : ℤ) {g : GQ} (hg : g ∈ C.Zeta.grp K) : Int.Good (hN v ϖ f N g) where
  supp x hx := by
    by_cases k : Valued.v x = 1
    · simp [mem_B, k]
    · simp [hN, k] at hx
  osc ε e0 := by
    obtain ⟨n, -, hn⟩ := exists_oscillation_hN_le hϖ hf e0
    exact ⟨n, hn N g hg⟩

theorem good_ker (hf : IsFn (C.Zeta.grp K) S f) (N : ℤ) {g : GQ} (hg : g ∈ C.Zeta.grp K) : Int.Good (ker ι v ϖ f N g) where
  supp x hx := (good_rayClassIntegrand hϖ hf N hg).supp x (left_ne_zero_of_mul hx)
  osc ε e0 := by
    obtain ⟨n, -, hn⟩ := exists_oscillation_hN_le hϖ hf e0
    obtain ⟨d, hd, -⟩ := exists_cond (C.Zeta.pl K v)
    refine ⟨max n (d - N).toNat, fun x y hy => ?_⟩
    have e : localAdditiveCharacter (C.Zeta.pl K v) (-ϖ ^ N * y) = 1 := hd _ <| (mem_B_iff_mul (v := N) (by rw [Valuation.map_neg]; exact Tate.v_pow hϖ N)).2
      (B_mono (by push_cast; omega) hy)
    simp only [ker, mul_add, localAdditiveCharacter_add, e, mul_one, ← sub_mul, norm_mul, Int.norm_localAddChar_eq_one, mul_one]
    exact hn N g hg x y (B_mono (by push_cast; omega) hy)

variable (hι : ∀ n : ℕ, ‖ι (idx (C.Zeta.pl K v) n)‖ = 1)
include hι

theorem A_add (hf : IsFn (C.Zeta.grp K) S f) (hf' : IsFn (C.Zeta.grp K) S f') (N : ℤ) :
    A ι v ϖ N (f + f') = A ι v ϖ N f + A ι v ϖ N f' := by
  funext g
  by_cases hg : g ∈ C.Zeta.grp K
  · simp only [A, Pi.add_apply, if_pos hg]
    rw [← Int.I_add hι (good_ker hϖ hf N hg) (good_ker hϖ hf' N hg)]
    congr 1; funext x
    simp only [ker, hN, Pi.add_apply]; split_ifs <;> ring
  · simp [A, hg]

theorem A_smul (hf : IsFn (C.Zeta.grp K) S f) (a : ℂ_[p]) (N : ℤ) : A ι v ϖ N (a • f) = a • A ι v ϖ N f := by
  funext g
  by_cases hg : g ∈ C.Zeta.grp K
  · simp only [A, Pi.smul_apply, if_pos hg, smul_eq_mul]
    rw [← Int.I_smul hι a (good_ker hϖ hf N hg)]
    congr 1; funext x
    simp only [ker, hN, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  · simp [A, hg]

theorem A_le (hf : IsFn (C.Zeta.grp K) S f) (N : ℤ) {r : ℝ} (r0 : 0 ≤ r) (hr : ∀ g ∈ C.Zeta.grp K, ‖f g‖ ≤ r) (g : GQ) :
    ‖A ι v ϖ N f g‖ ≤ r := by
  by_cases hg : g ∈ C.Zeta.grp K
  · simp only [A, if_pos hg]
    refine Int.I_le hι (good_ker hϖ hf N hg) r0 fun x => ?_
    rw [ker, norm_mul, Int.norm_localAddChar_eq_one, mul_one, hN]
    split_ifs
    · exact hr _ (mul_mem hg (lift_mem v _))
    · simpa using r0
  · simp [A, hg, r0]

theorem A_decay (hf : IsFn (C.Zeta.grp K) S f) {d : ℤ} (hd : ∀ x ∈ B (C.Zeta.pl K v) d, localAdditiveCharacter (C.Zeta.pl K v) x = 1)
    (hd' : ∃ x ∈ B (C.Zeta.pl K v) (d - 1), localAdditiveCharacter (C.Zeta.pl K v) x ≠ 1) {ε : ℝ} (e0 : 0 < ε) :
    ∃ n : ℕ, ∀ N : ℤ, N < d - n → ∀ g, ‖A ι v ϖ N f g‖ ≤ ε := by
  obtain ⟨n, -, hn⟩ := exists_oscillation_hN_le hϖ hf e0
  refine ⟨n, fun N hN' g => ?_⟩
  by_cases hg : g ∈ C.Zeta.grp K
  · simp only [A, if_pos hg]
    refine Int.I_psi_le hι e0.le hd hd' (good_rayClassIntegrand hϖ hf N hg) (hn N g hg) (fun k => ?_) (fun x => (Int.norm_localAddChar_eq_one ι _).le)
      (good_ker hϖ hf N hg)
    rw [mem_B, Valuation.map_neg, Tate.v_pow hϖ N, WithZero.exp_le_exp] at k
    omega
  · simp [A, hg, e0.le]

theorem isFn_A (hf : IsFn (C.Zeta.grp K) S f) (N : ℤ) : IsFn (C.Zeta.grp K) S (A ι v ϖ N f) where
  cont := by
    intro g hg
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε e0
    have hH := ReciprocityContinuity.near_one hf (half_pos e0)
    have m : Tendsto (fun g' => g⁻¹ * g') (𝓝[(C.Zeta.grp K : Set GQ)] g) (𝓝 1) :=
      (((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g))).mono_left nhdsWithin_le_nhds
    filter_upwards [m.eventually hH, self_mem_nhdsWithin] with g' hu hg'
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self e0)
    simp only [A, if_pos (show g ∈ C.Zeta.grp K from hg), if_pos (show g' ∈ C.Zeta.grp K from hg')]
    refine Int.I_diff hι (half_pos e0).le (good_ker hϖ hf N hg') (good_ker hϖ hf N hg) fun x => ?_
    rw [ker, ker, ← sub_mul, norm_mul, Int.norm_localAddChar_eq_one, mul_one, hN, hN]
    split_ifs
    · have : f (g' * lift v (ϖ ^ N * x)) = f (g * lift v (ϖ ^ N * x) * (g⁻¹ * g')) := by
        have c := hf.comm g hg _ (mul_mem (inv_mem hg) hg') _ (lift_mem v (ϖ ^ N * x))
        rw [← mul_assoc, mul_inv_cancel_left] at c
        rw [c, mul_assoc]
      rw [this]
      exact (hu.2 _ (mul_mem hg (lift_mem v _))).le
    · simp [(half_pos e0).le]
  comm := fun g hg a ha b hb => by
    have m1 := mul_mem hg (mul_mem ha hb)
    have m2 := mul_mem hg (mul_mem hb ha)
    simp only [A, if_pos m1, if_pos m2]
    congr 1; funext x
    simp only [ker, hN]
    split_ifs
    · congr 1
      set r := lift v (ϖ ^ N * x)
      have hr : r ∈ C.Zeta.grp K := lift_mem v _
      rw [mul_assoc g (a * b), hf.comm g hg _ (mul_mem ha hb) r hr, ← mul_assoc g r, hf.comm _ (mul_mem hg hr) a ha b hb,
        mul_assoc g r, hf.comm g hg r hr _ (mul_mem hb ha), ← mul_assoc]
    · rfl
  unr := fun u hu g hg i hi hI => by
    simp only [A, if_pos hg, if_pos (mul_mem hg hi)]
    congr 1; funext x
    simp only [ker, hN]
    split_ifs
    · congr 1
      have hr : lift v (ϖ ^ N * x) ∈ C.Zeta.grp K := lift_mem v _
      rw [mul_assoc, hf.comm g hg i hi _ hr, ← mul_assoc, hf.unr u hu _ (mul_mem hg hr) i hi hI]
    · rfl

end ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.RayClassOperator
