import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Defs
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.PrimePowerSummable
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.FieldTowers ArtinGalois.InducedDatumApproximation DworkFamily.St ArtinGaloisProofs.e_adj

theorem ps_le {s : Multiset ℂ} (h : ∀ z ∈ s, ‖z‖ = 1) (m : ℕ) : ‖ps s m‖ ≤ s.card := by
  unfold ps
  refine (norm_multiset_sum_le _).trans (le_of_eq ?_)
  rw [Multiset.map_map]
  have : s.map (norm ∘ fun z : ℂ => z ^ m) = s.map (fun _ => (1 : ℝ)) :=
    Multiset.map_congr rfl (fun z hz => by simp [norm_pow, h z hz])
  rw [this, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]

theorem norm_residueCard_cpow₃ {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) (z : ℂ) :
    ‖((RamanujanSelberg.q w : ℝ) : ℂ) ^ z‖ = RamanujanSelberg.q w ^ z.re := Complex.norm_cpow_eq_rpow_re_of_pos (qpos w) z

variable {k : Fld} [NumberField k] [IsCMField k]

def ser (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (a : Dat k) (t : Tw.Dat) (u : ℂ) (p : PS Tw) : ℂ :=
  if p.1.1 ∈ Sig then 0 else
    ps (t p.1) (p.2 + 1) * a p.1.1 (p.2 + 1) /
      ((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 / 2 + u)))

theorem twistedPartialEulerProduct_eq (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (a : Dat k) (t : Tw.Dat) (u : ℂ) :
    TwistedPartialEulerProduct Tw Sig a t u = Complex.exp (∑' p, ser Tw Sig a t u p) := rfl

omit [IsCMField k] in
theorem den_norm (w : RamanujanSelberg.Pl k) (m : ℕ) (u : ℂ) :
    ‖((m + 1 : ℂ) * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ ((m + 1 : ℂ) * (1 / 2 + u)))‖ =
      (m + 1) * RamanujanSelberg.q w ^ ((m + 1) * (1 / 2 + u.re)) := by
  rw [norm_mul, norm_residueCard_cpow₃]
  congr 1
  · exact_mod_cast Complex.norm_natCast (m + 1)
  · congr 1; simp

theorem ser_bd (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (a : Dat k) (t : Tw.Dat) {N : ℕ} {Cb : ℝ}
    (hCb : 0 ≤ Cb) (ht : ∀ w, ∀ z ∈ t w, ‖z‖ = 1) (hN : ∀ w, (t w).card = N)
    (ha : ∀ w m, 0 < m → ‖a w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((m : ℝ) / 2)) (u : ℂ) (p : PS Tw) :
    ‖ser Tw Sig a t u p‖ ≤ N * Cb * RamanujanSelberg.q p.1.1 ^ (-(u.re * (p.2 + 1))) := by
  have hq := qpos p.1.1
  have hq1 := one_lt_residueCard₁₈ p.1.1
  unfold ser
  split_ifs
  · simp only [norm_zero]; positivity
  rw [norm_div, norm_mul, den_norm, div_le_iff₀ (by positivity)]
  have h1 : ‖ps (t p.1) (p.2 + 1)‖ ≤ N := (ps_le (ht p.1) _).trans (by rw [hN])
  have h2 := ha p.1.1 (p.2 + 1) (Nat.succ_pos _)
  calc ‖ps (t p.1) (p.2 + 1)‖ * ‖a p.1.1 (p.2 + 1)‖
      ≤ N * (Cb * RamanujanSelberg.q p.1.1 ^ (((p.2 + 1 : ℕ) : ℝ) / 2)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ N * Cb * RamanujanSelberg.q p.1.1 ^ (-(u.re * (p.2 + 1))) *
        ((p.2 + 1) * RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (1 / 2 + u.re))) := by
        have e : RamanujanSelberg.q p.1.1 ^ (-(u.re * (p.2 + 1))) * RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (1 / 2 + u.re)) =
            RamanujanSelberg.q p.1.1 ^ (((p.2 + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_add hq]; congr 1; push_cast; ring
        have hp : (1 : ℝ) ≤ p.2 + 1 := by linarith [(p.2.cast_nonneg : (0 : ℝ) ≤ p.2)]
        calc (N : ℝ) * (Cb * RamanujanSelberg.q p.1.1 ^ (((p.2 + 1 : ℕ) : ℝ) / 2))
            = N * Cb * (RamanujanSelberg.q p.1.1 ^ (-(u.re * (p.2 + 1))) * RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (1 / 2 + u.re))) := by
              rw [e]; ring
          _ ≤ N * Cb * (RamanujanSelberg.q p.1.1 ^ (-(u.re * (p.2 + 1))) * RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (1 / 2 + u.re))) * (p.2 + 1) :=
              le_mul_of_one_le_right (by positivity) hp
          _ = _ := by ring

theorem summable_residue_card_pow_off_bad_places (Tw : Tower k) {s : ℝ} (hs : 1 < s) :
    Summable fun p : PS Tw => RamanujanSelberg.q p.1.1 ^ (-(s * (p.2 + 1))) := by
  let f : PS Tw → RamanujanSelberg.Pl k × ℕ := fun p => (p.1.1, p.2)
  have hi : Function.Injective f := fun p q e => by
    simp only [f, Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) e.2
  have h := (summable_residueCard_rpow_neg_mul_succ (F := k) hs).comp_injective hi
  exact h

end ArtinGaloisProofs.TowerRankinSelbergBounds
