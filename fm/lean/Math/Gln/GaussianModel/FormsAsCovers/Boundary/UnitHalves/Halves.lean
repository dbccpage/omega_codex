import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.WeightedSupremum
import Gln.GaussianModel.FormsAsCovers.Boundary.Basic
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Defs

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Grand.𝔸 Half
variable {n : ℕ} {P : Type} {c : P → Chain n} {w : ℝ} {u : P → ℝ} {S : Support P n}

def halves (c : P → Chain n) (w : ℝ) : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ := .pi fun p => half (c p) w

@[simp] theorem halves_apply (φ p) : halves c w φ p = half (c p) w φ := rfl

theorem Tiny.small_of_le {d : P → Chain n} (t : Tiny d u) (le : ∀ p N, fibre (d p) N ≤ legs (c p) N) : Small c u :=
  have ⟨N, z, C, h, l⟩ := t.exists_pos
  ⟨N, z, C, h.le, fun p => by grw [l, le]⟩

theorem small_of_tiny (t : Tiny c u) : Small c u :=
  t.small_of_le fun p N => by unfold fibre legs; linarith [(c p).mirror.z_nonneg, (c p).mirror.fibreWeight_nonneg N]

variable [HasField n]

theorem small_of_tiny_fmirror (t : Tiny (fun p => (c p).fieldMirror) u) : Small c u :=
  t.small_of_le fun p N => by simp only [fibre, legs, Chain.fieldMirror_z, Chain.fmirror_zp_eq_mirror_zp]; linarith [(c p).z_nonneg, (c p).fibreWeight_nonneg N]

abbrev mirrorHalf (c : P → Chain n) (w : ℝ) := halves (fun p => (c p).fieldMirror) w

def earlyHalf (c : P → Chain n) (w : ℝ) : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ := .pi fun p => (c p).upto (-cutRadius (c p).fieldMirror w)

theorem Half.upto_fmirror (c : Chain n) (s φ) : c.fieldMirror.upto s φ = c.mirror.upto s (twist n • φ) := by
  simpa [twist_inv] using! (c.mirror.carries_smul (twist n)).upto_eq s φ

theorem earlyHalf_add_mirrorHalf (φ) : earlyHalf c w φ + mirrorHalf c w (Test.realPartFourierTransform φ) = fun p => (c p).G φ := funext fun p => by
  simpa [earlyHalf, half, upto_fmirror, Test.twist_fmirror] using (c p).upto_add_mirror (-cutRadius (c p).fieldMirror w) φ

variable [Divisors P]

theorem hasUnits_fmirror (h : HasUnits c) : HasUnits fun p => (c p).fieldMirror := by
  obtain ⟨k, C, _, H⟩ := exists_gauged h
  obtain ⟨l, D, -, K⟩ := Test.gauge_realPartFourierTransform_le n k
  refine ⟨fun φ => by simpa only [Chain.fieldMirror_G] using h.unit _, l, C * D, fun φ p => ?_⟩
  have := majorant_pos p
  grw [Chain.fieldMirror_G, (H p).le, K]; exact le_of_eq (by ring)

structure Leg (S : Support P n) (c : P → Chain n) (w : ℝ) : Prop where
  units : HasUnits c
  fixed (p) : (c p).IsFixed
  pos : 0 < w
  small {u : P → ℝ} : Tiny c u → Small S.chain u
  size {u : P → ℝ} : Small S.chain u → ∃ M, SizeLE u M

theorem Leg.first (h : HasUnits S.chain) (f : ∀ p, (S.chain p).IsFixed) (hw : 0 < w) : Leg S S.chain w := by
  refine ⟨h, f, hw, small_of_tiny, fun ⟨N, z, C, o, l⟩ => ?_⟩
  obtain ⟨_, a⟩ := (Tiny.fibre z).exists_size h
  obtain ⟨_, b⟩ := (Tiny.fibre z).exists_size (hasUnits_fmirror h)
  exact ⟨_, fun p => (l p).trans (le_of_eq_of_le (by simp only [fibre, legs, Chain.fieldMirror_z, Chain.fmirror_zp_eq_mirror_zp]; ring) (((a.add b).const_mul o).le p))⟩

theorem Leg.second (h : HasUnits S.chain) (f : ∀ p, (S.chain p).IsFixed) (hw : 0 < w) : Leg S (fun p => (S.chain p).fieldMirror) w :=
  ⟨hasUnits_fmirror h, fun p => (f p).isFixed_fieldMirror, hw, small_of_tiny_fmirror, (first h f hw).size⟩

namespace Leg
variable (h : Leg S c w)
include h

theorem convex : Nearly c u → S.Convex u := .imp fun _ => .imp_right h.small

theorem isDiv_cutTime : S.IsDiv fun p => cutTime (c p) w :=
  have ⟨_, k, t⟩ := nearly_cutTime h.units h.pos
  ⟨_, _, k.dominates.neg, h.small (t.neg.congr fun p => by simp; ring)⟩

theorem exists_dom (N : ℕ) [NeZero N] : ∃ (H : P → ℝ) (k : ℕ), ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → (∀ v, (1 + ‖real v‖) ^ k * |φ v| ≤ 1) →
    S.Dom H (halves c w φ) :=
  (exists_nearly_half h.units h.fixed h.pos N).imp fun _ => .imp fun _ H φ d l =>
    ⟨h.convex (H φ d l), (h.convex (H (-φ) (by simpa) (by simpa))).congr (by simp [sub_eq_add_neg])⟩

theorem isDiv (φ : Test (Fin n) ℝ) : S.IsDiv (halves c w φ) := by
  obtain ⟨H, k, D⟩ := h.exists_dom φ.level
  have o : 0 < φ.seminorm k + 1 := by linarith [φ.seminorm_nonneg k]
  simpa [o.ne'] using (D ((φ.seminorm k + 1)⁻¹ • φ) (Test.level_smul_dvd ..) fun v => (Test.le_seminorm ((φ.seminorm k + 1)⁻¹ • φ) k v).trans (by
    simp [Test.seminorm_smul, abs_of_pos o, inv_mul_le_one₀ o])).isDiv.smul (φ.seminorm k + 1)

end Leg

theorem isDiv_earlyHalf (h : HasUnits S.chain) (f : ∀ p, (S.chain p).IsFixed) (hw : 0 < w) (φ) : S.IsDiv (earlyHalf S.chain w φ) :=
  eq_sub_of_add_eq (earlyHalf_add_mirrorHalf (c := S.chain) (w := w) φ) ▸ .sub (.of_divisor (.of_unit (h.unit φ))) ((Leg.second h f hw).isDiv _)

theorem Halves.of_apart (h : HasUnits S.chain) (f : ∀ p, (S.chain p).IsFixed) (hw : 0 < w)
    (apart : ∀ {x v : AdelicVector n}, (fun a => GaussianFoundations.Ideles.arch (x a)) ≠ 0 → x ⬝ᵥ v ∉ Set.range (algebraMap (Fld n) _) →
      ∃ φ g, IsBump φ v ∧ IsBump g x ∧ S.Null {earlyHalf S.chain w φ, mirrorHalf S.chain w g}) :
    Halves S (earlyHalf S.chain w) (mirrorHalf S.chain w) where
  apart := apart
  unit g := by
    convert h.unit (Test.realPartFourierTransform g) using 1
    rw [← earlyHalf_add_mirrorHalf (w := w), Test.fmirror_fmirror_eq]
    exact congrArg _ (funext fun p => Chain.upto_congr _ (by simp) _)
  even φ := funext fun p => Chain.upto_congr _ (Chain.mirror_of_neg (by simp)) _
  nonneg o z := ⟨fun p => (MeasureTheory.integral_nonneg o).trans_eq (Chain.upto_of_zero _ z _).symm, fun _ => half_nonneg _ o z⟩
  dom {N} z := by
    have : NeZero N := ⟨z⟩
    obtain ⟨H, k, D⟩ := (Leg.second h f hw).exists_dom N
    obtain ⟨l, C, _, K⟩ := Test.gauge_realPartFourierTransform_le n k
    have o : 0 < C * N ^ l := by positivity
    refine ⟨0 + (C * N ^ l) • H, l, fun φ d le => ?_⟩
    convert (Support.Dom.of_dominates (S := S) (u := fun p => (S.chain p).G φ) (IsConvex.zero.dominates_unit (h.unit φ)) (by simpa using .zero)).add
      ((D ((C * N ^ l)⁻¹ • Test.realPartFourierTransform φ) ((Test.level_smul_dvd ..).trans (φ.level_realPartFourierTransform_dvd.trans d)) 
      fun v => (Test.le_seminorm ((C * N ^ l)⁻¹ • Test.realPartFourierTransform φ) k v).trans ?_).smul
      ((abs_neg _).trans (abs_of_pos o)).le) using 1
    · rw [← earlyHalf_add_mirrorHalf (w := w), map_smul, neg_smul, smul_inv_smul₀ o.ne', add_neg_cancel_right]
    · rw [Test.seminorm_smul, norm_inv, Real.norm_of_nonneg o.le, inv_mul_le_one₀ o]
      grw [Test.seminorm_le_gauge, K, Test.gauge_le d z le, mul_one]

end FormsAsCovers.Boundary
