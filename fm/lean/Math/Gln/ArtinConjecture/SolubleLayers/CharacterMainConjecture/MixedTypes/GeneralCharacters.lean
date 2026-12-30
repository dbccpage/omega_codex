import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.ClassicalPoint
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.TaylorCoefficients

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ ψ η e : Z.Twist K} {g g' : K.toSubgroup} {x y x' y' : ℤ_[p]} {Ψ Ψ' : Z.Twist K → Z.Twist K}

theorem pt_congr (h : IsPt T χ) (k : toCl _ T g = toCl _ T g') : χ g = χ g' := by
  obtain ⟨F, e⟩ := PointsOnArcs.descend h; rw [← e, k, e]

theorem tdiv : (χ / ψ) g = χ g / ψ g := by rw [div_eq_mul_inv, div_eq_mul_inv]; rfl

theorem pt_div (h : IsPt T χ) (k : IsPt T ψ) : IsPt T (χ / ψ) := ⟨fun w hw g hg => by rw [tdiv, h.unr w hw g hg, k.unr w hw g hg, div_one], fun g => by
  have n : ‖(ψ g).1‖ = 1 := by
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := (ψ g).1) (y := -1) (lt_max_of_lt_right (by simpa [sub_eq_add_neg] using k.pro g))
  rw [tdiv, Units.val_div_eq_div_val, div_sub_one (ψ g).ne_zero, norm_div, n, div_one, ← sub_add_sub_cancel _ 1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h.pro g) (by rw [norm_sub_rev]; exact k.pro g))⟩

theorem up_inj : (up χ g : 𝕌 p) = up ψ g' ↔ χ g = ψ g' := emb.injective.eq_iff.trans Units.ext_iff.symm

theorem up_one : (up χ g : 𝕌 p) = 1 ↔ χ g = 1 := by simpa only [map_one, Units.val_one] using up_inj (χ := χ) (ψ := χ) (g := g) (g' := 1)

theorem euler_ne (h : IsPt T χ) (hT : IsLevel K T) (n : χ g ≠ 1) : ev T W χ (1 - of W (toCl _ T g)) ≠ 0 := by
  rw [map_sub, map_one, h.ev_of hT]; exact sub_ne_zero.2 fun k => n (up_one.1 k.symm)

variable (K T W) in
def general : Filter (Z.Twist K) where
  sets := {s | ∃ x ∈ nonZeroDivisors _, ∀ χ, IsPt T χ → ev T W χ x ≠ 0 → χ ∈ s}
  univ_sets := ⟨1, one_mem _, by simp⟩
  sets_of_superset := fun ⟨x, a, h⟩ k => ⟨x, a, fun χ a b => k (h χ a b)⟩
  inter_sets := fun ⟨x, a, h⟩ ⟨y, b, k⟩ => ⟨x * y, mul_mem a b, fun χ a n => by
    rw [map_mul, mul_ne_zero_iff] at n; exact ⟨h χ a n.1, k χ a n.2⟩⟩

theorem general_pt : ∀ᶠ χ in general K T W, IsPt T χ := ⟨1, one_mem _, fun _ h _ => h⟩

variable [IsFiniteZpModule p (Cl K.toSubgroup T)]

theorem general_ne (hT : IsLevel K T) (hg : ¬ IsOfFinOrder (toCl _ T g)) (z) : ∀ᶠ χ in general K T W, χ g ≠ z := by
  by_cases n : ‖z.1 - 1‖ < 1
  swap
  · exact general_pt.mono fun χ h e => n (e ▸ h.pro g)
  obtain ⟨P, m, z0⟩ := PointsOnArcs.isIntegral_of_norm_le (PointsOnArcs.le_one n)
  refine ⟨_, (isPrimitive_aeval (A := W) (P := P.map (algebraMap _ _)) hg ((m.map _).map _).ne_zero).mem_nonZeroDivisors, fun χ h n e => n ?_⟩
  have := congrArg emb z0
  rw [Polynomial.hom_eval₂, map_zero, ← e] at this
  rw [← Polynomial.aeval_algHom_apply, h.ev_of hT, Polynomial.aeval_def, Polynomial.eval₂_map, ← this]
  congr 1; exact RingHom.ext Coef.zp

theorem exists_nat_mul (h : x ≠ 0) : ∃ (u : ℤ_[p]) (n : ℕ), n ≠ 0 ∧ u * x = n :=
  ⟨↑(PadicInt.unitCoeff h)⁻¹, p ^ x.valuation, NeZero.ne _, by rw [Units.inv_mul_eq_iff_eq_mul, Nat.cast_pow]; exact PadicInt.unitCoeff_spec h⟩

variable (K T) in
theorem exists_twist_padicPower (a : ℤ_[p]) : ∃ Ψ : Z.Twist K → Z.Twist K, ∀ χ, IsPt T χ → IsPt T (Ψ χ) ∧ ∀ g, Ψ χ g = χ (gpow T a g) := by
  choose! F e using fun χ : Z.Twist K => PointsOnArcs.descend (T := T) (χ := χ)
  refine ⟨fun χ => ((F χ).comp (pw _ a)).comp (toCl _ T), fun χ h => ?_⟩
  have k : ∀ g, ((F χ).comp (pw _ a)).comp (toCl _ T) g = χ (gpow T a g) := by simp [← e χ h]
  exact ⟨⟨fun w hw g hg => by simp [show toCl _ T g = 1 by rw [← cl_coe]; exact cl_eq_one_of_mem_I hw hg], fun g => k g ▸ h.pro _⟩, k⟩

variable (T e Ψ x y) in
def Aff : Prop := ∀ χ, IsPt T χ → IsPt T (Ψ χ) ∧ ∀ g, Ψ χ g = χ (gpow T x g) * e (gpow T y g)

theorem twist_gpow_sub_eq_div (h : IsPt T χ) : χ (gpow T (x - y) g) = χ (gpow T x g) / χ (gpow T y g) := by
  rw [eq_div_iff_mul_eq', ← map_mul]; exact pt_congr h (by simp [← padicPow_add₂])

theorem padicPowerLift_zero (h : IsPt T χ) : χ (gpow T 0 g) = 1 := by simpa using twist_gpow_sub_eq_div (x := 0) (y := 0) (g := g) h

theorem padicPowerLift_one (h : IsPt T χ) : χ (gpow T 1 g) = χ g := pt_congr h (by simp [padicPow_one₂])

namespace Aff

theorem id (he : IsPt T e) : Aff T e 1 0 fun χ => χ := fun χ h => ⟨h, fun g => by rw [padicPowerLift_one h, padicPowerLift_zero he, mul_one]⟩

theorem div (a : Aff T e x y Ψ) (b : Aff T e x' y' Ψ') (he : IsPt T e) : Aff T e (x - x') (y - y') fun χ => Ψ χ / Ψ' χ := fun χ h =>
  ⟨pt_div (a χ h).1 (b χ h).1, fun g => by rw [tdiv, (a χ h).2, (b χ h).2, twist_gpow_sub_eq_div h, twist_gpow_sub_eq_div he, mul_div_mul_comm]⟩

theorem dag (a : Aff T e x y Ψ) (he : IsPt T e) : Aff T e (0 - x) (1 - y) fun χ => e / Ψ χ :=
  div (fun χ h => ⟨he, fun g => by rw [padicPowerLift_one he, padicPowerLift_zero h, one_mul]⟩) a he

theorem pow (a : Aff T e x y Ψ) (he : IsPt T e) (b : ∀ χ, IsPt T χ → IsPt T (Ψ' χ) ∧ ∀ g, Ψ' χ g = χ (gpow T x' g)) :
    Aff T e (x * x') (y * x') fun χ => Ψ' (Ψ χ) := fun χ h => ⟨(b _ (a χ h).1).1, fun g => by
  rw [(b _ (a χ h).1).2, (a χ h).2]; exact congrArg₂ (· * ·) (pt_congr h (by simp [padicPow_mul₂])) (pt_congr he (by simp [padicPow_mul₂]))⟩

variable (W) (a : Aff T e x y Ψ) (hT : IsLevel K T)
include a hT

theorem ne (x0 : x ≠ 0) (hg : ¬ IsOfFinOrder (toCl _ T g)) (z) : ∀ᶠ χ in general K T W, Ψ χ g ≠ z := by
  obtain ⟨u, n, n0, k⟩ := exists_nat_mul x0
  filter_upwards [general_pt, general_ne (g := gpow T x g) hT (fun h => hg (.of_pow (by
    rw [← padicPow_natCast₃ (p := p), ← k, padicPow_mul₂, ← toCl_gpow_eq_pw]; exact (pw _ u).toMonoidHom.isOfFinOrder h) n0)) (z / e (gpow T y g))] with χ h n
  rwa [(a χ h).2, Ne, ← eq_div_iff_mul_eq']

theorem distinct (b : Aff T e x' y' Ψ') (he : IsPt T e) (hg : ¬ IsOfFinOrder (e g)) (ne : x = x' → y ≠ y') : ∀ᶠ χ in general K T W, Ψ χ ≠ Ψ' χ := by
  have d := a.div b he
  by_cases c : x = x'
  · obtain ⟨u, n, n0, k⟩ := exists_nat_mul (sub_ne_zero.2 (ne c))
    refine general_pt.mono fun χ h eq => hg (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0.bot_lt, ?_⟩)
    have := (d χ h).2 (gpow T u g)
    rw [tdiv, eq, div_self', c, sub_self, padicPowerLift_zero h, one_mul] at this
    rw [this, ← map_pow]; exact pt_congr he (by rw [toCl_gpow_eq_pw, toCl_gpow_eq_pw, ← padicPow_mul₂, mul_comm, k, padicPow_natCast₃, map_pow])
  obtain ⟨F, k⟩ := PointsOnArcs.descend he
  exact (d.ne W hT (sub_ne_zero.2 c) (g := g) (fun h => hg (k g ▸ F.toMonoidHom.isOfFinOrder h)) 1).mono fun χ n eq => n (by simp [eq])

theorem fin (hη : IsPt T η) (h : IsPt T χ) (f : IsOfFinOrder (χ / η)) : IsOfFinOrder (Ψ χ / Ψ η) :=
  PointsOnArcs.fin_iff.2 ((PointsOnArcs.fin_iff.1 f).imp fun n k => ⟨k.1, fun g => by rw [tdiv, (a χ h).2, (a η hη).2, mul_div_mul_right_eq_div, ← tdiv, k.2]⟩)

theorem good (x0 : x ≠ 0) (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (he : ∀ g, (up e g : 𝕌 p) = Z.ofZp p (eps p g))
    (inf : ∀ w ∈ T, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (toCl _ T g)) (g1 : eps p g = 1) (g2 : ¬ IsOfFinOrder (toCl _ T g))
    (hη : IsPt T η) (z : fr.OnZero (Ψ η)) (pl : ∀ i, fr.place i ∈ pPlaces p) : ∀ᶠ χ in general K T W, IsOfFinOrder (χ / η) →
      IsPt T (Ψ χ) ∧ Ψ χ g ≠ 1 ∧ Nondeg (ev T W (Ψ χ)).toRingHom ∧ fr.OnZero (Ψ χ) ∧ ∃ c, fr.Spans .univ (Ψ χ) c := by
  obtain ⟨N, N0, sp⟩ := Frame.Hyp.exists_spans (fr := fr) (I := .univ) (χ := Ψ η) hp ht hK fun i s =>
    ⟨fun _ n => ⟨0, by simpa using z i s n⟩, fun n => (n ((fr.place_mem ht hK i).imp fun _ h => ⟨trivial, h.2⟩)).elim⟩
  obtain ⟨m, v, hv⟩ := hT.toIsPrimeSet.exists_reps
  choose γ γD γ1 using fun i => inf _ (hv.mem i)
  have all : ∀ ψ : Z.Twist K, ∀ᶠ χ in general K T W, ∀ w ∈ T, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ Ψ χ g ^ N ≠ ψ g ^ N := fun ψ =>
    (Filter.eventually_all.2 fun i => a.ne W hT x0 (g := γ i ^ N) (fun h => γ1 i (.of_pow (by rwa [map_pow] at h) N0.ne')) (ψ (γ i) ^ N)).mono fun χ h w hw => by
      obtain ⟨i, k, hk, rfl⟩ := hv.surj w hw
      exact ⟨(⟨k, hk⟩ : K.toSubgroup) * γ i * ⟨k, hk⟩⁻¹, Place.mem_D_smul.2 (by simpa [mul_assoc] using γD i), by simpa using h i⟩
  filter_upwards [general_pt, all 1, all e, all (Ψ η), a.ne W hT x0 g2 1] with χ h a1 a2 a3 n f
  have pt := (a χ h).1
  replace f := a.fin hT hη h f
  obtain ⟨k, k0, hk⟩ := PointsOnArcs.fin_iff.1 f
  refine ⟨pt, n, ⟨fun w hw => (a1 w hw).imp fun g k => ⟨k.1, (euler_ne pt hT fun e => k.2 (by simp [e])).isUnit⟩,
    fun w hw => (a2 w (hT.pPlaces_subset hw)).imp fun g k => ⟨k.1, Ne.isUnit fun (z : ev T W _ _ = 0) => k.2 ?_⟩, g, g1, g2, (euler_ne pt hT n).isUnit⟩,
    onZero_of (a η hη).1 z 1 k0 fun g => by rw [padicPowerLift_one (a η hη).1, ← div_eq_one, ← div_pow, ← tdiv, hk], ?_⟩
  swap
  · rw [map_sub, AlgHom.commutes, Coef.zp, ← he, pt.ev_of hT, sub_eq_zero, up_inj] at z; rw [z]
  rw [← mul_div_cancel (Ψ η) (Ψ χ)]
  refine sp _ f fun i tr => (a3 _ (hT.pPlaces_subset (pl i))).elim fun g k => k.2 ?_
  rw [← div_eq_one, ← div_pow, ← tdiv, ← map_pow, ← up_one, map_pow]; exact congrArg Units.val (tr g k.1)

end Aff
end ArtinSoluble.C.Mix.Wt0
