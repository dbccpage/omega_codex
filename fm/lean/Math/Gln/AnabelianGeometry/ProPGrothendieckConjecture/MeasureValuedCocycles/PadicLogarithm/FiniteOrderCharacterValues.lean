import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]

theorem freePair_closed_induction (A : FreePair₂ p P) (S : P → Prop) (hc : IsClosed {g | S g}) (h1 : S 1) (hm : ∀ g h, S g → S h → S (g * h))
    (hx : S (A.x (ofAdd 1))) (hy : S (A.y (ofAdd 1))) (g : P) : S g := by
  have hz : ∀ c : Multiplicative ℤ_[p] →ₜ* P, S (c (ofAdd 1)) → ∀ t : ℤ_[p], S (c (ofAdd t)) := by
    intro c H t
    refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun t => S (c (ofAdd t))) t
      (hc.preimage (c.continuous_toFun.comp continuous_ofAdd)) fun m => ?_
    induction m with
    | zero => simpa using h1
    | succ m ih => rw [Nat.cast_succ, ofAdd_add, map_mul]; exact hm _ _ ih H
  refine closure_minimal (fun k hk => ?_) hc (A.gen g)
  refine Subgroup.closure_induction'' (p := fun k _ => S k) ?_ ?_ h1 (fun a b _ _ => hm a b) hk
  · rintro a (rfl | rfl); exacts [hx, hy]
  · rintro a (rfl | rfl)
    · simpa [ofAdd_neg] using hz A.x hx (-1)
    · simpa [ofAdd_neg] using hz A.y hy (-1)

theorem freePair_character_ext (A : FreePair₂ p P) (ψ ψ' : P →* ℂ_[p]) (h : Continuous ψ) (h' : Continuous ψ')
    (hx : ψ (A.x (ofAdd 1)) = ψ' (A.x (ofAdd 1))) (hy : ψ (A.y (ofAdd 1)) = ψ' (A.y (ofAdd 1))) (g : P) : ψ g = ψ' g :=
  freePair_closed_induction A (fun g => ψ g = ψ' g) (isClosed_eq h h') (by simp) (fun a b ha hb => by simp [ha, hb]) hx hy g

theorem freePair_character_eq_one_of_exponents (A : FreePair₂ p P) (ψ : P →* ℂ_[p]) (h : Continuous ψ) (q : P) (h1 : A.ex q = 1) (h2 : A.ey q = 1) : ψ q = 1 := by
  have := freePair_closed_induction A (fun g => ψ g = ψ (A.x (A.ex g)) * ψ (A.y (A.ey g)))
    (isClosed_eq h (by fun_prop)) (by simp) (fun a b ha hb => by simp only [map_mul]; rw [ha, hb]; ring)
    (by simp [A.xx, A.yx]) (by simp [A.xy, A.yy]) q
  simpa [h1, h2] using this

theorem cocycle_apply_one₆ {G R : Type} [Group G] [CommRing R] (ψ : G →* R) (φ : G → R) (h : ∀ g g', φ (g * g') = φ g + ψ g * φ g') : φ 1 = 0 := by
  simpa using h 1 1

theorem freePair_cocycle_eq_zero (A : FreePair₂ p P) (ψ : P →* ℂ_[p]) (θ : P → ℂ_[p]) (hθ : Continuous θ) (h : ∀ g g', θ (g * g') = θ g + ψ g * θ g')
    (hx : θ (A.x (ofAdd 1)) = 0) (hy : θ (A.y (ofAdd 1)) = 0) (g : P) : θ g = 0 :=
  freePair_closed_induction A (fun g => θ g = 0) (isClosed_eq hθ continuous_const) (cocycle_apply_one₆ ψ θ h) (fun a b ha hb => by simp [h, ha, hb]) hx hy g

theorem freePair_character_cocycle_mem_subring (A : FreePair₂ p P) (ψ : P →* ℂ_[p]) (hψ : Continuous ψ) (θ : P → ℂ_[p]) (hθ : Continuous θ) (h : ∀ g g', θ (g * g') = θ g + ψ g * θ g')
    (hx : θ (A.x (ofAdd 1)) = 0) (hy : θ (A.y (ofAdd 1)) = 1) (S : Subring ℂ_[p]) (hS : IsClosed (S : Set ℂ_[p]))
    (hu : ψ (A.x (ofAdd 1)) ∈ S) (hv : ψ (A.y (ofAdd 1)) ∈ S) (g : P) : ψ g ∈ S ∧ θ g ∈ S :=
  freePair_closed_induction A (fun g => ψ g ∈ S ∧ θ g ∈ S) ((hS.preimage hψ).inter (hS.preimage hθ))
    ⟨by simp, by simp [cocycle_apply_one₆ ψ θ h]⟩ (fun a b ha hb => ⟨by rw [map_mul]; exact S.mul_mem ha.1 hb.1,
      by rw [h]; exact S.add_mem ha.2 (S.mul_mem ha.1 hb.2)⟩) ⟨hu, by simp [hx]⟩ ⟨hv, by simp [hy]⟩ g

theorem padicComplex_norm_add_le_of_le₅ {a b : ℂ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem padicComplex_norm_mul_le_of_le_one {a b : ℂ_[p]} {r : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ r) : ‖a * b‖ ≤ r := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

theorem norm_cocycle_le_norm_character_sub_one (A : FreePair₂ p P) (ψ : P →* ℂ_[p]) (hψ : Continuous ψ) (θ : P → ℂ_[p]) (hθ : Continuous θ) (h : ∀ g g', θ (g * g') = θ g + ψ g * θ g')
    (hx : θ (A.x (ofAdd 1)) = 0) (hy : θ (A.y (ofAdd 1)) = 1)
    (hu : ‖ψ (A.x (ofAdd 1))‖ ≤ 1) (hv : ‖ψ (A.y (ofAdd 1))‖ ≤ 1) (q : P) (hq : A.ey q = 1) : ‖θ q‖ ≤ ‖ψ (A.x (ofAdd 1)) - 1‖ := by
  have h0 := cocycle_apply_one₆ ψ θ h
  have ha : ∀ g, ‖ψ g‖ ≤ 1 := freePair_closed_induction A (fun g => ‖ψ g‖ ≤ 1) (isClosed_le hψ.norm continuous_const) (by simp)
    (fun a b ha hb => by rw [map_mul]; exact padicComplex_norm_mul_le_of_le_one ha hb) hu hv
  have hb : ∀ g, ‖θ g‖ ≤ 1 := freePair_closed_induction A (fun g => ‖θ g‖ ≤ 1) (isClosed_le hθ.norm continuous_const) (by simp [h0])
    (fun a b h1 h2 => by rw [h]; exact padicComplex_norm_add_le_of_le₅ h1 (padicComplex_norm_mul_le_of_le_one (ha a) h2)) (by simp [hx]) (by simp [hy])
  have hc : ∀ g, ‖ψ g - ψ (A.y (A.ey g))‖ ≤ ‖ψ (A.x (ofAdd 1)) - 1‖ :=
    freePair_closed_induction A (fun g => ‖ψ g - ψ (A.y (A.ey g))‖ ≤ ‖ψ (A.x (ofAdd 1)) - 1‖) (isClosed_le (by fun_prop) continuous_const) (by simp)
    (fun a b h1 h2 => by
      have : ψ (a * b) - ψ (A.y (A.ey (a * b))) = ψ b * (ψ a - ψ (A.y (A.ey a))) + ψ (A.y (A.ey a)) * (ψ b - ψ (A.y (A.ey b))) := by
        simp only [map_mul]; ring
      rw [this]; exact padicComplex_norm_add_le_of_le₅ (padicComplex_norm_mul_le_of_le_one (ha _) h1) (padicComplex_norm_mul_le_of_le_one (ha _) h2)) (by simp [A.yx]) (by simp [A.yy])
  have hd : ∀ g, ‖θ g - θ (A.y (A.ey g))‖ ≤ ‖ψ (A.x (ofAdd 1)) - 1‖ :=
    freePair_closed_induction A (fun g => ‖θ g - θ (A.y (A.ey g))‖ ≤ ‖ψ (A.x (ofAdd 1)) - 1‖) (isClosed_le (by fun_prop) continuous_const) (by simp)
    (fun a b h1 h2 => by
      have : θ (a * b) - θ (A.y (A.ey (a * b))) = (θ a - θ (A.y (A.ey a))) + (ψ a * (θ b - θ (A.y (A.ey b))) +
          θ (A.y (A.ey b)) * (ψ a - ψ (A.y (A.ey a)))) := by
        simp only [map_mul, h]; ring
      rw [this]; exact padicComplex_norm_add_le_of_le₅ h1 (padicComplex_norm_add_le_of_le₅ (padicComplex_norm_mul_le_of_le_one (ha _) h2) (padicComplex_norm_mul_le_of_le_one (hb _) (hc _)))) (by simp [A.yx, hx, h0]) (by simp [A.yy])
  simpa [hq, h0] using hd q

theorem character_ofAdd_mul_eq_one (c : Multiplicative ℤ_[p] →* ℂ_[p]) (hc : Continuous c) (a : ℤ_[p]) (h : c (ofAdd a) = 1) (s : ℤ_[p]) : c (ofAdd (a * s)) = 1 := by
  have := continuous_hom_padicInt_ext_one (c.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft a))) 1
    (hc.comp (continuous_ofAdd.comp ((continuous_const.mul continuous_toAdd)))) continuous_const (by simpa using h)
  simpa using DFunLike.congr_fun this (ofAdd s)

theorem character_ofAdd_eq_pow_toZModPow_val (c : Multiplicative ℤ_[p] →* ℂ_[p]) (hc : Continuous c) (n : ℕ) (h : c (ofAdd 1) ^ p ^ n = 1) (t : ℤ_[p]) :
    c (ofAdd t) = c (ofAdd 1) ^ (PadicInt.toZModPow n t).val := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hn : ∀ m : ℕ, c (ofAdd (m : ℤ_[p])) = c (ofAdd 1) ^ m := fun m => by rw [← map_pow, ← ofAdd_nsmul]; simp
  have : t - ((PadicInt.toZModPow n t).val : ℕ) ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
  obtain ⟨s, hs⟩ := this
  have h2 := character_ofAdd_mul_eq_one c hc ((p : ℤ_[p]) ^ n) (by rw [← h, ← hn]; simp) s
  rw [← hn, ← one_mul (c (ofAdd (_ : ℕ))), ← h2, ← map_mul, ← ofAdd_add, ← hs, sub_add_cancel]
end ProPGrothendieck.MeasureValuedCocycles
