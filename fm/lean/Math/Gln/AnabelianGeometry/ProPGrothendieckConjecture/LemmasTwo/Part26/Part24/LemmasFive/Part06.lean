import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped Classical
open Multiplicative
theorem v1_hi {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {F : Q → ℤ_[p]} (h : F ∈ HomClassModule p) : F 1 = 0 ∧ (∀ a, F a⁻¹ = -F a) ∧ ∀ a (n : ℕ), F (a ^ n) = n * F a := by
  have a := (mem_homClassModule_iff.1 h).2
  have o : F 1 = 0 := by have := a 1 1; rw [mul_one] at this; linear_combination -this
  refine ⟨o, fun x => by have := a x x⁻¹; rw [mul_inv_cancel, o] at this; linear_combination -this, fun x n => ?_⟩
  induction n with
  | zero => simp [o]
  | succ n ih => rw [pow_succ, a, ih]; push_cast; ring
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (U V : Subgroup X.P) (l : ℕ) [nV : V.Normal] [Fintype (X.P ⧸ V)] (u : Subgroup (X.P ⧸ V) → ℤ_[p])
structure ElementaryAbelianQuotient : Prop where
  le : V ≤ U
  pw : ∀ g ∈ U, g ^ l ∈ V
  co : ∀ g ∈ U, ∀ h ∈ U, g * h * g⁻¹ * h⁻¹ ∈ V
  lp : l.Prime
  pl : ¬ p ∣ l
  hu : ∀ B, u B * (Nat.card B : ℤ_[p]) = 1
abbrev imageInQuotient (H : Subgroup X.P) : Subgroup (X.P ⧸ V) := H.map (QuotientGroup.mk' V)
abbrev lineIdempotent (H : Subgroup X.P) : Module.End ℤ_[p] (HomClassModule p (P := V)) := relativeAverageProjection (quotientActionOnClasses V) u (imageInQuotient X V H) (imageInQuotient X V U)
variable {X U V l u} (hy : ElementaryAbelianQuotient X U V l u)
include hy
omit [Fintype (X.P ⧸ V)] in
theorem v1_l0 : (l : ℤ_[p]) ≠ 0 := by exact_mod_cast hy.lp.ne_zero
omit [Fintype (X.P ⧸ V)] in
theorem imageInQuotient_mul_comm : ∀ b ∈ imageInQuotient X V U, ∀ b' ∈ imageInQuotient X V U, b' * b = b * b' := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
  refine QuotientGroup.eq.2 ?_
  have := hy.co g⁻¹ (U.inv_mem hg) h⁻¹ (U.inv_mem hh)
  simpa [mul_assoc] using this
theorem v1_tl1 {H : Subgroup X.P} (hH : IsLineSubgroup X U V l H) {E : V → ℤ_[p]} (hE : E ∈ ClassesAlongLine X U V l H) : ∃ h : E ∈ HomClassModule p, lineIdempotent X U V u H ⟨E, h⟩ = ⟨E, h⟩ := by
  obtain ⟨i, F, hF, rfl⟩ := hE
  obtain ⟨s, sU, sH⟩ : ∃ s ∈ U, s ∉ H := by
    by_contra! c
    have : H.relIndex U = 1 := Subgroup.relIndex_eq_one.2 c
    rw [hH.2.2] at this
    exact hy.lp.one_lt.ne' this
  obtain ⟨FH, tr⟩ := hF s sU sH
  obtain ⟨cF, aF⟩ := mem_homClassModule_iff.1 FH
  have iF := (v1_hi FH).2.1
  have hE : F ∘ Subgroup.inclusion i ∈ HomClassModule p := mem_homClassModule_iff.2 ⟨cF.comp (continuous_inclusion i), fun a b => by simp only [Function.comp, map_mul, aF]⟩
  refine ⟨hE, (relativeAverageProjection_eq_self_iff hy.hu (Subgroup.map_mono hH.2.1)).2 ⟨?_, ?_⟩⟩
  · rintro _ ⟨h, hh, rfl⟩
    refine Subtype.ext (funext fun d => ?_)
    show F (Subgroup.inclusion i (v1c V h d)) = F (Subgroup.inclusion i d)
    rw [show Subgroup.inclusion i (v1c V h d) = (⟨h, hh⟩ : H)⁻¹ * Subgroup.inclusion i d * ⟨h, hh⟩ from rfl, aF, aF, iF]; ring
  · have z : ∑ j ∈ Finset.range l, quotientActionOnClasses V (((s ^ j)⁻¹ : X.P) : X.P ⧸ V) ⟨_, hE⟩ = 0 := Subtype.ext (funext fun d => by
      rw [Submodule.coe_sum, Finset.sum_apply]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans (tr (fun j => ⟨s ^ j * d * (s ^ j)⁻¹, i (nV.conj_mem d d.2 _)⟩) fun j => by simp [pow_succ', mul_assoc])
      show F (Subgroup.inclusion i (v1c V (s ^ j)⁻¹ d)) = _
      exact congrArg F (Subtype.ext (by simp [v1c])))
    have m := congrArg (subgroupAverage₂ (quotientActionOnClasses V) u (imageInQuotient X V U)) z
    rw [map_sum, map_zero, Finset.sum_congr rfl fun j _ => by
      rw [← Module.End.mul_apply, v1_r (⟨_, U.inv_mem (U.pow_mem sU j), rfl⟩ : (((s ^ j)⁻¹ : X.P) : X.P ⧸ V) ∈ imageInQuotient X V U)], Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℤ_[p]] at m
    exact (smul_eq_zero.1 m).resolve_left (v1_l0 hy)
omit [Fintype (X.P ⧸ V)] in
theorem le_of_isLineSubgroup_lt {H K : Subgroup X.P} (hH : IsLineSubgroup X U V l H) (hHK : H ≤ K) (hKU : K ≤ U) (ne : ¬ K ≤ H) : U ≤ K := by
  have e := Subgroup.relIndex_mul_relIndex H K U hHK hKU
  rw [hH.2.2] at e
  rcases hy.lp.eq_one_or_self_of_dvd _ (Dvd.intro _ e) with a | a
  · exact (ne (Subgroup.relIndex_eq_one.1 a)).elim
  · rw [a] at e
    exact Subgroup.relIndex_eq_one.1 (Nat.eq_of_mul_eq_mul_left hy.lp.pos (e.trans (mul_one l).symm))
theorem v1_tl2 {H : Subgroup X.P} (hH : IsLineSubgroup X U V l H) (E : HomClassModule p (P := V)) (h : lineIdempotent X U V u H E = E) : E.1 ∈ ClassesAlongLine X U V l H := by
  obtain ⟨inv, m0⟩ := (relativeAverageProjection_eq_self_iff hy.hu (Subgroup.map_mono hH.2.1)).1 h
  have inv' : ∀ g ∈ H, conjugationOnClasses V g E = E := fun g hg => inv _ ⟨g, hg, rfl⟩
  obtain ⟨F, FH, hF⟩ := nf_ext hH.1 hy.pl (fun g hg => hy.pw g (hH.2.1 hg)) (fun g hg k hk => hy.co g (hH.2.1 hg) k (hH.2.1 hk)) E.2 fun g hg d d' e => by
    rw [← congrArg (fun y : HomClassModule p (P := V) => y.1 d) (inv' g⁻¹ (H.inv_mem hg))]
    exact congrArg E.1 (Subtype.ext (by simp [v1c, e]))
  refine ⟨hH.1, F, fun s sU sH => ⟨FH, fun z hz => ?_⟩, funext fun d => (hF d).symm⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → HomClassModule p (P := V), ∀ j, a j = conjugationOnClasses V (s ^ j)⁻¹ E := ⟨_, fun _ => rfl⟩
  have y0 : ∑ j ∈ Finset.range l, a j = 0 := by
    obtain ⟨y, hy'⟩ : ∃ y, y = ∑ j ∈ Finset.range l, a j := ⟨_, rfl⟩
    rw [← hy']
    let St : Subgroup X.P :=
      { carrier := {g | conjugationOnClasses V g y = y}
        mul_mem' := fun {a b} ha hb => by rw [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply, hb, ha]
        one_mem' := by simp
        inv_mem' := fun {a} ha => by
          rw [Set.mem_ofPred_eq] at ha ⊢
          conv_lhs => rw [← ha]
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
    have s1 : H ≤ St := fun g hg => by
      show conjugationOnClasses V g y = y
      rw [hy', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have gj : s ^ j * g * (s ^ j)⁻¹ ∈ H := by
        simpa using H.mul_mem (hH.1 (hy.co _ (U.pow_mem sU j) g (hH.2.1 hg))) hg
      rw [ha, ← Module.End.mul_apply, ← map_mul, show g * (s ^ j)⁻¹ = (s ^ j)⁻¹ * (s ^ j * g * (s ^ j)⁻¹) by group, map_mul, Module.End.mul_apply, inv' _ gj]
    have s2 : s ∈ St := by
      refine (St.inv_mem_iff).1 ?_
      show conjugationOnClasses V s⁻¹ y = y
      have st : ∀ j, conjugationOnClasses V s⁻¹ (a j) = a (j + 1) := fun j => by
        rw [ha, ha, ← Module.End.mul_apply, ← map_mul, pow_succ, mul_inv_rev]
      have al : a l = a 0 := by
        rw [ha, ha, conjugationOnClasses_of_mem V (V.inv_mem (hy.pw s sU)), pow_zero, inv_one, map_one]
      have := (Finset.sum_range_succ' a l).symm.trans (Finset.sum_range_succ a l)
      rw [al] at this
      rw [hy', map_sum, Finset.sum_congr rfl fun j _ => st j]
      exact add_right_cancel this
    have s3 : U ≤ St := (le_of_isLineSubgroup_lt hy hH le_sup_left (sup_le hH.2.1 (Subgroup.zpowers_le.2 sU)) fun c => sH (c (Subgroup.mem_sup_right (Subgroup.mem_zpowers s)))).trans
      (sup_le s1 (Subgroup.zpowers_le.2 s2))
    have mem : ∀ j, (((s ^ j)⁻¹ : X.P) : X.P ⧸ V) ∈ imageInQuotient X V U := fun j => ⟨_, U.inv_mem (U.pow_mem sU j), rfl⟩
    rw [← subgroupAverage_eq_self_of_fixed (ρ := quotientActionOnClasses V) (u := u) hy.hu (B := imageInQuotient X V U) (x := y) (by rintro _ ⟨g, hg, rfl⟩; exact s3 hg), hy', map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ha, ← quotientActionOnClasses_lemma, ← Module.End.mul_apply, v1_r (mem j), m0]
  have hzj : ∀ j, (z j).1 = s ^ j * (z 0).1 * (s ^ j)⁻¹ := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [hz, ih, pow_succ']; group
  have w := congrArg (fun y : HomClassModule p (P := V) => y.1 ⟨(z 0).1 ^ l, hy.pw _ (hH.2.1 (z 0).2)⟩) y0
  simp only [Submodule.coe_sum, Finset.sum_apply] at w
  refine mul_left_cancel₀ (v1_l0 hy) ?_
  rw [mul_zero, Finset.mul_sum, ← show _ = (0 : ℤ_[p]) from w]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (v1_hi FH).2.2, ha, homClassModule_action_lemma, ← hF]
  exact congrArg F (Subtype.ext (by simp [v1c, hzj j, conj_pow]))
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
