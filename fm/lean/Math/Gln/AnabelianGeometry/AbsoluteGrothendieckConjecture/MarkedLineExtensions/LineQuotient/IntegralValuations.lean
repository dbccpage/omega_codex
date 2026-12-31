import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PointClasses

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.DegreeOnePrimeRigidity NumberField IsDedekindDomain
noncomputable section

theorem val_of_eq_unit_mul_pow {k : Type} [Field k] [NumberField k] (x : Hat k) (u : kˣ)
    (h : ∀ M : ℕ+, ∃ z : k, z ≠ 0 ∧ (x.1 M : k) = u * z ^ (M : ℕ)) : Val x := by
  obtain ⟨n, hn⟩ := AbsoluteGrothendieck.DegreeOnePrimeRigidity.In.in_val u
  refine ⟨n, fun v M => ?_⟩
  obtain ⟨z, hz, e⟩ := h M
  have h0 : ∀ w : k, w ≠ 0 → v.valuation k w ≠ 0 := fun w hw => (Valuation.ne_zero_iff _).2 hw
  have e2 : ord v (x.1 M) = ord v u + (M : ℤ) * (- WithZero.log (v.valuation k z)) := by
    unfold ord
    rw [e, map_mul, map_pow, WithZero.log_mul (h0 _ u.ne_zero) (pow_ne_zero _ (h0 _ hz)), WithZero.log_pow]
    simp only [nsmul_eq_mul]
    ring
  have h1 := hn v M
  change (ord v u) ≡ n v [ZMOD ((M : ℕ) : ℤ)] at h1
  rw [e2]
  exact (Int.modEq_iff_dvd.2 ⟨- (- WithZero.log (v.valuation k z)), by ring⟩).trans h1

variable {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k} {m : ℕ}
  {x : Fin (m + 3) → E} {p : Fin (m + 2) → k}

theorem val_classes_of_full (hp : Function.Injective p) (hε : Eps ε) (hm : Mark pr x) (hF : Full pr ε x k p)
    {d : Fin (m + 2) → Fin (m + 2) → Hat k} (hd : Dcl pr ε x d) : ∀ i j : Fin (m + 2), i < j → Val (d i j) := by
  have hL : ∀ M : ℕ+, Line pr ε x k p M ((1 : ℕ) : ZMod M) := fun M => by
    rw [Nat.cast_one]; exact Lc.lc_lev LineInertia.canonical_generator_generates_inertia k E pr ε m x k p hε hm hF M
  have loc : ∀ (j i l : Fin (m + 2)) (a : Hat k), i ≠ j → l ≠ j → Cls pr ε x j i l a → ∀ M : ℕ+,
      ∃ z : k, z ≠ 0 ∧ (a.1 M : k) = (p i - p j) / (p l - p j) * z ^ (M : ℕ) := by
    intro j i l a hij hlj hC M
    obtain ⟨z, hz, e⟩ := Lc.lc_loc MarkedKummerTheory.character_eq_kummer_of_unramified LineInertia.ge_dec k E pr ε m x k p M 1 j i l a hε hm hp (hL M) hij hlj hC
    exact ⟨z, hz, by simpa using e⟩
  have hp10 : p 1 - p 0 ≠ 0 := sub_ne_zero.2 fun e => by simpa using hp e
  intro i j hij
  have hu : uu p i j ≠ 0 := div_ne_zero (sub_ne_zero.2 fun e => hij.ne (hp e).symm) hp10
  refine val_of_eq_unit_mul_pow _ (Units.mk0 _ hu) fun M => ?_
  rcases (Fin.zero_le i).eq_or_lt with rfl | hi
  · obtain ⟨z, hz, e⟩ := loc 0 j 1 _ hij.ne' (by simp) (hd.1 j hij) M
    exact ⟨z, hz, by rw [e]; rfl⟩
  · obtain ⟨a, ha, hda⟩ := hd.2 i j hi hij
    obtain ⟨z1, hz1, e1⟩ := loc i j 0 a hij.ne' hi.ne ha M
    obtain ⟨z2, hz2, e2⟩ := loc 0 i 1 _ hi.ne' (by simp) (hd.1 i hi) M
    obtain ⟨w, hw⟩ := hda M
    have hp0i : p 0 - p i ≠ 0 := sub_ne_zero.2 fun e => hi.ne (hp e)
    refine ⟨z1 * z2 * w, mul_ne_zero (mul_ne_zero hz1 hz2) w.ne_zero, ?_⟩
    rw [hw, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, e1, e2, Units.val_mk0]
    unfold uu
    have e3 : p i - p 0 = -(p 0 - p i) := by ring
    rw [e3]
    field_simp
    ring

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
