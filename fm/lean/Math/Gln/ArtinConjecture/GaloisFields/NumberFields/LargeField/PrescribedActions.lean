import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.EvenSurjective
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.CyclotomicSquareRoots

set_option autoImplicit false

open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_i9onto
open ArtinGalois.Data
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine cyc)

lemma agree_of {a b : AbsGaloisRat} {F : Fld} (h : b⁻¹ * a ∈ Gal F) : ∀ x ∈ F, a x = b x := fun x hx => by
  have e : (b⁻¹ * a) x = x := CharactersWithLocalConditions.mem_Gal.1 h x hx
  calc a x = (b * (b⁻¹ * a)) x := by rw [mul_inv_cancel_left]
    _ = b x := by rw [AlgEquiv.mul_apply, e]

lemma fix_of {a b : AbsGaloisRat} {y : Qb} (h : a y = b y) : (b⁻¹ * a) y = y := by
  rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

lemma flip_mul {g : AbsGaloisRat} {a b : ℚ} (ha : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a)
    (hb : g (ArtinGalois.Data.sq b) = -ArtinGalois.Data.sq b) : g (ArtinGalois.Data.sq (a * b)) = -ArtinGalois.Data.sq (a * b) := by
  have e : ArtinGalois.Data.sq (a * b) ^ 2 = (ArtinGalois.Data.sq a * ArtinGalois.Data.sq b) ^ 2 := by
    rw [mul_pow, sq_spec, sq_spec, sq_spec, map_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e <;> rw [e] <;> simp [map_mul, ha, hb]

lemma fixes {q : ℕ} (hq : q.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (hqP : (q : Zb) ∈ P) {g : AbsGaloisRat}
    (hg : g ∈ Ine P) (a : ℤ) (h4 : (4 : ℤ) ∣ a - 1) (hn : ¬ (q : ℤ) ∣ a) :
    g (ArtinGalois.Data.sq (a : ℚ)) = ArtinGalois.Data.sq (a : ℚ) :=
  ArtinGaloisProofs.InertPrimePairs.gen_inert g P hg _ a rfl h4 (fun h => hn ((AutomorphyLiftingStatement.int_mem hq hP hqP a).1 h))

section data
variable {d1 : I1} {d2 : I2 d1}

lemma exists_gal_neg_sqrt_fix_other_sqrt {q : ℕ} (hq : q.Prime) (hqm : q ∈ [d2.q1, d2.q2, d2.l1, d2.l2]) {a : ℤ}
    (ha : a = q ∨ a = -q) (h4 : (4 : ℤ) ∣ a - 1) :
    ∃ g : AbsGaloisRat, (∀ x ∈ d1.L, g x = x) ∧ g (ArtinGalois.Data.sq (a : ℚ)) = -ArtinGalois.Data.sq (a : ℚ) ∧
      ∀ b : ℤ, (4 : ℤ) ∣ b - 1 → ¬ (q : ℤ) ∣ b → g (ArtinGalois.Data.sq (b : ℚ)) = ArtinGalois.Data.sq (b : ℚ) := by
  obtain ⟨P, hP, hqP⟩ := DworkFamily.ClearedFamilyPolarisation.ex_over hq
  obtain ⟨g, hg, hmv⟩ := exists_inertia_map_sqrt_ne hq ha h4 hP hqP
  exact ⟨g, fun x hx => by simpa using d2.unr q hqm P hP hqP g hg 1 x hx,
    (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg g _).resolve_left hmv, fun b hb hn => fixes hq hP hqP hg b hb hn⟩

lemma signs (σ1 σ2 σ4 : AbsGaloisRat) : ∃ h : AbsGaloisRat, (∀ x ∈ d1.L, h x = σ1 x) ∧
    h (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = σ2 (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) ∧
    h (ArtinGalois.Data.sq (-(d2.q2 : ℚ))) = σ2 (ArtinGalois.Data.sq (-(d2.q2 : ℚ))) ∧
    h (ArtinGalois.Data.sq (d2.l1 : ℚ)) = σ4 (ArtinGalois.Data.sq (d2.l1 : ℚ)) ∧
    h (ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) = σ2 (ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) := by
  obtain ⟨pq1, pq2, pl1, pl2⟩ := d2.prime
  have hd := d2.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hd
  obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩ := hd
  obtain ⟨c1, c2, c3, c4⟩ := d2.cong
  have h4n : (4 : ℤ) ∣ ((8 * d2.S.prod id : ℕ) : ℤ) := ⟨2 * d2.S.prod id, by push_cast; ring⟩
  have m1 : (4 : ℤ) ∣ -(d2.q1 : ℤ) - 1 := h4n.trans (ArtinGaloisProofs.InertPrimePairs.dvd_neg_sub_one_of_cast_eq_neg_one _ _ c1)
  have m2 : (4 : ℤ) ∣ -(d2.q2 : ℤ) - 1 := h4n.trans (ArtinGaloisProofs.InertPrimePairs.dvd_neg_sub_one_of_cast_eq_neg_one _ _ c2)
  have m3 : (4 : ℤ) ∣ (d2.l1 : ℤ) - 1 := h4n.trans (ArtinGaloisProofs.InertPrimePairs.dvd_of_1 _ _ c3)
  have m4 : (4 : ℤ) ∣ (d2.l2 : ℤ) - 1 := h4n.trans (ArtinGaloisProofs.InertPrimePairs.dvd_of_1 _ _ c4)
  have nd : ∀ {x y : ℕ}, x.Prime → y.Prime → x ≠ y → ¬ (x : ℤ) ∣ -(y : ℤ) ∧ ¬ (x : ℤ) ∣ (y : ℤ) := by
    intro x y hx hy hxy
    rw [Int.dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hx hy]
    exact ⟨hxy, hxy⟩
  obtain ⟨f1, f1L, f1m, -⟩ := exists_gal_neg_sqrt_fix_other_sqrt (d2 := d2) pq1 (by simp) (a := -(d2.q1 : ℤ)) (Or.inr rfl) m1
  obtain ⟨f2, f2L, f2m, f2f⟩ := exists_gal_neg_sqrt_fix_other_sqrt (d2 := d2) pq2 (by simp) (a := -(d2.q2 : ℤ)) (Or.inr rfl) m2
  obtain ⟨f3, f3L, f3m, f3f⟩ := exists_gal_neg_sqrt_fix_other_sqrt (d2 := d2) pl1 (by simp) (a := (d2.l1 : ℤ)) (Or.inl rfl) m3
  obtain ⟨f4, f4L, f4m, f4f⟩ := exists_gal_neg_sqrt_fix_other_sqrt (d2 := d2) pl2 (by simp) (a := (d2.l2 : ℤ)) (Or.inl rfl) m4
  have f2b1 := f2f _ m1 (nd pq2 pq1 (Ne.symm n12)).1
  have f3b1 := f3f _ m1 (nd pl1 pq1 (Ne.symm n13)).1
  have f3b2 := f3f _ m2 (nd pl1 pq2 (Ne.symm n23)).1
  have f4b1 := f4f _ m1 (nd pl2 pq1 (Ne.symm n14)).1
  have f4b2 := f4f _ m2 (nd pl2 pq2 (Ne.symm n24)).1
  have f4b3 := f4f _ m3 (nd pl2 pl1 (Ne.symm n34.1)).2
  simp only [Int.cast_neg, Int.cast_natCast] at f1m f2m f3m f4m f2b1 f3b1 f3b2 f4b1 f4b2 f4b3
  have f4m' := flip_mul f4b3 f4m
  obtain ⟨h1, e1, r1⟩ := adj (h := σ1) (t := σ2) (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg _ _) (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg _ _) f1m
  obtain ⟨h2, e2, r2⟩ := adj (h := h1) (t := σ2) (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg _ _) (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg _ _) f2m
  obtain ⟨h3, e3, r3⟩ := adj (h := h2) (t := σ4) (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg _ _) (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg _ _) f3m
  obtain ⟨h4, e4, r4⟩ := adj (h := h3) (t := σ2) (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg _ _) (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg _ _) f4m'
  refine ⟨h4, fun x hx => ?_, ?_, ?_, ?_, e4⟩
  · rw [r4 x (f4L x hx), r3 x (f3L x hx), r2 x (f2L x hx), r1 x (f1L x hx)]
  · rw [r4 _ f4b1, r3 _ f3b1, r2 _ f2b1, e1]
  · rw [r4 _ f4b2, r3 _ f3b2, e2]
  · rw [r4 _ f4b3, e3]

end data
end ArtinGaloisProofs.b1_i9onto
