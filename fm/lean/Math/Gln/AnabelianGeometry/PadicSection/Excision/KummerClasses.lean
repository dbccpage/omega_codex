import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.PrincipalDivisors
import Gln.AnabelianGeometry.SectionConjecture.Statement.FunctionFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ AbsoluteGrothendieck.CurvePicardCorrespondences AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)

variable {κ : Type} [Field κ] [IsAlgClosed κ] (C : Cv κ) {n : ℕ}

theorem exists_valuation_eq_pow_iff (V : Place κ C.F) (hn : n ≠ 0) {u : C.F} (hu : u ≠ 0) :
    (∃ h, V.1.valuation u = V.1.valuation h ^ n) ↔ (n : ℤ) ∣ ord V u := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  constructor
  · rintro ⟨h, e⟩
    have h0 : h ≠ 0 := by rintro rfl; simp [hn, hu] at e
    exact ⟨ord V h, ord_eq_of_val V ht (by rw [e, ord_spec V ht h0, zpow_mul', zpow_natCast])⟩
  · rintro ⟨m, e⟩
    exact ⟨t ^ m, by rw [ord_spec V ht hu, e, map_zpow₀, zpow_mul', zpow_natCast]⟩

theorem kummerClass_eq_iff (hn : n ≠ 0) {x y : J C} {D E : Dv κ C.F} (hD : Rep x D) (hE : Rep y E)
    {u w : C.Fˣ} (hu : ∀ V, ord V (u : C.F) = n * D V) (hw : ∀ V, ord V (w : C.F) = n * E V) :
    (u : C.Fˣ ⧸ (powMonoidHom n : C.Fˣ →* C.Fˣ).range) = w ↔ x = y := by
  have hdiv (V : Place κ C.F) : ord V (u / w : C.F) = n * (D - E) V := by
    rw [ord_div V u.ne_zero w.ne_zero, hu, hw, Finsupp.sub_apply, mul_sub]
  rw [divisorClass_eq_iff_isDiv_sub_of_rep hD hE, QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨f, e⟩
    have e' : (f : C.F) ^ n = u / w := by simpa using congrArg Units.val e
    refine ⟨f, f.ne_zero, fun V => mul_left_cancel₀ (Nat.cast_ne_zero.2 hn) ?_⟩
    rw [← hdiv, ← e', ord_pow]
  · rintro ⟨f, f0, hf⟩
    have h0 : (u / w : C.F) ≠ 0 := div_ne_zero u.ne_zero w.ne_zero
    obtain ⟨c, hc⟩ := const_of_regular (k := κ) (f := (u / w / f ^ n : C.F)) fun V => by
      rw [ord_div V h0 (pow_ne_zero n f0), hdiv, ord_pow, hf, sub_self]
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
    rw [div_eq_iff (pow_ne_zero n f0), map_pow, ← mul_pow] at hc
    exact ⟨.mk0 _ (ne_zero_pow hn (hc ▸ h0)), Units.ext ((Units.val_div_eq_div_val u w).trans hc).symm⟩

theorem card_kummerClasses (hn : n ≠ 0) :
    Nat.card (QuotientGroup.mk (s := (powMonoidHom n : C.Fˣ →* C.Fˣ).range) ''
      {u : C.Fˣ | ∀ O : ValuationSubring C.F, IsPlace κ O → ∃ h, O.valuation u = O.valuation h ^ n}) =
      (Tor C n).ncard := by
  have torsion {x : J C} {D : Dv κ C.F} (hD : Rep x D) :
      x ∈ Tor C n ↔ ∃ u : C.Fˣ, ∀ V, ord V (u : C.F) = n * D V := by
    have := divisorClass_eq_iff_isDiv_sub_of_rep (rep_zsmul hD n) (rep_zsmul hD 0)
    rw [zero_zsmul, zero_zsmul, sub_zero, natCast_zsmul x] at this
    exact this.trans ⟨fun ⟨f, f0, h⟩ => ⟨.mk0 f f0, fun V => (h V).symm⟩,
      fun ⟨u, h⟩ => ⟨u, u.ne_zero, fun V => (h V).symm⟩⟩
  choose D hD using exists_divisorClass_rep (X := C)
  choose u hu using fun x => (torsion (hD x)).1
  rw [Nat.card_coe_set_eq, eq_comm]
  refine Set.ncard_congr (fun x hx => QuotientGroup.mk (u x hx)) (fun x hx => ⟨_, fun O hO => ?_, rfl⟩)
    (fun x y hx hy => (kummerClass_eq_iff C hn (hD x) (hD y) (hu x hx) (hu y hy)).1) ?_
  · exact (exists_valuation_eq_pow_iff C ⟨O, hO.mem, hO.ne⟩ hn (Units.ne_zero _)).2 ⟨_, hu x hx _⟩
  · rintro _ ⟨w, hw, rfl⟩
    let E : Dv κ C.F := (dv κ (w : C.F)).mapRange (· / (n : ℤ)) (Int.zero_ediv _)
    have hE (V : Place κ C.F) : ord V (w : C.F) = n * E V := (Int.mul_ediv_cancel'
      ((exists_valuation_eq_pow_iff C V hn w.ne_zero).1 (hw V.1 ⟨V.2.2, V.2.1⟩))).symm
    have hdeg : deg ((n : ℤ) • E) = 0 := deg_isDiv ⟨w.ne_zero, fun V => (hE V).symm⟩
    rw [deg_smul] at hdeg
    obtain ⟨x, hx⟩ : ∃ x : J C, Rep x E := ⟨_, (mem_Dz_iff_deg_eq_zero E).2 (by simpa [hn] using hdeg), rfl⟩
    have ht := (torsion hx).2 ⟨w, hE⟩
    exact ⟨x, ht, (kummerClass_eq_iff C hn (hD x) hx (hu x ht) hE).2 rfl⟩

end MainClauses.AnabelianReciprocity.PadicSection.Excision
