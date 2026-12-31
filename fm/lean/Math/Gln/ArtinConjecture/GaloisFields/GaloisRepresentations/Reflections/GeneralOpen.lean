import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.Existence
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.ConjugateDistinct
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.FieldConditions

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ReflectionExistence
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

def Adm (E : Fld) (lam : AbsGaloisRat → ℤ_[p]) : Prop :=
  (∀ x ∈ Gal E, ∀ y ∈ Gal E, lam (x * y) = lam x + lam y) ∧ ContinuousOn lam (Gal E : Set AbsGaloisRat) ∧
  (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ h ∈ Gal E, lam (c * h * c⁻¹) = -lam h) ∧ ∃ h ∈ Gal E, lam h ≠ 0

theorem coe_cont : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val

theorem E_neg (d2 : I2 d1) : -(d2.q1 : ℚ) < 0 := by
  have := d2.prime.1.pos
  have : (0 : ℚ) < d2.q1 := by exact_mod_cast this
  linarith

theorem not_isSquare_neg_q1 (d2 : I2 d1) : ¬ ∃ b : ℚ, b ^ 2 = -(d2.q1 : ℚ) := by
  rintro ⟨b, hb⟩
  have := sq_nonneg b
  have := E_neg d2
  linarith

theorem E_le_K (d9 : I9 d8) : d2.E ≤ d9.K :=
  ((le_sup_left.trans le_sup_left : d2.E ≤ d2.k).trans (le_sup_right : d2.k ≤ d1.L ⊔ d2.k)).trans
    (le_sup_left.trans le_sup_left)

theorem E_of_refl {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {g : AbsGaloisRat} (hg : Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g) : g ∈ Gal d2.E :=
  gal_anti (E_le_K d9) (gal_sup.mp hg.2.1).1

theorem lam_one {E : Fld} {lam : AbsGaloisRat → ℤ_[p]} (hl : ∀ x ∈ Gal E, ∀ y ∈ Gal E, lam (x * y) = lam x + lam y) :
    lam 1 = 0 := by
  have := hl 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  exact add_eq_left.mp this.symm

theorem lam_pow {E : Fld} {lam : AbsGaloisRat → ℤ_[p]} (hl : ∀ x ∈ Gal E, ∀ y ∈ Gal E, lam (x * y) = lam x + lam y)
    {h : AbsGaloisRat} (hh : h ∈ Gal E) (n : ℕ) : lam (h ^ n) = (n : ℤ_[p]) * lam h := by
  induction n with
  | zero => simp [lam_one hl]
  | succ n ih => rw [pow_succ, hl _ (pow_mem hh n) _ hh, ih]; push_cast; ring

theorem lam_conj {E : Fld} {lam : AbsGaloisRat → ℤ_[p]} (hl : ∀ x ∈ Gal E, ∀ y ∈ Gal E, lam (x * y) = lam x + lam y)
    {u h : AbsGaloisRat} (hu : u ∈ Gal E) (hh : h ∈ Gal E) : lam (u * h * u⁻¹) = lam h := by
  rw [hl _ (mul_mem hu hh) _ (inv_mem hu), hl _ hu _ hh]
  have e := hl _ hu _ (inv_mem hu)
  rw [mul_inv_cancel, lam_one hl] at e
  linear_combination e.symm

theorem general_of (R1 : ArtinGalois.BNodes18.AntiCycRank1) {lam1 : AbsGaloisRat → ℤ_[p]} (h1 : Adm d2.E lam1) {h : AbsGaloisRat}
    (hh : h ∈ Gal d2.E) (hne : lam1 h ≠ 0) : General (p := p) d2.E h := by
  intro lam hhom hcont hinv ⟨h0, hh0, hne0⟩
  obtain ⟨u, v, huv, e⟩ := R1 p (-(d2.q1 : ℚ)) (E_neg d2) (not_isSquare_neg_q1 d2) (fun x => (lam x : ℚ_[p]))
    (fun x => (lam1 x : ℚ_[p]))
    (fun x hx y hy => by simp only [hhom x hx y hy, PadicInt.coe_add])
    (coe_cont.comp_continuousOn hcont)
    (fun c hc k hk => by simp only [hinv c hc k hk, PadicInt.coe_neg])
    (fun x hx y hy => by simp only [h1.1 x hx y hy, PadicInt.coe_add])
    (coe_cont.comp_continuousOn h1.2.1)
    (fun c hc k hk => by simp only [h1.2.2.1 c hc k hk, PadicInt.coe_neg])
  have hne' : (lam1 h : ℚ_[p]) ≠ 0 := fun h' => hne (PadicInt.coe_eq_zero.mp h')
  have hu : u ≠ 0 := by
    rintro rfl
    have := e h hh
    rw [zero_mul] at this
    rcases huv with huv | huv
    · exact huv rfl
    · exact mul_ne_zero huv hne' this.symm
  intro hz
  have e1 := e h hh
  rw [show (lam h : ℚ_[p]) = 0 by rw [hz]; simp, mul_zero] at e1
  have hv : v = 0 := (mul_eq_zero.mp e1.symm).resolve_right hne'
  have e2 := e h0 hh0
  rw [hv, zero_mul] at e2
  have : (lam h0 : ℚ_[p]) = 0 := (mul_eq_zero.mp e2).resolve_left hu
  exact hne0 (PadicInt.coe_eq_zero.mp this)

theorem gen_open (R1 : ArtinGalois.BNodes18.AntiCycRank1) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (g : AbsGaloisRat)
    (hg : Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g) (hgen : General (p := p) d2.E g) :
    ∃ O : Set AbsGaloisRat, IsOpen O ∧ g ∈ O ∧ ∀ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h → General (p := p) d2.E h := by
  by_cases hA : ∃ lam1 : AbsGaloisRat → ℤ_[p], Adm d2.E lam1
  · obtain ⟨lam1, h1⟩ := hA
    have hg1 : lam1 g ≠ 0 := hgen lam1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
    obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.mp h1.2.1 {0}ᶜ isOpen_compl_singleton
    refine ⟨O, hO, ?_, fun h hO' hr => general_of R1 h1 (E_of_refl hr) ?_⟩
    · have : g ∈ lam1 ⁻¹' {0}ᶜ ∩ (Gal d2.E : Set AbsGaloisRat) := ⟨hg1, E_of_refl hg⟩
      rw [hOe] at this
      exact this.1
    · have : h ∈ O ∩ (Gal d2.E : Set AbsGaloisRat) := ⟨hO', E_of_refl hr⟩
      rw [← hOe] at this
      exact this.1
  · exact ⟨Set.univ, isOpen_univ, trivial, fun h _ _ lam a b c d => absurd ⟨lam, a, b, c, d⟩ hA⟩

end ArtinGaloisProofs.ReflectionExistence
