import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.CyclicExtension
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.Composita
import Gln.ArtinConjecture.GaloisFields.NumberFields.CompositeTower.BadPrimesFinite
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.QuadraticSubgroup

set_option autoImplicit false

open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TamePointReduction
open ArtinGaloisProofs.TameLinkPieces
open DworkFamily.St ArtinGalois.Data ArtinGaloisProofs.DihedralCocycleKernel
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_sup mem_gal_sqrtField_iff₃ apply_sqrt_eq_or_eq_neg₂ conj_mem_gal_sqrtField)

theorem gal_bot' (g : DworkFamily.St.AbsGaloisRat) : g ∈ Gal (⊥ : DworkFamily.St.Fld) := gal_iff.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem not_exists_sq_eq_prime {l : ℕ} (hl : l.Prime) : ¬ ∃ b : ℚ, b ^ 2 = (l : ℚ) := by
  rintro ⟨b, hb⟩
  apply hl.irrational_sqrt
  refine ⟨|b|, ?_⟩
  have h2 : ((b : ℝ)) ^ 2 = (l : ℝ) := by exact_mod_cast hb
  rw [← h2, Real.sqrt_sq_eq_abs]
  push_cast
  rfl

theorem le_of_gal {A B : DworkFamily.St.Fld} (h : Gal A ≤ Gal B) : B ≤ A := fun x hx =>
  (mem_iff_fix A x).2 fun g hg => (mem_iff_fix B x).1 hx g (h hg)

theorem cyc_sqrt {a : ℚ} (hns : ¬ ∃ b : ℚ, b ^ 2 = a) {σ : DworkFamily.St.AbsGaloisRat} (hσ : σ (ArtinGalois.Data.sq a) ≠ ArtinGalois.Data.sq a) :
    CycExt 2 ⊥ (sqrtF a) := by
  refine ⟨bot_le, inferInstance, ?_, fun g _ x hx => ?_, σ, gal_bot' σ, fun g _ => ?_⟩
  · rw [ArtinGaloisProofs.b1_indep2.finrank_two hns, IntermediateField.finrank_bot]
  · rw [mem_iff_fix] at hx ⊢
    intro h hh
    have e := hx _ (conj_mem_gal_sqrtField g hh)
    calc h (g x) = g ((g⁻¹ * h * g) x) := by simp [AlgEquiv.mul_apply]
      _ = g x := by rw [e]
  · rcases apply_sqrt_eq_or_eq_neg₂ a g with h | h
    · refine ⟨0, fun x hx => ?_⟩
      simp [gal_iff.1 (mem_gal_sqrtField_iff₃.2 h) x hx]
    · refine ⟨1, fun x hx => ?_⟩
      have hσ' : σ (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := (apply_sqrt_eq_or_eq_neg₂ a σ).resolve_left hσ
      have hm : σ⁻¹ * g ∈ Gal (sqrtF a) := mem_gal_sqrtField_iff₃.2 (by
        rw [AlgEquiv.mul_apply, h, map_neg]
        have e1 : σ⁻¹ (σ (ArtinGalois.Data.sq a)) = ArtinGalois.Data.sq a := by simp
        rw [hσ', map_neg] at e1
        exact e1)
      have := gal_iff.1 hm x hx
      rw [AlgEquiv.mul_apply] at this
      rw [pow_one]
      calc g x = σ (σ⁻¹ (g x)) := by simp
        _ = σ x := by rw [this]


theorem sq2_fix (g : DworkFamily.St.AbsGaloisRat) (a : ℚ) : g ^ 2 ∈ Gal (sqrtF a) := mem_gal_sqrtField_iff₃.2 (by
  rw [pow_two, AlgEquiv.mul_apply]
  rcases apply_sqrt_eq_or_eq_neg₂ a g with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg])

theorem sq2_k' {d1 : I1} (d2 : I2 d1) (g : DworkFamily.St.AbsGaloisRat) : g ^ 2 ∈ Gal d2.k' := by
  unfold I2.k' I2.k I2.E
  simp only [gal_sup]
  exact ⟨⟨⟨sq2_fix g _, sq2_fix g _⟩, sq2_fix g _⟩, sq2_fix g _⟩

theorem fix_l1_of_omega {d1 : I1} {d2 : I2 d1} {g : DworkFamily.St.AbsGaloisRat} (h : d2.ω g = 1) :
    g ∈ Gal (sqrtF (d2.l1 : ℚ)) := by
  unfold I2.ω quad at h
  split_ifs at h with h1
  exact mem_gal_sqrtField_iff₃.2 h1

theorem move_l1 {d1 : I1} {d2 : I2 d1} {g : DworkFamily.St.AbsGaloisRat} (h : d2.ω g = -1) :
    g (ArtinGalois.Data.sq (d2.l1 : ℚ)) ≠ ArtinGalois.Data.sq (d2.l1 : ℚ) := by
  intro e
  unfold I2.ω quad at h
  rw [if_pos e] at h
  norm_num at h

theorem chain : Chain := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ' hSol _ _
  have hcoc : Coc d2 d6.c := d6.cocyc
  obtain ⟨F1, hF1, hF1c⟩ := d6.cont
  have hcont : ∃ F1 : DworkFamily.St.Fld, FiniteDimensional ℚ F1 ∧
      ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, d6.c (a * g) = d6.c a :=
    ⟨F1, hF1, fun a ha g hg => hF1c a ha g (Subgroup.mem_inf.1 hg).2⟩
  obtain ⟨g1, hg1, hc1, hw1⟩ := d6.onto 1 1 (Or.inl rfl)
  obtain ⟨g2, -, -, hw2⟩ := d6.onto 0 (-1) (Or.inr rfl)
  have hl1 : g1 ∈ Gal (sqrtF (d2.l1 : ℚ)) := fix_l1_of_omega hw1
  have hσ : g1 ^ (p + 1) ∈ Gal d2.k' := by
    rw [show p + 1 = 2 * (d3.b + 1) by have := d3.hb; omega, pow_mul]
    exact pow_mem (sq2_k' d2 g1) _
  have hcσ : d6.c (g1 ^ (p + 1)) = 1 := by
    rw [dihedralCocycle_pow hcoc hg1 hl1, hc1, mul_one]
    simp
  have hcyc2 : CycExt p d2.k' (d2.k' ⊔ M0 d2 d6.c hcoc) := cycExt hcoc hcont hσ hcσ
  have hkK1 : d2.k ≤ K0 ⊔ d2.k ⊔ d9.F := le_sup_right.trans le_sup_left
  have hK1M : K0 ⊔ d2.k ⊔ d9.F ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := le_sup_left
  have hMt : ∀ g, g ∈ Gal d6.Mt ↔ g ∈ Gal d2.kp ∧ d6.c g = 0 ∧ d2.ω g = 1 := d6.hMt
  have hsqrtFieldLe : sqrtF (d2.l1 : ℚ) ≤ d6.Mt := le_of_gal fun g hg => fix_l1_of_omega ((hMt g).1 hg).2.2
  have hkp : ∀ g ∈ Gal (K0 ⊔ d2.k ⊔ d9.F), g ∈ Gal d2.kp := fun g hg => gal_mono (kPlus_le_k.trans hkK1) hg
  have hGM0 := gal_M0 hcoc hcont
  have hsupLeCompositum : d2.k' ⊔ M0 d2 d6.c hcoc ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := by
    apply le_of_gal
    intro g hg
    rw [gal_sup] at hg
    obtain ⟨hgK1, hgMt⟩ := hg
    obtain ⟨-, hc0, hw⟩ := (hMt g).1 hgMt
    rw [gal_sup, hGM0]
    refine ⟨?_, (mem_ker hcoc).2 ⟨hkp g hgK1, hc0⟩⟩
    unfold I2.k'
    rw [gal_sup]
    exact ⟨gal_mono hkK1 hgK1, fix_l1_of_omega hw⟩
  have hl1K1M : sqrtF (d2.l1 : ℚ) ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := hsqrtFieldLe.trans le_sup_right
  have : NumberField (⊥ : DworkFamily.St.Fld) := nfLe (B := K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) bot_le
  have : NumberField (sqrtF (d2.l1 : ℚ)) := nfLe (B := K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) hl1K1M
  have hsqrtSupLeCompositum : sqrtF (d2.l1 : ℚ) ⊔ (K0 ⊔ d2.k ⊔ d9.F) ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := sup_le hl1K1M hK1M
  have : NumberField ↥(d2.k' ⊔ M0 d2 d6.c hcoc) := nfLe (B := K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) hsupLeCompositum
  have : NumberField ↥(sqrtF (d2.l1 : ℚ) ⊔ (K0 ⊔ d2.k ⊔ d9.F)) := nfLe (B := K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) hsqrtSupLeCompositum
  have hT1 : IsTotallyComplexField (K0 ⊔ d2.k ⊔ d9.F) := by
    refine ArtinGaloisProofs.b1_b91.totallyComplex_mono (F := sqrtF (-(d2.q1 : ℚ))) ?_ (ArtinGaloisProofs.CyclicTowerSteps.totallyComplex_sqrtField_of_neg ?_)
    · have : d2.E ≤ d2.k := by unfold I2.k; exact le_sup_left.trans le_sup_left
      exact this.trans hkK1
    · have := d2.prime.1.pos
      exact neg_neg_of_pos (by exact_mod_cast this)
  have hk'M1 : d2.k' ≤ sqrtF (d2.l1 : ℚ) ⊔ (K0 ⊔ d2.k ⊔ d9.F) := by
    unfold I2.k'
    exact sup_le (hkK1.trans le_sup_right) le_sup_left
  have key : ∀ g, g ∈ Gal (sqrtF (d2.l1 : ℚ) ⊔ (K0 ⊔ d2.k ⊔ d9.F)) → g ∈ Gal (d2.k' ⊔ M0 d2 d6.c hcoc) →
      g ∈ Gal d6.Mt := by
    intro g h1 h2
    rw [gal_sup] at h1 h2
    rw [hGM0] at h2
    obtain ⟨hkp', hc0⟩ := (mem_ker hcoc).1 h2.2
    exact (hMt g).2 ⟨hkp', hc0, omega_fix h1.1⟩
  refine ⟨sqrtF (d2.l1 : ℚ) ⊔ (K0 ⊔ d2.k ⊔ d9.F), le_sup_right, hsqrtSupLeCompositum, hT1,
    ArtinGaloisProofs.b1_b91.totallyComplex_mono le_sup_right hT1, ?_, ?_⟩
  · by_cases hn : Gal (K0 ⊔ d2.k ⊔ d9.F) ≤ Gal (sqrtF (d2.l1 : ℚ))
    · left
      exact (sup_eq_right.2 (le_of_gal hn)).symm
    · right
      exact ⟨2, Nat.prime_two, ArtinGaloisProofs.b1_b91.sup_step Nat.prime_two
        (cyc_sqrt (not_exists_sq_eq_prime d2.prime.2.2.1) (move_l1 hw2)) bot_le hn⟩
  · by_cases hn : Gal (sqrtF (d2.l1 : ℚ) ⊔ (K0 ⊔ d2.k ⊔ d9.F)) ≤ Gal (d2.k' ⊔ M0 d2 d6.c hcoc)
    · left
      exact le_antisymm hsqrtSupLeCompositum (sup_le le_sup_right (le_of_gal fun g hg => key g hg (hn hg)))
    · right
      have hc := ArtinGaloisProofs.b1_b91.sup_step (Fact.out : p.Prime) hcyc2 hk'M1 hn
      have heq : (d2.k' ⊔ M0 d2 d6.c hcoc) ⊔ (sqrtF (d2.l1 : ℚ) ⊔ (K0 ⊔ d2.k ⊔ d9.F)) =
          K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt :=
        le_antisymm (sup_le hsupLeCompositum hsqrtSupLeCompositum) (sup_le (le_sup_right.trans le_sup_right)
          (le_of_gal fun g hg => by
            rw [gal_sup] at hg
            exact key g hg.2 hg.1))
      exact ⟨p, Fact.out, heq ▸ hc⟩

end ArtinGaloisProofs.TamePointReduction
