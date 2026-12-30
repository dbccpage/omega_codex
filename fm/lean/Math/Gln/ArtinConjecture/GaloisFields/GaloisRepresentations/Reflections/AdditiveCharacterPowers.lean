import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.GoodElements
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.AbsoluteIrreducibility

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ReflectionExistence
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem k_le_K (d9 : I9 d8) : d2.k ≤ d9.K := (le_sup_right : d2.k ≤ d1.L ⊔ d2.k).trans (le_sup_left.trans le_sup_left)

theorem L_le_K (d9 : I9 d8) : d1.L ≤ d9.K := (le_sup_left : d1.L ≤ d1.L ⊔ d2.k).trans (le_sup_left.trans le_sup_left)

theorem sqrt_neg_q1_mem : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d2.k :=
  (le_sup_left.trans le_sup_left : d2.E ≤ d2.k) (by unfold I2.E sqrtF; exact IntermediateField.subset_adjoin _ _ rfl)

theorem cs_sq (d9 : I9 d8) {L1 : Fld} {l3 : ℕ} (hL3 : ArtinGalois.BNodes16.L3 d1 L1 l3) {c s : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c)
    (hs : s ∈ Gal d9.F) (hsfix : ∀ x ∈ L1 ⊔ d2.k ⊔ DworkFamily.St.cyc p ⊔ d6.Mt, s x = x)
    (hsl : s (ArtinGalois.Data.sq (l3 : ℚ)) ≠ ArtinGalois.Data.sq (l3 : ℚ)) : (c * s) * (c * s) ∈ Gal d9.K := by
  obtain ⟨c', hc', hcc⟩ := hc.2.2.1
  have hcL : ∀ x ∈ d1.L, c x = x := fun x hx => hc.2.1 x ((le_sup_left.trans le_sup_left : d1.L ≤ d1.L ⊔ d9.F ⊔ d6.M) hx)
  have hLeq : d1.L = L1 ⊔ sqrtF (l3 : ℚ) := hL3.2.2.2.2.2.1
  have hQ : ArtinGalois.Data.sq (l3 : ℚ) ∈ d1.L := by
    rw [hLeq]; exact (le_sup_right : sqrtF (l3 : ℚ) ≤ L1 ⊔ sqrtF (l3 : ℚ)) (IntermediateField.subset_adjoin _ _ rfl)
  have hsk : ∀ x ∈ d2.k, s x = x := fun x hx =>
    hsfix x (((le_sup_right : d2.k ≤ L1 ⊔ d2.k).trans (le_sup_left.trans le_sup_left)) hx)
  have hscy : ∀ x ∈ DworkFamily.St.cyc p, s x = x := fun x hx =>
    hsfix x (((le_sup_right : DworkFamily.St.cyc p ≤ L1 ⊔ d2.k ⊔ DworkFamily.St.cyc p).trans le_sup_left) hx)
  have hsL1 : ∀ x ∈ L1, s x = x := fun x hx =>
    hsfix x (((le_sup_left : L1 ≤ L1 ⊔ d2.k).trans (le_sup_left.trans le_sup_left)) hx)
  have hk2 : ∀ {x}, x ∈ d2.k → x ∈ d2.k ⊔ DworkFamily.St.cyc p := fun h => (le_sup_left : d2.k ≤ d2.k ⊔ DworkFamily.St.cyc p) h
  have hc2 : ∀ {x}, x ∈ DworkFamily.St.cyc p → x ∈ d2.k ⊔ DworkFamily.St.cyc p := fun h =>
    (le_sup_right : DworkFamily.St.cyc p ≤ d2.k ⊔ DworkFamily.St.cyc p) h
  simp only [I9.K, Kf, gal_sup]
  refine ⟨⟨⟨?_, ?_⟩, mul_mem (mul_mem hc.1 hs) (mul_mem hc.1 hs)⟩, ?_⟩
  · rw [hLeq, gal_sup]
    refine ⟨gal_mem.mpr fun x hx => ?_, mem_gal_sqrtField_of_map_sqrt_eq ?_⟩
    · have hxL : x ∈ d1.L := by rw [hLeq]; exact (le_sup_left : L1 ≤ L1 ⊔ sqrtF (l3 : ℚ)) hx
      show c (s (c (s x))) = x
      rw [hsL1 x hx, hcL x hxL, hsL1 x hx, hcL x hxL]
    · show c (s (c (s _))) = _
      rw [sq_neg_of_ne hsl, map_neg, hcL _ hQ, map_neg, sq_neg_of_ne hsl, neg_neg, hcL _ hQ]
  · refine gal_mem.mpr fun x hx => ?_
    show c (s (c (s x))) = x
    have h1 := k_stab c' hx
    rw [hsk x hx, hcc x (hk2 hx), hsk _ h1, hcc _ (hk2 h1), cc_invol hc' x]
  · refine gal_mem.mpr fun x hx => ?_
    show c (s (c (s x))) = x
    have h1 := cyc_stab p c' x hx
    rw [hscy x hx, hcc x (hc2 hx), hscy _ h1, hcc _ (hc2 h1), cc_invol hc' x]

theorem additive_on_gal_pow {E : Fld} {lam : AbsGaloisRat → ℚ_[p]} (hl : ∀ x ∈ Gal E, ∀ y ∈ Gal E, lam (x * y) = lam x + lam y)
    {h : AbsGaloisRat} (hh : h ∈ Gal E) (n : ℕ) : lam (h ^ n) = (n : ℚ_[p]) * lam h := by
  induction n with
  | zero => simp [galHom_one hl]
  | succ n ih => rw [pow_succ, hl _ (pow_mem hh n) _ hh, ih]; push_cast; ring

end ArtinGaloisProofs.ReflectionExistence
