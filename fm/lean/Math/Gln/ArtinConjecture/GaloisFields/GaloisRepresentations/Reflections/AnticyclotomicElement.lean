import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.AdditiveCharacterPowers
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.EigenvalueRestricted

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ReflectionExistence
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem part_c (AC : ArtinGalois.BNodes16.AntiCyc) (EC : ArtinGalois.BNodes22.RestrictedEigenvalueCondition) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {L1 : Fld} {l3 : ℕ}
    (hL3 : ArtinGalois.BNodes16.L3 d1 L1 l3) {c : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c) {Pv : Ideal Zb} (hPv : SmallV d8 Pv) {dW : ℕ}
    {a : AbsGaloisRat → Fin dW → ℤ_[p]} (haW : IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW a) {tt : Fin p → AbsGaloisRat}
    (htt : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) (s : AbsGaloisRat) (hs : s ∈ Gal d9.F)
    (hsfix : ∀ x ∈ L1 ⊔ d2.k ⊔ DworkFamily.St.cyc p ⊔ d6.Mt, s x = x)
    (hsl : s (ArtinGalois.Data.sq (l3 : ℚ)) ≠ ArtinGalois.Data.sq (l3 : ℚ)) :
    ∃ g ∈ Gal d9.F, (∀ x ∈ d9.K, g x = (c * s) x) ∧ (∀ x ∈ d10.Ω, g x = x) ∧ Good (p := p) d9.K c (g ^ 2) ∧
      (d8.r0 (g ^ 2)).val.charpoly.rootMultiplicity 1 = 1 ∧
      (Vax tt (d2.k ⊔ d9.F ⊔ d6.M) a (g ^ 2)).charpoly.rootMultiplicity 1 = 1 := by
  obtain ⟨c', hc', hcc⟩ := hc.2.2.1
  have hcF := hc.1
  have hcsF : c * s ∈ Gal d9.F := mul_mem hcF hs
  have hcL : ∀ x ∈ d1.L, c x = x := fun x hx => hc.2.1 x ((le_sup_left.trans le_sup_left : d1.L ≤ d1.L ⊔ d9.F ⊔ d6.M) hx)
  have hLeq : d1.L = L1 ⊔ sqrtF (l3 : ℚ) := hL3.2.2.2.2.2.1
  have hQ : ArtinGalois.Data.sq (l3 : ℚ) ∈ d1.L := by
    rw [hLeq]; exact (le_sup_right : sqrtF (l3 : ℚ) ≤ L1 ⊔ sqrtF (l3 : ℚ)) (IntermediateField.subset_adjoin _ _ rfl)
  have hA := sqrt_neg_q1_mem (d2 := d2)
  set Aq := ArtinGalois.Data.sq (-(d2.q1 : ℚ)) with hAq
  set Q := ArtinGalois.Data.sq (l3 : ℚ) with hQdef
  have hcA : c Aq = -Aq := by
    rw [hcc Aq ((le_sup_left : d2.k ≤ d2.k ⊔ DworkFamily.St.cyc p) hA)]
    exact cc_neg hc' (E_neg d2)
  have hcQ : c Q = Q := hcL Q hQ
  have hsQ : s Q = -Q := sq_neg_of_ne hsl
  have hsA : s Aq = Aq := hsfix Aq (((le_sup_right : d2.k ≤ L1 ⊔ d2.k).trans (le_sup_left.trans le_sup_left)) hA)
  have hl3 : (0 : ℚ) < l3 := by exact_mod_cast hL3.1.pos
  have ha3 : -(d2.q1 : ℚ) * (l3 : ℚ) < 0 := mul_neg_of_neg_of_pos (E_neg d2) hl3
  have hnsq : ¬ ∃ b : ℚ, b ^ 2 = -(d2.q1 : ℚ) * (l3 : ℚ) := by
    rintro ⟨b, hb⟩; nlinarith [sq_nonneg b]
  set a3 : ℚ := -(d2.q1 : ℚ) * (l3 : ℚ) with hyp362
  have hsq : ArtinGalois.Data.sq a3 = Aq * Q ∨ ArtinGalois.Data.sq a3 = -(Aq * Q) := by
    have : ArtinGalois.Data.sq a3 ^ 2 = (Aq * Q) ^ 2 := by
      rw [sq_spec, mul_pow, hAq, hQdef, sq_spec, sq_spec, ← map_mul]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  have hBK : Aq * Q ∈ d9.K := mul_mem (k_le_K d9 hA) (L_le_K d9 hQ)
  have ha3K : ArtinGalois.Data.sq a3 ∈ d9.K := by
    rcases hsq with h | h <;> rw [h]
    · exact hBK
    · exact neg_mem hBK
  have hle : sqrtF a3 ≤ d9.K := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ha3K)
  have fixB : ∀ σ : AbsGaloisRat, σ (Aq * Q) = Aq * Q → σ (ArtinGalois.Data.sq a3) = ArtinGalois.Data.sq a3 := by
    intro σ hσ; rcases hsq with h | h <;> rw [h] <;> simp [map_neg, hσ]
  have negB : ∀ σ : AbsGaloisRat, σ (Aq * Q) = -(Aq * Q) → σ (ArtinGalois.Data.sq a3) = -ArtinGalois.Data.sq a3 := by
    intro σ hσ; rcases hsq with h | h <;> rw [h] <;> simp [map_neg, hσ]
  have hcsB : (c * s) (Aq * Q) = Aq * Q := by
    show c (s (Aq * Q)) = Aq * Q
    rw [map_mul, hsA, hsQ, map_mul, map_neg, hcA, hcQ, neg_mul_neg]
  have hcB : c (Aq * Q) = -(Aq * Q) := by rw [map_mul, hcA, hcQ, neg_mul]
  obtain ⟨g0, hg0Ω, hg0A⟩ := lift d9 d10 hcsF
  have hg0F : g0 ∈ Gal d9.F := gal_anti d10.hΩ.1 hg0Ω
  have hg0a3 : g0 ∈ Gal (sqrtF a3) :=
    mem_gal_sqrtField_of_map_sqrt_eq (fixB g0 (by rw [hg0A _ ((le_sup_left : d9.K ≤ d9.K ⊔ d6.Mt) hBK)]; exact hcsB))
  obtain ⟨lam, hadd, hcont, ⟨h1, hh1, hne1⟩, hinvcc⟩ := AC p a3 ha3 hnsq
  have hK3 : ∀ {x}, x ∈ Gal d9.K → x ∈ Gal (sqrtF a3) := fun hx => gal_anti hle hx
  have haddK : ∀ x ∈ Gal d9.K, ∀ y ∈ Gal d9.K, lam (x * y) = lam x + lam y :=
    fun x hx y hy => hadd x (hK3 hx) y (hK3 hy)
  have hcontK : ContinuousOn lam (Gal d9.K : Set AbsGaloisRat) := hcont.mono fun x hx => hK3 hx
  have hu : c'⁻¹ * c ∈ Gal (sqrtF a3) := by
    refine mem_gal_sqrtField_of_map_sqrt_eq ?_
    show c'.symm (c (ArtinGalois.Data.sq a3)) = ArtinGalois.Data.sq a3
    rw [negB c hcB, ← cc_neg hc' ha3]
    exact c'.symm_apply_apply _
  have hinvK : ∀ h ∈ Gal d9.K, lam (c * h * c⁻¹) = -lam h := by
    intro h hh
    have e : c * h * c⁻¹ = c' * ((c'⁻¹ * c) * h * (c'⁻¹ * c)⁻¹) * c'⁻¹ := by group
    rw [e, hinvcc c' hc' _ (mul_mem (mul_mem hu (hK3 hh)) (inv_mem hu)), additive_on_gal_conj hadd hu (hK3 hh)]
  have hlamConjInv : ∀ h ∈ Gal d9.K, lam (g0 * h * g0⁻¹) = lam h := fun h hh => additive_on_gal_conj hadd hg0a3 (hK3 hh)
  have hKA : d9.K ≤ d9.K ⊔ d6.Mt := le_sup_left
  have hnz : ∃ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), lam h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let L : AbsGaloisRat → Ql p := fun x => algebraMap ℚ_[p] (Ql p) (lam x)
    have hl : ∀ x ∈ Gal (d9.K ⊔ d6.Mt), ∀ y ∈ Gal (d9.K ⊔ d6.Mt), L (x * y) = L x + L y := by
      intro x hx y hy
      simp only [L, haddK x (gal_anti hKA hx) y (gal_anti hKA hy), map_add]
    have hinvF := inv_of_vanish (p := p) (F_le d9) d10.hΩ.1 d10.hΩ.2.2.2.2.1 d10.hΩ.2.1
      (fun g hg h hh => conj_mem_gal_sup_dihedralField d9 hg hh) hl ⊤ (by simp) (fun h hh => by simp [L, hcon h hh.2])
    have hzero : ∀ h ∈ Gal (d9.K ⊔ d6.Mt), lam h = 0 := by
      intro h hh
      have e1 := hinvF c hcF h hh
      simp only [L, hinvK h (gal_anti hKA hh), map_neg] at e1
      have : (2 : Ql p) * algebraMap ℚ_[p] (Ql p) (lam h) = 0 := by linear_combination -e1
      have e2 := (mul_eq_zero.mp this).resolve_left two_ne_zero
      exact (map_eq_zero_iff _ (algebraMap ℚ_[p] (Ql p)).injective).mp e2
    have := finiteDimensional_sup_dihedralField d9
    have hop := IntermediateField.fixingSubgroup_isOpen (d9.K ⊔ d6.Mt)
    have := Subgroup.quotient_finite_of_isOpen (Gal (d9.K ⊔ d6.Mt)) hop
    have := Subgroup.finiteIndex_of_finite_quotient (H := Gal (d9.K ⊔ d6.Mt))
    obtain ⟨n, hn0, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (H := Gal (d9.K ⊔ d6.Mt)) Subgroup.FiniteIndex.index_ne_zero h1
    have := hzero _ hmem
    rw [additive_on_gal_pow hadd hh1] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hn0.ne' (by exact_mod_cast h)
    · exact hne1 h
  have hsfix' : ∀ x ∈ d2.k ⊔ DworkFamily.St.cyc p ⊔ d6.Mt, s x = x := fun x hx =>
    hsfix x ((sup_le_sup_right (sup_le_sup_right (le_sup_right : d2.k ≤ L1 ⊔ d2.k) _) _) hx)
  obtain ⟨h, hH, hlam, hr0, hV⟩ := EC p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c hc Pv hPv dW a haW tt htt s g0 hs hsfix' hg0F
    hg0A (gal_mem.mp hg0Ω) lam haddK hcontK hinvK hlamConjInv hnz
  obtain ⟨hHA, hHΩ⟩ := gal_sup.mp hH
  have hhK : h ∈ Gal d9.K := gal_anti hKA hHA
  set b := (c * s)⁻¹ * g0 with hbdef
  have hb : b ∈ Gal (d9.K ⊔ d6.Mt) := gal_mem.mpr fun x hx => by
    show (c * s).symm (g0 x) = x
    rw [hg0A x hx]
    exact (c * s).symm_apply_apply x
  have hbc : (c * s)⁻¹ * b * (c * s) ∈ Gal (d9.K ⊔ d6.Mt) := by
    simpa using conj_mem_gal_sup_dihedralField d9 (inv_mem hcsF) hb
  have hsqMemGal : g0 * g0 ∈ Gal d9.K := by
    have e : g0 * g0 = ((c * s) * (c * s)) * ((c * s)⁻¹ * b * (c * s)) * b := by rw [hbdef]; group
    rw [e]
    exact mul_mem (mul_mem (cs_sq d9 hL3 hc hs hsfix hsl) (gal_anti hKA hbc)) (gal_anti hKA hb)
  have hsqK : (h * g0) ^ 2 ∈ Gal d9.K := by
    have e : (h * g0) ^ 2 = h * (g0 * h * g0⁻¹) * (g0 * g0) := by rw [pow_two]; group
    rw [e]
    exact mul_mem (mul_mem hhK (gal_anti hKA (conj_mem_gal_sup_dihedralField d9 hg0F hHA))) hsqMemGal
  refine ⟨h * g0, mul_mem (gal_anti ((F_le d9).trans le_sup_left) hH) hg0F, fun x hx => ?_, fun x hx => ?_,
    good_of d9 hcF haddK hcontK hinvK hsqK hlam, hr0, hV⟩
  · show h (g0 x) = (c * s) x
    rw [hg0A x (hKA hx)]
    exact gal_mem.mp hHA _ (A_stab d9 hcsF (hKA hx))
  · show h (g0 x) = x
    rw [gal_mem.mp hg0Ω x hx, gal_mem.mp hHΩ x hx]

end ArtinGaloisProofs.ReflectionExistence
