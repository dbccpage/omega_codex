import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedIrreducibility.BurnsideMonomial
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedIrreducibility.UniversalCharacterInjective
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedIrreducibility.CosetTransitivity
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.InducedMonomialMatrix
open scoped Classical
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem chi_conj {G : Type} [Group G] {R : Type} [CommRing R] [IsDomain R] {Hm : Subgroup G} {χ : G → R}
    (hmul : ∀ a ∈ Hm, ∀ b ∈ Hm, χ (a * b) = χ a * χ b) (hne : ∀ a ∈ Hm, χ a ≠ 0) {m u : G}
    (hm : m ∈ Hm) (hu : u ∈ Hm) : χ (m⁻¹ * u * m) = χ u := by
  have h1 := hmul _ (inv_mem hm) _ hm
  rw [inv_mul_cancel, chi_one hmul hne] at h1
  rw [hmul _ (mul_mem (inv_mem hm) hu) _ hm, hmul _ (inv_mem hm) _ hu]
  linear_combination (-χ u) * h1

theorem frakK_le_compositum (d9 : I9 d8) : d7.kk ≤ d2.k ⊔ d9.F := by
  show d2.k ⊔ d7.frakKPlus ≤ _
  exact sup_le le_sup_left ((extensionPlusField_le_auxiliaryField d9).trans le_sup_right)

theorem psi_mul {a b : AbsGaloisRat} (ha : a ∈ Gal d7.frakKCompositumM) (hb : b ∈ Gal d7.frakKCompositumM) :
    (d8.ψ (a * b)).val 0 0 = (d8.ψ a).val 0 0 * (d8.ψ b).val 0 0 := by
  rw [d8.hψ.1.1 a ha b hb, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem psi_ne (a : AbsGaloisRat) : (d8.ψ a).val 0 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) (Ql p) => M 0 0) (Units.mul_inv (d8.ψ a))
  simp only [Matrix.mul_apply, Fin.sum_univ_one, h0, zero_mul, Matrix.one_apply_eq] at h
  exact zero_ne_one h

theorem psi_ext {u v : AbsGaloisRat} (h : (d8.ψ u).val 0 0 = (d8.ψ v).val 0 0) : d8.ψ u = d8.ψ v := by
  refine Units.ext ?_
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact h

theorem r0_eq {g : AbsGaloisRat} (hg : g ∈ Gal d7.kk) :
    (d8.r0 g).val = mono (Gal d7.frakKCompositumM) d8.s (fun u => (d8.ψ u).val 0 0) g := by
  have hmul : ∀ a ∈ Gal d7.frakKCompositumM, ∀ b ∈ Gal d7.frakKCompositumM,
      (d8.ψ (a * b)).val 0 0 = (d8.ψ a).val 0 0 * (d8.ψ b).val 0 0 := fun a ha b hb => psi_mul ha hb
  have hne : ∀ a ∈ Gal d7.frakKCompositumM, (d8.ψ a).val 0 0 ≠ 0 := fun a _ => psi_ne a
  have hA : IsUnit (mono (Gal d7.frakKCompositumM) d8.s (fun u => (d8.ψ u).val 0 0) g) := by
    have e := (mono_mul (χ := fun u => (d8.ψ u).val 0 0) d8.cos.1 d8.cos.2.1 d8.cos.2.2 hmul (g₁ := g)
      (inv_mem hg)).symm
    rw [mul_inv_cancel, mono_one (χ := fun u => (d8.ψ u).val 0 0) d8.cos.2.1 hmul hne] at e
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse e)
  unfold I8.r0 IndRep
  show ((if h : IsUnit (mono (Gal d7.frakKCompositumM) d8.s (fun u => (d8.ψ u).val 0 0) g) then h.unit else 1 :
    GL (Fin p) (Ql p)) : Matrix (Fin p) (Fin p) (Ql p)) = _
  rw [dif_pos hA]
  exact hA.unit_spec

theorem irr_r0 (hR : ArtinGalois.BNodes18.ConjDistinctR0) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (tt : Fin p → AbsGaloisRat)
    (htt : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) :
    AbsIrr (d9.K ⊔ d10.Ω) (fun g => (d8.r0 g).val) := by
  have hmul : ∀ a ∈ Gal d7.frakKCompositumM, ∀ b ∈ Gal d7.frakKCompositumM,
      (d8.ψ (a * b)).val 0 0 = (d8.ψ a).val 0 0 * (d8.ψ b).val 0 0 := fun a ha b hb => psi_mul ha hb
  have hne : ∀ a ∈ Gal d7.frakKCompositumM, (d8.ψ a).val 0 0 ≠ 0 := fun a _ => psi_ne a
  have dist : ∀ x y, x ≠ y → ∃ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω),
      (d8.ψ ((d8.s x)⁻¹ * h * d8.s x)).val 0 0 ≠ (d8.ψ ((d8.s y)⁻¹ * h * d8.s y)).val 0 0 := by
    have httk : ∀ a, tt a ∈ Gal d7.kk := fun a => gal_anti (frakK_le_compositum d9) (htt.1 a)
    choose π hπ using fun a => d8.cos.2.2 (tt a) (httk a)
    have hπinj : Function.Injective π := by
      intro a b hab
      apply htt.2.1 a b
      have h1 := mul_mem (inv_mem (hπ a)) (hπ b)
      rw [hab] at h1
      have e : ((d8.s (π b))⁻¹ * tt a)⁻¹ * ((d8.s (π b))⁻¹ * tt b) = (tt a)⁻¹ * tt b := by group
      rw [e] at h1
      exact gal_sup.mpr ⟨mul_mem (inv_mem (htt.1 a)) (htt.1 b),
        (gal_sup.mp (show _ ∈ Gal (d7.kk ⊔ d6.M) from h1)).2⟩
    have hπsurj : Function.Surjective π := Finite.injective_iff_surjective.mp hπinj
    intro x y hxy
    obtain ⟨a, rfl⟩ := hπsurj x
    obtain ⟨b, rfl⟩ := hπsurj y
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    obtain ⟨h, hh, hne'⟩ := hR p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 tt htt a b hab ⊥ inferInstance
    have hhD : h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω) := (Subgroup.mem_inf.mp hh).2
    refine ⟨h, hhD, fun heq => hne' (psi_ext ?_)⟩
    have key : ∀ c, (d8.ψ ((tt c)⁻¹ * h * tt c)).val 0 0 =
        (d8.ψ ((d8.s (π c))⁻¹ * h * d8.s (π c))).val 0 0 := by
      intro c
      have hu : (d8.s (π c))⁻¹ * h * d8.s (π c) ∈ Gal d7.frakKCompositumM :=
        D_mem d9 d10 plusField_le_extensionField (frakK_le_K d9) hhD (d8.cos.1 _)
      have e : (tt c)⁻¹ * h * tt c = ((d8.s (π c))⁻¹ * tt c)⁻¹ * ((d8.s (π c))⁻¹ * h * d8.s (π c)) *
          ((d8.s (π c))⁻¹ * tt c) := by group
      rw [e]
      exact chi_conj (χ := fun u => (d8.ψ u).val 0 0) hmul hne (hπ c) hu
    exact (key a).trans (heq.trans (key b).symm)
  have S : Setup (Gal d7.kk) (Gal d7.frakKCompositumM) (Gal (d9.K ⊔ d10.Ω)) (Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω)) d8.s
      (fun u => (d8.ψ u).val 0 0) :=
    { sk := d8.cos.1, sectionInjective := d8.cos.2.1, exists_coset_representative := d8.cos.2.2, mul := hmul, ne := hne
      HH := fun g hg => gal_anti (frakK_le_K d9) (gal_sup.mp hg).1
      SmallSubgroupLe := gal_sup_dihedralField_sup_le d9 d10
      Dc := fun h hh x => D_mem d9 d10 plusField_le_extensionField (frakK_le_K d9) hh (d8.cos.1 x)
      dist := dist
      tr := fun x y => trans_lemma d9 d10 plusField_le_extensionField (frakK_le_K d9) d8.cos.1 x y }
  obtain ⟨g, hg, hli⟩ := burnside_field S
  refine ⟨g, hg, ?_⟩
  have e : (fun i => (d8.r0 (g i)).val) = fun i => mono (Gal d7.frakKCompositumM) d8.s (fun u => (d8.ψ u).val 0 0) (g i) :=
    funext fun i => r0_eq (gal_anti (frakK_le_K d9) (gal_sup.mp (hg i)).1)
  rw [e]
  exact hli

theorem irr_V (hW : ArtinGalois.BNodes18.ConjDistinctW) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (c : AbsGaloisRat) (hc : d9.IsAdaptedConjugation c)
    (Pv : Ideal Zb) (hPv : SmallV d8 Pv) (dW : ℕ) (a : AbsGaloisRat → Fin dW → ℤ_[p])
    (hIsW : IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW a) (tt : Fin p → AbsGaloisRat)
    (htt : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) :
    AbsIrr (d9.K ⊔ d10.Ω) (Vax tt (d2.k ⊔ d9.F ⊔ d6.M) a) := by
  have hmul : ∀ x ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M), ∀ y ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M),
      BinomialProductSeriesModP (a (x * y)) = BinomialProductSeriesModP (a x) * BinomialProductSeriesModP (a y) := fun x hx y hy => by rw [hIsW.hom x hx y hy, binomialProductSeriesModP_add]
  have S : Setup (Gal (d2.k ⊔ d9.F)) (Gal (d2.k ⊔ d9.F ⊔ d6.M)) (Gal (d9.K ⊔ d10.Ω))
      (Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω)) tt (fun u => BinomialProductSeriesModP (a u)) :=
    { sk := htt.1, sectionInjective := htt.2.1, exists_coset_representative := htt.2.2, mul := hmul, ne := fun x _ => universalCharacter_Xs_ne_zero _
      HH := fun g hg => gal_anti (kF_le_K d9) (gal_sup.mp hg).1
      SmallSubgroupLe := gal_sup_dihedralField_sup_le d9 d10
      Dc := fun h hh x => D_mem d9 d10 (kp_le_k_sup_F d9) (kF_le_K d9) hh (htt.1 x)
      dist := fun x y hxy => by
        obtain ⟨h, hh, hne'⟩ := hW p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c Pv dW a tt hc hPv hIsW htt x y hxy ⊥ inferInstance
        exact ⟨h, (Subgroup.mem_inf.mp hh).2, fun e => hne' (eq_of_Xs_eq e)⟩
      tr := fun x y => trans_lemma d9 d10 (kp_le_k_sup_F d9) (kF_le_K d9) htt.1 x y }
  obtain ⟨g, hg, hli⟩ := burnside_domain S
  exact ⟨g, hg, hli⟩

end ArtinGaloisProofs.InducedMonomialMatrix
