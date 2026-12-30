import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Preliminaries.InvariantHomomorphism
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.RestrictionSurjective
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.AbsoluteIrreducibility
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.InducedMonomialMatrix
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem extensionPlusField_le_auxiliaryField (d9 : I9 d8) : d7.frakKPlus ≤ d9.F := le_sup_left.trans (base_le d9)

theorem plusField_le_auxiliaryField (d9 : I9 d8) : d2.kp ≤ d9.F := by
  have h1 : d2.kp ≤ d7.s2 := d7.st2.1.1
  have h2 : d7.s2 ≤ d7.frakKPlus := le_sup_left
  exact h1.trans (h2.trans (extensionPlusField_le_auxiliaryField d9))

theorem kF_le_K (d9 : I9 d8) : d2.k ⊔ d9.F ≤ d9.K := by
  show d2.k ⊔ d9.F ≤ d1.L ⊔ d2.k ⊔ d9.F ⊔ cyc p
  exact sup_le (le_sup_right.trans (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)

theorem frakK_le_K (d9 : I9 d8) : d7.kk ≤ d9.K := by
  show d2.k ⊔ d7.frakKPlus ≤ _
  exact sup_le ((le_sup_left : d2.k ≤ d2.k ⊔ d9.F).trans (kF_le_K d9))
    ((extensionPlusField_le_auxiliaryField d9).trans ((le_sup_right : d9.F ≤ d2.k ⊔ d9.F).trans (kF_le_K d9)))

theorem kp_le_k_sup_F (d9 : I9 d8) : d2.kp ≤ d2.k ⊔ d9.F := (plusField_le_auxiliaryField d9).trans le_sup_right

theorem plusField_le_extensionField : d2.kp ≤ d7.kk := by
  have h1 : d2.kp ≤ d7.s2 := d7.st2.1.1
  have h2 : d7.s2 ≤ d7.frakKPlus := le_sup_left
  exact (h1.trans h2).trans le_sup_right

theorem c_one' (d6 : I6 d5) : d6.c 1 = 0 := by
  have w1 : d2.ω (1 : AbsGaloisRat) = 1 := (quad_one_iff _ _).mpr rfl
  have h := d6.cocyc 1 (one_mem _) 1 (one_mem _)
  rw [w1, one_mul, Int.cast_one, one_mul] at h
  exact add_eq_left.mp h.symm

theorem c_conj_zero (d6 : I6 d5) {x y g : AbsGaloisRat} (hx : x ∈ Gal d2.kp) (hy : y ∈ Gal d2.kp) (hg : g ∈ Gal d2.kp)
    (hω : d2.ω g = 1) (hc : d6.c g = d6.c x - d6.c y) : d6.c (x⁻¹ * g * y) = 0 := by
  have e1 := d6.cocyc _ (inv_mem hx) _ hx
  rw [inv_mul_cancel, c_one'] at e1
  have e2 := d6.cocyc _ (inv_mem hx) _ (mul_mem hg hy)
  have e3 := d6.cocyc _ hg _ hy
  rw [hω, Int.cast_one, one_mul] at e3
  rw [mul_assoc, e2, e3, hc]
  linear_combination -e1

theorem gal_sup_dihedralField_sup_le (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) : Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω) ≤ Gal (d9.K ⊔ d10.Ω) := fun _ hh =>
  gal_sup.mpr ⟨(gal_sup.mp (gal_sup.mp hh).1).1, (gal_sup.mp hh).2⟩

theorem D_mem (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {kf : Fld} (hkp : d2.kp ≤ kf) (hkK : kf ≤ d9.K) {h t : AbsGaloisRat}
    (hh : h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω)) (ht : t ∈ Gal kf) : t⁻¹ * h * t ∈ Gal (kf ⊔ d6.M) := by
  have h1 := gal_sup.mp (gal_sup.mp hh).1
  refine gal_sup.mpr ⟨mul_mem (mul_mem (inv_mem ht) (gal_anti hkK h1.1)) ht, ?_⟩
  have h2 := conj_mem_Gal_Mt d6 (inv_mem (gal_anti hkp ht)) h1.2
  rw [inv_inv] at h2
  exact (d6.hM _).mpr ⟨((d6.hMt _).mp h2).1, ((d6.hMt _).mp h2).2.1⟩

theorem trans_lemma (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {kf : Fld} (hkp : d2.kp ≤ kf) (hkK : kf ≤ d9.K) {N : ℕ}
    {s : Fin N → AbsGaloisRat} (hs : ∀ x, s x ∈ Gal kf) (x y : Fin N) :
    ∃ g ∈ Gal (d9.K ⊔ d10.Ω), (s x)⁻¹ * g * s y ∈ Gal (kf ⊔ d6.M) := by
  obtain ⟨σ, hσ, hcσ, hωσ⟩ := d6.onto (d6.c (s x) - d6.c (s y)) 1 (Or.inl rfl)
  have hO := ArtinGalois.BNodes6.i9Onto_holds
  unfold ArtinGalois.BNodes6.I9Onto ArtinGalois.BNodes6.ForAllDataUpToNine at hO
  obtain ⟨g0, hg0F, hL, hk, hcy, hMt⟩ := hO p d1 d2 d3 d4 d5 d6 d7 d8 d9 1 (one_mem _) 1 1 (one_mem _) σ hσ
  have hg0K : g0 ∈ Gal d9.K := by
    show g0 ∈ Gal (d1.L ⊔ d2.k ⊔ d9.F ⊔ cyc p)
    simp only [gal_sup]
    exact ⟨⟨⟨gal_mem.mpr fun z hz => by simpa using hL z hz, gal_mem.mpr fun z hz => by simpa using hk z hz⟩,
      hg0F⟩, gal_mem.mpr fun z hz => by simpa using hcy z hz⟩
  have hΩ := d10.hΩ
  obtain ⟨a, ha, b, hb, hab⟩ := gal_eq_mul (F_le d9) hΩ.1 hΩ.2.2.2.2.1 hΩ.2.1 hg0F
  have haK : a ∈ Gal d9.K := (gal_sup.mp ha).1
  have haMt : a ∈ Gal d6.Mt := (gal_sup.mp ha).2
  have hbe : b = a⁻¹ * g0 := by rw [hab]; group
  have hbK : b ∈ Gal d9.K := hbe ▸ mul_mem (inv_mem haK) hg0K
  have hbKΩ : b ∈ Gal (d9.K ⊔ d10.Ω) := gal_sup.mpr ⟨hbK, hb⟩
  have hkpK : d2.kp ≤ d9.K := hkp.trans hkK
  have hm : σ⁻¹ * b ∈ Gal d6.Mt := by
    have e : σ⁻¹ * b = (σ⁻¹ * a⁻¹ * σ⁻¹⁻¹) * (σ⁻¹ * g0) := by rw [hbe]; group
    rw [e]
    refine mul_mem (conj_mem_Gal_Mt d6 (inv_mem hσ) (inv_mem haMt)) (gal_mem.mpr fun z hz => ?_)
    rw [AlgEquiv.mul_apply, hMt z hz, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  obtain ⟨-, hcm, hωm⟩ := (d6.hMt _).mp hm
  have hbσ : b = σ * (σ⁻¹ * b) := by group
  have hbkp : b ∈ Gal d2.kp := gal_anti hkpK hbK
  have hcb : d6.c b = d6.c (s x) - d6.c (s y) := by
    rw [hbσ, d6.cocyc _ hσ _ (mul_mem (inv_mem hσ) hbkp), hcm, mul_zero, add_zero, hcσ]
  have hωb : d2.ω b = 1 := by
    have h1 := (quad_one_iff _ _).mp hωσ
    have h2 := (quad_one_iff _ _).mp hωm
    refine (quad_one_iff _ _).mpr ?_
    rw [hbσ, AlgEquiv.mul_apply, h2, h1]
  refine ⟨b, hbKΩ, gal_sup.mpr ⟨?_, ?_⟩⟩
  · exact mul_mem (mul_mem (inv_mem (hs x)) (gal_anti hkK hbK)) (hs y)
  · refine (d6.hM _).mpr ⟨?_, c_conj_zero d6 (gal_anti hkp (hs x)) (gal_anti hkp (hs y)) hbkp hωb hcb⟩
    exact mul_mem (mul_mem (inv_mem (gal_anti hkp (hs x))) hbkp) (gal_anti hkp (hs y))

end ArtinGaloisProofs.InducedMonomialMatrix
