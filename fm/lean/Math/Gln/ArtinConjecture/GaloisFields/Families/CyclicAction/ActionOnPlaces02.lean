import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.LocalUnitsAutomorphism
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
set_option autoImplicit false
open IsDedekindDomain NumberField DworkFamily.St
open scoped Pointwise Classical
noncomputable section
namespace ArtinGaloisProofs.rk_cyc

theorem mem_smul_iff (σ : AbsGaloisRat) (P : Ideal Zb) (z : Zb) : z ∈ σ • P ↔ σ⁻¹ • z ∈ P := by
  show z ∈ P.map (MulSemiringAction.toRingEquiv AbsGaloisRat Zb σ) ↔ _
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨σ⁻¹ • z, h, by simp⟩

theorem inv_app (σ : AbsGaloisRat) (y : Qb) : σ⁻¹ (σ y) = y := by
  show (σ⁻¹ * σ) y = y
  rw [inv_mul_cancel]; rfl

theorem app_inv (σ : AbsGaloisRat) (y : Qb) : σ (σ⁻¹ y) = y := by
  show (σ * σ⁻¹) y = y
  rw [mul_inv_cancel]; rfl

theorem under_smul (σ : AbsGaloisRat) (L : Fld) (gO : 𝓞 L ≃+* 𝓞 L) (hg : ∀ x : 𝓞 L, ((gO x : L) : Qb) = σ ((x : L) : Qb))
    (P : Ideal Zb) : (σ • P).under (𝓞 L) = (P.under (𝓞 L)).map gO := by
  ext y
  rw [Ideal.mem_map_of_equiv]
  show algebraMap (𝓞 L) Zb y ∈ σ • P ↔ ∃ x, algebraMap (𝓞 L) Zb x ∈ P ∧ gO x = y
  rw [mem_smul_iff]
  have key : ∀ x : 𝓞 L, σ⁻¹ • algebraMap (𝓞 L) Zb (gO x) = algebraMap (𝓞 L) Zb x := by
    intro x
    apply RingOfIntegers.ext
    show σ⁻¹ ((gO x : L) : Qb) = ((x : L) : Qb)
    rw [hg, inv_app]
  constructor
  · intro h
    refine ⟨gO.symm y, ?_, gO.apply_symm_apply y⟩
    rw [← key, gO.apply_symm_apply]; exact h
  · rintro ⟨x, hx, rfl⟩
    rw [key]; exact hx

def plMap {L : Fld} [NumberField L] (gO : 𝓞 L ≃+* 𝓞 L) (v : RamanujanSelberg.Pl L) : RamanujanSelberg.Pl L where
  asIdeal := v.asIdeal.map gO
  isPrime := Ideal.map_isPrime_of_equiv gO
  ne_bot := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective gO.injective]; exact v.ne_bot

theorem smul_max (σ : AbsGaloisRat) (P : Ideal Zb) (h : P.IsMaximal) : (σ • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb σ)

theorem eq_plMap_of_moves_place (σ : AbsGaloisRat) (L : Fld) [NumberField L] (gO : 𝓞 L ≃+* 𝓞 L)
    (hg : ∀ x : 𝓞 L, ((gO x : L) : Qb) = σ ((x : L) : Qb)) (v v' : RamanujanSelberg.Pl L) (h : ArtinGalois.Fam.MvP σ v v') :
    v' = plMap gO v := by
  obtain ⟨P, h1, h2⟩ := h
  apply HeightOneSpectrum.ext
  rw [← h2.2, under_smul σ L gO hg, h1.2]; rfl

theorem liesOver_plMap (σ : AbsGaloisRat) (A L : Fld) [NumberField A] [NumberField L] (gO : 𝓞 L ≃+* 𝓞 L)
    (hg : ∀ x : 𝓞 L, ((gO x : L) : Qb) = σ ((x : L) : Qb)) (hA : ∀ x ∈ A, σ x = x) (w : RamanujanSelberg.Pl L) (v : RamanujanSelberg.Pl A)
    (h : ArtinGalois.Fam.PlaceLiesAbove w v) : ArtinGalois.Fam.PlaceLiesAbove (plMap gO w) v := by
  obtain ⟨P, hP, h1, h2⟩ := h
  refine ⟨σ • P, smul_max σ P hP, by rw [under_smul σ L gO hg, h1]; rfl, ?_⟩
  rw [under_smul σ A (RingEquiv.refl _) (fun x => (hA _ (x : A).2).symm), h2]
  exact Ideal.map_id _

def restrictToStableField (L : Fld) (σ : AbsGaloisRat) (h1 : ∀ x ∈ L, σ x ∈ L) (h2 : ∀ x ∈ L, σ⁻¹ x ∈ L) : L ≃+* L where
  toFun x := ⟨σ (x : Qb), h1 _ x.2⟩
  invFun x := ⟨σ⁻¹ (x : Qb), h2 _ x.2⟩
  left_inv x := Subtype.ext (inv_app σ (x : Qb))
  right_inv x := Subtype.ext (app_inv σ (x : Qb))
  map_mul' x y := Subtype.ext (map_mul σ (x : Qb) (y : Qb))
  map_add' x y := Subtype.ext (map_add σ (x : Qb) (y : Qb))

theorem coe_gres_apply (L : Fld) (σ : AbsGaloisRat) (h1 : ∀ x ∈ L, σ x ∈ L) (h2 : ∀ x ∈ L, σ⁻¹ x ∈ L) (x : L) :
    ((restrictToStableField L σ h1 h2 x : L) : Qb) = σ (x : Qb) := rfl

theorem coe_mapRingEquiv_restrictToStableField (L : Fld) (σ : AbsGaloisRat) (h1 : ∀ x ∈ L, σ x ∈ L) (h2 : ∀ x ∈ L, σ⁻¹ x ∈ L) (x : 𝓞 L) :
    ((RingOfIntegers.mapRingEquiv (restrictToStableField L σ h1 h2) x : L) : Qb) = σ ((x : L) : Qb) := rfl

theorem coe_ringOfIntegersEquiv_symm (L : Fld) (σ : AbsGaloisRat) (gO : 𝓞 L ≃+* 𝓞 L) (hg : ∀ x : 𝓞 L, ((gO x : L) : Qb) = σ ((x : L) : Qb))
    (x : 𝓞 L) : ((gO.symm x : L) : Qb) = σ⁻¹ ((x : L) : Qb) := by
  have := hg (gO.symm x)
  rw [gO.apply_symm_apply] at this
  rw [this, inv_app]

end ArtinGaloisProofs.rk_cyc
