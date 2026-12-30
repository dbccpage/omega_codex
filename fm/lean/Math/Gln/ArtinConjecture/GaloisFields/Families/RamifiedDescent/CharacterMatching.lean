import Gln.ArtinConjecture.GaloisFields.Families.RamifiedDescent.InertiaSurjection
import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option linter.all false
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalEulerProductInertia
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine Ql)
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.TotallyRamifiedTowerDescent (img img_spec weilToGaloisHom)

theorem prod_filter_map {α β : Type} [CommMonoid β] {n : ℕ} {c c' : Fin n → α}
    (h : Finset.univ.val.map c = Finset.univ.val.map c') (p : α → Prop) (G : α → β) :
    ∏ j ∈ Finset.univ.filter (fun j => p (c j)), G (c j) = ∏ j ∈ Finset.univ.filter (fun j => p (c' j)), G (c' j) := by
  rw [Finset.prod_filter, Finset.prod_filter]
  have e : ∀ d : Fin n → α, ∏ j, (if p (d j) then G (d j) else 1) =
      ((Finset.univ.val.map d).map fun a => if p a then G a else 1).prod := by
    intro d
    rw [Multiset.map_map]
    rfl
  rw [e c, e c', h]

theorem chv_apply_coe_eq {K : Fld} (η : Gal K →* ℂˣ) (g : Gal K) : galoisCharacterValue η g.1 = η g := by
  rw [galoisCharacterValue, dif_pos g.2]

theorem fin_prod {ι M : Type} [CommMonoid M] [DecidableEq ι] {n : ℕ} (P : ι → M) (ηk : Fin n → ι) (G : Fin n → M)
    (h : ∀ η, P η = ∏ k ∈ Finset.univ.filter (fun k => ηk k = η), G k) : ∏ᶠ η, P η = ∏ k, G k := by
  have hsub : Function.mulSupport P ⊆ (Finset.univ.image ηk : Set ι) := by
    intro η hη
    rw [Function.mem_mulSupport, h η] at hη
    obtain ⟨k, hk, -⟩ := Finset.exists_ne_one_of_prod_ne_one hη
    rw [Finset.mem_filter] at hk
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk.2⟩)
  rw [finprod_eq_prod_of_mulSupport_subset P hsub]
  exact (Finset.prod_congr rfl fun η _ => h η).trans
    (Finset.prod_fiberwise_of_maps_to (fun k _ => Finset.mem_image_of_mem ηk (Finset.mem_univ k)) _)

variable {K K' : Fld} [NumberField K] {v : RamanujanSelberg.Pl K}

theorem matchη {n : ℕ} {i0 : Qb →+* (lf v).Kb} (hi0 : RegularReciprocity.St.Over v i0) (c : Fin n → (lf v).W → ℂ)
    (θ : Fin n → (Gal K →* ℂˣ)) (hθ1 : ∀ k (g : Gal K), g.1 ∈ Gal K' → θ k g = 1)
    (hθ2 : ∀ k u s, deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i0 u s → c k u = galoisCharacterValue (θ k) s)
    (hsur : ∀ s ∈ Gal K, ∃ u, deg u = 0 ∧ (img hi0 u).1⁻¹ * s ∈ Gal K') :
    ∃ ηk : Fin n → ArtinGalois.Fam.TwistedEulerPolynomials₂.ChK K K', ∀ η k,
      (∀ (u : (lf v).W) (g' : AbsGaloisRat), deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i0 u g' → c k u * galoisCharacterValue η.1 g' = 1) ↔ ηk k = η := by
  refine ⟨fun k => ⟨(θ k)⁻¹, fun g hg => by rw [MonoidHom.inv_apply, hθ1 k g hg, inv_one]⟩,
    fun η k => ⟨fun hpr => ?_, ?_⟩⟩
  · refine Subtype.ext (MonoidHom.ext fun g => ?_)
    obtain ⟨u, hu, hus⟩ := hsur g.1 g.2
    have e1 := hpr u (img hi0 u).1 hu (img_spec hi0 u)
    rw [hθ2 k u _ hu (img_spec hi0 u), chv_apply_coe_eq, chv_apply_coe_eq] at e1
    have e2 : η.1 (img hi0 u) = (θ k (img hi0 u))⁻¹ :=
      eq_inv_of_mul_eq_one_right (Units.ext (by rw [Units.val_mul, e1, Units.val_one]))
    have ht : ((img hi0 u)⁻¹ * g).1 ∈ Gal K' := by simpa using hus
    have hgt : g = img hi0 u * ((img hi0 u)⁻¹ * g) := by group
    have eη : η.1 g = η.1 (img hi0 u) := by
      conv_lhs => rw [hgt]
      rw [map_mul, η.2 _ ht, mul_one]
    have eθ : θ k g = θ k (img hi0 u) := by
      conv_lhs => rw [hgt]
      rw [map_mul, hθ1 k _ ht, mul_one]
    show (θ k)⁻¹ g = η.1 g
    rw [MonoidHom.inv_apply, eθ, eη, e2]
  · rintro rfl u g' hu hg'
    rw [ArtinGaloisProofs.e_loc3.img_uniq hg' (img_spec hi0 u), hθ2 k u _ hu (img_spec hi0 u), chv_apply_coe_eq, chv_apply_coe_eq]
    show ((θ k (img hi0 u) : ℂˣ) : ℂ) * (((θ k)⁻¹ (img hi0 u) : ℂˣ) : ℂ) = 1
    rw [MonoidHom.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem eul_eq {B : Base} {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (η : ArtinGalois.Fam.TwistedEulerPolynomials₂.ChK K K') {Pη : (Ql B.p)[X]}
    (hE : EulTw B v φ η.1 Pη) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {V : WD (lf v) n}
    (hV : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V) {U0 : Fin n → WD (lf v) 1} (hU0 : WD.IsSum U0 0 V) {i0 : Qb →+* (lf v).Kb}
    (hi0 : RegularReciprocity.St.Over v i0) {Φ : (lf v).W} (hΦ : deg Φ = -1) {g : Gal K} (hg : RegularReciprocity.St.IsWeilGroupImage i0 Φ g.1)
    (hgK : g.1 ∈ Gal K') (ηk : Fin n → ArtinGalois.Fam.TwistedEulerPolynomials₂.ChK K K')
    (hA : ∀ k, (∀ (u : (lf v).W) (g' : AbsGaloisRat), deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i0 u g' → (U0 k).ρ u 0 0 * galoisCharacterValue η.1 g' = 1) ↔
      ηk k = η) :
    Pη = ∏ k ∈ Finset.univ.filter (fun k => ηk k = η), (1 - C (B.iC.symm ((U0 k).ρ Φ 0 0)) * X) := by
  unfold EulTw at hE
  obtain ⟨Uη, hUη, hPe⟩ := hE ar ε r hL V hV
  have h2 := hPe i0 Φ g.1 hi0 hΦ hg
  have hchv : galoisCharacterValue η.1 g.1 = 1 := by rw [chv_apply_coe_eq, η.2 _ hgK, Units.val_one]
  simp only [hchv, mul_one] at h2
  refine h2.trans ?_
  let pr : ((lf v).W → ℂ) → Prop := fun χ =>
    ∀ (u : (lf v).W) (g' : AbsGaloisRat), deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i0 u g' → χ u * galoisCharacterValue η.1 g' = 1
  have h3 := prod_filter_map (chars_eq hUη hU0) pr (fun χ => 1 - C (B.iC.symm (χ Φ)) * X)
  have h4 : ∏ j ∈ Finset.univ.filter (fun j => pr (fun u => (U0 j).ρ u 0 0)), (1 - C (B.iC.symm ((U0 j).ρ Φ 0 0)) * X)
      = ∏ k ∈ Finset.univ.filter (fun k => ηk k = η), (1 - C (B.iC.symm ((U0 k).ρ Φ 0 0)) * X) :=
    Finset.prod_congr (Finset.filter_congr fun k _ => hA k) fun _ _ => rfl
  refine Eq.trans ?_ (h3.trans h4)
  exact Finset.prod_congr (Finset.filter_congr fun k _ => Iff.rfl) fun _ _ => rfl

end ArtinGaloisProofs.LocalEulerProductInertia
