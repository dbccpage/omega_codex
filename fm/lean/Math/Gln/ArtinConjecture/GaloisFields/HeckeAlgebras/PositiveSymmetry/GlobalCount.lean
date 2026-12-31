import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.LocalCount
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry
open ArtinGaloisProofs.DoubleCosetLeftReps

section glob
variable {G H : Type} [Group G] [Group H] (φ : G →* H) (ℓ : H →* G) (U : Subgroup G) (J : Subgroup H)

def rr (z : G) : G := (ℓ (φ z))⁻¹ * z

structure GlobHyp : Prop where
  sec : ∀ a, φ (ℓ a) = a
  comm : ∀ a z, φ z = 1 → ℓ a * z = z * ℓ a
  locU : ∀ a, ℓ a ∈ U ↔ a ∈ J
  atJ : ∀ u ∈ U, φ u ∈ J

variable {φ ℓ U J}
variable (hg : GlobHyp φ ℓ U J)
include hg

lemma map_rr_eq_one (z : G) : φ (rr φ ℓ z) = 1 := by
  unfold rr; rw [map_mul, map_inv, hg.sec, inv_mul_cancel]

lemma awayPart_mul (z1 z2 : G) : rr φ ℓ (z1 * z2) = rr φ ℓ z1 * rr φ ℓ z2 := by
  unfold rr
  have hc := hg.comm (φ z2)⁻¹ _ (map_rr_eq_one hg z1)
  unfold rr at hc
  rw [map_inv] at hc
  rw [map_mul, map_mul, mul_inv_rev]
  calc (ℓ (φ z2))⁻¹ * (ℓ (φ z1))⁻¹ * (z1 * z2) = ((ℓ (φ z2))⁻¹ * ((ℓ (φ z1))⁻¹ * z1)) * z2 := by group
    _ = ((ℓ (φ z1))⁻¹ * z1 * (ℓ (φ z2))⁻¹) * z2 := by rw [hc]
    _ = _ := by group

lemma awayPart_inv (z : G) : rr φ ℓ z⁻¹ = (rr φ ℓ z)⁻¹ := by
  have h := awayPart_mul hg z z⁻¹
  rw [mul_inv_cancel] at h
  have h1 : rr φ ℓ 1 = 1 := by unfold rr; simp
  rw [h1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma awayPart_section_eq_one (a : H) : rr φ ℓ (ℓ a) = 1 := by unfold rr; rw [hg.sec, inv_mul_cancel]

lemma memU (z : G) : z ∈ U ↔ φ z ∈ J ∧ rr φ ℓ z ∈ U := by
  constructor
  · intro h
    exact ⟨hg.atJ z h, U.mul_mem (U.inv_mem ((hg.locU _).2 (hg.atJ z h))) h⟩
  · rintro ⟨h1, h2⟩
    have e : z = ℓ (φ z) * rr φ ℓ z := by unfold rr; group
    rw [e]; exact U.mul_mem ((hg.locU _).2 h1) h2

lemma doubleCoset_iff_local_and_awayPart_mem (l : H) (z : G) : InDoubleCoset₂ U (ℓ l) z ↔ InDoubleCoset₂ J l (φ z) ∧ rr φ ℓ z ∈ U := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨φ a, hg.atJ a ha, φ b, hg.atJ b hb, by rw [map_mul, map_mul, hg.sec]⟩, ?_⟩
    rw [awayPart_mul hg, awayPart_mul hg, awayPart_section_eq_one hg, mul_one]
    exact U.mul_mem ((memU hg a).1 ha).2 ((memU hg b).1 hb).2
  · rintro ⟨⟨j1, hj1, j2, hj2, e⟩, h2⟩
    have ez : z = ℓ j1 * ℓ l * (ℓ j2 * rr φ ℓ z) := by
      have : z = ℓ (φ z) * rr φ ℓ z := by unfold rr; group
      calc z = ℓ (φ z) * rr φ ℓ z := this
        _ = _ := by rw [e, map_mul, map_mul]; group
    exact ⟨ℓ j1, (hg.locU _).2 hj1, _, U.mul_mem ((hg.locU _).2 hj2) h2, ez⟩


lemma rr_mem_of_DC {x : G} {t : H} (hx : InDoubleCoset₂ U (ℓ t) x) : rr φ ℓ x ∈ U := ((doubleCoset_iff_local_and_awayPart_mem hg t x).1 hx).2

lemma reps_loc {t : H} {Rs : Finset G} (hR : IsDoubleCosetLeftReps U (ℓ t) Rs) :
    IsDoubleCosetLeftReps J t (Rs.image φ) ∧ Set.InjOn φ Rs := by
  have inj : Set.InjOn φ Rs := by
    intro x1 h1 x2 h2 he
    refine (IsDoubleCosetLeftReps.uniq hR h1 h2 ?_).symm
    refine (memU hg _).2 ⟨?_, ?_⟩
    · rw [map_mul, map_inv, he, inv_mul_cancel]; exact J.one_mem
    · rw [awayPart_mul hg, awayPart_inv hg]
      exact U.mul_mem (U.inv_mem (rr_mem_of_DC hg (hR.1 x2 h2))) (rr_mem_of_DC hg (hR.1 x1 h1))
  refine ⟨⟨?_, ?_⟩, inj⟩
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    exact ((doubleCoset_iff_local_and_awayPart_mem hg t x).1 (hR.1 x hx)).1
  · intro y hy
    have hY : InDoubleCoset₂ U (ℓ t) (ℓ y) := (doubleCoset_iff_local_and_awayPart_mem hg t _).2 ⟨by rwa [hg.sec], by rw [awayPart_section_eq_one hg]; exact U.one_mem⟩
    have back : ∀ x ∈ Rs, (φ x)⁻¹ * y ∈ J → x⁻¹ * ℓ y ∈ U := by
      intro x hx h
      refine (memU hg _).2 ⟨?_, ?_⟩
      · rwa [map_mul, map_inv, hg.sec]
      · rw [awayPart_mul hg, awayPart_inv hg, awayPart_section_eq_one hg, mul_one]
        exact U.inv_mem (rr_mem_of_DC hg (hR.1 x hx))
    obtain ⟨x, ⟨hx, hxU⟩, huniq⟩ := hR.2 _ hY
    refine ⟨φ x, ⟨Finset.mem_image_of_mem _ hx, ?_⟩, ?_⟩
    · have := hg.atJ _ hxU
      rwa [map_mul, map_inv, hg.sec] at this
    · rintro b ⟨hb, hb'⟩
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hb
      rw [huniq x1 ⟨hx1, back x1 hx1 hb'⟩]

lemma cnt_glob {t t' : H} {Rs : Finset G} (hR : IsDoubleCosetLeftReps U (ℓ t) Rs) (g : G) :
    cnt U Rs (ℓ t') g = if rr φ ℓ g ∈ U then cnt J (Rs.image φ) t' (φ g) else 0 := by
  unfold cnt
  have e : ∀ x ∈ Rs, InDoubleCoset₂ U (ℓ t') (x⁻¹ * g) ↔ InDoubleCoset₂ J t' ((φ x)⁻¹ * φ g) ∧ rr φ ℓ g ∈ U := by
    intro x hx
    rw [doubleCoset_iff_local_and_awayPart_mem hg, map_mul, map_inv, awayPart_mul hg, awayPart_inv hg]
    have hr := rr_mem_of_DC hg (hR.1 x hx)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := U.mul_mem hr h2
      rwa [mul_inv_cancel_left] at this
    · rintro ⟨h1, h2⟩
      exact ⟨h1, U.mul_mem (U.inv_mem hr) h2⟩
  rw [Finset.filter_congr e]
  split_ifs with hgU
  · simp only [hgU, and_true]
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    exact (reps_loc hg hR).2.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  · simp [hgU]

theorem glob_sym {t t' : H} {Rs Rs' : Finset G} (hR : IsDoubleCosetLeftReps U (ℓ t) Rs) (hR' : IsDoubleCosetLeftReps U (ℓ t') Rs')
    (hloc : ∀ Rl Rl' : Finset H, IsDoubleCosetLeftReps J t Rl → IsDoubleCosetLeftReps J t' Rl' → ∀ h, cnt J Rl t' h = cnt J Rl' t h) (g : G) :
    ((Rs ×ˢ Rs').filter fun q => (q.1 * q.2)⁻¹ * g ∈ U).card =
      ((Rs' ×ˢ Rs).filter fun q => (q.1 * q.2)⁻¹ * g ∈ U).card := by
  rw [cnt_R hR', cnt_R hR, cnt_glob hg hR, cnt_glob hg hR']
  split_ifs
  · exact hloc _ _ (reps_loc hg hR).1 (reps_loc hg hR').1 _
  · rfl

end glob
end ArtinGaloisProofs.PositiveMonoidSymmetry
