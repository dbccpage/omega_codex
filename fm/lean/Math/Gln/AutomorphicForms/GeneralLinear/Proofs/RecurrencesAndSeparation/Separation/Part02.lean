import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SeparationSecondPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M]

theorem cusp_character_pullback (aC : ProductsFromTransfers.St_aC) (ov : PlacesOverLevelProperties) (N₁ : ℕ) (S₁ : Finset (Pl K)) (SM : Finset (Pl M)) (κ : Pl K → ℂ) (h1 : OvN N₁ S₁) (hM : OvN N₁ SM)
    (g : K →ₐ[F] M) (hst : @StF K M _ _ _ _ g.toRingHom.toAlgebra) (hk : PowersAreUnramifiedCharacters κ) :
    satakeSystemTheory.Cusp SM (ch (fun u => κ (gU g u) ^ gF g u)) := by
  letI := g.toRingHom.toAlgebra
  exact aC K M S₁ SM κ (hst N₁ S₁ SM h1 hM) (ov.2.2.1 K M N₁ S₁ SM h1 hM) (by simpa using hk S₁ 1)

theorem plain (hpt : St_pt) (g : K →ₐ[F] M) (u : Pl M) (hu : HasResidueDegreeOne F u) : gF g u = 1 := by
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have := ((hpt F K).2.2.2 M u).2
  unfold HasResidueDegreeOne at hu
  rw [hu] at this
  exact Nat.dvd_one.1 (Dvd.intro_left _ this.symm)

theorem nz (a1 : ProductsFromTransfers.St_a1) (vd : EisensteinSums.VandermondeMomentUniqueness) (SM : Finset (Pl M)) (x : ShiftedCuspidalTerm SM) (u : Pl M) (hu : u ∉ SM) :
    ∃ i : ℕ+, fn x.1 (u, i) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨n, hn, hs⟩ := a1 M SM {x.1} x.2
  obtain ⟨hc, h0⟩ := hs u hu
  have := vd.2 (ev {x.1} u) 0 (by simpa using h0) fun j hj => by
    have := h ⟨j, hj⟩
    simpa [fn, ps] using this
  rw [this] at hc
  simp at hn hc
  omega

theorem main : ProductsFromTransfers.St_aC → ProductsFromTransfers.St_aT → ProductsFromTransfers.St_a1 → EisensteinSums.VandermondeMomentUniqueness → PlacesOverLevelProperties → St_pt → St_e2 := by
  intro aC aT a1 vd ov hpt F K M _ _ _ _ _ _ _ _ _ o N₁ S₁ SM κ h1 hM hst hk hκ
  have hR : ∀ g : K →ₐ[F] M, ∃ R : Equiv.Perm (ShiftedCuspidalTerm SM), ∀ x, ∀ p : PlaceExponentPair M, p.1 ∉ SM →
      fn (R x).1 p = (κ (gU g p.1) ^ gF g p.1) ^ (p.2 : ℕ) * fn x.1 p := fun g => by
    obtain ⟨-, -, R, hR⟩ := aT M SM _ (cusp_character_pullback aC ov N₁ S₁ SM κ h1 hM g (hst g) hk)
    exact ⟨R, fun x p hp => (hR x).2.2 p hp⟩
  choose R hR using hR
  have key : ∀ g x (p : DegreeOnePlacePairs F SM), fM F SM (R g x) p = κ (gU g p.1.1) ^ (p.1.2 : ℕ) * fM F SM x p := fun g x p => by
    show fn _ _ = _ * fn _ _
    rw [hR g x p.1 p.2.1, plain hpt g _ p.2.2, pow_one]
  have hT : ∀ g x, fM F SM ((R g * (R o)⁻¹) x) = xi SM κ o g * fM F SM x := fun g x => by
    obtain ⟨y, rfl⟩ := (R o).surjective x
    have : (R g * (R o)⁻¹) (R o y) = R g y := by simp
    rw [this]
    funext p
    rw [Pi.mul_apply, key, key]
    unfold xi
    have := pow_ne_zero (p.1.2 : ℕ) (hκ (gU o p.1.1))
    rw [div_pow]
    field_simp
  have hTn : ∀ g (n : ℕ) x, fM F SM (((R g * (R o)⁻¹) ^ n) x) = xi SM κ o g ^ n * fM F SM x := fun g n => by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hT, ih, pow_succ', mul_assoc]
  refine ⟨fun g => R g * (R o)⁻¹, hT, fun g h x n hn e u hu hp => ?_⟩
  obtain ⟨i, hi⟩ := nz a1 vd SM x u hu
  have e1 := congrFun ((hTn g n x).symm.trans ((congrArg (fM F SM) e).trans (hTn h n x))) ⟨(u, i), hu, hp⟩
  simp only [Pi.mul_apply, Pi.pow_apply] at e1
  have e2 := mul_right_cancel₀ (show fM F SM x ⟨(u, i), hu, hp⟩ ≠ 0 from hi) e1
  unfold xi at e2
  simp only at e2
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨(i : ℕ) * n, Nat.mul_pos i.pos hn, ?_⟩
  have ho := hκ (gU o u)
  have hh := hκ (gU h u)
  rw [pow_mul, div_pow, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hh))]
  rw [div_pow, div_pow, div_pow, div_pow] at e2
  exact (div_left_inj' (pow_ne_zero _ (pow_ne_zero _ ho))).1 e2

end GeneralLinearForms.Proofs₂.SeparationSecondPart
