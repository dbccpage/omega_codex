import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.FrobeniusInverse
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Polynomial
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPrimesFrobenius

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem K_Fn (d11 : ReflectionTowerDatum d10) (n : ℕ) : d9.K ≤ d11.Fn n :=
  (le_sup_left.trans le_sup_left).trans (d11.big n)

theorem g_K (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) {x : Qb} (hx : x ∈ d9.K ⊔ d10.Ω) : g x = x :=
  ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.1 (d11.refl g hg).1.2.1 x hx

theorem cl1 (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (n : ℕ) :
    ∀ h ∈ DecompositionGroupAt (d11.q g n) ⊓ Gal d9.F, ∀ x ∈ d9.K, h x = x := fun _ hh x hx =>
  dec_fix d11 hg n hh (K_Fn d11 n hx) (g_K d11 hg ((le_sup_left : d9.K ≤ d9.K ⊔ d10.Ω) hx))

theorem tower_le {p' : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld} (h : Tower p' T T' Fs F0 m t) :
    F0 ≤ t m := by
  obtain ⟨h0, hs⟩ := h
  have key : ∀ i ≤ m, F0 ≤ t i := by
    intro i
    induction i with
    | zero => intro _; rw [h0]
    | succ i ih => intro hi; exact (ih (by omega)).trans (hs i (by omega)).1.1
  exact key m le_rfl

theorem frakK_le_K : d7.kk ≤ d9.K := by
  have hF : d7.frakKPlus ≤ d9.F := le_sup_left.trans (tower_le d9.tower)
  have hK : d9.K = d1.L ⊔ d2.k ⊔ d9.F ⊔ cyc p := rfl
  have hkk : d7.kk = d2.k ⊔ d7.frakKPlus := rfl
  rw [hK, hkk]
  exact sup_le (le_sup_right.trans (le_sup_left.trans le_sup_left)) (hF.trans (le_sup_right.trans le_sup_left))

theorem cl3 (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (n : ℕ) :
    ∀ f, IsFrob d9.F (d11.q g n) f → ∀ i, ‖((d8.r0 f⁻¹).val.charpoly -
      (X - 1) ^ (d3.b + 1) * (X + 1) ^ d3.b).coeff i‖ < 1 := by
  intro f hf i
  have hK : ∀ x ∈ d9.K, f⁻¹ x = x := fun x hx =>
    (frob_inv d11 hg n hf (K_Fn d11 n hx)).trans (g_K d11 hg ((le_sup_left : d9.K ≤ d9.K ⊔ d10.Ω) hx))
  have hkk : f⁻¹ ∈ Gal d7.kk := ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.2 fun x hx => hK x (frakK_le_K hx)
  have h := (ArtinGalois.BNodes.seedRed_holds p d1 d2 d3 d4 d5 d6 d7 d8 f⁻¹ hkk i).2
  have hs : sq (d2.l1 : ℚ) ∈ d11.Fn n :=
    ((le_sup_right.trans le_sup_left).trans (d11.big n)) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hω : d2.ω f⁻¹ = -1 := by
    have e := frob_inv d11 hg n hf hs
    have hg' := (d11.refl g hg).1.2.2
    unfold I2.ω quad at hg' ⊢
    rw [e]; exact hg'
  have e2 : (X - C (((d2.ω f⁻¹ : ℤ)) : Ql p)) = (X + 1 : (Ql p)[X]) := by
    rw [hω]; simp
  unfold I3.residualCharpoly at h
  rwa [e2] at h

end ArtinGaloisProofs.AuxiliaryPrimesFrobenius
