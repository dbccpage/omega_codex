import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.QuadraticCompositum
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.LargeCoefficientField
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem isLift_mono {n : ℕ} {A : Type} [CommRing A] {δ s : Qb} {F F' : Fld} (h : F ≤ F') {r : AbsGaloisRat → GL (Fin n) A}
    (hr : IsLift δ s F r) : IsLift δ s F' r := by
  have hG := gal_anti h
  refine ⟨fun a ha b hb => hr.hom a (hG ha) b (hG hb), fun N => ?_, fun g hg => hr.red g (hG hg)⟩
  obtain ⟨U, hU, hUg⟩ := hr.cont N
  exact ⟨U, hU, fun g hg hgH => hUg g hg (hG hgH)⟩

theorem iso_mono {n : ℕ} {A : Type} [CommRing A] {H H' : Subgroup AbsGaloisRat} (h : H' ≤ H) {r r' : AbsGaloisRat → GL (Fin n) A}
    (hr : AutomorphyLiftingStatement.Iso H r r') : AutomorphyLiftingStatement.Iso H' r r' := by
  obtain ⟨X, hX⟩ := hr; exact ⟨X, fun g hg => hX g (h hg)⟩

theorem galOver_step {p' : ℕ} {T T' : Finset ℕ} {Fs F F' : Fld} (h : Step p' T T' Fs F F') : CharactersWithLocalConditions.GalOver F F' := by
  refine ⟨h.1.1, fun g hg k hk => mem_gal.2 fun x hx => ?_⟩
  have h1 : g⁻¹ x ∈ F' := h.1.2.2.2.2.2.1 g⁻¹ (inv_mem hg) x hx
  have h2 : k (g⁻¹ x) = g⁻¹ x := mem_gal.1 hk _ h1
  simp only [AlgEquiv.mul_apply, h2]
  exact AlgEquiv.apply_symm_apply g x

theorem projs_tower (hPF : ProjFacts) {δ s : Qb} {T T' : Finset ℕ} {Fs F : Fld} {m : ℕ} {t : ℕ → Fld}
    (h7 : 7 ≤ p) (ht : Tower p T T' Fs F m t) (hok : ∀ i ≤ m, Ok δ s (t i)) {E : LocalLiftingRing.Cf p}
    (fd : FiniteDimensional ℚ_[p] E) {r : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)} (hr : IsLift δ s F r) :
    ∀ i ≤ m, InvolutionProjectors (Gal (kF δ (t i))) r = InvolutionProjectors (Gal (kF δ F)) r := by
  have hcpl := ArtinGaloisProofs.InitialLiftForm.isComplete_coefficientRing E fd
  intro i
  induction i with
  | zero => intro _; rw [ht.1]
  | succ i ih =>
    intro hi
    have hs := ht.2 i (by omega)
    have hri : IsLift δ s (t i) r := isLift_mono (by rw [← ht.1]; exact tower_mono ht i (by omega) |>.trans' (by rw [ht.1])) hr
    have := (hPF p δ s (t i) (LocalLiftingRing.OE E) r h7 (hok i (by omega)) hcpl hri).2.2 (t (i + 1)) (t (i + 1)) hs.1.1 le_rfl
      (galOver_step hs) (hok (i + 1) hi)
    have e1 : InvolutionProjectors (Gal (kF δ (t (i + 1)))) r = InvolutionProjectors (Gal (kF δ (t i))) r := this
    rw [e1, ih (by omega)]

theorem tower_le {p' : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld}
    (h : Tower p' T T' Fs F0 m t) {i : ℕ} : ∀ j, i ≤ j → j ≤ m → t i ≤ t j := by
  intro j
  induction j with
  | zero => intro hij _; rw [show i = 0 by omega]
  | succ j ih =>
    intro hij hj
    rcases Nat.eq_or_lt_of_le hij with e | e
    · rw [e]
    · exact (ih (by omega) (by omega)).trans (h.2 j (by omega)).1.1

theorem admissible_tower_step (d9 : I9 d8) (hc : d9.Claims) (m' : ℕ) (t' : ℕ → Fld)
    (ht : Tower p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F) d9.F m' t')
    (hok : Ok (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) (up d9 hc m' t' ht).F) :
    ∀ i ≤ m', Ok (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) (t' i) := by
  intro i hi
  have hF : TotReal (t' i) ∧ FiniteDimensional ℚ (t' i) := by
    rcases i with _ | i
    · rw [ht.1]; exact ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9
    · have h := (ht.2 i (by omega)).1; exact ⟨h.2.2.2.1, h.2.1⟩
  refine ⟨ArtinGaloisProofs.ImageUnderFieldExtension.totallyReal_of_totReal hF.2 hF.1, hok.im, hok.re, fun hs => hok.out ?_⟩
  rw [up_F]; exact tower_le ht m' hi le_rfl hs

theorem lifts_up (hPF : ProjFacts) (d9 : I9 d8) (hc : d9.Claims) (m' : ℕ) (t' : ℕ → Fld)
    (ht : Tower p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F) d9.F m' t')
    (hok : Ok (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) (up d9 hc m' t' ht).F)
    {E : LocalLiftingRing.Cf p} {r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)} (hL : Lifts d9 E r₀ r₁) :
    Lifts (up d9 hc m' t' ht) E r₀ r₁ := by
  have hle : d9.F ≤ (up d9 hc m' t' ht).F := le_up_F d9 hc m' t' ht
  have hG : Gal (d2.k ⊔ (up d9 hc m' t' ht).F) ≤ Gal (d2.k ⊔ d9.F) := gal_anti (sup_le_sup_left hle _)
  have e0 : d2.k ⊔ (up d9 hc m' t' ht).F = kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (t' m') := by
    rw [k_sup (realSubfield_le_field _), up_F]
  have e1 : d2.k ⊔ d9.F = kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F := k_sup (realSubfield_le_field _)
  have hs : ∀ {r : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)}, IsLift (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F r →
      SpansE (Gal (d2.k ⊔ d9.F)) r → SpansE (Gal (d2.k ⊔ (up d9 hc m' t' ht).F)) r := by
    intro r hr h0
    have := projs_tower hPF d3.ge7 ht (admissible_tower_step d9 hc m' t' ht hok) hL.fd hr m' le_rfl
    unfold SpansE at h0 ⊢
    rw [e0, this, ← e1]; exact h0
  exact ⟨hL.fd, isLift_mono hle hL.l0, isLift_mono hle hL.l1, iso_mono hG hL.i0,
    by obtain ⟨h, hi⟩ := hL.i1; exact ⟨h, iso_mono hG hi⟩, hs hL.l0 hL.s0, hs hL.l1 hL.s1⟩

end ArtinGaloisProofs.B3pre2
