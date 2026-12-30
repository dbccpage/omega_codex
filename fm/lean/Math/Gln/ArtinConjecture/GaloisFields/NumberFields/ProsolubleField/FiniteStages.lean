import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.DiagonalEnumeration

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem hasLocalCharacterSolution_mono {F' Ω Ω' : Fld} {l : ℕ} {Z : Finset (Ideal Zb)} {χ : Ideal Zb → AbsGaloisRat → ZMod l} (h : Ω ≤ Ω')
    (hs : HasLocalCharacterSolution F' Ω l Z χ) : HasLocalCharacterSolution F' Ω' l Z χ := by
  obtain ⟨ψ, h1, ⟨F1, a, b, c, d⟩, h3, h4⟩ := hs
  exact ⟨ψ, h1, ⟨F1, a, b.trans h, c, d⟩, h3, h4⟩

def StepBAll : Prop := ∀ F W : Fld, FiniteDimensional ℚ F → FiniteDimensional ℚ W → F ≤ W → Stab F W → LocalCharacterStageStep F W

theorem omega_of_steps (hB : StepBAll) (hEB : ∀ F : Fld, FiniteDimensional ℚ F → LocalCharacterProblemEnumeration F) (hEA : FieldPairEnumeration) {p : ℕ} [Fact p.Prime] {d1 : I1}
    {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8)
    (hC : CExists d9) : ∃ Ω : Fld, OmegaP (p := p) d9.F (d9.K ⊔ d6.Mt) Ω := by
  classical
  obtain ⟨hfdF, hTF, -, -⟩ := F_facts d9
  have hW : FiniteDimensional ℚ (SqrtCompositumField d9) := W_fd d9
  have hFW := W_le d9
  have hSW := W_stab d9
  set F := d9.F with hF
  set W := SqrtCompositumField d9 with hWdef
  obtain ⟨n, hcop, hn⟩ := W_exp d9
  obtain ⟨c0, hc0⟩ := hC
  have hodd : Odd p := ⟨d3.b, d3.hb⟩
  obtain ⟨EA, hEA⟩ := hEA
  obtain ⟨EB, hEBv, hEBc⟩ := hEB F hfdF
  let T := Sum (Fld × Fld) LocalCharacterProblem
  let E : ℕ → T := fun k => if k % 2 = 0 then Sum.inl (EA (k / 2)) else Sum.inr (EB (k / 2))
  let act : T → Fld → Prop := fun t x => match t with
    | Sum.inl q => F ≤ q.1 ∧ FiniteDimensional ℚ q.1 ∧ q.1 ≤ x ∧ CycExt p q.1 q.2
    | Sum.inr b => b.Valid F ∧ b.F' ≤ x
  let sol : T → Fld → Prop := fun t x => match t with
    | Sum.inl q => q.2 ≤ x
    | Sum.inr b => HasLocalCharacterSolution b.F' x b.l b.Z b.χ
  have hact : ∀ t x y, x ≤ y → act t x → act t y := by
    intro t x y hxy h
    rcases t with q | b
    · exact ⟨h.1, h.2.1, h.2.2.1.trans hxy, h.2.2.2⟩
    · exact ⟨h.1, h.2.trans hxy⟩
  have hstep : ∀ x, FinAllowed F W x → ∀ k, act (E k) x → ∃ y, x ≤ y ∧ FinAllowed F W y ∧ sol (E k) y := by
    intro x hx k hk
    by_cases h2 : k % 2 = 0
    · simp only [E, if_pos h2] at hk ⊢
      obtain ⟨-, hfd', hle, hc⟩ := hk
      have := join_a hFW hSW hodd hcop hn hx hle hc
      exact ⟨_, le_sup_left, this.1, this.2⟩
    · simp only [E, if_neg h2] at hk ⊢
      exact hB F W hfdF hW hFW hSW x hx _ hk.1 hk.2
  have h0 : FinAllowed F W F :=
    ⟨⟨le_rfl, fun g hg x hx => by rw [mem_Gal.mp hg x hx]; exact hx, hTF, prosoluble_of_derived_le_gal 0 (Der_le _ 0),
      inf_eq_left.mpr hFW⟩, hfdF⟩
  obtain ⟨s, hs0, hmono, hA, hsol⟩ := exists_diagonal_enumeration_solving (FinAllowed F W) act sol E hact hstep F h0
  have hchain : IsChain (· ≤ ·) (Set.range s) := hmono.isChain_range
  have hΩ : Allowed F W (sSup (Set.range s)) :=
    Allowed_sSup hchain (by rintro _ ⟨i, rfl⟩; exact (hA i).1) ⟨0, rfl⟩
  have hle : ∀ i, s i ≤ sSup (Set.range s) := fun i => le_sSup ⟨i, rfl⟩
  have hfin : ∀ F' : Fld, F' ≤ sSup (Set.range s) → FiniteDimensional ℚ F' → ∃ i, F' ≤ s i := by
    intro F' h hfd
    rw [sSup_range] at h
    exact fin_le_of_directed hmono.directed_le F' h
  have hFK : F ≤ d9.K ⊔ d6.Mt := by
    rw [hF]; unfold I9.K Kf
    exact le_sup_of_le_left (le_sup_of_le_left (le_sup_right : d9.F ≤ d1.L ⊔ d2.k ⊔ d9.F))
  refine ⟨sSup (Set.range s), hΩ.1, hΩ.2.1, hΩ.2.2.1, ?_, ?_, ?_⟩
  · intro F1 _ hF1 hfd _
    exact exists_derived_le_gal_of_prosoluble hΩ.2.2.2.1 hF1
  · exact inf_KM_eq_base hodd hΩ.1 hΩ.2.1 hFW hSW hFK hΩ.2.2.2.2 d6.c (c_add d9) (c_ker d9) hc0.1
      (c_inv d9 hc0.1 hc0.2.2.2)
  · intro F' hF' hF'Ω hfd
    obtain ⟨i, hi⟩ := hfin F' hF'Ω hfd
    refine ⟨fun F'' hc => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hEA F' F'' hfd hc.2.1
      have hE : E (2 * k) = Sum.inl (F', F'') := by
        simp only [E, if_pos (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega, hk]
      have hact' : act (E (2 * k)) (s i) := by rw [hE]; exact ⟨hF', hfd, hi, hc⟩
      obtain ⟨m, hm⟩ := hsol i (2 * k) hact'
      rw [hE] at hm
      exact hm.trans (hle m)
    · intro l hl Z χ hZ hdist
      obtain ⟨k, hkF, hkS⟩ := hEBc ⟨F', l, Z, χ⟩ ⟨hF', hfd, hl, hZ, hdist⟩
      have hE : E (2 * k + 1) = Sum.inr (EB k) := by
        simp only [E, if_neg (show ¬ (2 * k + 1) % 2 = 0 by omega), show (2 * k + 1) / 2 = k by omega]
      have hact' : act (E (2 * k + 1)) (s i) := by
        rw [hE]; exact ⟨hEBv k, hkF ▸ hi⟩
      obtain ⟨m, hm⟩ := hsol i (2 * k + 1) hact'
      rw [hE] at hm
      exact hasLocalCharacterSolution_mono (hle m) (hkS _ hm)

theorem omega2_of_steps (hB : LemmaB1_1 → CharactersWithLocalConditions.Chebotarev → StepBAll) (hEB : ∀ F : Fld, FiniteDimensional ℚ F → LocalCharacterProblemEnumeration F)
    (hEA : FieldPairEnumeration) :
    ArtinGalois.BNodes5.Omega2 := by
  intro h1 h2 p _ d1 d2 d3 d4 d5 d6 d7 d8 hcl d9
  exact omega_of_steps (hB h1 h2) hEB hEA d9 (hcl d9).2

end ArtinGaloisProofs.b1_omega
