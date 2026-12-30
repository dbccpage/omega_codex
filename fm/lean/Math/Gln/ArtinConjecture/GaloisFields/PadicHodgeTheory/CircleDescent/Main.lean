import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.KernelCokernel
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.CircleCohomologyDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conj_mem_Hof {G' : Subgroup (Γ p)} :
    ∀ h ∈ Hof p G', ∀ g ∈ G', g⁻¹ * h * g ∈ Hof p G' := by
  intro h hh g hg
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
  refine Subgroup.mem_inf.2 ⟨G'.mul_mem (G'.mul_mem (G'.inv_mem hg) h1) hg, ?_⟩
  have := (MonoidHom.normal_ker ((cyclotomicCharacter (Qp p) p).comp
    (MulSemiringAction.toRingAut (Γ p) (Qp p)))).conj_mem h h2 g⁻¹
  rwa [inv_inv] at this

theorem commutator_mem_Hof {G' : Subgroup (Γ p)} :
    ∀ g ∈ G', ∀ k ∈ G', k * g * k⁻¹ * g⁻¹ ∈ Hof p G' := by
  intro g hg k hk
  refine Subgroup.mem_inf.2 ⟨G'.mul_mem (G'.mul_mem (G'.mul_mem hk hg) (G'.inv_mem hk)) (G'.inv_mem hg), ?_⟩
  show _ ∈ MonoidHom.ker _
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_comm]

theorem desc_main (hp7 : 7 ≤ p) {z : Fl p} (hz : IsZeta z) {G' : Subgroup (Γ p)} (hN : G'.Normal)
    (hO : IsOpen (G' : Set (Γ p))) (hTr : @CircleCohomologyKilledByX p _) (hGap : @Gap178 p _) :
    ∃ G'' : Subgroup (Γ p), G'' ≤ G' ∧ G''.Normal ∧ IsOpen (G'' : Set (Γ p)) ∧ ∃ a : ℕ, ∀ c : ℕ,
      (∀ x, (∀ g ∈ G'', Cong z c (act z c g x) x) → Cong z c (circleMulXPow z a x) 0) ∧
      ∀ y : Γ p → Circ p,
        (∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀, Cong z c (y g) (y g₀)) →
        (∀ g ∈ G'', ∀ h ∈ G'', Cong z c (y (g * h)) (y g + act z c g (y h))) →
          ∃ w, ∀ g ∈ G'', Cong z c (circleMulXPow z a (y g)) (act z c g w - w) := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨m, γ, a, -, hγ, -, -, hgap⟩ := hGap z hz hp7 G' hN hO
  have hHG : Hof p G' ≤ G' := inf_le_left
  have hnorm := conj_mem_Hof (G' := G')
  have hcomm := commutator_mem_Hof (G' := G')
  refine ⟨G', le_rfl, hN, hO, 2 * a + 3, fun c => ⟨fun x hx => ?_, fun y hcont hcoc => ?_⟩⟩
  · have k := k0 hp7 hz hN hO hTr (hgap c).1 (fun h hh => hx h (hHG hh)) (hx γ hγ)
    have e : circleMulXPow z (2 * a + 3) x = circleMulXPow z (a + 2) (circleMulXPow z (a + 1) x) := by
      rw [mulX_mulX]; congr 1; ring
    rw [e]; have := cong_mulX (a + 2) k; rwa [mulX_zero_right] at this
  · obtain ⟨W, hW⟩ := k2 hp7 hz hN hO hTr hcont hcoc
    set F1 : Γ p → Circ p := fun g => circleMulXPow z 1 (y g) - (act z c g W - W) with hF1d
    have hF1 : IsCoc z c G' F1 := isCoc_shift hz hp3 hcoc 1 W
    have hF1H : ∀ h ∈ Hof p G', Cong z c (F1 h) 0 := fun h hh => by
      have := cong_sub (hW h hh) (cong_refl z c (act z c h W - W)); rwa [sub_self] at this
    have hyp158 := inv_of_vanish hHG hnorm hF1 hF1H hγ
    obtain ⟨D, hDinv, hD⟩ := k1 hp7 hz hN hO hTr (hgap c).2 hyp158
    set F2 : Γ p → Circ p := fun g => circleMulXPow z (a + 1) (F1 g) - (act z c g D - D) with hF2d
    have hF2 : IsCoc z c G' F2 := isCoc_shift hz hp3 hF1 (a + 1) D
    have hF2H : ∀ h ∈ Hof p G', Cong z c (F2 h) 0 := fun h hh => by
      have t1 := cong_mulX (a + 1) (hF1H h hh); rw [mulX_zero_right] at t1
      have t2 := cong_sub (hDinv h hh) (cong_refl z c D); rw [sub_self] at t2
      have := cong_sub t1 t2; rwa [sub_zero] at this
    have hF2γ : Cong z c (F2 γ) 0 := by
      have := cong_sub hD (cong_refl z c (act z c γ D - D)); rwa [sub_self] at this
    refine ⟨circleMulXPow z (2 * a + 2) W + circleMulXPow z (a + 1) D, fun g hg => ?_⟩
    have k := k0 hp7 hz hN hO hTr (hgap c).1 (inv_of_vanish hHG hnorm hF2 hF2H hg)
      (gam_inv hHG hnorm hcomm hF2 hF2H hγ hF2γ hg)
    have n1 : a + 1 + (a + 1 + 1) = 2 * a + 3 := by ring
    have n2 : a + 1 + (a + 1) = 2 * a + 2 := by ring
    have e : circleMulXPow z (a + 1) (F2 g) =
        circleMulXPow z (2 * a + 3) (y g) - (act z c g (circleMulXPow z (2 * a + 2) W + circleMulXPow z (a + 1) D) -
          (circleMulXPow z (2 * a + 2) W + circleMulXPow z (a + 1) D)) := by
      simp only [hF2d, hF1d, mulX_sub, mulX_mulX, act_add, act_mulX, n1, n2]
      abel
    rw [e] at k
    have := cong_add k (cong_refl z c (act z c g (circleMulXPow z (2 * a + 2) W + circleMulXPow z (a + 1) D) -
      (circleMulXPow z (2 * a + 2) W + circleMulXPow z (a + 1) D)))
    rwa [sub_add_cancel, zero_add] at this

end
end ArtinGaloisProofs.CircleCohomologyDescent

theorem ArtinGalois.CyclotomicTiltDescent.desc178_holds : ArtinGalois.CyclotomicTiltDescent.Desc178 := by
  unfold ArtinGalois.CyclotomicTiltDescent.Desc178
  intro hall q _ hq
  unfold ArtinGalois.FrobeniusAnnulusCircle.Circ178
  intro z hz G' hN hO
  exact ArtinGaloisProofs.CircleCohomologyDescent.desc_main hq hz hN hO (hall q).1 (hall q).2.2.1
