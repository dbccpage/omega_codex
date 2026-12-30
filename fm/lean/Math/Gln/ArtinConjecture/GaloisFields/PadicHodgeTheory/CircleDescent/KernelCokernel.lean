import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.Cocycles
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.CircleCohomologyDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem toHat_zero : toHat (0 : Circ p) = 0 := by funext n; simp [toHat]

theorem toHat_add (x y : Circ p) : toHat (x + y) = toHat x + toHat y := by funext n; simp [toHat]

theorem mem_kerEps_of_mem_inter {G' : Subgroup (Γ p)} {h : Γ p} (hh : h ∈ Hof p G') : h ∈ kerEps := (Subgroup.mem_inf.1 hh).2

theorem to_D (hp7 : 7 ≤ p) {z : Fl p} (hz : IsZeta z) {G' : Subgroup (Γ p)} (hN : G'.Normal)
    (hO : IsOpen (G' : Set (Γ p))) (hTr : @CircleCohomologyKilledByX p _) {c : ℕ} {x : Circ p}
    (hinv : ∀ h ∈ Hof p G', Cong z c (act z c h x) x) :
    ∃ d, InD z (Hof p G') d ∧ CongrModVarpiPow z c (completedCircleMulXPow z 1 (toHat x)) d := by
  have hp3 : 3 ≤ p := by omega
  refine (hTr z hz hp7 G' hN hO c).2 (toHat x) (isHat_toHat z x) fun h hh => ?_
  rw [← toHat_eq_completedCircleAction, ← act_ker hp3 z c (mem_kerEps_of_mem_inter hh)]
  exact completedCong_toHat_iff.2 (hinv h hh)

theorem k0 (hp7 : 7 ≤ p) {z : Fl p} (hz : IsZeta z) {G' : Subgroup (Γ p)} (hN : G'.Normal)
    (hO : IsOpen (G' : Set (Γ p))) (hTr : @CircleCohomologyKilledByX p _) {γ : Γ p} {a c : ℕ}
    (hker : ∀ f, InD z (Hof p G') f → CongrModVarpiPow z c (delta z c γ f) 0 → CongrModVarpiPow z c (completedCircleMulXPow z a f) 0)
    {x : Circ p} (hinv : ∀ h ∈ Hof p G', Cong z c (act z c h x) x) (hγx : Cong z c (act z c γ x) x) :
    Cong z c (circleMulXPow z (a + 1) x) 0 := by
  obtain ⟨d, hdD, hd⟩ := to_D hp7 hz hN hO hTr hinv
  have hδ : CongrModVarpiPow z c (delta z c γ d) 0 := by
    unfold delta
    have a1 : CongrModVarpiPow z c (twistedTruncatedAction z c γ d - d) (twistedTruncatedAction z c γ (completedCircleMulXPow z 1 (toHat x)) - completedCircleMulXPow z 1 (toHat x)) :=
      completedCong_sub (completedCong_act γ (completedCong_symm hd)) (completedCong_symm hd)
    have a2 : twistedTruncatedAction z c γ (completedCircleMulXPow z 1 (toHat x)) - completedCircleMulXPow z 1 (toHat x) = toHat (circleMulXPow z 1 (act z c γ x - x)) := by
      rw [← toHat_mulX_eq_completedCircleMulXPow, ← toHat_act, act_mulX, mulX_sub, toHat_sub]
    have a3 : Cong z c (circleMulXPow z 1 (act z c γ x - x)) 0 := by
      have := cong_mulX 1 (cong_sub hγx (cong_refl z c x)); rwa [sub_self, mulX_zero_right] at this
    rw [a2] at a1
    refine completedCong_trans a1 ?_
    rw [← toHat_zero]; exact completedCong_toHat_iff.2 a3
  have hk := hker d hdD hδ
  have e : toHat (circleMulXPow z (a + 1) x) = completedCircleMulXPow z a (completedCircleMulXPow z 1 (toHat x)) := by
    rw [completedCircleMulXPow_completedCircleMulXPow, ← toHat_mulX_eq_completedCircleMulXPow]
  have : CongrModVarpiPow z c (toHat (circleMulXPow z (a + 1) x)) (toHat 0) := by
    rw [e, toHat_zero]; exact completedCong_trans (congH_completedCircleMulXPow a hd) hk
  exact completedCong_toHat_iff.1 this

theorem k1 (hp7 : 7 ≤ p) {z : Fl p} (hz : IsZeta z) {G' : Subgroup (Γ p)} (hN : G'.Normal)
    (hO : IsOpen (G' : Set (Γ p))) (hTr : @CircleCohomologyKilledByX p _) {γ : Γ p} {a c : ℕ}
    (hcok : ∀ f, InD z (Hof p G') f → ∃ d, InD z (Hof p G') d ∧ CongrModVarpiPow z c (completedCircleMulXPow z a f) (delta z c γ d))
    {x : Circ p} (hinv : ∀ h ∈ Hof p G', Cong z c (act z c h x) x) :
    ∃ D : Circ p, (∀ h ∈ Hof p G', Cong z c (act z c h D) D) ∧
      Cong z c (circleMulXPow z (a + 1) x) (act z c γ D - D) := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨d, hdD, hd⟩ := to_D hp7 hz hN hO hTr hinv
  obtain ⟨d', hd'D, hd'⟩ := hcok d hdD
  obtain ⟨D, hD⟩ := trunc c hd'D.1
  refine ⟨D, fun h hh => ?_, ?_⟩
  · rw [act_ker hp3 z c (mem_kerEps_of_mem_inter hh), ← completedCong_toHat_iff, toHat_eq_completedCircleAction]
    have := congH_completedCircleAction (c := c) h hD
    rw [hd'D.2 h hh] at this
    exact completedCong_trans this (completedCong_symm hD)
  · rw [← completedCong_toHat_iff, toHat_sub, toHat_act]
    have e : toHat (circleMulXPow z (a + 1) x) = completedCircleMulXPow z a (completedCircleMulXPow z 1 (toHat x)) := by
      rw [completedCircleMulXPow_completedCircleMulXPow, ← toHat_mulX_eq_completedCircleMulXPow]
    rw [e]
    refine completedCong_trans (congH_completedCircleMulXPow a hd) (completedCong_trans hd' ?_)
    unfold delta
    exact completedCong_sub (completedCong_act γ (completedCong_symm hD)) (completedCong_symm hD)

theorem k2 (hp7 : 7 ≤ p) {z : Fl p} (hz : IsZeta z) {G' : Subgroup (Γ p)} (hN : G'.Normal)
    (hO : IsOpen (G' : Set (Γ p))) (hTr : @CircleCohomologyKilledByX p _) {c : ℕ} {y : Γ p → Circ p}
    (hcont : ∀ g₀ ∈ G', ∀ᶠ g in 𝓝[(G' : Set (Γ p))] g₀, Cong z c (y g) (y g₀))
    (hcoc : ∀ g ∈ G', ∀ h ∈ G', Cong z c (y (g * h)) (y g + act z c g (y h))) :
    ∃ W : Circ p, ∀ h ∈ Hof p G', Cong z c (circleMulXPow z 1 (y h)) (act z c h W - W) := by
  have hp3 : 3 ≤ p := by omega
  have hHG : Hof p G' ≤ G' := inf_le_left
  obtain ⟨w, hw, hwy⟩ := (hTr z hz hp7 G' hN hO c).1 (fun g => toHat (y g)) (fun g _ => isHat_toHat z _)
    (fun g₀ hg₀ => ((hcont g₀ (hHG hg₀)).filter_mono (nhdsWithin_mono _ (fun _ h => hHG h))).mono
      fun g hg => completedCong_toHat_iff.2 hg)
    (fun g hg h hh => by
      have := hcoc g (hHG hg) h (hHG hh)
      rw [act_ker hp3 z c (mem_kerEps_of_mem_inter hg)] at this
      rw [← toHat_eq_completedCircleAction, ← toHat_add]; exact completedCong_toHat_iff.2 this)
  obtain ⟨W, hW⟩ := trunc c hw
  refine ⟨W, fun h hh => ?_⟩
  rw [← completedCong_toHat_iff, toHat_mulX_eq_completedCircleMulXPow, toHat_sub, act_ker hp3 z c (mem_kerEps_of_mem_inter hh), toHat_eq_completedCircleAction]
  exact completedCong_trans (hwy h hh) (completedCong_sub (congH_completedCircleAction h (completedCong_symm hW)) (completedCong_symm hW))

end
end ArtinGaloisProofs.CircleCohomologyDescent
