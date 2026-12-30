import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.Truncation
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.CircleCohomologyDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem act_zero (z : Fl p) (c : ℕ) (g : Γ p) : act z c g 0 = 0 := by
  have := act_add z c g 0 0; rw [add_zero] at this
  simpa using this

theorem act_sub (z : Fl p) (c : ℕ) (g : Γ p) (x y : Circ p) : act z c g (x - y) = act z c g x - act z c g y := by
  have := act_add z c g (x - y) y; rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]

theorem cong_sub {z : Fl p} {c : ℕ} {x y x' y' : Circ p} (h : Cong z c x y) (h' : Cong z c x' y') :
    Cong z c (x - x') (y - y') := fun n => by
  have := dvd_sub (h n) (h' n); simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢; convert this using 1; ring

theorem mulX_sub (z : Fl p) (k : ℕ) (x y : Circ p) : circleMulXPow z k (x - y) = circleMulXPow z k x - circleMulXPow z k y := by
  have := mulX_add z k (x - y) y; rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]

theorem mulX_zero_right (z : Fl p) (k : ℕ) : circleMulXPow z k (0 : Circ p) = 0 := by
  ext n; simp [circleMulXPow_apply]

theorem cong_of_eq {z : Fl p} {c : ℕ} {x y : Circ p} (h : x = y) : Cong z c x y := h ▸ cong_refl z c x

def IsCoc (z : Fl p) (c : ℕ) (G : Subgroup (Γ p)) (F : Γ p → Circ p) : Prop :=
  ∀ g ∈ G, ∀ h ∈ G, Cong z c (F (g * h)) (F g + act z c g (F h))

theorem isCoc_shift {z : Fl p} (hz : IsZeta z) (hp3 : 3 ≤ p) {c : ℕ} {G : Subgroup (Γ p)} {y : Γ p → Circ p}
    (hy : IsCoc z c G y) (k : ℕ) (W : Circ p) :
    IsCoc z c G (fun g => circleMulXPow z k (y g) - (act z c g W - W)) := by
  intro g hg h hh
  have e : (circleMulXPow z k (y g) - (act z c g W - W)) + act z c g (circleMulXPow z k (y h) - (act z c h W - W)) =
      circleMulXPow z k (y g + act z c g (y h)) - (act z c g (act z c h W) - W) := by
    rw [act_sub, act_sub, act_mulX, mulX_add]; abel
  refine cong_trans ?_ (cong_of_eq e.symm)
  exact cong_sub (cong_mulX k (hy g hg h hh)) (cong_sub (act_mul hz hp3 c g h W) (cong_refl _ _ _))

theorem cong_act_zero {z : Fl p} {c : ℕ} (g : Γ p) {x : Circ p} (h : Cong z c x 0) : Cong z c (act z c g x) 0 := by
  have := cong_act g h; rwa [act_zero] at this

theorem add_cong_zero {z : Fl p} {c : ℕ} {x y : Circ p} (h : Cong z c y 0) : Cong z c (x + y) x := by
  have := cong_add (cong_refl z c x) h; rwa [add_zero] at this

theorem inv_of_vanish {z : Fl p} {c : ℕ} {G H : Subgroup (Γ p)} (hHG : H ≤ G)
    (hnorm : ∀ h ∈ H, ∀ g ∈ G, g⁻¹ * h * g ∈ H) {F : Γ p → Circ p} (hF : IsCoc z c G F)
    (h0 : ∀ h ∈ H, Cong z c (F h) 0) {g : Γ p} (hg : g ∈ G) : ∀ h ∈ H, Cong z c (act z c h (F g)) (F g) := by
  intro h hh
  have hgi : g⁻¹ * h * g ∈ H := hnorm h hh g hg
  have e : h * g = g * (g⁻¹ * h * g) := by group
  have t1 : Cong z c (F (h * g)) (act z c h (F g)) := by
    have := hF h (hHG hh) g hg
    refine cong_trans this ?_
    have := add_cong_zero (x := act z c h (F g)) (h0 h hh); rw [add_comm] at this; exact this
  have t2 : Cong z c (F (h * g)) (F g) := by
    rw [e]; exact cong_trans (hF g hg _ (hHG hgi)) (add_cong_zero (cong_act_zero g (h0 _ hgi)))
  exact cong_trans (cong_symm t1) t2

theorem gam_inv {z : Fl p} {c : ℕ} {G H : Subgroup (Γ p)} (hHG : H ≤ G)
    (hnorm : ∀ h ∈ H, ∀ g ∈ G, g⁻¹ * h * g ∈ H) (hcomm : ∀ g ∈ G, ∀ k ∈ G, k * g * k⁻¹ * g⁻¹ ∈ H)
    {F : Γ p → Circ p} (hF : IsCoc z c G F) (h0 : ∀ h ∈ H, Cong z c (F h) 0) {γ : Γ p} (hγ : γ ∈ G)
    (hFγ : Cong z c (F γ) 0) {g : Γ p} (hg : g ∈ G) : Cong z c (act z c γ (F g)) (F g) := by
  set n := γ * g * γ⁻¹ * g⁻¹ with hn
  have hnH : n ∈ H := hcomm g hg γ hγ
  have e : γ * g = n * (g * γ) := by rw [hn]; group
  have hgγ : g * γ ∈ G := G.mul_mem hg hγ
  have t1 : Cong z c (F (γ * g)) (act z c γ (F g)) := by
    refine cong_trans (hF γ hγ g hg) ?_
    have := add_cong_zero (x := act z c γ (F g)) hFγ; rw [add_comm] at this; exact this
  have t2 : Cong z c (F (g * γ)) (F g) := cong_trans (hF g hg γ hγ) (add_cong_zero (cong_act_zero g hFγ))
  have t3 : Cong z c (F (γ * g)) (F g) := by
    rw [e]
    refine cong_trans (hF n (hHG hnH) _ hgγ) ?_
    have a1 : Cong z c (F n + act z c n (F (g * γ))) (act z c n (F (g * γ))) := by
      have := add_cong_zero (x := act z c n (F (g * γ))) (h0 n hnH); rw [add_comm] at this; exact this
    exact cong_trans a1 (cong_trans (cong_act n t2) (inv_of_vanish hHG hnorm hF h0 hg n hnH))
  exact cong_trans (cong_symm t1) t3

end
end ArtinGaloisProofs.CircleCohomologyDescent
