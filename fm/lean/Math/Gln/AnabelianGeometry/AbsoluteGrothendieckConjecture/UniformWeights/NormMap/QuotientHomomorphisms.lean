import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.RootOfUnity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F Γ : Type} [Group F] [TopologicalSpace F] [Group Γ] [TopologicalSpace Γ]

def nr_ab {G : Type} [Group G] {g : ℕ} (a b : Fin g → (⊤ : Subgroup G)) (j : Fin (g + g)) : G :=
  ((Fin.append a b : Fin (g + g) → (⊤ : Subgroup G)) j : G)

theorem nr_ab_left {G : Type} [Group G] {g : ℕ} (a b : Fin g → (⊤ : Subgroup G)) (i : Fin g) :
    nr_ab a b (Fin.castAdd g i) = a i := by
  rw [nr_ab, Fin.append_left]

theorem nr_ab_right {G : Type} [Group G] {g : ℕ} (a b : Fin g → (⊤ : Subgroup G)) (i : Fin g) :
    nr_ab a b (Fin.natAdd g i) = b i := by
  rw [nr_ab, Fin.append_right]

open Classical in
def nr_up {W : Subgroup F} (π : W →* Γ) (lam : Γ → ℤ_[p]) : F → ℤ_[p] :=
  fun y => if h : y ∈ W then lam (π ⟨y, h⟩) else 0

theorem nr_up_apply {W : Subgroup F} (π : W →* Γ) (lam : Γ → ℤ_[p]) (w : W) :
    nr_up p π lam w = lam (π w) := by
  simp [nr_up]

theorem nr_top_cont {lam : Γ → ℤ_[p]} (hl : IsHom p ⊤ lam) : Continuous lam := by
  have := hl.1
  rw [Subgroup.coe_top, continuousOn_univ] at this
  exact this

theorem nr_up_hom {W N : Subgroup F} {π : W →* Γ} (hQ : Quo W N π) (hNW : N ≤ W)
    {lam : Γ → ℤ_[p]} (hl : IsHom p ⊤ lam) : IsContinuousHomKilling p W N (nr_up p π lam) := by
  refine ⟨⟨?_, fun y hy z hz => ?_⟩, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (W : Set F).domRestrict (nr_up p π lam) = fun w : W => lam (π w) := by
      funext w; exact nr_up_apply p π lam w
    rw [this]
    exact (nr_top_cont p hl).comp hQ.1
  · have e1 := nr_up_apply p π lam ⟨y * z, W.mul_mem hy hz⟩
    have e2 := nr_up_apply p π lam ⟨y, hy⟩
    have e3 := nr_up_apply p π lam ⟨z, hz⟩
    simp only at e1 e2 e3
    rw [e1, e2, e3]
    have : (⟨y * z, W.mul_mem hy hz⟩ : W) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
    rw [this, map_mul]
    exact hl.2 _ trivial _ trivial
  · have e1 := nr_up_apply p π lam ⟨y, hNW hy⟩
    simp only at e1
    rw [e1, (hQ.2.2 ⟨y, hNW hy⟩).mpr hy]
    have := hl.2 1 trivial 1 trivial
    simpa using this

theorem nr_down {W N : Subgroup F} {π : W →* Γ} (hQ : Quo W N π) [CompactSpace W] [T2Space Γ]
    {l : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) :
    ∃ lam : Γ → ℤ_[p], IsHom p ⊤ lam ∧ ∀ w : W, l w = lam (π w) := by
  set s := Function.surjInv hQ.2.1 with hs
  have hsp : ∀ γ, π (s γ) = γ := Function.surjInv_eq hQ.2.1
  have key : ∀ w : W, l w = l (s (π w)) := by
    intro w
    have h1 : π ((s (π w))⁻¹ * w) = 1 := by rw [map_mul, map_inv, hsp, inv_mul_cancel]
    have h2 := (hQ.2.2 _).mp h1
    have h3 := hl.2 _ h2
    have h4 := hl.1.2 _ (s (π w)).2 _ ((s (π w))⁻¹ * w).2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] at h4
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h3
    rw [h4, h3, add_zero]
  refine ⟨fun γ => l (s γ), ⟨?_, fun y _ z _ => ?_⟩, key⟩
  · have hc : Continuous ((fun γ => l (s γ)) ∘ π) := by
      have : ((fun γ => l (s γ)) ∘ π) = fun w : W => l w := by
        funext w; exact (key w).symm
      rw [this]
      exact hl.1.1.domRestrict
    exact (nr_cont_of_comp hQ.1 hQ.2.1 hc).continuousOn
  · simp only
    have := key (s y * s z)
    rw [map_mul, hsp, hsp] at this
    rw [← this]
    exact hl.1.2 _ (s y).2 _ (s z).2

def nr_Lift {W : Subgroup F} (π : W →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup Γ))
    (E : Fin (g + g) → W) : Prop :=
  ∀ j, π (E j) = nr_ab a b j

theorem nr_lift_ex {W N : Subgroup F} {π : W →* Γ} (hQ : Quo W N π) {g : ℕ}
    (a b : Fin g → (⊤ : Subgroup Γ)) : ∃ E, nr_Lift π a b E :=
  ⟨fun j => Function.surjInv hQ.2.1 (nr_ab a b j), fun _ => Function.surjInv_eq hQ.2.1 _⟩

theorem nr_ext {W N : Subgroup F} {π : W →* Γ} (hQ : Quo W N π) [CompactSpace W] [T2Space Γ]
    {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hS : SurfSys p ⊤ g a b) {E : Fin (g + g) → W}
    (hE : nr_Lift π a b E) {l l' : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) (hl' : IsContinuousHomKilling p W N l')
    (he : ∀ j, l (E j) = l' (E j)) : ∀ y ∈ W, l y = l' y := by
  obtain ⟨lam, hlam, hk⟩ := nr_down p hQ hl
  obtain ⟨lam', hlam', hk'⟩ := nr_down p hQ hl'
  have hv : ∀ j, lam (nr_ab a b j) = lam' (nr_ab a b j) := by
    intro j; rw [← hE j, ← hk, ← hk', he]
  have := isHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p hS) hlam hlam' (fun i => by
    cases i with
    | inl i => have := hv (Fin.castAdd g i); rw [nr_ab_left] at this; exact this
    | inr i => have := hv (Fin.natAdd g i); rw [nr_ab_right] at this; exact this)
  intro y hy
  rw [hk ⟨y, hy⟩, hk' ⟨y, hy⟩]
  exact this _ trivial

theorem nr_exist {W N : Subgroup F} {π : W →* Γ} (hQ : Quo W N π) (hNW : N ≤ W)
    {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hS : SurfSys p ⊤ g a b) {E : Fin (g + g) → W}
    (hE : nr_Lift π a b E) (c : Fin (g + g) → ℤ_[p]) :
    ∃ l, IsContinuousHomKilling p W N l ∧ ∀ j, l (E j) = c j := by
  obtain ⟨lam, hlam, hv⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS)
    (Sum.elim (fun i => c (Fin.castAdd g i)) (fun i => c (Fin.natAdd g i)))
  refine ⟨nr_up p π lam, nr_up_hom p hQ hNW hlam, fun j => ?_⟩
  rw [nr_up_apply, hE j]
  induction j using Fin.addCases with
  | left i => rw [nr_ab_left]; exact hv (.inl i)
  | right i => rw [nr_ab_right]; exact hv (.inr i)

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
