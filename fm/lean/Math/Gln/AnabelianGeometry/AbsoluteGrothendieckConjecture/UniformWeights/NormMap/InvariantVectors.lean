import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.ConjugationCoordinates

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F Γ : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group Γ] [TopologicalSpace Γ]
  {W N N₂ : Subgroup F} {n n₂ : ℕ} {ℓ : Fin n → F → ℤ_[p]} {E : Fin n → F}
  {μ : Fin n₂ → Γ → ℤ_[p]} {e₂ : Fin n₂ → Γ} {ρ : W →* Γ} (hEW : ∀ j, E j ∈ W)

def nr_Phi (μ : Fin n₂ → Γ → ℤ_[p]) (ρ : W →* Γ) (E : Fin n → F) (hEW : ∀ j, E j ∈ W) :
    (Fin n₂ → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]) :=
  Matrix.mulVecLin (Matrix.of fun j k => μ k (ρ ⟨E j, hEW j⟩))

theorem nr_Phi_apply (u : Fin n₂ → ℤ_[p]) (j : Fin n) :
    nr_Phi p μ ρ E hEW u j = nr_of p μ u (ρ ⟨E j, hEW j⟩) := by
  simp [nr_Phi, Matrix.mulVec, dotProduct, nr_of, mul_comm]

theorem nr_Phi_up (u : Fin n₂ → ℤ_[p]) :
    nr_Phi p μ ρ E hEW u = fun j => nr_up p ρ (nr_of p μ u) (E j) := by
  funext j
  rw [nr_Phi_apply]
  exact (nr_up_apply p ρ (nr_of p μ u) ⟨E j, hEW j⟩).symm

variable (hℓ : ∀ i, IsContinuousHomKilling p W N (ℓ i)) (hE : ∀ i j, ℓ i (E j) = if j = i then 1 else 0)
  (hX : nr_Ext p W N E) {x : F}
  (hW : ∀ k : ℕ, ∀ y ∈ W, x ^ k * y * (x ^ k)⁻¹ ∈ W) (hN : ∀ k : ℕ, ∀ y ∈ N, x ^ k * y * (x ^ k)⁻¹ ∈ N)
  (hμ : ∀ k, IsContinuousHomKilling p ⊤ ⊥ (μ k)) (hμE : ∀ k j, μ k (e₂ j) = if j = k then 1 else 0)
  (hX₂ : nr_Ext p ⊤ ⊥ e₂) (hρ : Quo W N₂ ρ) (hNN : N ≤ N₂) (hN₂W : N₂ ≤ W) (c : Γ)
  (hρx : ∀ w : W, ∀ h : x * w * x⁻¹ ∈ W, ρ ⟨x * w * x⁻¹, h⟩ = c * ρ w * c⁻¹)
  (hfix : ∀ l : F → ℤ_[p], IsContinuousHomKilling p W N l → (∀ y ∈ W, l (x * y * x⁻¹) = l y) →
    ∃ m : Γ → ℤ_[p], IsContinuousHomKilling p ⊤ ⊥ m ∧ ∀ w : W, l w = m (ρ w))

include hμ hρ hNN hN₂W in
theorem isContinuousHomKilling_pullback (u : Fin n₂ → ℤ_[p]) : IsContinuousHomKilling p W N (nr_up p ρ (nr_of p μ u)) := by
  have h := nr_up_hom p hρ hN₂W (nr_of_hom p hμ u).1
  exact ⟨h.1, fun y hy => h.2 y (hNN hy)⟩

include hμ hW in
theorem nr_up_fix (hρx : ∀ w : W, ∀ h : x * w * x⁻¹ ∈ W, ρ ⟨x * w * x⁻¹, h⟩ = c * ρ w * c⁻¹)
    (u : Fin n₂ → ℤ_[p]) {y : F} (hy : y ∈ W) :
    nr_up p ρ (nr_of p μ u) (x * y * x⁻¹) = nr_up p ρ (nr_of p μ u) y := by
  have h1 : x * y * x⁻¹ ∈ W := by have := hW 1 y hy; simpa using this
  have e1 := nr_up_apply p ρ (nr_of p μ u) ⟨_, h1⟩
  have e2 := nr_up_apply p ρ (nr_of p μ u) ⟨y, hy⟩
  simp only at e1 e2
  rw [e1, e2, hρx ⟨y, hy⟩ h1]
  have hm := (nr_of_hom p hμ u).1
  rw [hm.2 _ trivial _ trivial, hm.2 _ trivial _ trivial, isHom_map_inv₃ p hm trivial]
  ring

include hℓ hE hX hEW hW hN hμ hρ hNN hN₂W hρx in
theorem nr_range_le : LinearMap.range (nr_Phi p μ ρ E hEW) ≤ LinearMap.ker (nr_X p ℓ E x - 1) := by
  rintro v ⟨u, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, nr_Phi_up,
    conjOperator_coordinates p hℓ hE hX hEW hW hN (isContinuousHomKilling_pullback p hμ hρ hNN hN₂W u)]
  funext j
  exact nr_up_fix p hW hμ c hρx u (hEW j)

include hℓ hE hX hEW hW hN hμ hμE hX₂ hfix in
theorem nr_ker_le : LinearMap.ker (nr_X p ℓ E x - 1) ≤ LinearMap.range (nr_Phi p μ ρ E hEW) := by
  intro v hv
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
  have hl := nr_of_hom p hℓ v
  have hcv : (fun j => nr_of p ℓ v (E j)) = v := funext fun j => nr_of_E p hE v j
  have h1 := conjOperator_coordinates p hℓ hE hX hEW hW hN hl
  rw [hcv, hv] at h1
  have hinv : ∀ y ∈ W, nr_of p ℓ v (x * y * x⁻¹) = nr_of p ℓ v y := by
    have := hX _ _ (isContinuousHomKilling_conjPullback p (by simpa using hW 1) (by simpa using hN 1) hl) hl
      (fun j => by rw [← congrFun h1 j]; exact (nr_of_E p hE v j).symm)
    exact this
  obtain ⟨m, hm, hmw⟩ := hfix _ hl hinv
  refine ⟨fun k => m (e₂ k), ?_⟩
  funext j
  rw [nr_Phi_apply, ← nr_rep p hμ hμE hX₂ hm _ trivial, ← hmw]
  exact nr_of_E p hE v j

include hμ hμE hX₂ hρ hNN hN₂W hX in
theorem nr_Phi_inj : Function.Injective (nr_Phi p μ ρ E hEW) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hl := isContinuousHomKilling_pullback p hμ hρ hNN hN₂W u
  have h0 : IsContinuousHomKilling p W N (fun _ => (0 : ℤ_[p])) :=
    ⟨⟨continuousOn_const, fun _ _ _ _ => by simp⟩, fun _ _ => rfl⟩
  have hz := hX _ _ hl h0 (fun j => by
    have := congrFun hu j; rw [nr_Phi_up] at this; exact this)
  have hall : ∀ γ, nr_of p μ u γ = 0 := by
    intro γ
    obtain ⟨w, rfl⟩ := hρ.2.1 γ
    rw [← nr_up_apply p ρ (nr_of p μ u) w]
    exact hz w w.2
  funext k
  rw [← nr_of_E p hμE u k]
  exact hall _

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
