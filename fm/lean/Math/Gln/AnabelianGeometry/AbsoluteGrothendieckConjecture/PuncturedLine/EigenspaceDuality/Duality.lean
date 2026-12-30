import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.EigenspaceDuality.EigenspaceProjection

namespace AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {g m : ℕ} {E : Type} [Group E] [TopologicalSpace E]
  {G : Type} [Group G]

def duB (α β : Fin g → F) : (F → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  LinearMap.mk₂ ℂ_[p] (cuspidalSymplecticForm α β)
    (fun a b c => by
      simp only [cuspidalSymplecticForm, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun a b c => by
      simp only [cuspidalSymplecticForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun a b c => by
      simp only [cuspidalSymplecticForm, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun a b c => by
      simp only [cuspidalSymplecticForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

theorem eigenspace_duality_of_cuspidal_eigenvector [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [IsTopologicalGroup E] {α β : Fin g → F}
    {x : Fin (m + 1) → F} {r : E →* padicAbsGaloisGroup p} {κ : E →* MulAut F} {j : G →* E} {N : Subgroup G} [N.Normal]
    [Finite (G ⧸ N)] (hp : p ≠ 2) (hM : MarkSys p α β x) (hrc : Continuous r)
    (hr : ∀ W : Subgroup E, IsOpen (W : Set E) → IsOpen (W.map r : Set (padicAbsGaloisGroup p))) (hk : ActsCyclotomicallyOnCusps r κ x)
    (hκ : ∀ e : E, Continuous (κ e)) (hj : ∀ f : G, r (j f) = 1)
    (hN : ∀ u ∈ N, ∃ s : F, ∀ v : F, κ (j u) v = s * v * s⁻¹)
    (hx : ∀ f : G, ∃ τ : Equiv.Perm (Fin (m + 1)), ∀ c, ∃ s : F, κ (j f) (x c) = s * x (τ c) * s⁻¹)
    (hW : ∀ φ : F → ℂ_[p], IsContinuousAdditiveMap₃ φ → φ ∈ Submodule.span ℂ_[p] {ψ : F → ℂ_[p] | IsContinuousAdditiveMap₃ ψ ∧ (AdditiveMapHasWeight r κ 0 ψ ∨ AdditiveMapHasWeight r κ 1 ψ)})
    {lam : G →* (Qb p)ˣ} {w : F → ℂ_[p]} (w0 : w ≠ 0) (w1 : IsContinuousAdditiveMap₃ w) (w2 : ∀ c, w (x c) = 0)
    (w3 : ∀ (f : G) (v : F), w (κ (j f) v) = charValuePadicComplex lam f * w v) :
    ∃ w' : F → ℂ_[p], w' ≠ 0 ∧ w' ∈ Sk r κ x 1 ∧ ((∀ (f : G) (v : F), w' (κ (j f) v) = charValuePadicComplex lam f * w' v) ∨
      ∀ (f : G) (v : F), w' (κ (j f) v) = charValuePadicComplex lam⁻¹ f * w' v) := by
  classical
  have := Fintype.ofFinite (G ⧸ N)
  by_contra hne
  have hx' : ∀ (f : G) (c : Fin (m + 1)), ∃ (c' : Fin (m + 1)) (s : F), κ (j f) (x c) = s * x c' * s⁻¹ :=
    fun f c => (hx f).elim fun τ h => ⟨τ c, h c⟩
  have l1 : ∀ u ∈ N, charValuePadicComplex lam u = 1 := fun u hu => by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 w0
    obtain ⟨s, hs⟩ := hN u hu
    have h := w3 u v
    rw [hs, continuousAdditiveMap_conj w1] at h
    exact mul_right_cancel₀ hv (h.symm.trans (one_mul _).symm)
  have l2 : ∀ u ∈ N, charValuePadicComplex lam⁻¹ u = 1 := fun u hu => by
    have h := charValuePadicComplex_inv_mul lam u
    rwa [l1 u hu, mul_one] at h
  have key : ∀ ν : G →* (Qb p)ˣ, (∀ u ∈ N, charValuePadicComplex ν u = 1) → (ν⁻¹ = lam ∨ ν⁻¹ = lam⁻¹) → ∀ φ : F → ℂ_[p], IsContinuousAdditiveMap₃ φ →
      (∀ c, φ (x c) = 0) → duP κ j N ν φ ∈ Submodule.span ℂ_[p] (Sk r κ x 0) := fun ν h1 h2 φ h3 h4 => by
    refine (Submodule.span_le (p := (Submodule.span ℂ_[p] (Sk r κ x 0)).comap (duP κ j N ν))).2 ?_
      (mem_span_cuspidal_weight_zero_one hp hr hk h4 (hW φ h3))
    rintro ψ (h | h)
    · exact Submodule.subset_span (P_sk hκ hrc hj hx' h)
    · have h5 : duP κ j N ν ψ = 0 := by
        by_contra h6
        refine hne ⟨_, h6, P_sk hκ hrc hj hx' h, h2.imp (fun e => ?_) fun e => ?_⟩
        · exact e ▸ eigenspaceProjection_eigen hκ hN h1 h.1
        · exact e ▸ eigenspaceProjection_eigen hκ hN h1 h.1
      show duP κ j N ν ψ ∈ Submodule.span ℂ_[p] (Sk r κ x 0)
      rw [h5]
      exact zero_mem _
  have iso : ∀ φ ∈ Submodule.span ℂ_[p] (Sk r κ x 0), ∀ ψ ∈ Submodule.span ℂ_[p] (Sk r κ x 0),
      duB α β φ ψ = 0 := fun φ hφ ψ hψ => by
    refine (Submodule.span_le (p := LinearMap.ker ((duB α β).flip ψ))).2 (fun a ha => ?_) hφ
    exact (Submodule.span_le (p := LinearMap.ker (duB α β a))).2 (fun b hb => cuspidalSymplecticForm_weight_zero_eq_zero hp hM hr hk ha hb) hψ
  have hc : (Fintype.card (G ⧸ N) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e1 : duP κ j N lam⁻¹ w = (Fintype.card (G ⧸ N) : ℂ_[p]) • w := by
    funext v
    simp only [eigenspaceProjection_apply, w3, ← mul_assoc, charValuePadicComplex_inv_mul, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Pi.smul_apply, smul_eq_mul]
  refine w0 (funext (cuspidalSymplecticForm_nondegenerate hM w1 w2 fun ψ h1 h2 => ?_))
  have h3 := iso _ (key lam⁻¹ l2 (.inl (inv_inv lam)) w w1 w2) _ (key lam l1 (.inr rfl) ψ h1 h2)
  have e2 : duP κ j N lam ψ = ∑ c : G ⧸ N, charValuePadicComplex lam c.out • fun v => ψ (κ (j c.out) v) := by
    funext v
    simp [eigenspaceProjection_apply]
  have e3 : ∀ f : G, charValuePadicComplex lam f • duB α β w (fun v => ψ (κ (j f) v)) = cuspidalSymplecticForm α β w ψ := fun f => by
    obtain ⟨e, -, he, he1, -⟩ := hk
    obtain ⟨τ, hτ⟩ := hx f
    have h4 := cuspidalSymplecticForm_comp_eq_mul hM w1 h1 w2 h2 e he he1 (κ (j f)).toMonoidHom 1 τ (fun c => by rw [he1]; exact hτ c)
    rw [map_one, one_mul] at h4
    rw [← h4, ← LinearMap.smul_apply, ← map_smul]
    exact congrArg (fun z => cuspidalSymplecticForm α β z fun v => ψ (κ (j f) v)) (funext fun v => (w3 f v).symm)
  rw [e1, e2, map_smul, LinearMap.smul_apply, map_sum] at h3
  simp only [map_smul, e3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul] at h3
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hc)).resolve_left hc

end
end AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
