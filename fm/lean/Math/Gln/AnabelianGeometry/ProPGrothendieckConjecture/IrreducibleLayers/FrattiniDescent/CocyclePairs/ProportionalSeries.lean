import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.Coefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.IndependentForms

noncomputable section
namespace ProPGrothendieck.IR
open Matrix PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {F : Type} [Field F] {h : ℕ} {o : Fin h} {ξ x : Fin h ⊕ Fin h → F} {E : Module.End F (Fin h ⊕ Fin h → F)} {N : Type} {J : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F}
  {D : N → (Fin h ⊕ Fin h → F) →ₗ[F] Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F} {J₂ J₃ : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F⟦X⟧} {Y : Fin h ⊕ Fin h → F⟦X⟧}
  {T : (Fin h ⊕ Fin h → F⟦X⟧) →ₗ[F⟦X⟧] (Fin h ⊕ Fin h → F⟦X⟧) →ₗ[F⟦X⟧] Fin h ⊕ Fin h → F⟦X⟧} {d : F⟦X⟧} (n : ξ (.inl o) ≠ 0) (n' : x (.inl o) ≠ 0)
include n n'
theorem bilinear_mem_of_orthogonalizer_single_mem {M : Type} [AddCommGroup M] [Module F M] (f : (Fin h ⊕ Fin h → F) →ₗ[F] (Fin h ⊕ Fin h → F) →ₗ[F] M) (W : Submodule F M)
    (H : ∀ i j, f (y1P o x (Pi.single i 1)) (y1P o ξ (Pi.single j 1)) ∈ W) {w u} (p : mu x w = 0) (q : mu ξ u = 0) : f w u ∈ W :=
  y1_ext o n' (f.flip u) W (fun i => y1_ext o n _ W (H i) u q) w p
theorem y1_bas (H : ∀ i j w u, w = y1P o x (Pi.single i 1) → u = y1P o ξ (Pi.single j 1) → (∃ a : F⟦X⟧, T (y1C w) (y1C ξ) - d • y1C (E w) = a • Y) ∧
    (∃ r, mu Y (T (y1C w) (y1C u)) + d * C (mu (E w) u) = d * X * r) ∧ ∀ k, ∃ (a : F⟦X⟧) (r : _ → F⟦X⟧), J₃ k *ᵥ T (y1C w) (y1C u) + d • y1C (D k w *ᵥ u) - T (J₂ k *ᵥ y1C w) (y1C (J k *ᵥ u)) - (d * X) • r = a • Y) :
    y1H ξ x E J D J₂ J₃ Y T d := fun w p => by
  let S : (Fin h ⊕ Fin h → F⟦X⟧) →ₗ[F] (Fin h ⊕ Fin h → F⟦X⟧) →ₗ[F] Fin h ⊕ Fin h → F⟦X⟧ := T.restrictScalars₁₂ F F
  refine ⟨?_, fun u q => ⟨?_, fun k => ?_⟩⟩
  · exact (Submodule.mem_span_singleton.1 (y1_ext o n' (S.flip (y1C ξ) ∘ₗ y1C - d • (y1C ∘ₗ E)) ((Submodule.span F⟦X⟧ {Y}).restrictScalars F)
      (fun i => Submodule.mem_span_singleton.2 ((H i i _ _ rfl rfl).1.imp fun _ => Eq.symm)) w p)).imp fun _ => Eq.symm
  · let m : (Fin h ⊕ Fin h → F) →ₗ[F] (Fin h ⊕ Fin h → F) →ₗ[F] F := .mk₂ F mu (fun a b c => by simpa using mu_add_smul_left₂ 1 1 a b c) (fun a b c => by simpa using mu_add_smul_left₂ a 0 b 0 c) (fun a => (kaPhi a).map_add) fun a b => (kaPhi b).map_smul a
    exact Ideal.mem_span_singleton.1 (bilinear_mem_of_orthogonalizer_single_mem n n' ((S.compl₁₂ y1C y1C).compr₂ ((kaPhi Y).restrictScalars F) + (m ∘ₗ E).compr₂ (d • Algebra.linearMap F F⟦X⟧)) ((Ideal.span {d * X}).restrictScalars F)
      (fun i j => Ideal.mem_span_singleton.2 (H i j _ _ rfl rfl).2.1) p q)
  · obtain ⟨⟨a, r⟩, e⟩ := bilinear_mem_of_orthogonalizer_single_mem n n' ((S.compl₁₂ y1C y1C).compr₂ ((toLin' (J₃ k)).restrictScalars F) + (toLin'.toLinearMap ∘ₗ D k).compr₂ (d • y1C) - S.compl₁₂ ((toLin' (J₂ k)).restrictScalars F ∘ₗ y1C) (y1C ∘ₗ toLin' (J k)))
      ((LinearMap.range ((LinearMap.toSpanSingleton F⟦X⟧ _ Y).coprod ((d * X) • LinearMap.id))).restrictScalars F) (fun i j => by
        obtain ⟨a, r, e⟩ := (H i j _ _ rfl rfl).2.2 k
        exact ⟨(a, r), (sub_eq_iff_eq_add.1 e).symm⟩) p q
    exact ⟨a, r, sub_eq_iff_eq_add.2 e.symm⟩
theorem y1_cor (y0 : y1c 0 Y = ξ) (y1 : y1c 1 Y = E x) (j0 : ∀ k, (J₃ k).map (coeff 0) = J k) (j1 : ∀ k, (J₃ k).map (coeff 1) = D k x) (j3 : ∀ k, J₃ k *ᵥ Y = Y)
    (i0 : ∀ k, (J₂ k).map (coeff 0) = 1) (i1 : ∀ k w, mu x w = 0 → mu (y1C x) (J₂ k *ᵥ y1C w) = 0) (jp : ∀ k u, mu ξ u = 0 → mu ξ (J k *ᵥ u) = 0)
    (sp : Submodule.span F {A | ∃ k, isInducedOnOrthogonalQuotient ξ (J k) A} = ⊤) (d0 : d ≠ 0) (H : y1H ξ x E J D J₂ J₃ Y T d) (t1 : T (Pi.single (.inr o) 1) = 0) (t2 : ∀ w, T w (Pi.single (.inr o) 1) = 0) :
    ∃ (e : F) (l : _ → F), (e ≠ 0 ∨ ∃ w, mu x w = 0 ∧ l w ≠ 0) ∧ ∀ w, mu x w = 0 → y1D ξ (E (l w • x + e • w)) J fun k => D k (l w • x + e • w) := by
  obtain ⟨m, dm⟩ := not_forall.1 fun e => d0 (PowerSeries.ext e)
  let s := (Y (.inl o))⁻¹
  have hs : Y (.inl o) * s = 1 := PowerSeries.mul_inv_cancel _ (by rwa [← coeff_zero_eq_constantCoeff_apply, ← coeffVector_apply₂, y0])
  let T' := T.compr₂ (LinearMap.id - (s • LinearMap.proj (.inl o) : _ →ₗ[F⟦X⟧] F⟦X⟧).smulRight Y)
  have e : ∀ w u, T' w u = T w u - (s * T w u (.inl o)) • Y := fun _ _ => rfl
  refine y1_core n n' y0 y1 j0 j1 j3 i0 i1 jp sp m T' d dm (fun w p => ?_) (LinearMap.ext fun u => by simp [e, t1]) (fun w => by simp [e, t2]) fun w u => ?_
  · obtain ⟨⟨a, f⟩, g⟩ := H w p
    simp only [e]
    refine ⟨⟨_, by rw [sub_right_comm, f, ← sub_smul]⟩, fun u q => ⟨by rw [← koszulMap_eq_mu, map_sub, map_smul, koszulMap_eq_mu, koszulMap_eq_mu, mu_self_eq_zero, smul_zero, sub_zero]; exact (g u q).1, fun k => ?_⟩⟩
    obtain ⟨a, r, g⟩ := (g u q).2 k
    refine ⟨a - s * T (y1C w) (y1C u) (.inl o) + s * T (J₂ k *ᵥ y1C w) (y1C (J k *ᵥ u)) (.inl o), r, ?_⟩
    rw [mulVec_sub, mulVec_smul, j3, add_smul, sub_smul, ← g]
    abel
  · rw [e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -T w u (.inl o) * hs
omit n' in
theorem y1_min (y0 : y1c 0 Y = ξ) {A : Fin h ⊕ Fin h → F⟦X⟧} (H : ∀ i j, Y i * A j = Y j * A i) : ∃ a : F⟦X⟧, A = a • Y := ⟨(Y (.inl o))⁻¹ * A (.inl o), funext fun i => by
  have hs : Y (.inl o) * (Y (.inl o))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rwa [← coeff_zero_eq_constantCoeff_apply, ← coeffVector_apply₂, y0])
  rw [Pi.smul_apply, smul_eq_mul]
  linear_combination (Y (.inl o))⁻¹ * H (.inl o) i - A i * hs⟩
end ProPGrothendieck.IR
