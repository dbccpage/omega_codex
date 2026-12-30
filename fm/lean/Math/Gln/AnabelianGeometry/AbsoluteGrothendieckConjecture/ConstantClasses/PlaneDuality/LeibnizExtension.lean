import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.KoszulCycles

namespace AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
noncomputable section
variable {Λ S A : Type} [CommRing Λ] [CommRing S] [CommRing A] [IsDomain A] {g n R : ℕ}

theorem leibniz_rule_extends_to_domain (ζ : Λ →+* S) (j : S →+* A) (θ : Λ →+* A) (hθ : θ = j.comp ζ) (iZ : Λ →+* Λ) (iS : S → S)
    (ι : A →+* A) (hinj : Function.Injective ι) (hιθ : ∀ f, θ (iZ f) = ι (θ f)) (hi : ∀ f, j (iS f) = ι (j f))
    (ES : S → S) (E : A → A) (hE : ∀ f, j (ES f) = E (j f)) (hEa : ∀ a b, E (a + b) = E a + E b)
    (hEm : ∀ a b, E (a * b) = E a * b + a * E b) (hιE : ∀ a, ι (E a) = E (ι a)) {u0 : Gen g n → Λˣ}
    (uA : Gen g n → Sˣ) (huA : ∀ t, ζ (u0 t) = uA t) (hrel : surfaceRelator₄ u0 = 1) {N : Matrix (Fin R) (Gen g n) Λ}
    {Dm : Matrix (Gen g n) (Fin R) Λ} (hN : N * Dm = 1) {φ : Fin R → Λ} (hφ : Dm *ᵥ φ = bd u0)
    (T : Matrix (Fin R) (Fin R) S)
    (hA : ∀ (v v' : Fin R → S) (h h' k k' : Gen g n → S), bd uA ⬝ᵥ h = 0 → bd uA ⬝ᵥ h' = 0 →
      (∀ r, v r = ∑ i, h i * ζ (Dm i r)) → (∀ r, v' r = ∑ i, h' i * ζ (Dm i r)) →
      (∀ r, ES (v r) + T.mulVec v r = ∑ i, k i * ζ (Dm i r)) →
      (∀ r, ES (v' r) + T.mulVec v' r = ∑ i, k' i * ζ (Dm i r)) →
      ES (bf uA h (iS ∘ h')) + bf uA h (iS ∘ h') = bf uA k (iS ∘ h') + bf uA h (iS ∘ k'))
    (r0 : Fin R) (h0 : θ (φ r0) ≠ 0) (B : Matrix (Fin R) (Fin R) A) (hB : B = (formMatrixInBasis u0 N iZ).map θ)
    (v v' : Fin R → A) (hv : v ⬝ᵥ (θ ∘ φ) = 0) (hv' : v' ⬝ᵥ (θ ∘ φ) = 0) :
    E (v ⬝ᵥ (B *ᵥ (ι ∘ v'))) + v ⬝ᵥ (B *ᵥ (ι ∘ v')) = (E ∘ v + T.map j *ᵥ v) ⬝ᵥ (B *ᵥ (ι ∘ v')) +
      v ⬝ᵥ (B *ᵥ (ι ∘ (E ∘ v' + T.map j *ᵥ v'))) := by
  have hdef := leibniz_defect_eq_dotProduct_mulVec E hEa hEm ι hιE B (T.map j)
  rw [← sub_eq_zero, hdef]
  refine form_eq_zero_of_koszulCycleMatrix ι hinj _ (θ ∘ φ) r0 h0 (fun l l' => ?_) v v' hv hv'
  rw [← hdef, sub_eq_zero]
  let uP : Gen g n → Aˣ := fun t => Units.map (θ : Λ →* A) (u0 t)
  have huP : ∀ t, θ (u0 t) = uP t := fun _ => rfl
  have hAP : ∀ t, j (uA t) = uP t := fun t => by rw [← huP, ← huA, hθ]; rfl
  have hl : ∀ (w : Fin R → S) r, w r = ∑ i, (w ᵥ* N.map ζ) i * ζ (Dm i r) :=
    fun w r => (congrFun (vecMul_map_vecMul_map_of_mul_eq_one ζ hN w) r).symm
  have hc : ∀ l, bd uA ⬝ᵥ (koszulCycleMatrix (ζ ∘ φ) r0 l ᵥ* N.map ζ) = 0 := fun l => by
    rw [boundary_dotProduct_eq_vecMul_dotProduct ζ huA hφ, vecMul_map_vecMul_map_of_mul_eq_one ζ hN, K_cyc]
  have e := hA _ _ _ _ ((ES ∘ koszulCycleMatrix (ζ ∘ φ) r0 l + T *ᵥ koszulCycleMatrix (ζ ∘ φ) r0 l) ᵥ* N.map ζ)
    ((ES ∘ koszulCycleMatrix (ζ ∘ φ) r0 l' + T *ᵥ koszulCycleMatrix (ζ ∘ φ) r0 l') ᵥ* N.map ζ) (hc l) (hc l') (hl _) (hl _) (hl _) (hl _)
  have hb : ∀ w w' : Fin R → S, j (bf uA (w ᵥ* N.map ζ) (iS ∘ (w' ᵥ* N.map ζ))) =
      (j ∘ w) ⬝ᵥ (B *ᵥ (ι ∘ (j ∘ w'))) := by
    intro w w'
    have eN : (N.map ζ).map j = N.map θ := by rw [hθ]; rfl
    rw [hB, dotProduct_map_formMatrix_eq_bf θ iZ ι hιθ huP hrel, map_bf_eq_bf_comp j hAP (relation_eq_one_of_map ζ huA hrel), ← eN, ← ringHom_comp_vecMul₂,
      ← ringHom_comp_vecMul₂]
    congr 1
    funext i
    exact hi _
  have hΘ : ∀ w : Fin R → S, j ∘ (ES ∘ w + T *ᵥ w) = E ∘ (j ∘ w) + T.map j *ᵥ (j ∘ w) := by
    intro w
    rw [← ringHom_comp_mulVec₂]
    funext r
    simp only [Function.comp_apply, map_add, hE, Pi.add_apply]
  have e' := congrArg j e
  rw [map_add, map_add, hE, hb, hb, hb, hΘ, hΘ, koszulCycleMatrix_map, koszulCycleMatrix_map] at e'
  rw [hθ]
  exact e'

end
end AbsoluteGrothendieck.ConstantClassPlane.Dual
