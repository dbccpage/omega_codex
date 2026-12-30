import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.SemilinearMap

noncomputable section
namespace PadicSections
namespace G
namespace SemilinearMapReduction

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.FiniteLevelTraceDefs PadicSections.G.SemilinearBasisMap

variable {l : ℕ} [Fact l.Prime] {D : Type} [Group D] {d : ℕ} {x : Fin d → D} {U : Subgroup D} [U.Normal]

def red (m : ℕ) {X : Type} (p : X → ℤ_[l]) : X → ZMod (l ^ m) := fun c => PadicInt.toZModPow m (p c)

lemma red_add (m : ℕ) {X : Type} (p p' : X → ℤ_[l]) : red m (p + p') = red m p + red m p' := by
  funext c; simp [red]

lemma reduction_quotientTranslationRep (m : ℕ) (g : D) (p : (D ⧸ U) × Fin d → ℤ_[l]) :
    red m (quotientTranslationRep ℤ_[l] U d g p) = quotientTranslationRep (ZMod (l ^ m)) U d g (red m p) := rfl

lemma semi_apply (α : D ≃* D) (hS : Stable α U) [Fintype (D ⧸ U)]
    (w : Fin d → (D ⧸ U) × Fin d → ℤ_[l]) (g : D) (p : (D ⧸ U) × Fin d → ℤ_[l]) :
    sLin (qAut α U hS) w (quotientTranslationRep ℤ_[l] U d g p) = quotientTranslationRep ℤ_[l] U d (α g) (sLin (qAut α U hS) w p) := by
  exact LinearMap.congr_fun (sLin_semi (qAut α U hS) w (g : D ⧸ U)) p

lemma red_sLin_zero (m : ℕ) (α : D ≃* D) (hS : Stable α U) [Fintype (D ⧸ U)]
    (w : Fin d → (D ⧸ U) × Fin d → ℤ_[l]) (p : (D ⧸ U) × Fin d → ℤ_[l])
    (hp : ∀ c, PadicInt.toZModPow m (p c) = 0) (c : (D ⧸ U) × Fin d) :
    PadicInt.toZModPow m (sLin (qAut α U hS) w p c) = 0 := by
  rw [sLin_apply, Finset.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro c' _
  rw [Pi.smul_apply, smul_eq_mul, map_mul, hp, zero_mul]

section
variable [TopologicalSpace D] [IsTopologicalGroup D]

open Classical in
theorem semilinearMap_universalCocycle (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])) (hDc : IsUniversalCocycle l U x Dc)
    (α : D ≃* D) (hα : Continuous α) (hS : Stable α U) [Fintype (D ⧸ U)] (g : D) :
    sLin (qAut α U hS) (fun i => Dc (α (x i))) (Dc g) = Dc (α g) := by
  obtain ⟨hc, hxi, hV⟩ := hDc
  have key : ∀ m, red m ∘ (fun g => sLin (qAut α U hS) (fun i => Dc (α (x i))) (Dc g)) = red m ∘ (fun g => Dc (α g)) := by
    intro m
    obtain ⟨V, hVo, hV0⟩ := hV m
    let ρ : Representation (ZMod (l ^ m)) D ((D ⧸ U) × Fin d → ZMod (l ^ m)) :=
      (quotientTranslationRep (ZMod (l ^ m)) U d).comp α.toMonoidHom
    refine cocycle_eq_of_dense_generators ρ hx _ _ ?_ ?_ (V ⊓ V.comap α.toMonoidHom)
      (hVo.inter (hVo.preimage hα)) ?_ ?_
    · intro g h
      simp only [Function.comp_apply, hc, map_add, semi_apply]
      rw [red_add, reduction_quotientTranslationRep]; rfl
    · intro g h
      simp only [Function.comp_apply, map_mul, hc]
      rw [red_add, reduction_quotientTranslationRep]; rfl
    · intro v hv
      funext c
      simp only [Function.comp_apply, red]
      rw [red_sLin_zero m α hS _ _ (hV0 v hv.1) c, hV0 (α v) hv.2 c]
    · intro i
      simp only [Function.comp_apply, hxi, sLin_single]
  funext c
  rw [← PadicInt.ext_of_toZModPow]
  intro m
  exact congrFun (congrFun (key m) g) c

end

end SemilinearMapReduction
end G
end PadicSections
