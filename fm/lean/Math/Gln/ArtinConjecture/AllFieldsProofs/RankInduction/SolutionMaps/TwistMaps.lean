import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SolutionTwistMaps
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {m : ℕ} {R R' R'' : Type}

theorem sol_map_map (f : R → R') (g : R' → R'') (P : Sol F m R) : (P.map f).map g = P.map (g ∘ f) := rfl

theorem eq_of_map_eq_of_injective {f : R → R'} (hf : Function.Injective f) {g h : El m R} (e : g.map f = h.map f) : g = h := by
  obtain ⟨y, a⟩ := g
  obtain ⟨y', a'⟩ := h
  have e1 := congrArg El.y e
  have e2 := congrArg El.e e
  simp only [El.map] at e1 e2
  congr 1
  · ext i k
    exact hf (congrFun (congrFun e1 i) k)
  · funext j
    exact hf (congrFun e2 j)

theorem sol_map_inj {f : R → R'} (hf : Function.Injective f) {P Q : Sol F m R} (e : P.map f = Q.map f) : P = Q := by
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hf (congrArg (fun T : Sol F m R' => T.w) e)
  · funext v g i
    exact hf (congrArg (fun T : Sol F m R' => T.δ v g i) e)
  · funext j
    exact hf (congrArg (fun T : Sol F m R' => T.t j) e)
  · funext v g
    exact eq_of_map_eq_of_injective hf (congrArg (fun T : Sol F m R' => T.c v g) e)
  · funext g
    exact eq_of_map_eq_of_injective hf (congrArg (fun T : Sol F m R' => T.x g) e)
  · funext v i
    exact hf (congrArg (fun T : Sol F m R' => T.η v i) e)
  · funext v
    exact eq_of_map_eq_of_injective hf (congrArg (fun T : Sol F m R' => T.j v) e)

variable [CommRing R] [CommRing R']

theorem poly_map (φ : R →+* R') (a : Fin (m + 1) → R) : (poly a).map φ = poly (φ ∘ a) := by
  simp [poly, Polynomial.map_sum]

theorem scalarTwistElement_map (φ : R →+* R') (c : R') (a : R) (a₂ : R') (h : φ a = c * a₂) (g : El m R) :
    (scalarTwistElement a g).map φ = (scalarTwistElement a₂ (g.map φ)).map (c * ·) := by
  simp only [scalarTwistElement, El.map]
  congr 1
  · ext i k
    simp [Matrix.map_apply, Matrix.smul_apply, h]
    ring
  · funext j
    simp [h]
    ring

theorem twChart_map (φ : R →+* R') (c : R') (ψ : F.G → R) (ψ₂ : F.G → R') (hψ : ∀ g, φ (ψ g) = c * ψ₂ g)
    (η : TamePrime F → Fin (m + 1) → R) (v : TamePrime F) (i : Fin (m + 1)) :
    φ (twChart ψ η v i) = c * twChart ψ₂ (fun v => φ ∘ η v) v i := by
  simp only [twChart]
  rw [← Polynomial.coeff_map]
  simp only [Polynomial.map_sub, Polynomial.map_smul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, ← Polynomial.derivative_map, poly_map, hψ, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
  ring

theorem map_twist_with_frame (φ : R →+* R') (c : R') (P : Sol F m R) (ψ : F.G → R) (s : WildPrime F → R) (ψ₂ : F.G → R') (s₂ : WildPrime F → R')
    (hψ : ∀ g, φ (ψ g) = c * ψ₂ g) (hs : ∀ v, φ (s v) = c * s₂ v) :
    ({ P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) } : Sol F m R).map φ =
      ({ (P.map φ).tw ψ₂ with j := fun v => scalarTwistElement (s₂ v) ((P.map φ).j v) } : Sol F m R').map (c * ·) := by
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show φ 0 = c * 0
    simp
  · funext v g i
    show φ (ψ g * P.δ v g i) = c * (ψ₂ g * φ (P.δ v g i))
    rw [map_mul, hψ]
    ring
  · funext j
    show φ 0 = c * 0
    simp
  · funext v g
    exact scalarTwistElement_map φ c _ _ (hψ g) _
  · funext g
    exact scalarTwistElement_map φ c _ _ (hψ g) _
  · funext v i
    exact twChart_map φ c ψ ψ₂ hψ P.η v i
  · funext v
    exact scalarTwistElement_map φ c _ _ (hs v) _

end ArtinAllFieldsProofs.SolutionTwistMaps
