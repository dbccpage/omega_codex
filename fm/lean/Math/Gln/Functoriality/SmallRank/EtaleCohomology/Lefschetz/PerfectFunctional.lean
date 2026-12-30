import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.CompositionMaps
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
variable {κ : Type} [Field κ] [IsAlgClosed κ] {l k : ℕ} [hΛ : Coef Λ l k] (hl : (l : κ) ≠ 0) {d : ℕ}
  {f : X ⟶ Sp κ} (hf : Good Λ d f)
include hΛ hl hf
theorem perfect_of_inj' {e : ℤ} (he : e = 2 * d) (t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ)
    (h : ∀ r : EtaleHypercohomology (done Λ X) 0, (∀ x : EtaleHypercohomology (done Λ X) e, t (r.comp x (𝟙 X) e) = 0) → r = 0) : Perfect t := by
  subst he
  obtain ⟨T, hT, -⟩ := poincare (Λ := Λ) hl d
  have h0 : Perfect (T f) := hT f hf
  obtain ⟨r, hr⟩ := (h0 (done Λ X) 0 0 (2 * d) 0 (by omega)).2 t
  have hr' : ∀ x : EtaleHypercohomology (done Λ X) (2 * d), T f (r.comp x (𝟙 X) (2 * d)) = t x := by
    intro x
    have := LinearMap.congr_fun hr x
    simpa [DerivedArrowOver.actL_apply', DerivedArrowOver.act_id_map] using this
  have hfin : Finite (EtaleHypercohomology (done Λ X) 0) := Good.finite hl hf 0
  have inj : Function.Injective fun u : EtaleHypercohomology (done Λ X) 0 => r.comp u (𝟙 X) 0 := by
    intro u u' huu
    have : u - u' = 0 := by
      apply h
      intro x
      rw [← hr', ← DerivedArrowOver.assoc1 (a := 0) (b := 2 * d) (c := 2 * d) r (u - u') x (by omega) (by omega) (by omega), DerivedArrowOver.comp_sub']
      simp only at huu
      rw [huu, sub_self, DerivedArrowOver.zero_comp, map_zero]
    exact sub_eq_zero.1 this
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.1 inj) (DerivedArrowOver.id _)
  simp only at hu
  have hu' : u.comp r (𝟙 X) 0 = DerivedArrowOver.id _ := by
    rw [cup_comm u r (by omega)]; simpa using hu
  intro B a b _ _ i j hij
  have key : (fun v : DerivedArrowOver (𝟙 X) j (done Λ X) B => (t ∘ₗ v.actLinearMap i (2 * d) hij : Module.Dual Λ (EtaleHypercohomology B i))) =
      (fun v : DerivedArrowOver (𝟙 X) j (done Λ X) B => (T f ∘ₗ v.actLinearMap i (2 * d) hij : Module.Dual Λ (EtaleHypercohomology B i))) ∘
        fun v => r.comp v (𝟙 X) j := by
    funext v; ext w
    simp only [LinearMap.coe_comp, Function.comp_apply, DerivedArrowOver.actL_apply', DerivedArrowOver.act_id_map]
    rw [← hr', DerivedArrowOver.assoc1 (a := j) (b := 2 * d) (c := 2 * d) r v w (by omega) (by omega) (by omega)]
  rw [key]
  refine (h0 B a b i j hij).comp ⟨fun v v' hv => ?_, fun v => ⟨u.comp v (𝟙 X) j, ?_⟩⟩
  · 
    have e1 := congrArg (fun z => u.comp z (𝟙 X) j) hv
    simp only at e1
    rwa [← DerivedArrowOver.assoc1 (a := 0) (b := j) (c := j) u r v (by omega) (by omega) (by omega), ← DerivedArrowOver.assoc1 (a := 0) (b := j) (c := j) u r v' (by omega) (by omega) (by omega),
      hu', DerivedArrowOver.id_comp, DerivedArrowOver.id_comp] at e1
  · simp only
    rw [← DerivedArrowOver.assoc1 (a := 0) (b := j) (c := j) r u v (by omega) (by omega) (by omega), hu, DerivedArrowOver.id_comp]
end EtaleCohomologyTheory
