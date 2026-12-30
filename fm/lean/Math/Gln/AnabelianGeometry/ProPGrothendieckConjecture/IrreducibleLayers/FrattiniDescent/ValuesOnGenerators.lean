import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries Filter Topology
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {h : ℕ} (x : Fin h ⊕ Fin h → V) (χ : V →* SurfacePowerSeriesRing p h)
def f2P (z y : V) (α : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h) (β : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p])) : Prop :=
  ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  (e : _ →+* R) (e₁ e₂ e₃ : SurfacePowerSeriesRing p h →+* R) (v c b : V → R), Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) ∧ e₃ (1 + X i) = e₁ (1 + X i) * e₂ (1 + X i)) →
  c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → Continuous b → (∀ s t, b (s * t) = b s + e₃ (χ s) * b t + v s * e₁ (χ s) * c t) →
  b 1 = 0 → b z - b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (β i j) * v (x i) * c (x j)
end
theorem f2_holds : F2 := by
  intro p _ Q _ _ _ _ _ _ g a b G h2 hQ h3 h4 h5 O h x χ h6 h7 y
  have fx := (foxVectorStatement_holds p Q g a b G h2 hQ h3 h4 h5 O h x χ h6 h7).1
  obtain ⟨o, sf, cχ, hχ⟩ := h7
  classical
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : CompactSpace (SurfacePowerSeriesRing p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : CompactSpace (MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p]) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map O.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  have dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D := fun D c m => SurfaceGroupOuterActions.M.mk_dense hO sf D c (by rintro (i | i) <;> exact m _)
  obtain ⟨s₁, c1, k1⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, true)) fun i => constantCoeff_X _
  obtain ⟨s₂, c2, k2⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, false)) fun i => constantCoeff_X _
  have key : ∀ s t α β, f2P x χ t 1 α β → ∃ α' β', f2P x χ (s * t) s α' β' := fun s t α β H => by
    obtain ⟨γ, hγ, -⟩ := fx s
    obtain ⟨δ, hδ, -⟩ := fx t
    refine ⟨χ s • α, Matrix.of fun i j => s₁ (χ s) * s₂ (χ s) * β i j + s₂ (γ i) * s₁ (χ s) * s₁ (δ j), ?_⟩
    intro R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
    have q1 : ∀ f, e (s₁ f) = e₁ f := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := e.comp s₁) (ce.comp c1) d1 fun i => by rw [RingHom.comp_apply, k1, (he i).1])
    have q2 : ∀ f, e (s₂ f) = e₂ f := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := e.comp s₂) (ce.comp c2) d2 fun i => by rw [RingHom.comp_apply, k2, (he i).2.1])
    have q3 : e₃ (χ s) = e₁ (χ s) * e₂ (χ s) := dn ((e₃.toMonoidHom.comp χ).eqLocus (e₁.toMonoidHom.comp χ * e₂.toMonoidHom.comp χ))
      (isClosed_eq (d3.comp cχ) ((d1.comp cχ).mul (d2.comp cχ))) (fun i => show e₃ (χ (x i)) = e₁ (χ (x i)) * e₂ (χ (x i)) by rw [hχ, (he i).2.2]) s
    have q4 := H R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
    rw [b1, sub_zero] at q4
    rw [hb, add_assoc, add_sub_cancel_left, q4, hγ R e₂ d2 v hv, hδ R e₁ d1 c hc, Finset.sum_mul, Finset.sum_mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.of_apply, map_add, map_mul, q1, q2, q3]
      ring
  let D : Subgroup O :=
    { carrier := Prod.fst '' {z : O × (_ → SurfacePowerSeriesRing p h) × (_ → _ → MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p]) | f2P x χ z.1 1 z.2.1 z.2.2}
      one_mem' := ⟨(1, 0, 0), fun R _ _ _ _ e e₁ e₂ e₃ v c b _ _ _ _ _ _ _ _ _ _ => by simp, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨⟨u, α, β⟩, h1, rfl⟩ ⟨⟨w, α', β'⟩, h2, rfl⟩
        obtain ⟨γ, δ, h3⟩ := key u w α' β' h2
        exact ⟨(u * w, α + γ, fun i j => β i j + δ i j), fun R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1 => by
          have m := h1 R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
          have n := h3 R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at m n ⊢
          linear_combination m + n, rfl⟩
      inv_mem' := by
        rintro _ ⟨⟨u, α, β⟩, h1, rfl⟩
        obtain ⟨γ, δ, h3⟩ := key u⁻¹ u α β h1
        exact ⟨(u⁻¹, -γ, fun i j => -δ i j), fun R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1 => by
          have n := h3 R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
          simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, inv_mul_cancel] at n ⊢
          linear_combination -n, rfl⟩ }
  obtain ⟨⟨y, α, β⟩, hα, rfl⟩ := dn D (isClosedMap_fst_of_compactSpace _ (isClosed_of_closure_subset fun z hz R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1 =>
    closure_minimal (t := {z : O × (_ → SurfacePowerSeriesRing p h) × (_ → _ → MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p]) | b z.1 - b 1 = ∑ i, e₃ (z.2.1 i) * b (x i) + ∑ i, ∑ j, e (z.2.2 i j) * v (x i) * c (x j)})
      (fun z (n : f2P x χ z.1 1 z.2.1 z.2.2) => n R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1) (isClosed_eq (by fun_prop) (by fun_prop)) hz))
    (fun i => ⟨(x i, Pi.single i 1, 0), fun R _ _ _ _ e e₁ e₂ e₃ v c b _ _ _ _ _ _ _ _ _ b1 => by simp [Pi.single_apply, apply_ite e₃, b1, -Fintype.sum_sum_type], rfl⟩) y
  refine ⟨α, β, fun R _ _ _ _ e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb => ?_⟩
  have b1 : b 1 = 0 := by simpa [twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ hv).2] using hb 1 1
  simpa only [b1, sub_zero] using hα R e e₁ e₂ e₃ v c b ce d1 d2 d3 he hc hv cb hb b1
end ProPGrothendieck.IR
