import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.ChowFormSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.ApproximantExponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.CompatiblePoints.InvisibleClassSum

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

def baseLevelFieldEmbedding (hNL : LevelMatricesCocycle p) (Φ : Fam A) (l : ℕ) : Φ.C 0 →ₐ[ℂ_[p]] Φ.C l :=
  { Φ.φ0 l with commutes' := (hNL X A Φ.toAp.toSc l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }

theorem chAt_phi0_baseLevelHyperplane_ne_zero₂ (hNL : LevelMatricesCocycle p) (Φ : Fam A) (l : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (h : polynomialInSecondVariables p Ch (baseLevelHyperplane₃ Φ l) ≠ 0) :
    polynomialInSecondVariables p Ch (fun j => Φ.φ0 l (baseLevelHyperplane₃ Φ l j)) ≠ 0 := by
  have h1 := chAt_map_semilinear (RingHom.id _) (Φ.φ0 l) (baseLevelFieldEmbedding hNL Φ l).commutes Ch (baseLevelHyperplane₃ Φ l)
  rw [MvPolynomial.map_id] at h1
  rw [h1]
  exact fun h0 => h (MvPolynomial.map_injective _ (Φ.φ0 l).injective (by rw [h0, map_zero]))

theorem tendsto_scaled_theta_baseLevelHyperplane₂ (hNL : LevelMatricesCocycle p) (Φ : Fam A) (l : ℕ) :
    Tendsto (fun t j => (p : Φ.C l) ^ Φ.e t l j * (Φ.z l).G.θ j) NonprincipalUltrafilter (𝓝 fun j => Φ.φ0 l (baseLevelHyperplane₃ Φ l j)) := by
  obtain ⟨hinj, -, -, hθ⟩ := (hNL X A Φ.toAp.toSc l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine tendsto_pi_nhds.2 fun j => ?_
  by_cases hj : j ∈ Set.range (Φ.ι0 l)
  · obtain ⟨b, rfl⟩ := hj
    have h1 : baseLevelHyperplane₃ Φ l (Φ.ι0 l b) = (Φ.z 0).G.θ b := by
      simp [baseLevelHyperplane₃, Pi.single_apply, hinj.eq_iff, apply_ite]
    simp only [approximantExponent_iota0_eq_zero Φ.toAp, pow_zero, one_mul, h1, hθ]
    exact tendsto_const_nhds
  · have h1 : baseLevelHyperplane₃ Φ l j = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Pi.single_eq_of_ne (fun h => hj ⟨b, h.symm⟩), map_zero, mul_zero]
    rw [h1, map_zero, ← zero_mul ((Φ.z l).G.θ j)]
    refine Tendsto.mul_const _ ?_
    have hp : ‖(p : Φ.C l)‖ < 1 := by
      rw [(Φ.z l).G.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have h2 : Tendsto (fun t => Φ.e t l j) NonprincipalUltrafilter atTop :=
      tendsto_atTop_mono (fun t => yy_largeWeight Φ.toAp t l j hj)
        (tendsto_id.mono_left (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite))
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).comp h2

theorem supp_const_mul₂ {n : ℕ} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (Ch : BigradedPolynomial p n) (c : Ω) (hc : c ≠ 0)
    (y : Fin n → Ω) (h : Supp p Ch y) : Supp p Ch fun j => c * y j := by
  have h1 : ∀ t : Fin n → Ω, ∑ i, t i * (c * y i) = 0 → ∑ i, t i * y i = 0 := fun t ht => by
    apply mul_left_cancel₀ hc
    rw [mul_zero, ← ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact fun t w ht hw => h t w (h1 t ht) (h1 w hw)

theorem vis_const_mul₂ {M : L0.Mod X} (z : Pt M) (c : z.G.CC) (hc : c ≠ 0) (y : Fin (M.d + 1) → z.G.CC)
    (h : z.IsVisible₂ y) : z.IsVisible₂ fun j => c * y j := by
  have h1 : ∀ x, z.HasBlockPointAt x (fun j => c * y j) ↔ z.HasBlockPointAt x y := fun x => and_congr_right fun _ => forall_congr' fun k =>
    ⟨fun ⟨la, h⟩ => ⟨la * c, fun j => by rw [h j, mul_assoc]⟩,
      fun ⟨la, h⟩ => ⟨la * c⁻¹, fun j => by rw [h j]; field_simp⟩⟩
  obtain ⟨h0, XX, h2, h3⟩ := h
  refine ⟨fun h4 => h0 (funext fun j => (mul_eq_zero.1 (congrFun h4 j)).resolve_left hc), XX, h2, ?_⟩
  have h5 : z.etaAt XX (fun j => c * y j) = z.etaAt XX y := by
    have h6 : (fun x => z.HasBlockPointAt x fun j => c * y j) = fun x => z.HasBlockPointAt x y := funext fun x => propext (h1 x)
    exact congrArg (fun P : z.G.CC → Prop => fun i k => ∑ x ∈ @Finset.filter _ P (fun _ => Classical.propDecidable _) XX,
      (z.m x : z.G.CC) * z.eta x i k) h6
  rwa [h5]

theorem vis_dim_one_and_vis_of_spec_hyperplane (hI : In p) (hG : G0 X) (Φ : Fam A) (l t : ℕ) (y : Φ.J l → Φ.C l) (hy : (Φ.zt t l).IsVisible₂ y) :
    Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧ ∀ y' : Φ.J l → Φ.C l, y' ≠ 0 →
      Spec p y y' → ∑ j, (Φ.z l).G.θ j * y' j = 0 → (Φ.zt t l).IsVisible₂ y' := by
  have h := (hI.ab X hG.2.2 _ (Φ.zt t l) (Φ.full l) (Φ.n3 l)).2 (Φ.lev t l) y hy
  exact ⟨h.1, fun y' a b c => (h.2.1 y' a b c).1⟩

end
end AbsoluteGrothendieck.LevelTower.Yy
