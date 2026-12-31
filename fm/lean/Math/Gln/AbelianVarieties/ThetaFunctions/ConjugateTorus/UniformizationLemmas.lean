import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.Main
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

namespace ThetaGeometricPoints.ExponentialDifferentials

open Five Filter Topology CategoryTheory AlgebraicGeometry ValuativeLift ComplexPointConvergence MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem differentiableAt_ev_uniformization {F : Type} [Field F] {n : ℕ} {A : AbVar F} (C : Et A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ AdditiveValuedPoints A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).mor ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).mor ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).mor W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, eo⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = tr o ≫ C.θ := by rw [eo, tr_comp, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := chart1 (n := n) o
  have b0 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1 : e₀.symm 0 = o := by rw [← b0, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3⟩ : ∃ e : OpenPartialHomeomorph (sO F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (tr w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = tr (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (open_emb C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (open_emb C.θ), fun _ => rfl⟩
  have an : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : sO F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      tr (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (tr (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ := loc C.θ h (congrArg lf (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hZ (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((hZ f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
    filter_upwards [(hZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsChart e := ⟨e1, by rw [ho, e2, b0], by
    simp only [e3, mul_tr]
    refine an _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← mul_tr, Prod.fst_zero, Prod.snd_zero, b1, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := compact (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := ComplexPointConvergence.main A
  obtain ⟨u, u1, u2, u3, ⟨k, k1, k2, k3⟩, -⟩ := exp_pack hc hd
  have dk : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [k2]; exact (a3 a).differentiableAt)
      k3.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ lf (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ lf (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (lf (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := exists_chart_at (u z).toMul
    have ev1 : ∀ᶠ x in 𝓝 0, lf (u (z + x)).toMul = sp (productMap w (e₀.symm (k x))).toRingHom ≫
        lf ((tr includeLeft ≫ κ) * (tr includeRight ≫ C.θ)) := k1.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3, mul_tr]; rfl
    obtain ⟨q1, q2⟩ := hol_loc (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (dk b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← ev1.self_of_nhds, add_zero]; exact hz) s
    have tz : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tz.eventually (ev1.and q1)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ q2)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tz.eventually ev1).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  exact ⟨u, u1, u2, u3, key⟩

end ThetaGeometricPoints.ExponentialDifferentials
