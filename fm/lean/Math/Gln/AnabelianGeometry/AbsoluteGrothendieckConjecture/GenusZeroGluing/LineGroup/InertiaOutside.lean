import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.LinePlaces

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord in_value in_pole mem_iff_ord ord_inv valuation_lt_one_iff_inv_not_mem₃)
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem ge_out {n : ℕ} (y : Fin n → K) (V : Place (AA K Ω) (RatFunc (AA K Ω))) (hV : V ∉ geS K Ω y)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) = V.1)
    (δ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω) (hI : ∀ z : Ω, z ∈ O ↔ δ z ∈ O) : Out K y (iota K Ω δ) := by
  classical
  rcases lt_or_ge (ord V (RatFunc.X : RatFunc (AA K Ω))) 0 with hp | hp
  · exfalso; apply hV
    have : V = gePi K Ω := by
      by_contra hne
      have := (in_pole (ge_Pi K Ω)).2 V hne
      omega
    rw [this]; exact Finset.mem_insert_self _ _
  obtain ⟨a, ha⟩ := in_value V hp
  have ha' : 0 < ord V (xm a) := ha
  have hne : ∀ c : Fin n, algebraMap (AA K Ω) Ω a ≠ algebraMap K Ω (y c) := by
    intro c hc
    apply hV
    have e : a = algebraMap K (AA K Ω) (y c) := by
      apply (algebraMap (AA K Ω) Ω).injective
      rw [hc, ← IsScalarTower.algebraMap_apply]
    rw [e] at ha'
    have : V = gePt K Ω (algebraMap K (AA K Ω) (y c)) := place_eq_of_ord_xm_pos ha' (ge_Pt K Ω _)
    rw [this]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  have hm : ∀ f : RatFunc (AA K Ω), algebraMap (RatFunc (AA K Ω)) Ω f ∈ O ↔ f ∈ V.1 := fun f => by
    rw [← hO]; exact Iff.rfl
  refine ⟨O, algebraMap (AA K Ω) Ω a, ⟨mem_algebraicClosure_iff.1 a.2, fun c => ?_, ?_⟩, hne,
    ge_iota_geo δ, fun z => hI z⟩
  · have e : algebraMap K Ω c = algebraMap (RatFunc (AA K Ω)) Ω
        (algebraMap (AA K Ω) (RatFunc (AA K Ω)) (algebraMap K (AA K Ω) c)) := by
      rw [← IsScalarTower.algebraMap_apply (AA K Ω) (RatFunc (AA K Ω)) Ω,
        ← IsScalarTower.algebraMap_apply K (AA K Ω) Ω]
    rw [e, hm]; exact V.2.1 _
  · rw [← algebraMap_xm_eq_X_sub, ValuationSubring.mem_nonunits_iff, valuation_lt_one_iff_inv_not_mem₃ O ((_root_.map_ne_zero _).2 (xm_ne_zero _)),
      ← map_inv₀, hm, mem_iff_ord, ord_inv]
    omega

end
end AbsoluteGrothendieck.GenusZeroProLGluing
