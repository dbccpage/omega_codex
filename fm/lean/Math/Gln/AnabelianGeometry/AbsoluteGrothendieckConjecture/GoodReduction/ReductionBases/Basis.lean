import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.Coordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.SimpleExtensionIndependence

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.ClassGroupPTorsion.C (poleDivisor₇)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

open scoped IntermediateField

theorem on_tr (s : R.O) (hs : Transcendental κ (R.r s)) : Transcendental k (s : X.F) := by
  have h : LinearIndependent κ fun n : ℕ => R.r (s ^ n) := by
    simp only [map_pow]
    exact on_pow hs
  have h2 := on_indep R _ h
  exact on_trans (by simpa using h2)

theorem on_scale (s : R.O) (hs : Transcendental κ (R.r s)) (d : k[X]) (hd : aeval (s : X.F) d ≠ 0) :
    ∃ (a : k) (h : aeval (s : X.F) (C a * d) ∈ R.O), R.r ⟨_, h⟩ ≠ 0 := by
  have h : LinearIndependent κ fun n : ℕ => R.r (s ^ n) := by
    simp only [map_pow]
    exact on_pow hs
  have hd0 : d ≠ 0 := fun e => hd (by rw [e, map_zero])
  obtain ⟨j, hj, hj0, hm⟩ := on_max R (Finset.range (d.natDegree + 1)) d.coeff d.natDegree
    (Finset.self_mem_range_succ _) (leadingCoeff_ne_zero.2 hd0)
  obtain ⟨o, ho, e⟩ := on_core R _ h _ _ j hj hj0 hm
  have e2 : aeval (s : X.F) (C (d.coeff j)⁻¹ * d) = (o : X.F) := by
    have e3 : aeval (s : X.F) d = algebraMap k X.F (d.coeff j) * (o : X.F) := by
      rw [aeval_eq_sum_range, ← e]
      rfl
    rw [map_mul, aeval_C, e3, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hj0, map_one, one_mul]
  refine ⟨(d.coeff j)⁻¹, e2 ▸ o.2, ?_⟩
  rwa [show (⟨_, e2 ▸ o.2⟩ : R.O) = o from Subtype.ext e2]

theorem existsBasisWithReducedBasis_holds : ExistsBasisWithReducedBasis R := by
  intro s hs
  obtain ⟨_, h1⟩ := ClassGroupPTorsion.C.finrank_eq_deg_poleDivisor₂ hs.1
  obtain ⟨_, h2⟩ := ClassGroupPTorsion.C.finrank_eq_deg_poleDivisor₂ (on_tr R s hs.1)
  have hN : Module.finrank κ⟮R.r s⟯ Y.F = Module.finrank k⟮(s : X.F)⟯ X.F := by
    have := hs.2
    omega
  choose u hu using fun i : Fin (Module.finrank κ⟮R.r s⟯ Y.F) => R.onto (Module.finBasis κ⟮R.r s⟯ Y.F i)
  have h3 : LinearIndependent κ fun p : ℕ × Fin (Module.finrank κ⟮R.r s⟯ Y.F) => R.r (s ^ p.1 * u p.2) := by
    simp only [map_mul, map_pow, hu]
    exact on_pow_mul hs.1 _ (Module.finBasis κ⟮R.r s⟯ Y.F).linearIndependent
  refine ⟨_, u, h3, fun f => ?_⟩
  have h4 : LinearIndependent k⟮(s : X.F)⟯ fun i : Fin (Module.finrank κ⟮R.r s⟯ Y.F) => (u i : X.F) :=
    on_of_pow (s : X.F) _ (on_indep R _ h3)
  have h5 : f ∈ Submodule.span k⟮(s : X.F)⟯
      (Set.range fun i : Fin (Module.finrank κ⟮R.r s⟯ Y.F) => (u i : X.F)) := by
    rw [h4.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hN])]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h5
  obtain ⟨d, q, hd, e⟩ := on_den (s : X.F) c
  obtain ⟨a, h, ha⟩ := on_scale R s hs.1 d hd
  refine ⟨C a * d, h, fun i => C a * q i, ha, ?_⟩
  rw [← hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, ← e, mul_assoc, mul_assoc, mul_assoc]
  rfl

end
end AbsoluteGrothendieck.ReductionOfPlaces
