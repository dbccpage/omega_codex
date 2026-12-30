import Gln.GaussianModel.ArthurParameters.SquareIntegrable.ClassMatrices
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Pullback
import Gln.GaussianModel.ArthurParameters.Tower.Main
import Gln.GaussianModel.Ramanujan.Laminations.Product.Main
import Gln.GaussianModel.Ramanujan.HardFields.Main

namespace ArthurParameters.Square

open RamanujanBound Variety Lift Average

theorem twists_eq_zero {k Γ M : Type} [Field k] [Group Γ] [AddCommGroup M] [Module ℂ M] {P : Variety k} [P.Projective] {π : P.Covering Γ}
    {ρ : Representation ℂ Γ M} {B : P.Params} {s} (e : Fin s ≃ B.τ) {ζ : π.Test ρ} (z : B.theta ζ = 0) : twists (fun v => B.deg (B.block (e v))) ζ = 0 := by
  let ψ := AddMonoidAlgebra.lift ℂ (Module.End ℂ (π.Test ρ)) P.G ⟨⟨fun g => Test.twist g.toAdd, Test.twist_zero⟩, Test.twist_add⟩
  have key (l : List P.Form) (ζ) (z : (l.map fun s => Test.chern s.deg).prod ζ = 0) : ψ (l.map fun s => 1 + .single s.deg (-1)).prod ζ = 0 := by
    induction l generalizing ζ with
    | nil => simpa using z
    | cons s l ih =>
      have c : Commute (Test.twist s.deg) (l.map fun s => (Test.chern s.deg : Module.End ℂ (π.Test ρ))).prod :=
        .list_prod_right _ _ (List.forall_mem_map.2 fun _ _ => LinearMap.ext (Test.twist_chern _ _))
      rw [List.map_cons, List.prod_cons, mul_comm, map_mul]
      exact ih _ (by simpa [ψ, add_neg_eq_zero] using! (Test.chern_eq_zero_iff.1 z).symm.trans congr($c.eq ζ))
  have := key B.forms ζ z
  rw [Params.forms, List.map_map, Finset.prod_map_toList, ← e.prod_comp] at this
  simpa only [Function.comp_apply, Finset.prod_one_add, AddMonoidAlgebra.prod_single, map_sum, ψ, AddMonoidAlgebra.lift_single, LinearMap.sum_apply,
    Finset.prod_const, Finset.powerset_univ] using! this

theorem averages_of_weak {k : Type} [Field k] [IsAlgClosed k] [Countable k] (p : ℕ) [Fact p.Prime] [CharP k p] [Formal.IsLocallyFinite k p] {X : Variety k} {Γ Ω H : Type} [Group Γ]
    [MeasurableSpace Ω] [MulAction Γ Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : X.Covering Γ) (𝒞 : Colours Ω) [𝒞.Invariant Γ]
    [L : C.IsWeakLamination 𝒞] [IsSymmetric 𝒞 Γ] {ρ : Representation ℂ Γ H} (weak : WeaklyContained 𝒞 ρ) : C.Averages ρ {0} := by
  intro P _ _ π sm f _ B dom reg z hz lci ζ zero
  have := L.projective
  have := L.integral
  have := dom.good L.weakLef
  obtain ⟨-, -, lef, _, out⟩ := Covering.IsWeakLamination.of_hom 𝒞 f dom.surjective
  obtain ⟨𝔽, _, ⟨Λ⟩⟩ := out p
  obtain ⟨F, -⟩ := exists_frames p sm.out.regular (Projective.exists_polarises (X := P)).choose_spec
  obtain ⟨R, _⟩ := Tower.exists_symmetric B
  obtain ⟨O, -, start⟩ := Λ.exists_start lef sm.out
  obtain ⟨_, -, ⟨S⟩⟩ := start _ (𝔽.spaces_over k)
  obtain ⟨W, one⟩ := exists_unit (k := k) 𝔽
  obtain ⟨w, t⟩ := exists_tends (w := (·.rootEuler p 0)) (S.colouring W) F fun x m V o => by simp [GrMod.Colouring.cls_eq _ m o, S.euler, one]
  rw [← dot_euler hz]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => remove_factor hz (isWeight_euler upper) isRoots_push (Λ.tends_rootEuler lef) ℓ
    (remove_factor hz (Λ.isWeight_rootEuler lef) (isRoots_dual F) t _ fun ζ zero => ?_) ζ zero
  rw [(Tower.nearFibres' Λ R F lef reg hz lci t).dot_eq_zero (t.isWeight (isRoots_dual F) upper (Λ.isWeight_rootEuler lef)) hz weak
    (twists_eq_zero R.e zero), map_zero]

instance squareAveraging : SquareAveraging := by
  constructor
  intro k _ _ _ p _ _ _ X Γ Ω H _ _ _ _ _ C 𝒞 _ L _ ρ weak
  have := L.weak
  exact averages_of_weak p C 𝒞 weak

end ArthurParameters.Square
