import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial Classical

theorem coe_aeval_tA_eq_aeval {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} (t : Fin d → Ω) (f : MvPolynomial (Fin d) k) : (aeval (tA k t) f).1 = aeval t f :=
  DFunLike.congr_fun (comp_aeval (tA k t) (CoordinateIntegralClosure k t).val) f

theorem unq_of_sml_pts : SmallSetProperties → RationalPointProperties → SpanOffSmallSet := fun hS hP k _ _ _ _ d Ω _ _ _ t tb n _ m v w h => by
  obtain ⟨s1, s2, s3, s4, -⟩ := hS k d
  obtain ⟨p1, -, -, p4, p5, -⟩ := hP k d Ω t tb
  by_contra c
  obtain ⟨φ, φw, φv⟩ := Submodule.exists_le_ker_of_notMem c
  have hφ : ∀ z : n → Ω, φ z = ∑ i, z i * φ (Pi.single i 1) := fun z => by
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]; congr 2; funext j; simp [Pi.single_apply, eq_comm]
  choose f f0 hf using fun i => p5 (φ (Pi.single i 1))
  let u : n → CoordinateIntegralClosure k t := fun i => aeval (tA k t) (∏ j ∈ Finset.univ.erase i, f j) * ⟨_, hf i⟩
  have hu : ∀ z : n → CoordinateIntegralClosure k t, (∑ i, z i * u i).1 = aeval t (∏ j, f j) * φ fun i => z i := fun z => by
    rw [hφ, Finset.mul_sum, AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul]
    simp only [u, MulMemClass.coe_mul, coe_aeval_tA_eq_aeval]; ring
  have n0 : ∑ i, w i * u i ≠ 0 := fun e => by
    have := hu w
    rw [e] at this
    refine mul_ne_zero (fun e => Finset.prod_ne_zero_iff.2 (fun j _ => f0 j) (tb.1 (e.trans (map_zero _).symm))) φw this.symm
  have z0 : ∀ a, ∑ i, v a i * u i = 0 := fun a => Subtype.ext (by
    rw [hu, show φ _ = 0 from φv (Submodule.subset_span ⟨a, rfl⟩), mul_zero]; rfl)
  obtain ⟨g, g0, hg⟩ := p4 _ n0
  refine s1 (s2 _ _ ?_ (s3 Bool (fun b => cond b _ _) (Bool.forall_bool.2 ⟨h, s4 g g0⟩)))
  rintro y -
  obtain ⟨x, rfl⟩ := p1 y
  by_cases e : (fun i => x (w i)) ∈ sp v x
  · refine Set.mem_iUnion.2 ⟨true, hg x ?_⟩
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 e
    have h1 : ∀ i, x (w i) = ∑ a, r a * x (v a i) := fun i => by rw [← congrFun hr i]; simp
    have h2 : ∀ a, ∑ i, x (v a i) * x (u i) = 0 := fun a => by simpa using congrArg x (z0 a)
    simp only [map_sum, map_mul, h1, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h2, mul_zero, Finset.sum_const_zero]
  · exact Set.mem_iUnion.2 ⟨false, x, e, rfl⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
