import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.ShiftsAndUltrafilterLimits
set_option autoImplicit false

open Polynomial Filter Topology HilbertianFields HilbertianFields.HilbertianProofs.LiouvilleBound in
theorem HilbertianFields.HilbertianProofs.rootlessHilbertianOfLiouvilleBound_of_valuationRings (alg : HilbertianFields.PolynomialRootOfValuationRings) (bdd : HilbertianFields.BoundedElementsValuationSubring) (acl : HilbertianFields.AlgebraicallyClosedInUltrapower) : HilbertianFields.RootlessHilbertianOfLiouvilleBound := by
  intro I K J _ _ _ U t v t0 ht hL H g g0 hH
  by_contra! z
  obtain ⟨i₀⟩ : Nonempty J := inferInstance
  obtain ⟨j₀, l1⟩ := ((ht i₀).eventually_lt_const zero_lt_one).exists
  have := infinite_of_nontrivial_absoluteValue (v i₀) (t0 j₀) l1
  choose! a b d d0 hd using fun h m => (hH h m).2.1
  obtain ⟨a₀, n1, n2⟩ := exists_eval_ne_zero_forall_mem H d g g0 d0
  obtain ⟨h, m, S, x, iS, hx⟩ := exists_infinite_slopes_eventually_root U H (fun c j => c * t j + a₀) fun c => (eventually_eval_ne_zero_of_tendsto (v i₀) (ht i₀) n1 c).mono fun j n => z _ n
  obtain ⟨g₀, hg⟩ := exists_uniform_natDegree_bound_affine_substitution h
  obtain ⟨N, hN⟩ := hL g₀
  choose O hO using fun i => bdd I K U (v i)
  obtain ⟨π, hπ⟩ : ∃ π : (I → K) →ₐ[K] FieldUltrapower₂ U K, ∀ y, π y = ultrapowerMk₂ U y := ⟨Ideal.Quotient.mkₐ K (ultrafilterNullIdeal₈ U K), fun _ => rfl⟩
  have π0 : ∀ y, π y = 0 ↔ ∀ᶠ j in U, y j = 0 := fun y => by
    rw [← map_zero π, hπ, hπ]
    exact ultrapower_eq_iff U y 0
  have tn : π t ≠ 0 := fun e => by
    obtain ⟨j, e⟩ := ((π0 t).1 e).exists
    exact t0 j e
  have dv : ∀ (y : I → K) (n : ℕ), π y / π t ^ n = π fun j => y j / t j ^ n := fun y n => by
    rw [div_eq_iff (pow_ne_zero n tn), ← map_pow, ← map_mul]
    congr 1
    funext j
    exact (div_mul_cancel₀ _ (pow_ne_zero n (t0 j))).symm
  obtain ⟨P, r⟩ := alg K (FieldUltrapower₂ U K) J O (π t) (h.map (compRingHom (X + C a₀))) S (fun c => π (x c)) N (acl I K U)
    (fun i c => by
      rw [← π.commutes, hπ]
      exact (hO i _).2 ⟨v i c, Eventually.of_forall fun _ => le_rfl⟩) tn
    (fun i e => by
      have u := dv 1 1
      rw [map_one, pow_one, one_div] at u
      rw [u, hπ] at e
      obtain ⟨B, e⟩ := (hO i _).1 e
      exact not_eventually_inv_le_of_tendsto_zero (v i) t0 (ht i) B (by simpa using e))
    ((hH h m).1.map _) (by
      rw [HilbertianFields.HilbertianProofs.LiouvilleBound.map_compRingHom_map_evalRingHom]
      exact separable_map_evalRingHom_of_bezout (hd h m) (by simpa using n2 h m)) iS
    (fun c mc => by
      rw [← map_smul, aevalAeval_map_map, π0]
      refine (hx c mc).mono fun j e => ?_
      rw [aevalAeval_pi_apply, evalEval_map_compRingHom₂]
      simpa using e)
    (fun Δ mΔ q => by
      have le : Submodule.span K ((fun c => π (x c)) '' S) ≤ (Submodule.span K (MonicRootsAlongUltrafilter U t g₀)).map π.toLinearMap :=
        Submodule.span_le.2 (by
          rintro _ ⟨c, mc, rfl⟩
          refine ⟨x c, Submodule.subset_span ⟨h.map (compRingHom (C c * X + C a₀)), (hH h m).1.map _, hg c a₀, ?_⟩, rfl⟩
          refine (hx c mc).mono fun j e => ?_
          rw [evalEval_map_compRingHom₂]
          simpa using e)
      obtain ⟨y, my, e⟩ := le mΔ
      have e : π y = Δ := e
      subst e
      refine (π0 y).2 (hN y my fun i => ?_)
      have u := q i
      rw [dv, hπ] at u
      obtain ⟨B, u⟩ := (hO i _).1 u
      refine ⟨B, u.mono fun j w => ?_⟩
      rwa [map_div₀, map_pow, div_le_iff₀ (pow_pos ((v i).pos (t0 j)) N)] at w)
  exact (hH h m).2.2 _ (isRoot_comp_X_sub_C_of_isRoot_shift h a₀ P r)
