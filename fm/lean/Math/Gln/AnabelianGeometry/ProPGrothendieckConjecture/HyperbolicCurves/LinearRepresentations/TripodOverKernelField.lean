import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DeterminantWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.ThricePuncturedLineImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.InertiaOnRoots

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem tripod_over_kernel_fixed_field (eh : DeterminantWeightStatement) (hp : p ≠ 2) (X : ClosedCurveField p) {K : Type} [Field K] [Algebra K X.Ω] (hK : ∀ x : X.Ω, IsAlgebraic K x ↔ IsAlgebraic (Qb p) x) (t : X.Ω) [Algebra.IsAlgebraic K⟮t⟯ X.Ω]
    {e : ℕ} (U : OpenSubgroup (padicAbsGaloisGroup p)) (ρ : U →* Matrix (Fin e) (Fin e) ℤ_[p]) (cρ : Continuous ρ)
    (hρ : ∀ s : X.Au, (∃ σ ∈ ρ.ker, σ.1 = X.res s) → ∀ c, s (algebraMap K _ c) = algebraMap K _ c) (C) (tp : IsThreePointSet (K := K) t C) : HasInfiniteOuterImage₂ {p} _ C := by
  have hq : p.Prime := Fact.out
  have ht : Transcendental (Qb p) t := fun a => tp.1 ((hK t).2 a)
  have le : NuS _ C {p} ≤ NuS _ (threePointPlaces K t) {p} := sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v n => u.2.2.2 V v ((pl_and_comap_notMem_iff_isPlaceOffPunctures hK).2 ⟨⟨v.1, fun x o => v.2 x ((hK x).2 o)⟩, by
    obtain ⟨a, b, c⟩ := mem_of_valuation_mul_one_sub_eq_one V ((tp.2 V v).1 n)
    rintro x (rfl | rfl | rfl) <;> assumption⟩).2⟩
  obtain ⟨ψ, s1, s2, s3⟩ := exists_surjective_geometric_group_threePointPlaces hK (t := t)
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hq.pos
  have hw : Transcendental (Qb p) w := fun a => ht (a.pow p)
  have := isAlgebraic_adjoin_transcendental ht
  have m := mem_adjoin_simple_self (Qb p) (w ^ p)
  have et : w ^ p ^ 1 = w ^ p := by rw [pow_one]
  obtain ⟨Q, _, _, _, _, k, G⟩ := exists_isProPCurveGroup (cv_adjoin_puncturePlaces ht (w ^ p))
  obtain ⟨_, _, t, B, π, mp, id'⟩ := existsUnramifiedContinuousMap_holds p X hp _ _ Q k G
  have fx : ∀ u : Ge (Qb p)⟮w ^ p⟯, restrictScalarsAut₂ u ∈ X.PointwiseFixingSubgroup (Qb p)⟮w ^ p⟯ := fun u => mem_Fx_iff_forall_apply_eq.2 fun z hz => u.1.commutes ⟨z, hz⟩
  have pk : ∀ u, π (restrictScalarsAut₂ u) = k u := fun u => by
    obtain ⟨u', a, b⟩ := id' _ (fx u)
    rw [← b, show u' = u from Subtype.ext (AlgEquiv.ext fun z => (a z).symm)]
  intro W
  by_contra! H
  refine eh p X hp Q ⟨t, B, _, π, mp⟩ ⟨_, _, k, G, rfl, id'⟩ ?_ ?_ e U ρ cρ ?_
  · obtain ⟨u, v, r, r1, r2⟩ := exists_not_commute_on_root_sub_one hw
    refine ⟨_, fx v, _, fx u, fun o => r2 ?_⟩
    simp only [pk, ← map_mul] at o
    exact (v * u).1.symm_apply_eq.1 (proP_kernel_fixes_iterated_root ht m et r1 (n := (v * u)⁻¹ * (u * v)) (G.2.2.2.le (by rw [MonoidHom.mem_ker, map_mul, map_inv, o, inv_mul_cancel])))
  · obtain ⟨V, -, v, l, -⟩ := exists_inertia_map_root_eq_zeta_mul ht 0
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_inertia_moves_root_at_zero ht (Pl_Qb_iff_Pl_padic.1 v) (by simpa using l) et
    obtain ⟨u, hu⟩ := exists_galois_adjoin_of_fixes_constants g g1 g2
    obtain rfl : restrictScalarsAut₂ u = g := AlgEquiv.ext hu
    exact ⟨V, Pl_Qb_iff_Pl_padic.1 v, _, fx u, g3, fun e => g4 (maxProPUnramifiedKernel_fixes_tripod_root ht m (.inl et) (G.2.2.2.le ((pk u).symm.trans e)))⟩
  obtain ⟨E, hE, l⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 W.mem_nhds_one
  let b := Module.finBasis K⟮w ^ p⟯ E
  refine ⟨insert (w ^ p) (Set.range fun i => (b i).1), (Set.finite_range _).insert _, fun s hs κ ga hσ => ?_⟩
  replace hs := mem_Fx_iff_forall_apply_eq.1 hs
  let s' : X.Ω ≃ₐ[K⟮w ^ p⟯] X.Ω := .ofRingEquiv (f := s.toRingEquiv) fun y => adjoin_induction K (p := fun x _ => s x = x) (by rintro _ rfl; exact hs _ (.inl rfl))
      (hρ s hσ) (fun _ _ _ _ a b => by rw [map_add, a, b]) (fun _ _ a => by rw [map_inv₀, a]) (fun _ _ _ _ a b => by rw [map_mul, a, b]) y.2
  obtain ⟨τ, a, h⟩ := H s' (l ((mem_fixingSubgroup_iff _ _).2 fun x hx =>
    LinearMap.congr_fun (b.ext (f₁ := s'.toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun i => hs _ (.inr ⟨i, rfl⟩)) ⟨x, hx⟩))
  refine ⟨(k (ψ ⟨τ, a⟩))⁻¹, MulEquiv.ext fun q => ?_⟩
  obtain ⟨u, rfl⟩ := (G.2.2.1.comp s1) q
  obtain ⟨n, n1, n2⟩ := h u.1 u.2
  obtain ⟨v, hv⟩ : ∃ v : Ge K⟮w ^ p⟯, v = (⟨τ, a⟩ : Ge K⟮w ^ p⟯)⁻¹ * n * u * ⟨τ, a⟩ := ⟨_, rfl⟩
  have v1 : v.1 = s' * u.1 * s'⁻¹ := by
    rw [hv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, show n.1 = _ from n2]; group
  have c : s * restrictScalarsAut₂ (ψ u) * s⁻¹ = restrictScalarsAut₂ (ψ v) := by
    ext x
    change s ((ψ u).1 (s⁻¹ x)) = (ψ v).1 x
    rw [s2, s2, v1]
    rfl
  have d := (ga.2 _ (fx (ψ u))).2.2
  have z : k (ψ n) = 1 := G.2.2.2.ge (s3 {p} rfl n (le n1))
  rw [c] at d
  simp only [pk, hv, map_mul, map_inv, z, mul_one] at d
  simp [← d]
theorem kernelFieldTripod_gen (eh : DeterminantWeightStatement) (hp : p ≠ 2) {d : ℕ} (k K Ω : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Field K] [Algebra k K] [IsGalois k K]
    (ρ : (K ≃ₐ[k] K) →* GL (Fin d) ℤ_[p]) (c : Continuous ρ) (i : Function.Injective ρ) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (dm : Algebra.trdeg K Ω = 1)
    (t : Ω) [Algebra.IsAlgebraic K⟮t⟯ Ω] (C) (tp : IsThreePointSet (K := K) t C) : HasInfiniteOuterImage₂ {p} _ C := by
  obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
  let f₀ : k →ₐ[ℚ_[p]] Qb p := IsAlgClosed.lift
  let _ := f₀.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] k (Qb p) := .of_algebraMap_eq fun x => (f₀.commutes x).symm
  let f₁ : K →ₐ[k] Qb p := IsAlgClosed.lift
  let _ := f₁.toRingHom.toAlgebra
  have : IsScalarTower k K (Qb p) := .of_algebraMap_eq fun x => (f₁.commutes x).symm
  have : Algebra.IsAlgebraic k (Qb p) := .tower_top (K := ℚ_[p]) k
  have : Algebra.IsAlgebraic K (Qb p) := .tower_top (K := k) K
  let f : Qb p →ₐ[K] Ω := IsAlgClosed.lift
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower K (Qb p) Ω := .of_algebraMap_eq fun x => (f.commutes x).symm
  let _ := (f.toRingHom.comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun x => rfl
  have dd : Algebra.trdeg (Qb p) Ω = 1 := by
    rw [← dm, ← trdeg_add_eq K (Qb p) (A := Ω), trdeg_eq_zero (R := K), zero_add]
  let X : ClosedCurveField p := { Ω := Ω, dim := dd, ζ := ζ, ep := hζ }
  have : FiniteDimensional ℚ_[p] f₀.fieldRange := f₀.equivFieldRange.toLinearEquiv.finiteDimensional
  let U : OpenSubgroup (padicAbsGaloisGroup p) := ⟨f₀.fieldRange.fixingSubgroup, f₀.fieldRange.fixingSubgroup_isOpen⟩
  let g : U →* (Qb p ≃ₐ[k] Qb p) := .mk' (fun σ => { σ.1.toRingEquiv with commutes' := fun a => σ.2 ⟨_, a, rfl⟩ }) fun _ _ => rfl
  let r : U →* (K ≃ₐ[k] K) := (AlgEquiv.restrictNormalHom K).comp g
  have re : ∀ σ a, f₁ (r σ a) = σ.1 (f₁ a) := fun σ a => AlgEquiv.restrictNormal_commutes (g σ) K a
  have : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  have cr : Continuous r := FinitelyGeneratedFields.continuous_monoidHom_galois_of_eventually_fixes r fun a => ((continuous_subtype_val.tendsto' (1 : U) 1 rfl).eventually (FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq (E := ℚ_[p]) (f₁ a))).mono fun σ e => f₁.injective ((re σ a).trans e)
  refine tripod_over_kernel_fixed_field eh hp X (K := K) (fun x => ⟨fun a => a.tower_top _, fun a => a.restrictScalars K⟩) t U ((Units.coeHom _).comp (ρ.comp r)) (Units.continuous_val.comp (c.comp cr)) ?_ C tp
  rintro s ⟨σ, a, b⟩ y
  have o : r σ = 1 := i (Units.ext (a.trans (by simp)))
  have := re σ y
  rw [o, b] at this
  exact (f.commutes y ▸ (c_res_eq_apply_c (X := X) s (f₁ y)).symm.trans (congrArg X.c this.symm) :)
theorem kernelFieldTripod_of (eh : ProPGrothendieck.HyperbolicCurves.DeterminantWeightStatement) : ProPGrothendieck.HyperbolicCurves.PadicLieExtensionInfiniteImage := by
  intro p d _ k K _ _ _ _ _ _ ρ hp c i C tp
  have : Algebra.IsAlgebraic (Polynomial K) (RatFunc K) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have dm : Algebra.trdeg K (AlgebraicClosure (RatFunc K)) = 1 := by
    rw [← trdeg_add_eq K (RatFunc K), ← trdeg_add_eq K (Polynomial K) (A := RatFunc K), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  have := ((algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ => algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X)).2 tp.1).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [dm]) |>.isAlgebraic_field
  rw [Set.range_const] at this
  exact kernelFieldTripod_gen eh hp k K _ ρ c i dm _ C tp
end ProPGrothendieck.HyperbolicCurves
