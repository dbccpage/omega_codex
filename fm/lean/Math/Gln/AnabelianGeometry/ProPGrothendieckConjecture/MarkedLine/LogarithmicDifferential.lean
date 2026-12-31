import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.KummerLogarithmicDerivative
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PowerSeriesDerivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.AdjoinSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.MarkedLine
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CrossedProductTowers IntermediateField PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
theorem hy_eq {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] (h : Algebra.IsAlgebraic M Ω) : Nonempty (AlgebraicClosure M ≃ₐ[M] Ω) :=
  have : IsAlgClosure M Ω := ⟨‹_›, h⟩; ⟨IsAlgClosure.equiv M _ Ω⟩
set_option maxHeartbeats 800000 in
theorem differentialFormOfClass_of_rationalPointDecomposition : CompatibleRootsOfUnityExist₃ → PowerDivisibleElementsFinite → RationalPointDecomposition → DifferentialFormOfClass := by
  classical
  intro ru _ dv p _ hp K Ω _ _ _ _ _ _ F D O cv hO ε ζ c r u ch ep ur ⟨u1, un⟩ km
  obtain ⟨⟨t, ht⟩, hd, _, ha, hD⟩ := id cv
  have hq : p.Prime := Fact.out
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨G⟩ := W71.GaussFieldEmbeddings.nonempty_gaussField p 1
  let ι : K →ₐ[ℚ_[p]] Qb p := IsAlgClosed.lift
  let _ : Algebra K (Qb p) := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] K (Qb p) := .of_algebraMap_eq fun c => (ι.commutes c).symm
  have : Algebra.IsAlgebraic K (Qb p) := .tower_top (K := ℚ_[p]) K
  obtain ⟨J, hJ⟩ : ∃ J : Qb p →+* G.CC, ∀ s, J s = G.io (algebraMap (Qb p) ℂ_[p] s) := ⟨G.io.comp (algebraMap _ _), fun _ => rfl⟩
  have JC : ∀ s, J s ∈ G.C' := fun s => (G.memIffMemRangeEmbedding _).2 ⟨_, (hJ s).symm⟩
  obtain ⟨Φ, f1, f2, f3, f4⟩ := exists_hom_logDerivation_comm_derivative G ((J.comp (algebraMap K _)).comp O.subtype) (fun _ => JC _) fun a => by
    change ‖J (ι a)‖ ≤ 1
    rw [hJ, G.io_norm, show ‖algebraMap _ ℂ_[p] (ι a)‖ = spectralNorm ℚ_[p] _ (ι a) from PadicComplex.norm_extends p _, spectralNorm, minpoly.algHom_eq ι ι.injective]
    exact (NormedAlgebra.norm_eq_spectralNorm ℚ_[p] a.1).symm.trans_le ((hO _).1 a.2)
  have f0 : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun a o => PowerSeries.ext fun n => by
    simpa using f3 Unit 1 (fun _ => a) (fun _ => one_mem _) (by simp [o]) n
  obtain ⟨ω, w1, w2⟩ := exists_ringHom_extending_fractions ch Φ f0 (J.comp (algebraMap K _)) f2
  obtain ⟨e, w3⟩ := ClosedSurfaceTowers.PuncturedCurveTower.exists_ringHom_factor_of_range_le J ω fun s => (IsAlgClosed.splits ((minpoly K s).map (algebraMap K Ω))).mem_range_of_isRoot
    (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral s))) (by
      rw [Polynomial.map_map, show ω.comp _ = _ from RingHom.ext w2, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero])
  let _ : Algebra (Qb p) Ω := e.toAlgebra
  replace w3 : ∀ s, ω (algebraMap (Qb p) Ω s) = J s := w3
  have : IsScalarTower K (Qb p) Ω := .of_algebraMap_eq fun c => ω.injective ((w2 c).trans (w3 _).symm)
  have r1 : ∀ z, IsAlgebraic (Qb p) z → z ∈ (algebraMap (Qb p) Ω).range := fun z hz =>
    minpoly.mem_range_of_degree_eq_one _ z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hz.isIntegral))
  have r2 : ∀ z, IsAlgebraic K z → z ∈ (algebraMap (Qb p) Ω).range := fun z hz => r1 z (hz.tower_top _)
  have r3 : ∀ c, IsAlgebraic K (algebraMap (Qb p) Ω c) := fun c => (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  have sub : ∀ (k : Type) [Field k] [Algebra k Ω] (S : Set Ω), (∀ c, IsAlgebraic K (algebraMap k Ω c)) → ∀ z ∈ adjoin k S, z ∈ adjoin (Qb p) S := fun k _ _ S hk =>
    Subfield.closure_mono (Set.union_subset_union_left _ (by rintro _ ⟨c, rfl⟩; exact r2 _ (hk c)))
  obtain ⟨x, hxF, hx, hxa⟩ := exists_transcendental_over_algebraicClosure F hd
  let M := adjoin (Qb p) (t : Set Ω)
  have hF : ∀ z ∈ F, z ∈ M := fun z hz => sub K _ isAlgebraic_algebraMap z (ht ▸ hz)
  have tF : (t : Set Ω) ⊆ F := ht ▸ subset_adjoin K _
  have : Algebra.IsAlgebraic (Qb p)⟮x⟯ Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := (algebraicClosure K Ω)⟮x⟯) _ fun a => sub _ _ (fun c => mem_algebraicClosure_iff.1 c.2) _ a.2
  obtain ⟨_, _, _, _, -⟩ := exists_genus_of_adjoin_finset x (fun e => by
    obtain ⟨c, rfl⟩ := r1 x e
    exact hx ((r3 c).tower_top _)) t M rfl (hF x hxF)
  obtain ⟨Ψ⟩ := hy_eq (M := M) (Ω := Ω) (isAlgebraic_intermediateField_of_algebraMap_mem (A := F) _ fun a => hF _ a.2)
  have Ψ1 : ∀ z : M, Ψ (algebraMap M _ z) = z := Ψ.commutes
  have Ψ2 : ∀ s, Ψ (algebraMap (Qb p) _ s) = algebraMap (Qb p) Ω s := fun s => Ψ1 (algebraMap (Qb p) M s)
  have Ψ3 : ∀ s, Ψ.symm (algebraMap (Qb p) _ s) = algebraMap (Qb p) _ s := fun s => Ψ.symm.commutes (algebraMap (Qb p) M s)
  let ψ : GaM M → Ω ≃ₐ[F] Ω := fun γ => { (AlgEquiv.autCongr Ψ γ).toRingEquiv with commutes' := fun z => (AlgEquiv.autCongr Ψ γ).commutes ⟨z, hF z z.2⟩ }
  have ψ1 : ∀ γ z, ψ γ z = Ψ (γ (Ψ.symm z)) := fun _ _ => rfl
  have ψ2 : ∀ γ z, IsAlgebraic K z → ψ γ z = z := fun γ z hz => by
    obtain ⟨c, rfl⟩ := r2 z hz
    exact (AlgEquiv.autCongr Ψ γ).commutes (algebraMap (Qb p) M c)
  clear_value ψ
  have fix : ∀ (k : Type) [Field k] [Algebra k Ω] (T : Ω →+* Ω), (∀ c, T (algebraMap k Ω c) = algebraMap k Ω c) →
      (∀ z ∈ t, T z = z) → ∀ z ∈ adjoin k (t : Set Ω), T z = z := fun k _ _ T h1 h2 =>
    (Subfield.closure_le (t := T.eqLocusField (RingHom.id Ω))).2 (Set.union_subset (by rintro _ ⟨c, rfl⟩; exact h1 c) h2)
  obtain ⟨-, u2, u3, u4, -⟩ := (ru p Ω).2 _ (ep_epsK.map (algebraMap (Qb p) Ω))
  obtain ⟨τ, hτ, -⟩ := u3 ζ (by simpa using (ep 0).1.1) fun m => (ep m).2
  have τ0 := ((u4 τ).1 (funext hτ ▸ ep :)).ne_zero
  have km' : ∀ γ, Km p (fun m => algebraMap (Qb p) _ (algClosureRootOfUnity p m)) (τ * c (ψ γ)) γ fun m => Ψ.symm (r m) := fun γ m => Ψ.injective (by
    rw [← ψ1, km _ ((_root_.mem_fixingSubgroup_iff _).2 (ψ2 γ)), map_mul, map_pow, Ψ2, (u2 ..).2, ← hτ, Ψ.apply_symm_apply])
  have rw : ∀ m, ∃ w ∈ G.FF, w ≠ 0 ∧ ω (r m) ^ p ^ m = Φ u * w ^ p ^ m := fun m => by
    obtain ⟨f, a, v, e1, a0, v1, e2⟩ := un m
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (Qb p) a) (pow_pos hq.pos m)
    have := w1 (algebraMap K F a⁻¹ * f) (u * v ^ p ^ m) 1 (by simp [e2, a0])
    refine ⟨J d * Φ v, mul_mem (GA.mem_gaussField_of_mem_constants G (JC _)) (f1 _), mul_ne_zero ((map_ne_zero J).2 (by rintro rfl; exact a0 (by simpa [hq.ne_zero] using hd.symm)))
      ((map_ne_zero_iff _ f0).2 (by rintro rfl; simp at v1)), ?_⟩
    rw [mul_pow, mul_left_comm, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← this, hd, e1]
    simp [w2, a0]
  have u0 : Φ u ≠ 0 := (map_ne_zero_iff _ f0).2 (by rintro rfl; simp at u1)
  have r0 : ∀ m, Ψ.symm (r m) ≠ 0 := fun m => (map_ne_zero _).2 fun o => let ⟨w, _, a, b⟩ := rw m; by simp [o, u0, a, hq.ne_zero] at b
  choose! n hn using fun (W : ValuationSubring F) (o : ¬ ⊤ ≤ W) => SetLike.not_le_iff_exists.1 o
  let b := Module.finBasis ℚ_[p] K
  have hc := ch_of_vanishing_on_stabilizers (S := (hD.biUnion fun W _ => FunctionFieldAdelesRiemannRoch.finite_setOf_poles₂ (k := Qb p) (⟨n W, hF _ (n W).2⟩ : M)).toFinset) r0 km' ru
    ((t ∪ Finset.univ.image fun i => algebraMap K Ω (b i)).image Ψ.symm) (fun σ T ⟨h1, h2⟩ m => by
      let T' : Ω ≃+* Ω := (Ψ.symm.toRingEquiv.trans T).trans Ψ.toRingEquiv
      have a0 : ∀ z, T' z = Ψ (T (Ψ.symm z)) := fun _ => rfl
      have a2 : ∀ z ∈ t ∪ Finset.univ.image fun i => algebraMap K Ω (b i), T' z = z := fun z hz => by rw [a0, h2 _ (Finset.mem_image_of_mem _ hz), Ψ.apply_symm_apply]
      obtain ⟨f, -, -, e1, -⟩ := un m
      rw [← map_pow, e1, ← Ψ.injective.eq_iff, Ψ.apply_symm_apply]
      refine fix K T' (fun c => show T' _ = _ from ?_) (fun z hz => a2 z (Finset.mem_union_left _ hz)) f (ht ▸ f.2)
      rw [← b.sum_repr c, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, map_mul, a2 (algebraMap K Ω (b i)) (by simp), IsScalarTower.algebraMap_apply K (Qb p) Ω, ← IsScalarTower.algebraMap_apply ℚ_[p], a0, Ψ3, h1, σ.commutes, Ψ2])
    fun V hV W o δ d => by
      let U := W.comap (Ψ.symm : Ω →+* AlgebraicClosure M)
      have mU : ∀ z : M, z.1 ∈ U ↔ z ∈ V.1 := fun z => by rw [← o, ← Ψ1]; exact show Ψ.symm _ ∈ W ↔ _ by rw [Ψ.symm_apply_apply]; rfl
      have pl : IsPlaceTrivialOnConstants K U := ⟨fun e => V.2.2 (top_unique fun z _ => (mU z).1 (e ▸ trivial)), fun z hz => by
        obtain ⟨s, rfl⟩ := r2 z hz
        exact (mU (algebraMap (Qb p) M s)).2 (V.2.1 s)⟩
      have eU : U.comap (ψ δ : Ω →+* Ω) = U := SetLike.ext fun z => show Ψ.symm (ψ δ z) ∈ W ↔ Ψ.symm z ∈ W by rw [ψ1, Ψ.symm_apply_apply, ← d]
      rw [ur U pl (fun a => hV ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion a fun o => (hn (U.comap (algebraMap F Ω)) fun l => pl.1 (top_unique fun z _ =>
        mem_valuationSubring_of_isIntegral_base (K := F) U (fun y => l (show y ∈ (⊤ : ValuationSubring F) from trivial)) (Algebra.IsIntegral.isIntegral z))).2 ((mU _).2 o)))) _ fun y m => ?_, mul_zero]
      obtain ⟨a, e⟩ := (dv K Ω F D U cv).1 pl y m
      have := U.valuation.map_sub_lt ((valuation_comap_algEquiv_lt_one_iff _ U (ψ δ) _).1 (eU.symm ▸ e)) e
      rwa [map_sub (ψ δ), ψ2 δ a (mem_algebraicClosure_iff.1 a.2), sub_sub_sub_cancel_right] at this
  have wF : ∀ f : F, ω f ∈ G.FF := fun f => let ⟨a, b, o, e⟩ := ch.2 f; eq_div_of_mul_eq ((map_ne_zero_iff _ f0).2 o) (w1 f a b e) ▸ div_mem (f1 _) (f1 _)
  obtain ⟨Dv, hv⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext (genOver_self_zero_X₃ G))
  obtain ⟨d1, d2⟩ := f4 _ Dv hv
  obtain ⟨y, hy⟩ := ch.1
  have wy : ω.comp (Ψ : AlgebraicClosure M →+* Ω) (algebraMap M _ ⟨y, hF _ y.2⟩) = Φ X := by simpa [Ψ1] using w1 y X 1 (by simp [hy])
  obtain ⟨⟨g, hg⟩, h1⟩ := exists_logDeriv_form_of_kummer r0 km' hp hc G (ω.comp (Ψ : AlgebraicClosure M →+* Ω)) (fun s => by simp [Ψ2, w3, hJ]) (fun z => by
    obtain ⟨n, α, f, e⟩ := exists_sum_eq_of_mem_adjoin tF z.2
    simpa [Ψ1, e, w3] using sum_mem fun i _ => mul_mem (GA.mem_gaussField_of_mem_constants G (JC _)) (wF _)) hv (wy ▸ d1) (f1 u) fun m => let ⟨w, a, _, b⟩ := rw m; ⟨w, a, by simpa using b⟩
  refine ⟨?_, fun o s hs => ?_⟩
  · rw [wy, d2 u, mul_right_comm, mul_left_inj' d1] at hg
    obtain ⟨n, α, f, e⟩ := exists_sum_eq_of_mem_adjoin tF g.2
    obtain ⟨b, b0, hb⟩ := exists_common_denominator_of_isOpenDiscChart ch f
    choose a ha using hb
    obtain ⟨l, hl⟩ := (Algebra.linearMap K (Qb p)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K (Qb p)).injective)
    have l1 : l 1 = 1 := by simpa using LinearMap.congr_fun hl 1
    have := sum_algebraMap_mul_eq_zero_of_coeff_sum_eq_zero (fun i => l (Option.elim i (-1) α)) (fun i => Option.elim i (PowerSeries.derivative (R := O) u * b) fun i => a i * u) fun n => by
      have := f3 _ (fun i => J (Option.elim i (-1) α)) (fun i => Option.elim i (PowerSeries.derivative (R := O) u * b) fun i => a i * u) (fun _ => JC _) (by
        simp [← hg, Ψ1, e, w3, ← fun i => w1 _ _ _ (ha i), Finset.sum_mul, mul_assoc, mul_comm (Φ b)]) n
      simp only [RingHom.comp_apply, ← map_mul, ← map_sum, _root_.map_eq_zero, mul_comm _ (algebraMap K (Qb p) _), ← Algebra.smul_def] at this
      simpa only [map_sum, map_smul, map_zero, smul_eq_mul, mul_comm _ (l _), ValuationSubring.subtype_apply] using congrArg l this
    refine ⟨∑ i, algebraMap K F (l (α i)) * f i, mul_right_cancel₀ ((map_ne_zero_iff _ integralSeriesToLaurent_injective).2 b0) ?_⟩
    simpa [l1, ← ha, Finset.sum_mul, mul_assoc, mul_comm (io O b), neg_add_eq_zero] using this
  let γ : Ω ≃ₐ[M] Ω := { s.toRingEquiv with commutes' := fun z => fix (Qb p) s.toRingEquiv (fun c =>
    (_root_.mem_fixingSubgroup_iff _).1 hs _ (r3 c)) (fun z hz => s.commutes ⟨z, tF hz⟩) z z.2 }
  obtain ⟨δ, hδ⟩ := (AlgEquiv.autCongr Ψ).surjective γ
  rw [← show ψ δ = s from AlgEquiv.ext fun z => (ψ1 ..).trans (DFunLike.congr_fun hδ z)]
  exact (mul_eq_zero.1 (h1 (o ▸ map_one Φ) δ)).resolve_left τ0
end ProPGrothendieck.MarkedLine
