import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DerivationCoordinates.IteratedDerivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Transcendence.SubfieldFunctionals

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Matrix
theorem aeval_mem_and_residue_aeval₂ {p : ℕ} [Fact p.Prime] {Y : ClosedCurveField p} (hp : p ≠ 2) {W : Y.ValuationRings} (hW : IsPlaceTrivialOnConstants ℚ_[p] W) {J : Type} (u : J → Y.Ω) (hu : ∀ j, u j ∈ W) (q : MvPolynomial J (Qb p)) :
    aeval u q ∈ W ∧ Y.ev W (aeval u q) = aeval (fun j => Y.ev W (u j)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact ⟨bas_c_mem hW a, bas_ev_c ev_holds₂ hp hW a⟩
  | add a b ha hb => simp only [map_add]; exact ⟨add_mem ha.1 hb.1, by rw [bas_ev_add ev_holds₂ hp hW ha.1 hb.1, ha.2, hb.2]⟩
  | mul_X a j ha => simp only [map_mul, aeval_X]; exact ⟨mul_mem ha.1 (hu j), by rw [bas_ev_mul ev_holds₂ hp hW ha.1 (hu j), ha.2]⟩
theorem affineModelOfSource_of (sp : ProPGrothendieck.HyperbolicCurves.CountableConstantsSpecialise) : ProPGrothendieck.HyperbolicCurves.AffineModelOfSource := by
  intro p _ Y hp t B h n G A D hB h1 li h3
  classical
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  have ht := transcendental_of_derivation_eq_one₂ h1
  obtain ⟨m, u, V, y, u0, V0, hV, uy⟩ := exists_coordinates_closed_under_derivation Y.dim h1 G
  choose Ψ z0 nz using fun j => exists_aevalAeval_eq_zero_derivative_ne_zero Y.dim ht (u j)
  choose Θ hΘ using fun j => derivation_aevalAeval (Ψ j)
  obtain ⟨α, b, L, Lb, hb⟩ := exists_specialisation_det_ne_zero (k := Qb p) sp A h3
  let ι := algebraMap (Qb p) ℂ_[p]
  let T : Fin (m + 1) → Polynomial (Polynomial (Qb p)) → MvPolynomial (Fin (m + 1)) (Qb p) := fun j q => Polynomial.aevalAeval (X 0) (X j) q
  have uT : ∀ j q, aeval u (T j q) = Polynomial.aevalAeval t (u j) q := fun j q => by rw [algHom_map_aevalAeval, aeval_X, aeval_X, u0]
  let A' : Fin n → Ix h → ℂ_[p] := fun l => Sum.elim (fun i => A l (.inr i)) fun i => -A l (.inl i)
  let c : AffineCurveWithVectorField ℂ_[p] h := ⟨m, Finset.univ.image fun j => MvPolynomial.map ι (T j (Ψ j)), fun j => MvPolynomial.map ι (V j), fun i => ∑ l, A' l i • MvPolynomial.map ι (X (y l))⟩
  let Q : Matrix (Fin 3) (Fin n) (MvPolynomial (Fin (m + 1)) (Qb p)) := Matrix.of fun e l => (mkDerivation (Qb p) V)^[e] (X (y l))
  have dQ : aeval u (Q * b.map (C : Qb p →+* MvPolynomial (Fin (m + 1)) (Qb p))).det ≠ 0 := by
    have lf : LinearIndependent (Qb p) fun j => ∑ l, b l j • G l := by
      rw [Fintype.linearIndependent_iff] at li ⊢
      intro g hg
      have : b *ᵥ g = 0 := funext (li _ (by
        rw [← hg]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]))
      have := congrArg (L *ᵥ ·) this
      simp only [Matrix.mulVec_mulVec, Lb, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact congrFun this
    have := wronskian_three_ne_zero_of_linearIndependent D (fun f => exists_eq_algebraMap_of_derivation_eq_zero₂ Y.dim h1) _ lf
    rw [AlgHom.map_det]
    convert this
    ext e j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply, Q, map_sum, map_mul, aeval_iterate_mkDerivation D u V hV, aeval_X, uy, iterate_derivation_sum_smul, aeval_C]
    simp only [Algebra.smul_def, mul_comm]
  refine ⟨c, fun E hE => ?_⟩
  have ev := ((ev_holds₂ p Y hp).2 t ht).2.2
  have co : ∀ᶠ x in cofinite, x ∉ B ∧ (∀ j, ∀ W ∈ Y.PP t {x}, u j ∈ W) ∧ (∀ j, ∀ W ∈ Y.PP t {x}, W.valuation (aeval u (T j (Polynomial.derivative (Ψ j)))) = 1) ∧
      ∀ W ∈ Y.PP t {x}, W.valuation (aeval u (Q * b.map (C : Qb p →+* MvPolynomial (Fin (m + 1)) (Qb p))).det) = 1 :=
    hB.eventually_cofinite_notMem.and ((eventually_all.2 fun j => eventually_cofinite_mem_of_mem_PP ht _).and ((eventually_all.2 fun j => ev _ (by rw [uT]; exact nz j)).and (ev _ dQ)))
  intro fin
  refine Set.not_countable_univ ((fin.countable.union ((eventually_cofinite.1 co).countable.union (hE.preimage_of_injOn ι.injective.injOn))).mono fun x _ => ?_)
  by_contra hx
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, Set.mem_preimage] at hx
  obtain ⟨hx, ⟨xB, xu, xd, xQ⟩, xE⟩ := hx
  obtain ⟨W, hW⟩ := PP_singleton_nonempty ht x
  have wx : Y.ev W t = x := hW.2.2
  refine hx ⟨⟨W, hW.1, hW.2.1, by rw [wx]; exact xB⟩, ?_, wx⟩
  let z : Fin (m + 1) → Qb p := fun j => Y.ev W (u j)
  have ez : ∀ q, aeval u q ∈ W ∧ Y.ev W (aeval u q) = aeval z q := aeval_mem_and_residue_aeval₂ hp hW.1 u fun j => xu j W hW
  have zz : ∀ q : MvPolynomial _ (Qb p), aeval u q = 0 → aeval z q = 0 := fun q e => by rw [← (ez q).2, e, bas_ev_zero ev_holds₂ hp hW.1]
  have zn : ∀ q : MvPolynomial _ (Qb p), W.valuation (aeval u q) = 1 → aeval z q ≠ 0 := fun q e => by
    rw [← (ez q).2]; exact (bas_ev_ne_zero ev_holds₂ hp hW.1 (ez q).1).2 e
  have mz : ∀ q, aeval (ι ∘ z) (MvPolynomial.map ι q) = ι (aeval z q) := aeval_comp_map_eq ι ι z fun _ => rfl
  have jz : ∀ (e : ℕ) β, sy (c.jt (ι ∘ z) e) β = ∑ l, ι (aeval z ((mkDerivation (Qb p) V)^[e] (X (y l)))) * (A *ᵥ β) l := fun e β => by
    simp only [sy, AffineCurveWithVectorField.jt, c, iterate_derivation_sum_smul, mkDerivation_iterate_map_map, map_sum, map_smul, mz, smul_eq_mul, A', Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  have wr : c.JetsLinearIndependent (ι ∘ z) := by
    have d := hb (Q.map (aeval z)) (by
      have := zn _ (xQ W hW)
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map] at this
      rwa [show b.map (aeval z ∘ C) = b by ext i j; simp] at this)
    have r := Matrix.linearIndependent_rows_of_det_ne_zero d
    unfold AffineCurveWithVectorField.JetsLinearIndependent
    rw [Fintype.linearIndependent_iff] at r ⊢
    refine fun g hg => r g (funext fun j => ?_)
    have : ∑ e : Fin 3, g e * sy (c.jt (ι ∘ z) e) (α j) = sy (∑ e : Fin 3, g e • c.jt (ι ∘ z) e) (α j) := by
      simp only [sy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hg] at this
    simp only [jz] at this
    simp only [sy, Pi.zero_apply, zero_mul, sub_self, Finset.sum_const_zero] at this
    exact this
  refine ⟨ι ∘ z, ?_, ?_, ⟨by simp [c, V0], wr.ne_zero 0, fun w hw j => ?_⟩, wr, fun e β => ?_⟩
  · simpa only [Function.comp_apply, z, u0, wx] using xE
  · intro f hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hf
    rw [mz, zz _ (by rw [uT, z0]), map_zero]
  · have a1 := hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have a2 := zz (mkDerivation (Qb p) V (T j (Ψ j))) ((aeval_iterate_mkDerivation D u V hV 1 _).trans (by rw [uT, z0]; exact map_zero D))
    have a3 := zn _ (xd j W hW)
    simp only [T, hΘ, mkDerivation_X, V0, map_add, map_mul, mul_one] at a2
    simp only [pderiv_map, mz, T, hΘ, pderiv_X, map_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval z), apply_ite ι, map_zero,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at a1
    change w j = w 0 * aeval (ι ∘ z) (MvPolynomial.map ι (V j))
    rw [mz]
    replace a2 := congrArg ι a2
    rw [map_add, map_mul, map_zero] at a2
    exact mul_left_cancel₀ ((map_ne_zero ι).2 a3) (by linear_combination a1 - w 0 * a2)
  · rw [jz]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← (ez _).2, aeval_iterate_mkDerivation D u V hV, aeval_X, uy]
    rfl
end ProPGrothendieck.HyperbolicCurves
