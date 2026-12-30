import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.NoLineKeepsTraces
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05


noncomputable section

namespace ProPGrothendieck.BigImage₂
open Matrix Multiplicative AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D Module
open ProPGrothendieck.MonodromyTensorLemmas.K (PreservesLinesSemilinearly en SelectionMatrix₃ WedgeMatrix₂ transpose_mul_eq_smul_one_sub_vecMulVec entry_eq_wedgeMatrix_mul)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical

section
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {D : CharacterVariety.DerivationFamily p h} {f : padicIntMvPowerSeries p h}
variable {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} (X : FdAtEveryPrime p W)

def cohomologyTraceSeriesAtEveryPrime (n : G) : padicIntMvPowerSeries p X.h := (X.J n).1.trace - 1 - X.u n

theorem frame_covector_dotProduct_vector_eq_zero_atEveryPrime : X.d ⬝ᵥ X.ρ = 0 := by simp [X.hd, vecMul_J_dotProduct_eq_neg_mu, SurfaceGroupOuterActions.mu, mul_comm]

theorem keeps_line_and_hyperplane_of_mem_ker_atEveryPrime {n} (m : n ∈ X.g.ker) : PreservesLinesSemilinearly X.ρ X.d id (X.J n).1 1 (X.u n) := by
  have := (X.ok.2.2.2.2.2.2.2.2.1 n).1
  rwa [M.ringAction_eq_one_of_mem_ker_atEveryPrime X m] at this
variable {X} {ev : Pt p X.h}

theorem exists_complement_indices_eval_ne_zero_atEveryPrime (t : Tq ev) (o : ¬ IsPointOfLevel ev 0) : ∃ i j, ∃ c : Fin (Fintype.card (Fin X.U.g ⊕ Fin X.U.g) - 2) → _, IsComplementIndexing c i j ∧ ev (X.ρ i * X.d j) ≠ 0 := by
  obtain ⟨i, q⟩ := Function.ne_iff.1 fun e => o ((FdAtEveryPrime.l0 t).2 e)
  obtain ⟨c, k⟩ := exists_isComplementIndexing_of_ne (i := i) (j := i.swap) (by cases i <;> simp)
  refine ⟨i, _, c, k, ?_⟩
  rcases i with l | l <;> simpa [X.hd, Matrix.J, vecMul_fromBlocks, vecMul_neg] using q

theorem isLocallyConstant_character_of_torsion_point_atEveryPrime (t : Tq ev) : IsLocallyConstant (ev.toMonoidHom.comp X.χ) := fun s => by
  obtain ⟨n, l⟩ := t
  have := (((Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).finite_toSet.inter_of_left sᶜ).isClosed.preimage (l.1.comp X.c)).isOpen_compl
  convert this using 1
  ext y
  simp [Polynomial.mem_nthRoots (pow_pos hp.out.pos n), X.k, l.2]

theorem character_ne_one_of_not_level_zero_atEveryPrime (o : ¬ IsPointOfLevel ev 0) (t : Tq ev) : ev.toMonoidHom.comp X.χ ≠ 1 := fun e => o ((FdAtEveryPrime.l0 t).2 (funext fun i => by simpa [X.hr, sub_eq_zero] using DFunLike.congr_fun e (X.x i)))
variable [IsTopologicalGroup G] {N : Subgroup G}

theorem cohomologyTraceSeries_conj_atEveryPrime (t : Tq ev) (o : ¬ IsPointOfLevel ev 0) (nn : N.Normal) (hN : N ≤ X.g.ker) (e) {n} (m : n ∈ N) : X.σ e (cohomologyTraceSeriesAtEveryPrime X n) = cohomologyTraceSeriesAtEveryPrime X (e * n * e⁻¹) := by
  obtain ⟨i, j, c, k, z⟩ := exists_complement_indices_eval_ne_zero_atEveryPrime t o
  have := congrArg trace (subquotientMatrix_congr (c := c) (i := i) (j := j) (M.subquotientEnd_conj_atEveryPrime X coneFrameCocycles_holds_atEveryPrime nn hN e n m))
  rw [trace_subquotientMatrix k (frame_covector_dotProduct_vector_eq_zero_atEveryPrime X) (keeps_line_and_hyperplane_of_mem_ker_atEveryPrime X (hN (nn.conj_mem n m e)))] at this
  erw [trace_subquotientMatrix k (frame_covector_dotProduct_vector_eq_zero_atEveryPrime X) (keeps_line_and_hyperplane_conj (σ := (X.σ e : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) (X.ok.2.2.2.2.2.2.2.2.1 e).1 (keeps_line_and_hyperplane_of_mem_ker_atEveryPrime X (hN m)))] at this
  refine .trans ?_ (mul_left_cancel₀ (fun q => z (by rw [q, map_zero])) this)
  rw [trace_units_conj, cohomologyTraceSeriesAtEveryPrime, map_sub, map_sub, map_one, AddMonoidHom.map_trace]; rfl

theorem eval_cohomologyTraceSeries_eq_on_line_atEveryPrime (mp : MatricesAtTorsionPointAtEveryPrime) (hN : N ≤ X.g.ker) {ξ} {l : X.U.Q →* Multiplicative ℤ_[p]} (hl : ∀ y, (l y).toAdd = ξ ⬝ᵥ (X.τ y).toAdd)
    (H : ∀ η ψ : X.U.Q →* ℂ_[p], IsLocallyConstant η → IsLocallyConstant ψ → l.ker ≤ η.ker → ψ ≠ 1 → η * ψ ≠ 1 → ∀ r (ρ ρ' : N →* Matrix (Fin r) (Fin r) ℂ_[p]), IsTwistedCohomologyAction X.α ψ ρ → IsTwistedCohomologyAction X.α (η * ψ) ρ' → ∀ n, (ρ n).trace = (ρ' n).trace)
    {ev' : Pt p X.h} (t : Tq ev) (t' : Tq ev') (o : ¬ IsPointOfLevel ev 0) (o' : ¬ IsPointOfLevel ev' 0) (b : ∀ a, ξ ⬝ᵥ a = 0 → ev' (th p a) = ev (th p a)) {n} (m : n ∈ N) : ev' (cohomologyTraceSeriesAtEveryPrime X n) = ev (cohomologyTraceSeriesAtEveryPrime X n) := by
  have q {e : Pt p X.h} (t : Tq e) (o : ¬ IsPointOfLevel e 0) : ∃ ρ : N →* Matrix (Fin (Fintype.card (Fin X.U.g ⊕ Fin X.U.g) - 2)) _ ℂ_[p], IsTwistedCohomologyAction X.α (e.toMonoidHom.comp X.χ) ρ ∧ (ρ ⟨n, m⟩).trace = e (cohomologyTraceSeriesAtEveryPrime X n) := by
    obtain ⟨i, j, c, k, z⟩ := exists_complement_indices_eval_ne_zero_atEveryPrime t o
    obtain ⟨ρ, -, a, a', -⟩ := mp p G W X N _ c i j e hN k t z
    refine ⟨ρ, a, mul_left_cancel₀ z ?_⟩
    rw [← smul_eq_mul, ← trace_smul, a', ← AddMonoidHom.map_trace, trace_subquotientMatrix k (frame_covector_dotProduct_vector_eq_zero_atEveryPrime X) (keeps_line_and_hyperplane_of_mem_ker_atEveryPrime X (hN m)), map_mul, cohomologyTraceSeriesAtEveryPrime]
  obtain ⟨ρ, a, e⟩ := q t o
  obtain ⟨ρ', a', e'⟩ := q t' o'
  obtain ⟨η, u, v⟩ := exists_torsion_point_mul t' t .id (-.id)
  have w (a) : η (th p a) * ev (th p a) = ev' (th p a) := by rw [v, mul_assoc, ← map_mul, ← groupElement_add]; simp [groupElement_zero]
  have s : η.toMonoidHom.comp X.χ * ev.toMonoidHom.comp X.χ = ev'.toMonoidHom.comp X.χ := MonoidHom.ext fun y => by simpa [X.k] using w _
  rw [← e, ← e']
  refine (H _ _ (isLocallyConstant_character_of_torsion_point_atEveryPrime u) (isLocallyConstant_character_of_torsion_point_atEveryPrime t) (fun y z => show η (X.χ y) = 1 from ?_) (character_ne_one_of_not_level_zero_atEveryPrime o t) (s ▸ character_ne_one_of_not_level_zero_atEveryPrime o' t') _ ρ ρ' a (s ▸ a') _).symm
  rw [X.k, v, LinearMap.id_apply, b _ (by rw [← hl, show l y = 1 from z, toAdd_one]), ← map_mul, ← groupElement_add]; simp [groupElement_zero]

omit [IsTopologicalGroup G] in
theorem torsion_level_comp_automorphism_iff_atEveryPrime (e) (n) : IsPointOfLevel (ev.comp (X.σ e : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) n ↔ IsPointOfLevel ev n := by
  have q (ev : Pt p X.h) (e) (l : IsPointOfLevel ev n) : IsPointOfLevel (ev.comp (X.σ e : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) n := ⟨l.1.comp ((X.ad 0).2.2 e).1, fun a => (congrArg (ev · ^ _) ((X.ad a).2.2 e).2).trans (l.2 _)⟩
  refine ⟨fun l => ?_, q ev e⟩
  convert q _ e⁻¹ l using 1
  exact RingHom.ext fun f => by simp

theorem cohomologyTraceSeries_const_on_orbit_flats_atEveryPrime (h2 : 2 ≤ X.h) (t₀ : Tq ev) (o₀ : ¬ IsPointOfLevel ev 0) (nn : N.Normal) (hN : N ≤ X.g.ker) {ξ} (H : ∀ ev ev' : Pt p X.h, Tq ev → Tq ev' → ¬ IsPointOfLevel ev 0 → ¬ IsPointOfLevel ev' 0 → (∀ a, ξ ⬝ᵥ a = 0 → ev' (th p a) = ev (th p a)) → ∀ n ∈ N, ev' (cohomologyTraceSeriesAtEveryPrime X n) = ev (cohomologyTraceSeriesAtEveryPrime X n))
    {B : Submodule ℤ_[p] _} (s : IsPSaturated B) (hB : ∀ a, (∀ e, ξ ⬝ᵥ X.g e a = 0) → a ∈ B) {e e' : Pt p X.h} (t : Tq e) (b : IsTorsionPointOnFlat e B e') {n} (m : n ∈ N) : e' (cohomologyTraceSeriesAtEveryPrime X n) = e (cohomologyTraceSeriesAtEveryPrime X n) := by
  obtain ⟨D, d⟩ := (jet_statement_holds p X.h).1
  refine eval_eq_on_flat_of_derivation_eq_zero d s (fun x k => mem_saturated_dual_of_annihilator ⟨⟨⟨{x | D x (cohomologyTraceSeriesAtEveryPrime X n) = 0}, fun a b => by simp_all⟩, by simp⟩, fun c x a => by simp_all⟩ (fun x a => ?_) x fun a u => k (hB a fun g => u (dotProductEquiv ℤ_[p] _ ξ ∘ₗ (X.g g).toLinearMap) ?_)) t b
  · replace a : D ((p : ℤ_[p]) • x) (cohomologyTraceSeriesAtEveryPrime X n) = 0 := a
    rw [map_smul] at a
    exact MvPowerSeries.ext fun c => by simpa [hp.out.ne_zero] using congrArg (MvPowerSeries.coeff c) a
  refine derivation_eq_zero_of_eval_eq_on_flats d h2 _ fun v v' ⟨_, t⟩ ⟨⟨_, t'⟩, b⟩ o o' => ?_
  rw [show n = g⁻¹ * (g * n * g⁻¹) * g⁻¹⁻¹ by group, ← cohomologyTraceSeries_conj_atEveryPrime t₀ o₀ nn hN _ (nn.conj_mem n m g)]
  refine H _ _ ⟨_, (torsion_level_comp_automorphism_iff_atEveryPrime g⁻¹ _).2 t⟩ ⟨_, (torsion_level_comp_automorphism_iff_atEveryPrime g⁻¹ _).2 t'⟩ ((torsion_level_comp_automorphism_iff_atEveryPrime ..).not.2 o) ((torsion_level_comp_automorphism_iff_atEveryPrime ..).not.2 o') (fun a z => ?_) _ (nn.conj_mem n m g)
  have := ((X.ad a).2.2 g⁻¹).2
  refine (congrArg v' this).trans ((b _ (show ξ ⬝ᵥ (X.g g * X.g g⁻¹) a = 0 from ?_)).trans (congrArg v this).symm)
  rwa [← map_mul, mul_inv_cancel, map_one]

theorem form_eq_zero_of_traces_const_on_lines_atEveryPrime (mp : MatricesAtTorsionPointAtEveryPrime) (c2 : CountForAnyExpectedOrders) (pd : ExistsSecondDiscWithSplitMapsAtEveryPrime) (be : ExistsIntertwinerTensorAtEveryPrime) (lw : WeightsAndOrdersOfMixedSlotsAtEveryPrime) (hh : X.h = 2 * X.U.g) (nn : N.Normal) (hN : N ≤ X.g.ker) {ξ} (t₀ : Tq ev) (o₀ : ¬ IsPointOfLevel ev 0) {r} {ρ : N →* Matrix (Fin r) (Fin r) ℂ_[p]} (lk : IsTwistedCohomologyAction X.α (ev.toMonoidHom.comp X.χ) ρ)
    (sp : Submodule.span ℂ_[p] (Set.range ρ) = ⊤) (H : ∀ ev ev' : Pt p X.h, Tq ev → Tq ev' → ¬ IsPointOfLevel ev 0 → ¬ IsPointOfLevel ev' 0 → (∀ a, ξ ⬝ᵥ a = 0 → ev' (th p a) = ev (th p a)) → ∀ n ∈ N, ev' (cohomologyTraceSeriesAtEveryPrime X n) = ev (cohomologyTraceSeriesAtEveryPrime X n)) : ξ = 0 := by
  by_contra x0
  obtain ⟨B, hB⟩ : ∃ B : Submodule ℤ_[p] _, ∀ a, a ∈ B ↔ ∀ e, ξ ⬝ᵥ X.g e a = 0 := ⟨⨅ e, LinearMap.ker (dotProductEquiv ℤ_[p] _ ξ ∘ₗ (X.g e).toLinearMap), fun a => Submodule.mem_iInf _⟩
  have s : IsPSaturated B := fun a q => (hB a).2 fun e => by simpa [hp.out.ne_zero] using (hB _).1 q e
  obtain ⟨k, g, σ, π, P, ag, e₀, t, l0, l1⟩ := pd p G W X B (fun q => x0 (dotProduct_eq_zero_iff.1 fun a => by simpa using (hB a).1 (q.ge trivial) 1)) s fun e b m => (hB _).2 fun e' => by simpa using (hB b).1 m (e' * e)
  have tq {e : Pt p k} (t : Tq e) (b) : Tq (e.comp (π b)) := t.imp fun n l => ⟨l.1.comp (P.2 b).1, fun a => let ⟨_, _, _, q⟩ := (P.2 b).2.2.2; (congrArg (e · ^ _) (q a)).trans (l.2 _)⟩
  obtain ⟨i, j, c, ci, z⟩ := exists_complement_indices_eval_ne_zero_atEveryPrime t₀ o₀
  obtain ⟨ρ', -, -, a, a'⟩ := mp p G W X N _ c i j ev hN ci t₀ z
  obtain ⟨δ, e, pv, ml, sl⟩ := be p G W X k g σ π hh P N _ c i j _ nn hN ci rfl ⟨ev, eq_top_iff.2 (((a' _ ρ lk).2 sp).ge.trans (Submodule.span_le.2 (Set.forall_mem_range.2 fun n =>
    (Submodule.smul_mem_iff _ z).1 (Submodule.subset_span ⟨n, n.2, (a n).symm⟩))))⟩ fun n m => by
      have : π true (cohomologyTraceSeriesAtEveryPrime X n) = π false (cohomologyTraceSeriesAtEveryPrime X n) := sub_eq_zero.1 ((iwasawaAlgebraBasics_holds p k).2.2.1 _ fun v u => (map_sub ..).trans (sub_eq_zero.2
        (cohomologyTraceSeries_const_on_orbit_flats_atEveryPrime (by have := X.U.sf.1; omega) t₀ o₀ nn hN H s (fun a => (hB a).2) (tq u false) ⟨tq u true, fun b q => congrArg v (ag b q)⟩ m)))
      rw [trace_subquotientMatrix ci (frame_covector_dotProduct_vector_eq_zero_atEveryPrime X) (keeps_line_and_hyperplane_of_mem_ker_atEveryPrime X (hN m)), map_mul _ (_ * _), map_mul _ (_ * _), ← cohomologyTraceSeriesAtEveryPrime, this]; ring
  obtain ⟨D, d⟩ := (jet_statement_holds p k).1
  have w := fun v u => lw p G W X k g σ π hh P δ D v d sl u
  refine c2 p k G W g σ D P.1 d _ _ δ e 0 _ ml pv (fun v u => ⟨(w v u).1, fun l y q o => (w v u).2 (by_contra fun n => by simp [not_exists.1 n] at o) l y q (o.trans_le ?_)⟩) e₀ t (by rw [Fintype.sum_bool, if_neg l1, if_pos l0]; exact (w e₀ t).2 ⟨_, l0⟩)
  rw [Fintype.sum_bool]; split_ifs <;> simp

end

theorem noLineKeepsTracesUnderWeights_of_premises_atEveryPrime (fw : ExistsFrameOfWholeDiscAtEveryPrime) (mp : MatricesAtTorsionPointAtEveryPrime) (c2 : CountForAnyExpectedOrders) (pd : ExistsSecondDiscWithSplitMapsAtEveryPrime) (be : ExistsIntertwinerTensorAtEveryPrime) (lw : WeightsAndOrdersOfMixedSlotsAtEveryPrime) : NoLineKeepsTracesUnderWeightsAtEveryPrime := by
  intro p _ Y G _ _ _ α ca kw g7 N l nn tf cl ⟨ψ, lc, n1, r, ρ, lk, sp⟩ H
  obtain ⟨W, τ, χ, g, σ, x, ρ', d, J, u, ok, X, rfl, -, f1, f2, f3⟩ := fw p Y G α ca kw g7
  obtain ⟨ξ, hl⟩ := f3 l cl
  let X : FdAtEveryPrime p W := ⟨Y, 2 * Y.g, α, τ, χ, g, σ, x, ρ', d, J, u, ok⟩
  obtain ⟨ev, t, e, o, -⟩ := M.exists_point_cocycle_action_atEveryPrime X coneFrameCocycles_holds_atEveryPrime ψ lc (f1 ψ lc) n1
  obtain rfl : ψ = ev.toMonoidHom.comp X.χ := MonoidHom.ext fun y => (e y).trans (congrArg ev (X.k y).symm)
  have hN := (f2 N).1 tf
  obtain rfl := form_eq_zero_of_traces_const_on_lines_atEveryPrime (X := X) mp c2 pd be lw rfl nn hN t (fun q => o ((FdAtEveryPrime.l0 t).1 q)) lk sp fun _ _ t t' o o' b _ m => eval_cohomologyTraceSeries_eq_on_line_atEveryPrime (X := X) mp hN hl H t t' o o' b m
  exact MonoidHom.ext fun y => toAdd.injective ((hl y).trans (zero_dotProduct _))

end ProPGrothendieck.BigImage₂
