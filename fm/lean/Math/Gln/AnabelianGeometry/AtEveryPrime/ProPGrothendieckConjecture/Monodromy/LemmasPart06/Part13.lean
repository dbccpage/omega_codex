import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part13
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Topology Module Matrix Function Multiplicative ProPGrothendieck.CharacterVariety ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology

theorem auxiliary_claim_of_inputs_atEveryPrime (qt : SaturatedLatticeQuotients) : TAAtEveryPrime := by
  intro p hp Y U g x o s
  classical
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  obtain ⟨l, l1, l2, -⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p U g _ _ (fun N a _ => let ⟨_, a⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ a⟩
    ((Nat.dvd_prime_pow hp.out).1 (Dvd.intro _ (Subgroup.index_map_subtype _).symm |>.trans a.dvd)).imp fun _ => (·.2)) s
  rw [Sum.elim_comp_inl_inr] at l1
  choose f cf hf using exists_padic_power_one_add_X (p := p) (I := Fin g ⊕ Fin g)
  have hl : ∀ i k, l i (x k) = ofAdd (if i = k then 1 else 0) := fun i k => (l1 i).2 k
  have u : IsUniversalSurfaceCharacter x (∏ i, (f i).comp (l i)) := ⟨o, s, (continuous_finsetProd _ fun i _ => (cf i).comp (l1 i).1).congr fun y => (MonoidHom.finsetProd_apply (fun i => (f i).comp (l i)) _ y).symm, fun k => by
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single k (fun i _ n => by simp [hl, n]) (by simp)]; simp [hl, hf]⟩
  have dn := VirtuallySolubleAction.mem_closed_subgroup_of_generators_mem₄ (VirtuallySolubleAction.ub_of_uv pp u)
  have bj : ∀ ψ : U →* ℂ_[p], Continuous ψ → Set.BijOn (· ∘ x) (ContinuousTwistedCocycles ψ) {w | mu (ψ ∘ x - 1) w = 0} := fun ψ c => ⟨fun d m => (twistedCocycle_rel (continuous_and_cocycle_of_mem_Zc₂ m).2 _ _).symm.trans ((congrArg d s.2.1).trans (twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ m).2)),
    fun d m d' m' e => funext (dn ⟨⟨⟨{y | d y = d' y}, fun {a b} i j => by rw [Set.mem_setOf, (continuous_and_cocycle_of_mem_Zc₂ m).2, (continuous_and_cocycle_of_mem_Zc₂ m').2, i, j]⟩, (twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ m).2).trans (twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ m').2).symm⟩,
      fun {a} i => (twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ m).2 a).trans ((congrArg (-(_ * ·)) i).trans (twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ m').2 a).symm)⟩ (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ m).1 (continuous_and_cocycle_of_mem_Zc₂ m').1) (congrFun e)), fun w m => by
      obtain ⟨E, hE⟩ := VirtuallySolubleAction.exists_evaluation_universalCharacter (VirtuallySolubleAction.ub_of_uv pp u)
      obtain ⟨d, a, b⟩ := ((VirtuallySolubleAction.conj_range_of_forallSurfaceLayer_atEveryPrime foxVectorStatement_holds_atEveryPrime Y.odd pp u).2.1 _ (E ψ) (hE ψ c).1 w).1 ((congrArg (mu · w) (funext fun i => eq_sub_of_add_eq' (by simpa only [u.2.2.2, map_add, map_one] using (hE ψ c).2 (x i) :))).trans m)
      exact ⟨fun y => d ⟨y, trivial⟩, Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ a).1.comp (continuous_id.subtype_mk _), fun y z => (hE ψ c).2 y ▸ (continuous_and_cocycle_of_mem_Zc₂ a).2 ⟨y, trivial⟩ ⟨z, trivial⟩⟩, b⟩⟩
  refine ⟨⟨_, u⟩, Nat.sub_eq_of_eq_add ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds_atEveryPrime p Y U).2 g _ ⟨o, x, fun _ => rfl, s⟩).1, fun ψ c => ⟨bj ψ c, fun n => ?_⟩, fun A a => ?_⟩
  · let φ : Dual ℂ_[p] (Fin g ⊕ Fin g → ℂ_[p]) := ⟨⟨mu (ψ ∘ x - 1), fun v w => by simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]; congr! 1; ring⟩, fun v w => by simp only [mu, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; congr! 1; ring⟩
    have := φ.finrank_ker_add_one_of_ne_zero fun z => n (MonoidHom.ext (dn ψ.ker (isClosed_eq c continuous_const) fun i => by
      have := DFunLike.congr_fun z (Pi.single i.swap 1)
      rcases i with i | i <;> simpa [φ, mu, Pi.single_apply, sub_eq_zero, eq_comm (a := (1 : ℂ_[p]))] using this))
    rw [(LinearEquiv.ofBijective ((LinearMap.funLeft _ _ x).restrict (q := φ.ker) (bj ψ c).1) (bj ψ c).bijective).finrank_eq, Nat.eq_sub_of_add_eq this]; simp [two_mul]
  let E : Fin (g + g) ≃ Fin g ⊕ Fin g := finSumFinEquiv.symm
  have z : ∀ i, (fun y => zC p (l i y).toAdd) ∈ ContinuousTwistedCocycles (1 : U →* ℂ_[p]) := fun i => Submodule.subset_span ⟨continuous_and_injective_zC₂.1.comp (l1 i).1, by simp⟩
  have e : ∀ m ∈ A, ∀ y, m y = ∑ k, m (x (E k)) * zC p (l (E k) y).toAdd := fun m i y => by
    simpa using congrFun ((bj 1 continuous_const).2.1 (a i) (sum_mem (t := .univ) fun k _ => Submodule.smul_mem _ (m (x (E k))) (z (E k))) (funext (E.surjective.forall.2 fun j => by simp [hl, apply_ite (zC p)]))) y
  let B : Submodule ℤ_[p] (PadicIntLattice₂ p (g + g)) := ⟨⟨⟨{v | ∀ m ∈ A, ∑ k, m (x (E k)) * zC p (v k) = 0}, fun i j m o => by simp [mul_add, Finset.sum_add_distrib, i m o, j m o]⟩, by simp⟩, fun c v i m o => by simp [mul_left_comm, ← Finset.mul_sum, i m o]⟩
  obtain ⟨L, s1, s2⟩ := qt p _ B fun v i m o => by simpa [mul_left_comm, ← Finset.mul_sum, hp.out.ne_zero] using i m o
  refine ⟨_, .mk' (fun y => ofAdd (L fun k => (l (E k) y).toAdd)) fun y z => (congrArg L (funext fun k => by simp)).trans (L.map_add ..), L.continuous_on_pi.comp (continuous_pi fun k => (l1 _).1),
    s1.forall.2 fun v => (l2 (v ∘ E.symm)).imp fun y i => congrArg L (funext fun k => by simp [i]), fun y => (SetLike.ext_iff.1 s2 _).trans (forall₂_congr fun m i => by rw [e m i y]), ?_, ?_⟩
  · rw [eq_top_iff, ← L.range_eq_top.2 s1, LinearMap.range_eq_map, ← (Pi.basisFun ..).span_eq, Submodule.map_span, ← Set.range_comp]
    exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨E k, congrArg L (funext fun j => by simp [hl, Pi.single_apply])⟩)
  rintro rfl
  rw [show B = ⊥ from eq_bot_iff.2 fun v i => funext fun k => continuous_and_injective_zC₂.2 (by simpa [hl, apply_ite (zC p)] using i _ (z (E k)))]; simp [two_mul]

end ProPGrothendieck.MonodromyTensorLemmas.P
