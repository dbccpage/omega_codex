import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.IndexDividesRank.SemilinearModules
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.IndexDividesRank.RestrictionKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.IndexDividesRank.AdaptedBasis

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Subgroup
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime]
theorem exists_central_ne_one_mem_normal_of_isPGroup {G : Type} [Group G] [Finite G] (hG : IsPGroup p G) (N : Subgroup G) [N.Normal] (h : N ≠ ⊥) : ∃ g ∈ N, g ≠ 1 ∧ ∀ u, u * g * u⁻¹ = g := by
  obtain ⟨n, n0, e⟩ := (hG.to_subgroup N).nontrivial_iff_card.1 ((nontrivial_iff_ne_bot N).2 h)
  obtain ⟨g, a, b⟩ := (hG.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point N (e ▸ dvd_pow_self _ n0.ne') (a := 1) fun u => smul_one u
  exact ⟨g, g.2, fun o => b (Subtype.ext o.symm), fun u => congrArg Subtype.val (a (ConjAct.toConjAct u))⟩
variable (A : Subalgebra ℤ_[p] (PadicAlgCl p)) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem continuous_conjNormal₇ (O : Subgroup Q) [O.Normal] (u : Q) : Continuous (MulAut.conjNormal u : MulAut O).toMonoidHom := continuous_induced_rng.2 (show Continuous fun y : O => u * y * u⁻¹ by fun_prop)
def functionRingConj (O : Subgroup Q) [O.Normal] (u : Q) : closedFunctionRing A O →+* closedFunctionRing A O := functionRingMap A _ (continuous_conjNormal₇ O u)
theorem functionRingConj_apply_of_mem (O : Subgroup Q) [O.Normal] (o : O) (r) : functionRingConj A O o r = r := Subtype.ext (funext fun Ψ => congrArg r.1 (Subtype.ext (MonoidHom.ext fun y => show Ψ.1 (o * y * o⁻¹) = _ by
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul])))
variable [Module.Finite ℤ_[p] A] [CompactSpace Q]
theorem dvdSemilinearRank_functionRingConj_relIndex (hf : RankEqHilbertFunctionDifference) (pp : ProP p Q) (fv : ∀ O : Subgroup Q, IsOpen (O : Set Q) → HasFreeFiniteRankHomology p O) (U : Subgroup Q) [U.Normal] (n : ℕ) (O : Subgroup Q) [O.Normal] (h : O ≤ U) (op : IsOpen (O : Set Q))
    (hn : O.relIndex U = n) : dvdSemilinearRank (inclusion h) (fun u => functionRingConj A O u) (fun o => evaluationInFunctionRing A o⁻¹) n := by
  induction n using Nat.strong_induction_on generalizing O with | _ n ih
  by_cases l : U ≤ O
  · rw [← hn, relIndex_eq_one.2 l]
    exact fun _ _ _ _ _ _ _ => one_dvd _
  obtain ⟨e, he⟩ := pp O op ‹_›
  have := O.quotient_finite_of_isOpen op
  have := QuotientGroup.discreteTopology op
  let π := QuotientGroup.mk' O
  have sπ := QuotientGroup.mk'_surjective O
  have := Normal.map ‹U.Normal› π sπ
  obtain ⟨_, ⟨g, gU, rfl⟩, g1, gc⟩ := exists_central_ne_one_mem_normal_of_isPGroup (IsPGroup.of_card (G := Q ⧸ O) he) (U.map π) fun o => l (by rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at o)
  have : (zpowers (π g)).Normal := ⟨by rintro _ ⟨k, rfl⟩ u; exact ⟨k, by rw [← conj_zpow, gc]⟩⟩
  let V := (zpowers (π g)).comap π
  have OV : O ≤ V := fun y m => ⟨0, (zpow_zero _).trans ((QuotientGroup.eq_one_iff y).2 m).symm⟩
  have gV : g ∈ V := mem_zpowers _
  set q := orderOf (π g)
  have dc : ∀ v : V, ∃ (o : O) (k : Fin q), v = inclusion OV o * ⟨g, gV⟩ ^ k.1 := fun v => by
    obtain ⟨k, a, b⟩ := Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 v.2)
    exact ⟨⟨v * (g ^ k)⁻¹, (QuotientGroup.eq_one_iff _).1 (show π _ = 1 by rw [map_mul, map_inv, map_pow, b, mul_inv_cancel])⟩, ⟨k, Finset.mem_range.1 a⟩, Subtype.ext (by simp)⟩
  have VU : V ≤ U := fun v m => by
    obtain ⟨o, k, a⟩ := dc ⟨v, m⟩
    exact (show v = o * g ^ k.1 from congrArg Subtype.val a) ▸ mul_mem (h o.2) (pow_mem gU _)
  have ix : q * V.relIndex U = n := by
    rw [← hn, ← relIndex_mul_relIndex O V U OV VU, ← QuotientGroup.ker_mk' O, relIndex_ker, map_comap_eq_self_of_surjective sπ, Nat.card_zpowers]
  have q1 : 1 < q := Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨(orderOf_pos _).ne', mt orderOf_eq_one_iff.1 g1⟩
  have oV := isOpen_mono OV op
  have n0 : n ≠ 0 := hn ▸ fun o => index_ne_zero_of_finite (index_eq_zero_of_relIndex_eq_zero o)
  have ci : Continuous (inclusion OV) := continuous_inclusion OV
  obtain ⟨_, _, _, -⟩ := closedFunctionRing_compact_domain_noetherian A (fv O op)
  obtain ⟨-, _, -⟩ := closedFunctionRing_compact_domain_noetherian A (fv V oV)
  obtain ⟨a1, a2, a3, _, x, χ, a4⟩ := fv O op
  obtain ⟨b1, b2, b3, _, x', χ', b4⟩ := fv V oV
  obtain ⟨_, _, z, θ, w, z1, z2⟩ := exists_characterBasis_adapted_to_map (x := x) ⟨a1, a2, a3, a4⟩ (x' := x') ⟨b1, b2, b3, b4⟩ (inclusion OV) ci (e := e) fun w => ⟨⟨_, he ▸ O.pow_index_mem w.1⟩, rfl⟩
  obtain ⟨Θ, k⟩ := ker_functionRingMap_eq_span_X A w _ ci z1 z2
  let j := functionRingMap A _ ci
  let γ := evaluationInFunctionRing A (⟨g, gV⟩ : V)⁻¹
  have dc' : ∀ (o : O) (k : ℕ), evaluationInFunctionRing A (inclusion OV o * ⟨g, gV⟩ ^ k)⁻¹ = j (evaluationInFunctionRing A o⁻¹) * γ ^ k := fun o k => by
    rw [mul_inv_rev, ← inv_pow, map_mul, map_pow, mul_comm]
    rfl
  rw [← ix]
  refine dvdSemilinearRank_mul_of_graded_pieces (j := j) (g := ⟨g, gU⟩) (γ := γ) (fun _ _ => rfl) (fun _ => functionRingConj_apply_of_mem A V ⟨g, gV⟩ _) ⟨⟨g ^ q, (QuotientGroup.eq_one_iff _).1 (pow_orderOf_eq_one (π g))⟩, rfl, by rw [← map_pow, inv_pow]; rfl⟩ (fun s => ?_) (fun r o i => ?_)
    (fun v => by obtain ⟨o, k, rfl⟩ := dc v; exact ⟨o, k, rfl, dc' o k⟩) (fun u => ⟨MulAut.conjNormal u.1 ⟨g, gV⟩, Subtype.ext (by simp), by rw [← map_inv]; rfl⟩) ⟨1, rfl, by simp⟩
    (ih _ (by rw [← ix] at n0 ⊢; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul n0)) q1) V VU oV rfl) fun M _ _ _ P a => hf A _ _ _ M Θ _ P (a.trans k)
  · let L : (Fin q → closedFunctionRing A O) →+ ContinuousCharacterPoint p V → ℂ_[p] := .mk' (fun r => (∑ k, j (r k) * γ ^ k.1 :)) fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
    have cL : Continuous L := continuous_subtype_val.comp (continuous_finsetSum _ fun k _ => ((continuous_functionRingMap A _ ci).comp (continuous_apply k)).mul continuous_const)
    refine (closedFunctionRing_induction A L.range (isCompact_range cL).isClosed (fun y => ?_) s.1 s.2).imp fun _ => Subtype.ext
    obtain ⟨o, k, a⟩ := dc y.2⁻¹
    refine ⟨Pi.single k ⟨_, scaledEvaluationHom_mem_closedFunctionRing A (y.1, o⁻¹)⟩, (congrArg Subtype.val (Finset.sum_eq_single k (fun _ _ n => by simp [n]) (by simp))).trans (funext fun Ψ => ?_)⟩
    have := congrFun (congrArg Subtype.val (dc' o k)) Ψ
    rw [← a, inv_inv] at this
    rw [Pi.single_eq_same]
    exact (mul_assoc ..).trans (congrArg (constantsEmbedding₃ A y.1 * ·) this.symm)
  · have : NeZero q := ⟨by omega⟩
    obtain ⟨ω, a⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] q
    obtain ⟨ω, rfl⟩ := a.isUnit (NeZero.ne q)
    have b := IsPrimitiveRoot.coe_units_iff.1 a
    have gz : ∀ y : zpowers (π g), y ∈ zpowers ⟨π g, mem_zpowers _⟩ := by rintro ⟨_, k, rfl⟩; exact ⟨k, rfl⟩
    have od : orderOf ω⁻¹ ∣ orderOf (⟨π g, mem_zpowers _⟩ : zpowers (π g)) := by rw [orderOf_inv, ← b.eq_orderOf, orderOf_mk]
    let ζ : V →* ℂ_[p] := ((Units.coeHom _).comp (monoidHomOfForallMemZpowers gz od)).comp ((π.comp V.subtype).codRestrict _ fun v => v.2)
    have cζ : Continuous ζ := (continuous_of_discreteTopology (f := (Units.coeHom ℂ_[p]).comp (monoidHomOfForallMemZpowers gz od))).comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk fun v : V => v.2)
    have ζ1 : ∀ y, ζ (inclusion OV y) = 1 := fun y => (congrArg ((Units.coeHom ℂ_[p]).comp (monoidHomOfForallMemZpowers gz od)) (Subtype.ext ((QuotientGroup.eq_one_iff y.1).2 y.2))).trans (map_one _)
    have ζ2 : ζ ⟨g, gV⟩⁻¹ = ω := congrArg Units.val ((map_inv _ _).trans (inv_eq_iff_eq_inv.2 (monoidHomOfForallMemZpowers_apply_gen gz od)))
    refine Subtype.ext (funext fun Ψ => ?_)
    have := congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := fun m : Fin q => ω.1 ^ m.1) (v := fun k => (j (r k)).1 Ψ * Ψ.1 ⟨g, gV⟩⁻¹ ^ k.1) (fun m m' t => Fin.ext (a.pow_inj m.2 m'.2 t)) fun m => by
      have := congrFun (congrArg Subtype.val o) ⟨Ψ.1 * ζ ^ m.1, Ψ.2.mul (cζ.pow _)⟩
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
      refine .trans (Finset.sum_congr rfl fun k _ => ?_) this
      rw [mul_assoc, ← mul_pow, ← ζ2]
      exact congrArg₂ (· * ·) (congrArg (r k).1 (Subtype.ext (MonoidHom.ext fun y => by simp [pointComap, ζ1]))) rfl) i
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ ((Group.isUnit _).map Ψ.1).ne_zero)
end ProPGrothendieck.VirtuallySolubleAction
