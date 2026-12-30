import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.GeneralOrthogonalVector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.InducedGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.JetsAndDerivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.GroupAverage

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {I : Type} {U : Ultrafilter I} {t : X.Ω} (hp : p ≠ 2) (ht : Transcendental (Qb p) t)
include ht
theorem exists_algHom_germ_eval {V : I → X.ValuationRings} (v : ∀ i, IsPlaceTrivialOnConstants ℚ_[p] (V i) ∧ t ∈ V i) (h : Tendsto (fun i => X.ev (V i) t) U cofinite)
    [Algebra (Qb p) (Germ (U : Filter I) (Qb p))] (al : ∀ c, algebraMap _ (Germ (U : Filter I) (Qb p)) c = Germ.ofFun fun _ => c) :
    ∃ α : X.Ω →ₐ[Qb p] Germ (U : Filter I) (Qb p), ∀ f, α f = Germ.ofFun fun i => X.ev (V i) f := by
  have m : ∀ f, ∀ᶠ i in U, f ∈ V i := fun f => (h.eventually (eventually_cofinite_mem_of_mem_PP ht f)).mono fun i k => k _ ⟨(v i).1, (v i).2, rfl⟩
  exact ⟨⟨⟨⟨⟨fun f => Germ.ofFun fun i => X.ev (V i) f, Germ.coe_eq.2 (.of_forall fun i => placeValue_one (v i).1)⟩, fun f g => Germ.coe_eq.2 (((m f).and (m g)).mono fun i k => place_ev_mul (v i).1 k.1 k.2)⟩,
    Germ.coe_eq.2 (.of_forall fun i => place_ev_zero (v i).1), fun f g => Germ.coe_eq.2 (((m f).and (m g)).mono fun i k => place_ev_add (v i).1 k.1 k.2)⟩,
    fun c => (Germ.coe_eq.2 (.of_forall fun i => placeValue_const (v i).1 c)).trans (al c).symm⟩, fun _ => rfl⟩
include hp
theorem exists_eq_of_sum_mul_eq_zero {K : Type} [Field K] [Algebra (Qb p) K] (α β : X.Ω →ₐ[Qb p] K) {n : ℕ} {f H : Fin n → X.Ω} (f0 : f ≠ 0) (li : LinearIndependent (Qb p) H) (e : ∑ r, α (f r) * β (H r) = 0) (x : X.Ω) :
    ∃ y, α y = β x := by
  let := α.toRingHom.toAlgebra
  by_contra n
  have tr : Transcendental X.Ω (β x) := fun a => n ((exists_eq_algebraMap_of_isAlgebraic₂ a).imp fun _ => Eq.symm)
  obtain ⟨δ, hδ⟩ := exists_derivation_of_algebraicIndependent (x := fun _ : Unit => β x) (algebraicIndependent_unique_type_iff.2 tr) 1
  obtain ⟨D, dt⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp ht
  have z : ∀ y, δ (α y) = 0 := δ.map_algebraMap
  have c : ∀ y, δ (β y) = β (D y) * δ (β t) := fun y => (chain_rule_general_point X.dim dt y).elim fun _ k => k.2 K β (δ.restrictScalars ℤ) fun c _ => α.commutes c ▸ z _
  have t0 : δ (β t) ≠ 0 := fun o => by simpa [c x, o] using hδ ()
  have w : ∀ j, ∑ r, α (f r) * β (D^[j] (H r)) = 0 := fun j => by
    induction j with
    | zero => exact e
    | succ j ih =>
      have := congrArg δ ih
      simp only [map_sum, Derivation.leibniz, z, smul_eq_mul, mul_zero, add_zero, map_zero] at this
      rw [Finset.sum_congr rfl fun r _ => by rw [c, ← mul_assoc], ← Finset.sum_mul] at this
      simpa only [Function.iterate_succ_apply'] using (mul_eq_zero.1 this).resolve_right t0
  have s : ∀ v ∈ Submodule.span X.Ω (Set.range fun j r => D^[j] (H r)), ∑ r, α (f r) * β (v r) = 0 := fun v m => by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨j, rfl⟩ := m; exact w j
    | zero => simp
    | add _ _ _ _ a b => simp [mul_add, Finset.sum_add_distrib, a, b]
    | smul a _ _ b => simp [mul_left_comm _ (β a), ← Finset.mul_sum, b]
  refine f0 (funext fun r => ?_)
  have := s (Pi.single r 1) ((span_jets_eq_top_of_linearIndependent D (fun _ o => (exists_eq_algebraMap_of_derivation_eq_zero₂ X.dim dt o).imp fun _ => Eq.symm) li).ge trivial)
  simpa [Pi.single_apply, apply_ite] using this
theorem exists_automorphism_of_sum_mul_eq_zero {K : Type} [Field K] [Algebra (Qb p) K] (α β : X.Ω →ₐ[Qb p] K) {n : ℕ} {f H : Fin n → X.Ω} (r : Fin n) (lf : LinearIndependent (Qb p) f) (li : LinearIndependent (Qb p) H)
    (e : ∑ r, α (f r) * β (H r) = 0) : ∃ θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃, ∀ x, α (θ x) = β x := by
  choose θ h using exists_eq_of_sum_mul_eq_zero hp ht α β (fun o => lf.ne_zero r (congrFun o r)) li e
  have a : Function.Injective α := α.toRingHom.injective
  let φ : X.Ω →ₐ[Qb p] X.Ω := ⟨⟨⟨⟨θ, a (by simp [h])⟩, fun _ _ => a (by simp [h])⟩, a (by simp [h]), fun _ _ => a (by simp [h])⟩, fun _ => a (by simp [h])⟩
  refine ⟨(AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, fun y => ?_⟩).restrictScalars _, mem_Fx_iff_forall_apply_eq.2 fun _ ⟨c, o⟩ => o ▸ φ.commutes c, h⟩
  exact (exists_eq_of_sum_mul_eq_zero hp ht β α (fun o => li.ne_zero r (congrFun o r)) lf (by simpa only [mul_comm] using e) y).imp fun x o => a ((h x).trans o)
omit ht hp [Fact p.Prime]
theorem movingZerosFinitelyManyBranches_holds : movingZerosFinitelyManyBranches := by
  intro p _ X hp Q _ _ _ _ _ _ A tg nc nh n f H lf li lw
  have ht := A.mp.rc.1
  obtain ⟨-, _, -, -, G, -, sp, -⟩ := weightsZeroAndOne_holds p X hp Q A tg ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
  let T := {θ // θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ ∑ r, f r * θ (H r) = 0}
  let R : T → A.P × A.P → Prop := fun θ x => ∃ U : A.P, θ.1 • U.1 = x.1.1 ∧ A.AreConjugatePlaces₂ ⊤ U x.2
  let Φ := comap Prod.fst A.𝓩 ⊓ 𝓟 {x : A.P × A.P | ∑ r, X.ev x.1 (f r) * X.ev x.2 (H r) = 0 ∧ ∃ r, X.ev x.2 (H r) ≠ 0}
  suffices Φ ⊓ ⨅ θ, 𝓟 {x | ¬ R θ x} = ⊥ by
    obtain ⟨S, s1, S', s2, e⟩ := inf_eq_bot_iff.1 this
    obtain ⟨J, fJ, E, e1, rfl⟩ := mem_iInf.1 s2
    refine ⟨Subtype.val '' J, fJ.image _, by rintro _ ⟨θ, -, rfl⟩; exact θ.2, (eventually_comap.1 (mem_inf_principal.1 s1)).mono fun V k W z => by_contra fun o => ?_⟩
    push Not at o
    exact e.le ⟨k (V, W) rfl ⟨z, o.1⟩, Set.mem_iInter.2 fun θ => e1 θ fun ⟨U, a, b⟩ => o.2 _ ⟨_, θ.2, rfl⟩ U a b⟩
  by_contra ne
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le _ (h := ⟨ne⟩)
  obtain ⟨⟨u1, u2⟩, u3⟩ := (le_inf_iff.1 hU).imp le_inf_iff.1 le_iInf_iff.1
  replace u1 : Tendsto Prod.fst (U : Filter (A.P × A.P)) A.𝓩 := tendsto_iff_comap.2 u1
  replace u2 : ∀ᶠ x in (U : Filter (A.P × A.P)), _ := le_principal_iff.1 u2
  have mf := u1.eventually (eventually_all.2 fun r => eventually_places_of_eventually_cofinite (eventually_cofinite_mem_of_mem_PP ht (f r)))
  rcases (U.map fun x => X.ev x.2 A.t).le_cofinite_or_eq_pure with o | ⟨c, o⟩
  · let := ((Germ.coeRingHom (U : Filter (A.P × A.P))).comp (Pi.constRingHom _ (Qb p))).toAlgebra
    obtain ⟨α, hα⟩ := exists_algHom_germ_eval (U := U) ht (fun x => ⟨x.1.2.1, x.1.2.2.1⟩) ((tendsto_comap_iff (g := fun V : A.P => X.ev V A.t)).1 u1) fun _ => rfl
    obtain ⟨β, hβ⟩ := exists_algHom_germ_eval (U := U) ht (fun x => ⟨x.2.2.1, x.2.2.2.1⟩) o fun _ => rfl
    have e : ∑ r, α (f r) * β (H r) = 0 := by
      simp only [hα, hβ, ← Germ.coe_mul]
      exact (map_sum (Germ.coeRingHom _) _ _).symm.trans (Germ.coe_eq.2 (u2.mono fun x k => by simpa using k.1))
    obtain ⟨x, -, r, -⟩ := u2.exists
    obtain ⟨θ, c, h⟩ := exists_automorphism_of_sum_mul_eq_zero hp ht α β r lf li e
    have cs : ∀ a, θ (X.c a) = X.c a := fun a => mem_Fx_iff_forall_apply_eq.1 c _ ⟨a, rfl⟩
    have q : ∀ y, ∀ᶠ x in (U : Filter (A.P × A.P)), y ∈ θ⁻¹ • x.1.1 ∧ X.ev (θ⁻¹ • x.1.1) y = X.ev x.2 y := fun y =>
      ((u1.eventually (eventually_places_of_eventually_cofinite (eventually_cofinite_mem_of_mem_PP ht (θ y)))).and (Germ.coe_eq.1 ((hα _).symm.trans ((h y).trans (hβ _))))).mono fun x k => by
        have m : y ∈ θ⁻¹ • x.1.1 := mem_smul_valuationSubring_iff_inv_apply_mem.2 k.1
        exact ⟨m, by rw [← ev_smul_apply_of_fixes_c (Pl_smul_valuationSubring x.1.2.1 _) cs m, smul_inv_smul]; exact k.2⟩
    obtain ⟨x, ⟨a, b⟩, k⟩ := (((q A.t).and (eventually_all.2 fun i => q (G i))).and (le_principal_iff.1 (u3 ⟨θ, c, α.toRingHom.injective (by simpa [h] using e)⟩))).exists
    have v := Pl_smul_valuationSubring x.1.2.1 θ⁻¹
    refine k ⟨⟨_, v, a.1, a.2 ▸ x.2.2.2.2⟩, smul_inv_smul _ _, nh _ _ fun ω l z => ?_⟩
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 l)
    rw [(sum_smul_mem_and_eval_sum x.2.2.1 d fun i => ((sp _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1 _).2, ← z, (sum_smul_mem_and_eval_sum v d fun i => (b i).1).2]
    simp only [(b _).2]
  · obtain ⟨Z, -, fZ, hZ⟩ := exists_finite_place_representatives hp ht (re_le A.mp.rc A.mp.ft) (homomorphismSpace_gm_of_rc A.mp.rc) (Set.finite_singleton c)
    have o' : ∀ᶠ x in (U : Filter (A.P × A.P)), X.ev x.2 A.t = c := (congrArg Ultrafilter.toFilter o).le (singleton_mem_pure (a := c))
    obtain ⟨W, -, k⟩ := (Ultrafilter.eventually_exists_mem_iff fZ).1 (o'.mono fun x k => hZ x.2 ⟨x.2.2.1, x.2.2.2.1, k⟩)
    replace k : ∀ᶠ x in (U : Filter (A.P × A.P)), ∀ r, X.ev x.2 (H r) = X.ev W (H r) := k.mono fun x ⟨s, a, b⟩ r => b ▸ eval_smul_eq_of_mem_fibreSums (O := ⊤) ⟨a, trivial⟩ (lw r).1 W
    obtain ⟨x, a, -, r, b⟩ := (k.and u2).exists
    obtain ⟨y, ⟨a1, a2⟩, a3, a4, -⟩ := ((mf.and (u1.eventually (eventually_places_of_eventually_cofinite (((ev_holds₂ p X hp).2 _ ht).2.2 _ fun z =>
      b ((a r).trans (Fintype.linearIndependent_iff.1 lf (fun r => X.ev W (H r)) z r)))))).and (k.and u2)).exists
    refine ((valuation_eq_one_iff_mem_and_ev_ne_zero y.1.2.1).1 a2).2 ?_
    simpa only [(sum_smul_mem_and_eval_sum y.1.2.1 _ a1).2, a3, mul_comm] using a4
end ProPGrothendieck.HyperbolicCurves
