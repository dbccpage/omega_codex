import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CurveStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {C : IntermediateField (Qb p) X.Ω} (cv : Cv C ∅)
include cv
theorem additive_mem_of_vanishes_on_inertia {F : Ge C → ℚ_[p]} (c : Continuous F) (a : ∀ x y, F (x * y) = F x + F y) (i : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ s : Ge C, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → F s = 0) : F ∈ PadicH1OfSubfield p C := by
  refine h1_mem.2 ⟨c, a, fun x m => by_contra fun n => ?_⟩
  have := cv.2.2.2.1
  have := compactSpace_Ge C
  let f : Ge C →* Multiplicative ℚ_[p] := .mk' (ofAdd ∘ F) a
  let B := IsUltrametricDist.ball_openAddSubgroup ℚ_[p] (norm_pos_iff.2 n)
  let U := B.toAddSubgroup.toSubgroup.comap f
  have o : IsOpen (U : Set (Ge C)) := B.isOpen.preimage c
  have := U.quotient_finite_of_isOpen o
  refine lt_irrefl _ (mem_ball_zero_iff.1 (Subgroup.mem_sInf.1 m U ⟨inferInstance, o, IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun g => ?_), fun V v _ s k => show F s ∈ B from i V v s k ▸ B.zero_mem⟩))
  obtain ⟨k, e⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℚ_[p])) Padic.norm_p_lt_one).mul_const (F g)).eventually_mem (B.isOpen.mem_nhds (by simp))).exists
  exact ⟨k, (QuotientGroup.eq_one_iff (g ^ p ^ k)).2 (show (f _).toAdd ∈ B by rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]; exact e)⟩
theorem exists_linearMap_additive_forms_onto {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] {W : CurveWithCusps X} (h : X.Au → Q) (φ : Ge C →* Q) (e : ∀ v, φ v = h (restrictScalarsToAutOnGe C v)) (c : Continuous φ) (k : φ.ker ≤ MaxProPUnramifiedKernel C ∅ p) : ∃ R : (Q → ℚ_[p]) →ₗ[ℚ_[p]] AbsoluteGenusZero.N.PadicGermSpace p (Qb p) X.Ω,
    (∀ (g : X.Au) (γ : ConstantPreservingAutomorphisms (Qb p) X.Ω) f f', (∀ z, γ.1.1 z = g z) → (∀ s ∈ W.J, f (h s) = f' (h (g⁻¹ * s * g))) → R f = ac p γ (R f')) ∧ (∀ f f', (∀ s ∈ W.J, f (h s) = f' (h s)) → R f = R f') ∧
      (∀ f, f ∘ φ ∈ PadicH1OfSubfield p C → R f ∈ GermSpanOfClasses p C ∧ (R f = 0 → f ∘ φ = 0)) ∧ ∀ x ∈ GermSpanOfClasses p C, ∃ f, ContinuousOn f φ.range ∧ (∀ y ∉ φ.range, f y = 0) ∧ (∀ y ∈ φ.range, ∀ z ∈ φ.range, f (y * z) = f y + f z) ∧ R f = x := by
  obtain ⟨au, ha⟩ : ∃ au : ConstantPreservingAutomorphisms (Qb p) X.Ω → X.Au, ∀ u s, (∀ z, u.1.1 z = s z) → au u = s :=
    ⟨fun u => Classical.epsilon fun s => ∀ z, u.1.1 z = s z, fun u s a => AlgEquiv.ext fun z => (Classical.epsilon_spec (p := fun s : X.Au => ∀ z, u.1.1 z = s z) ⟨s, a⟩ z).symm.trans (a z)⟩
  have ev : ∀ᶠ u in NearIdentityFilter₃ (Qb p) X.Ω, ∃ s ∈ W.J, ∀ z, u.1.1 z = s z := by
    obtain ⟨S, a, b⟩ := (go_geo W).2
    filter_upwards [(eventually_all_finite a).2 fun z _ => mem_inf_of_left (mem_iInf_of_mem z (mem_principal_self _)), mem_inf_of_right (mem_principal_self _)] with u v w
    have q : ∀ c, u.1.1 (X.c c) = X.c c := fun c => (u.2 c).trans (by rw [w]; rfl)
    exact ⟨{ u.1.1 with commutes' c := by rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p)]; exact q _ }, b _ (mem_Fx_iff_forall_apply_eq.2 (by rintro z (m | ⟨c, rfl⟩); exacts [v z m, q c])), fun _ => rfl⟩
  let R : (Q → ℚ_[p]) →ₗ[ℚ_[p]] AbsoluteGenusZero.N.PadicGermSpace p (Qb p) X.Ω := ⟨⟨fun f => ↑(f ∘ h ∘ au), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have go : ∀ f, Gof (f ∘ φ) (R f) := fun f => ⟨_, rfl, fun u v a => congrArg f ((congrArg h (ha u (restrictScalarsToAutOnGe C v) a)).trans (e v).symm)⟩
  obtain ⟨-, ⟨ε, hε⟩, -⟩ := ge_holds p X.Ω C cv
  refine ⟨R, fun g γ f f' a b => Germ.coe_eq.2 (ev.mono fun u ⟨s, m, w⟩ => ?_), fun f f' b => Germ.coe_eq.2 (ev.mono fun u ⟨s, m, w⟩ => by simpa [ha u s w] using b s m),
    fun f m => ⟨Submodule.subset_span ⟨⟨_, m⟩, go f⟩, fun z => congrArg Subtype.val (ε.map_eq_zero_iff.1 (Subtype.ext (((hε ⟨_, m⟩ _).1 (go f)).symm.trans z)))⟩, fun x m => ?_⟩
  · show f (h (au u)) = f' (h (au (γ⁻¹ * u * γ)))
    rw [ha u s w, ha _ (g⁻¹ * s * g) fun z => γ.1.1.symm_apply_eq.2 (by simp [a, w]), b s m]
  obtain ⟨⟨l, t⟩, o⟩ := ε.surjective ⟨x, m⟩
  obtain ⟨l1, l2, l3⟩ := h1_mem.1 t
  have := cv.2.2.2.1
  have := compactSpace_Ge C
  have fl : Function.extend φ l 0 ∘ φ = l := Function.FactorsThrough.extend_comp _ fun u v w => by
    simpa [l3 _ (k (show φ (u⁻¹ * v) = 1 by simp [w]))] using (l2 u (u⁻¹ * v)).symm
  have cr : Continuous φ.rangeRestrict := c.subtype_mk _
  refine ⟨Function.extend φ l 0, continuousOn_iff_continuous_domRestrict.2 ((cr.isClosedMap.isQuotientMap cr φ.rangeRestrict_surjective).continuous_iff.2 (fl.symm ▸ l1 : Continuous (_ ∘ φ))), fun y n => Function.extend_apply' _ _ _ n, ?_,
    ((hε ⟨l, t⟩ _).1 (fl ▸ go _ :)).trans (congrArg Subtype.val o)⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  simpa only [← map_mul, show ∀ v, Function.extend φ l 0 (φ v) = l v from congrFun fl] using l2 u v
omit cv
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {N : Subgroup Q} {z : Q} (n : ∀ x, z * x * z⁻¹ ∈ N ↔ x ∈ N)
include n
theorem comp_conj_mem_newForms {f} (h : f ∈ NewForms₂ p N z) : f ∘ MulAut.conj z ∈ NewForms₂ p N z := mem_newForms_iff.2 ((mem_newForms_iff.1 h).comp (show Continuous fun x => z * x * z⁻¹ by fun_prop) n fun i => by simp [← pow_succ', pow_succ])
theorem exists_eq_sub_comp_conj_of_mem_nf {f} (h : f ∈ NewForms₂ p N z) : ∃ f' ∈ NewForms₂ p N z, f = f' - f' ∘ MulAut.conj z := by
  have m : ∀ j : ℕ, (fun x => f (z ^ j * x * (z ^ j)⁻¹)) ∈ NewForms₂ p N z := fun j => j.rec (by simpa using h) fun j i => by simpa [pow_succ, mul_assoc, Function.comp_def] using comp_conj_mem_newForms n i
  refine ⟨(p : ℚ_[p])⁻¹ • ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range i, _, Submodule.smul_mem _ _ (sum_mem fun _ _ => sum_mem fun j _ => m j), funext fun x => ?_⟩
  have : ∀ j, z ^ j * (z * x * z⁻¹) * (z ^ j)⁻¹ = z ^ (j + 1) * x * (z ^ (j + 1))⁻¹ := fun j => by simp [pow_succ, mul_assoc]
  simp only [Pi.sub_apply, Pi.smul_apply, Function.comp, Finset.sum_apply, MulAut.conj_apply, this, ← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub' fun j => f (z ^ j * x * (z ^ j)⁻¹)]
  simp [(mem_newForms_iff.1 h).2.2.2, hp.1.ne_zero]
theorem isNewForm_comp_conj_inv_sub {f : Q → ℚ_[p]} (m : z ^ p ∈ N) (a : ContinuousOn f N) (b : ∀ y ∉ N, f y = 0) (c : ∀ x ∈ N, ∀ y ∈ N, f (x * y) = f x + f y) : IsNewForm N z (f ∘ MulAut.conj z⁻¹ - f) := by
  have n' : ∀ x, MulAut.conj z⁻¹ x ∈ N ↔ x ∈ N := fun x => (n _).symm.trans (by simp [mul_assoc])
  refine ⟨(a.comp (show Continuous fun x => z⁻¹ * x * z⁻¹⁻¹ by fun_prop).continuousOn fun x => (n' x).2).sub a, fun x o => sub_eq_zero.2 ((b _ (mt (n' x).1 o)).trans (b x o).symm), fun x u y v => by
    simp only [Pi.sub_apply, Function.comp, map_mul, c _ ((n' x).2 u) _ ((n' y).2 v), c x u y v]; ring, fun x => ?_⟩
  refine (Finset.sum_congr rfl fun i _ => ?_).trans ((Finset.sum_range_sub' (fun j => f (z ^ j * (z⁻¹ * x * z) * (z ^ j)⁻¹)) p).trans (sub_eq_zero.2 ?_))
  · exact congrArg₂ (f · - f ·) (by simp; group) (by group)
  generalize z⁻¹ * x * z = y
  by_cases o : y ∈ N
  · have := c _ (mul_mem (mul_mem m o) (inv_mem m)) _ m
    rw [inv_mul_cancel_right, c _ m y o] at this
    simp only [pow_zero, one_mul, inv_one, mul_one]; linear_combination this
  rw [b _ (by simpa using o), b _ (by rwa [N.mul_mem_cancel_right (inv_mem m), N.mul_mem_cancel_left m])]
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
