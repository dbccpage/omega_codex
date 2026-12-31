import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationDefs
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
open Reduction Filter Topology Matrix

variable {k : Type} [Field k] {C : FieldCurve k} {p N r : ℕ} [Fact p.Prime]

namespace Homology

theorem eventually_apply_eq (y : C.Ω) : ∀ᶠ s : C.Ω ≃ₐ[C.F] C.Ω in 𝓝 1, s y = y :=
  (stabilizer_isOpen_of_isIntegral (K := C.F) y).mem_nhds (one_mem _)

theorem exists_finset_of_mem_nhds {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {U : Set (Ω ≃ₐ[K] Ω)} (hU : U ∈ 𝓝 1) :
    ∃ Y : Finset Ω, ∀ s : Ω ≃ₐ[K] Ω, (∀ y ∈ Y, s y = y) → s ∈ U := by
  classical
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  let b := Module.finBasis K E
  refine ⟨Finset.univ.image fun i => b i, fun s hs => hE fun x => ?_⟩
  have : s.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => hs (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact LinearMap.congr_fun this x

theorem continuous_restriction {K κ : Type} [Field K] [Field κ] [Algebra K κ] (θ : κ →+* C.Ω)
    (res : (C.Ω ≃ₐ[C.F] C.Ω) →* κ ≃ₐ[K] κ) (h : ∀ s y, θ (res s y) = s (θ y)) : Continuous res := by
  refine continuous_of_continuousAt_one _ fun U hU => ?_
  obtain ⟨Y, hY⟩ := exists_finset_of_mem_nhds (map_one res ▸ hU)
  exact ((eventually_all_finset Y).2 fun y _ => eventually_apply_eq (θ y)).mono fun s hs =>
    hY _ fun y hy => θ.injective ((h s y).trans (hs y hy))

theorem exists_restriction [CharZero k] {κ : Type} [Field κ] [Algebra k κ] [IsAlgClosure k κ]
    (θ : κ →ₐ[k] C.Ω) : ∃ res : (C.Ω ≃ₐ[C.F] C.Ω) →* κ ≃ₐ[k] κ, Function.Surjective res ∧
      res.ker ≤ C.geometric ∧ ∀ s y, θ (res s y) = s (θ y) := by
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  algebraize [θ.toRingHom]
  let res : (C.Ω ≃ₐ[C.F] C.Ω) →* κ ≃ₐ[k] κ :=
    (AlgEquiv.restrictNormalHom κ).comp (AlgEquiv.restrictScalarsHom k)
  have h (s y) : θ (res s y) = s (θ y) := (s.restrictScalars k).restrictNormal_commutes κ y
  refine ⟨res, fun σ => ?_, fun s hs => (C.mem_geometric s).2 fun x hx => ?_, h⟩
  · obtain ⟨s, hs⟩ := C.exists_lift θ σ
    exact ⟨s, AlgEquiv.ext fun y => θ.injective ((h s y).trans (hs y).symm)⟩
  · obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one κ x
      (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible hx.isIntegral.tower_top))
    exact (h s y).symm.trans (congrArg θ (AlgEquiv.congr_fun (MonoidHom.mem_ker.1 hs) y))

def toHom (f : cohomology C p) : C.geometric →* Multiplicative ℚ_[p] :=
  .mk' (fun x => .ofAdd (f.1 x)) f.2.2.1

theorem apply_one (f : cohomology C p) : f.1 1 = 0 := map_one (toHom f)

theorem apply_inv (f : cohomology C p) (x : C.geometric) : f.1 x⁻¹ = -f.1 x := map_inv (toHom f) x

theorem eventually_mem (f : cohomology C p) (H : OpenAddSubgroup ℚ_[p]) : ∀ᶠ x in 𝓝 1, f.1 x ∈ H :=
  f.2.1.tendsto' 1 0 (apply_one f) H.mem_nhds_zero

def values (f : Fin N → cohomology C p) (x : Fin N → C.geometric) : Matrix (Fin N) (Fin N) ℚ_[p] :=
  of fun i j => (f i).1 (x j)

variable (b : Module.Basis (Fin N) ℚ_[p] (cohomology C p))

theorem exists_isUnit_values : ∃ x, IsUnit (values b x) := by
  have h := span_flip_eq_top_iff_linearIndependent.2
    (b.linearIndependent.map' _ (cohomology C p).ker_subtype)
  obtain ⟨ι, x, -, hspan, hx⟩ := exists_linearIndependent' ℚ_[p] (flip ((cohomology C p).subtype ∘ b))
  let e := (Pi.basisFun ℚ_[p] (Fin N)).indexEquiv (.mk hx (hspan.trans h).ge)
  exact ⟨x ∘ e, linearIndependent_cols_iff_isUnit.1 (hx.comp e e.injective)⟩

variable {b} in
theorem mul_values {s : C.Ω ≃ₐ[C.F] C.Ω} {M} (h : ActsBy b s M) (x : Fin N → C.geometric) :
    M * values b x = values b fun j => MulAut.conjNormal s (x j) :=
  Matrix.ext fun i j => (congrFun (h (x j) (MulAut.conjNormal s (x j)) rfl) i).symm

theorem exists_actsBy (s : C.Ω ≃ₐ[C.F] C.Ω) : ∃ M, ActsBy b s M := by
  have hmem (f : cohomology C p) : (fun x => f.1 (MulAut.conjNormal s x)) ∈ cohomology C p := by
    refine ⟨f.2.1.comp (continuous_induced_rng.2 ?_), fun x y => by simp only [map_mul, f.2.2.1],
      fun V hV x hx => f.2.2.2 _ (C.smul_mem_places hV s) _ ?_⟩
    · exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    · simpa [C.mem_inertia_smul, mul_assoc] using hx
  refine ⟨of fun i j => b.repr ⟨_, hmem (b i)⟩ j, fun x y hy => funext fun i => ?_⟩
  obtain rfl : y = MulAut.conjNormal s x := Subtype.ext hy
  have := congrArg (fun f : cohomology C p => f.1 x) (b.sum_repr ⟨_, hmem (b i)⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply] at this
  exact this.symm

theorem exists_action : ∃ R : (C.Ω ≃ₐ[C.F] C.Ω) →* Matrix (Fin N) (Fin N) ℚ_[p], Continuous R ∧
    (∀ s ∈ C.geometric, R s = 1) ∧ ∀ s M, ActsBy b s M ↔ R s = M := by
  obtain ⟨x, hx⟩ := exists_isUnit_values b
  choose R hR using exists_actsBy b
  have unique {s M} (h : ActsBy b s M) : R s = M :=
    hx.mul_right_cancel ((mul_values (hR s) x).trans (mul_values h x).symm)
  have geometric (s) (hs : s ∈ C.geometric) : R s = 1 := unique fun y z h => by
    obtain rfl : z = ⟨s, hs⟩ * y * ⟨s, hs⟩⁻¹ := Subtype.ext h
    exact funext fun i => by simp [(b i).2.2.1, apply_inv]
  have mul (s t) : R (s * t) = R s * R t := hx.mul_right_cancel <| by
    simp only [Matrix.mul_assoc, mul_values (hR _), map_mul, MulAut.mul_apply]
  have eq (s) : (values b fun j => MulAut.conjNormal s (x j)) * (values b x)⁻¹ = R s := by
    rw [← mul_values (hR s), mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hx)]
  refine ⟨⟨⟨R, geometric 1 (one_mem _)⟩, mul⟩, .congr ?_ eq, geometric,
    fun s M => ⟨unique, fun h => h ▸ hR s⟩⟩
  refine .matrix_mul (continuous_matrix fun i j => (b i).2.1.comp ?_) continuous_const
  exact continuous_induced_rng.2 ((continuous_id.mul continuous_const).mul continuous_inv)

theorem exists_openAddSubgroup {S : Set (Matrix (Fin N) (Fin N) ℚ_[p])} (hS : IsCompact S)
    {X : Matrix (Fin N) (Fin N) ℚ_[p]} (hX : IsUnit X) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : OpenAddSubgroup ℚ_[p], ∀ X' : Matrix (Fin N) (Fin N) ℚ_[p], (∀ i j, X' i j - X i j ∈ H) →
      IsUnit X' ∧ ∀ M ∈ S, ∀ M' : Matrix (Fin N) (Fin N) ℚ_[p],
        (∀ i j, (M' * X') i j - (M * X) i j ∈ H) → ∀ i j, ‖M' i j - M i j‖ < ε := by
  rw [isUnit_iff_isUnit_det] at hX
  have hinv : ContinuousAt Inv.inv X := continuousAt_matrix_inv X <| by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hX.ne_zero
  have hdet : ∀ᶠ A : _ × Matrix (Fin N) (Fin N) ℚ_[p] in 𝓝 (X, 0), A.1.det ≠ 0 :=
    continuous_fst.matrix_det.continuousAt.eventually_ne hX.ne_zero
  have hclose : ∀ᶠ A : _ × Matrix (Fin N) (Fin N) ℚ_[p] in 𝓝 (X, 0), ∀ M ∈ S, ∀ i j,
      ‖((A.2 + M * X) * A.1⁻¹ - M) i j‖ < ε := by
    refine hS.eventually_forall_of_forall_eventually fun M _ => ?_
    have h : ContinuousAt (fun z : (_ × _) × _ => (z.1.2 + z.2 * X) * z.1.1⁻¹ - z.2) ((X, 0), M) :=
      ((continuousAt_fst.snd.add (continuousAt_snd.mul continuousAt_const)).mul
        hinv.fst'.fst').sub continuousAt_snd
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    refine ((continuous_id.matrix_elem i j).continuousAt.comp h).norm.eventually_lt_const ?_
    simpa [mul_nonsing_inv_cancel_right _ _ hX] using hε
  obtain ⟨δ, hδ, h⟩ := (Metric.eventually_nhds_iff
    (α := (Fin N → Fin N → ℚ_[p]) × (Fin N → Fin N → ℚ_[p]))).1 (hdet.and hclose)
  have near {A B : Fin N → Fin N → ℚ_[p]} (h : ∀ i j, A i j - B i j ∈ Metric.ball 0 δ) : dist A B < δ :=
    (dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => by
      simpa [dist_eq_norm] using h i j
  refine ⟨IsUltrametricDist.ball_openAddSubgroup _ hδ, fun X' hX' => ?_⟩
  have hunit : IsUnit X'.det :=
    (@h (X', 0) (max_lt (near hX') ((dist_self _).trans_lt hδ))).1.isUnit
  refine ⟨(isUnit_iff_isUnit_det _).2 hunit, fun M hM M' hM' i j => ?_⟩
  have : ‖((M' * X' - M * X + M * X) * X'⁻¹ - M) i j‖ < ε :=
    (@h (X', (M' * X' - M * X :)) (max_lt (near hX') (near fun i j =>
      Set.mem_of_eq_of_mem (sub_zero _) (hM' i j)))).2 M hM i j
  rwa [sub_add_cancel, mul_nonsing_inv_cancel_right _ _ hunit] at this

end Homology
open Homology

theorem HasRank.nonempty_equiv (h : HasRank C p r) :
    Nonempty (cohomology C p ≃ₗ[ℚ_[p]] Fin r → ℚ_[p]) := by
  obtain ⟨a, free, dense⟩ := h
  refine ⟨.ofBijective (LinearMap.funLeft _ _ a ∘ₗ (cohomology C p).subtype)
    ⟨(injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun x => ?_), fun v => ?_⟩⟩
  · by_contra hx
    let H := IsUltrametricDist.ball_openAddSubgroup ℚ_[p] (norm_pos_iff.2 hx)
    have zero {y} (hy : f.1 y = 0) : f.1 y ∈ H := hy ▸ zero_mem H
    have := dense (H.toAddSubgroup.toSubgroup.comap (toHom f)) (H.isOpen.preimage f.2.1)
      (fun i => zero (congrFun hf i)) fun V hV s hs => zero (f.2.2.2 V hV s hs)
    have : f.1 x ∈ Metric.ball 0 ‖f.1 x‖ := this.ge (Subgroup.mem_top x)
    simp at this
  · obtain ⟨f, hf, e⟩ := free v
    exact ⟨⟨f, hf⟩, e⟩

theorem HasRank.le (h : HasRank C p r) (b : Module.Basis (Fin N) ℚ_[p] (cohomology C p)) : r ≤ N := by
  simpa using (h.nonempty_equiv.some.symm.trans b.equivFun).finrank_eq.le

theorem exists_representation [CharZero k] {κ : Type} [Field κ] [Algebra k κ] [IsAlgClosure k κ]
    (θ : κ →ₐ[k] C.Ω) (b : Module.Basis (Fin N) ℚ_[p] (cohomology C p)) :
    ∃ ρ : (κ ≃ₐ[k] κ) →ₜ* GL (Fin N) ℚ_[p], ∀ (s : C.Ω ≃ₐ[C.F] C.Ω) (σ : κ ≃ₐ[k] κ),
      (∀ y, θ (σ y) = s (θ y)) → ActsBy b s (ρ σ).val := by
  obtain ⟨R, hc, hgeom, hR⟩ := exists_action b
  obtain ⟨res, hsurj, hker, hres⟩ := exists_restriction θ
  let ρ := res.liftOfSurjective hsurj ⟨R.toHomUnits, fun s hs => Units.ext (hgeom s (hker hs))⟩
  have hρ (s) : R s = (ρ (res s)).val := by simp [ρ]
  have hcont := continuous_restriction θ.toRingHom res hres
  refine ⟨⟨ρ, .of_coeHom_comp ((hcont.isClosedMap.isQuotientMap hcont hsurj).continuous_iff.2
    (hc.congr hρ))⟩, fun s σ h => ?_⟩
  obtain rfl : res s = σ := AlgEquiv.ext fun y => θ.injective ((hres s y).trans (h y).symm)
  exact (hR _ _).2 (hρ s)

theorem isRep_of_actsBy {k : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] k]
    {C : FieldCurve k} (θ : PadicAlgCl p →ₐ[k] C.Ω) (b : Module.Basis (Fin N) ℚ_[p] (cohomology C p))
    {τ : LocalRep p N} (h : ∀ (s : C.Ω ≃ₐ[C.F] C.Ω) (g : LocalGroup p), (∀ y, θ (g y) = s (θ y)) →
      ActsBy b s (τ g)) : IsRep ⟨k.fixingSubgroup, k.fixingSubgroup_isOpen⟩ τ := by
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨R, hc, -, hR⟩ := exists_action b
  obtain ⟨res, hsurj, -, hres⟩ := exists_restriction θ
  obtain ⟨q, hq, hθ⟩ : ∃ q : (C.Ω ≃ₐ[C.F] C.Ω) →* k.fixingSubgroup, Function.Surjective q ∧
      ∀ s y, θ ((q s).1 y) = s (θ y) :=
    ⟨k.fixingSubgroupEquiv.symm.toMonoidHom.comp res,
      k.fixingSubgroupEquiv.symm.surjective.comp hsurj, hres⟩
  have hτ (s) : R s = τ (q s) := (hR _ _).1 (h s _ (hθ s))
  have hcont : Continuous q := continuous_induced_rng.2
    (continuous_restriction θ.toRingHom (k.fixingSubgroup.subtype.comp q) hθ)
  refine ⟨by simpa using (hτ 1).symm, fun g hg g' hg' => ?_, continuousOn_iff_continuous_domRestrict.2
    ((hcont.isClosedMap.isQuotientMap hcont hq).continuous_iff.2 (hc.congr hτ))⟩
  obtain ⟨s, hs⟩ := hq ⟨g, hg⟩
  obtain ⟨t, ht⟩ := hq ⟨g', hg'⟩
  have := R.map_mul s t
  rwa [hτ, hτ, hτ, q.map_mul, hs, ht] at this

theorem Matches.exists_class {L : Type} [Field L] {C' : FieldCurve L} {Y : Finset C.Ω}
    {φ : C.Ω → C'.Ω} (h : Matches C C' Y φ) (hr : HasRank C' p r) (f : cohomology C p)
    (H : OpenAddSubgroup ℚ_[p]) (hf : ∀ s : C.geometric, (∀ y ∈ Y, s.1 y = y) → f.1 s ∈ H) :
    ∃ f' : cohomology C' p, ∀ (s : C.geometric) (t : C'.geometric),
      (∀ y ∈ Y, t.1 (φ y) = φ (s.1 y)) → f'.1 t - f.1 s ∈ H := by
  obtain ⟨a, free, dense⟩ := hr
  have back (t : C'.geometric) : ∃ s : C.geometric, ∀ y ∈ Y, t.1 (φ y) = φ (s.1 y) :=
    let ⟨s, hs, e⟩ := h.back t t.2; ⟨⟨s, hs⟩, e⟩
  choose u hu using back
  obtain ⟨f', hf', ha⟩ := free fun i => f.1 (u (a i))
  let d (t : C'.geometric) : ℚ_[p] ⧸ H.toAddSubgroup := ↑(f' t - f.1 (u t))
  have hd (s : C.geometric) (t : C'.geometric) (hst : ∀ y ∈ Y, t.1 (φ y) = φ (s.1 y)) :
      d t = ↑(f' t - f.1 s) := by
    have := hf (s⁻¹ * u t) fun y hy => s.1.symm_apply_eq.2
      (h.injOn (h.stable _ y hy) (h.stable _ y hy) ((hu t y hy).symm.trans (hst y hy)))
    rw [f.2.2.1, apply_inv] at this
    exact QuotientAddGroup.eq.2 (Set.mem_of_eq_of_mem (by ring) this)
  have add (t t') : d (t * t') = d t + d t' := by
    rw [hd (u t * u t') (t * t') fun y hy => (congrArg t.1 (hu t' y hy)).trans
      (hu t _ (h.stable _ y hy)), hf'.2.1, f.2.2.1, add_sub_add_comm]
    rfl
  let U := (MonoidHom.mk' (fun t => Multiplicative.ofAdd (d t)) add).ker
  have hU (s : C.geometric) (t : C'.geometric) (hst : ∀ y ∈ Y, t.1 (φ y) = φ (s.1 y)) :
      t ∈ U ↔ f' t - f.1 s ∈ H := (hd s t hst).congr_left.trans (QuotientAddGroup.eq_zero_iff _)
  suffices U = ⊤ from ⟨⟨f', hf'⟩, fun s t hst => (hU s t hst).1 (this.ge trivial)⟩
  refine dense U (U.isOpen_of_mem_nhds (g := 1) ?_) (fun i => (hU _ _ (hu _)).2 ?_)
    fun V' hV' t ht => ?_
  · filter_upwards [Homology.eventually_mem ⟨f', hf'⟩ H, (eventually_all_finset Y).2 fun y _ =>
      (continuous_subtype_val.tendsto (1 : C'.geometric)).eventually (eventually_apply_eq (φ y))]
      with t ht hfix
    exact (hU 1 t hfix).2 (by rwa [apply_one, sub_zero])
  · exact Set.mem_of_eq_of_mem (sub_eq_zero.2 (congrFun ha i)) (zero_mem H)
  · obtain ⟨V, hV, s, hs, hst⟩ := h.inertia V' hV' t ht
    rw [hU ⟨s, C.inertia_subset_geometric hV hs⟩ t hst, hf'.2.2 V' hV' t ht, f.2.2.2 V hV _ hs,
      sub_zero]
    exact zero_mem H

theorem exists_finset_close [CharZero k] (b : Module.Basis (Fin N) ℚ_[p] (cohomology C p)) {ε : ℝ}
    (hε : 0 < ε) : ∃ Y₀ : Finset C.Ω, ∀ (L : Type) [Field L] [CharZero L] (C' : FieldCurve L)
      (Y : Finset C.Ω) (φ : C.Ω → C'.Ω) (r : ℕ), Y₀ ⊆ Y → Matches C C' Y φ → HasRank C' p r → r ≤ N →
      ∃ b' : Module.Basis (Fin N) ℚ_[p] (cohomology C' p), ∀ s t M M', ActsBy b s M → ActsBy b' t M' →
        (∀ y ∈ Y, t (φ y) = φ (s y)) → ∀ i j, ‖M' i j - M i j‖ < ε := by
  obtain ⟨R, hc, -, hR⟩ := exists_action b
  obtain ⟨x, hx⟩ := exists_isUnit_values b
  obtain ⟨H, hH⟩ := exists_openAddSubgroup (isCompact_range hc) hx hε
  obtain ⟨U, hU, hUH⟩ := (mem_nhds_induced _ _ _).1
    (eventually_all.2 fun i => Homology.eventually_mem (b i) H)
  obtain ⟨Y₀, hY₀⟩ := exists_finset_of_mem_nhds hU
  refine ⟨Y₀, fun L _ _ C' Y φ r hY h hr hrN => ?_⟩
  choose f hf using fun i => h.exists_class hr (b i) H fun s hs =>
    hUH (hY₀ s fun y hy => hs y (hY hy)) i
  have forth (j) : ∃ t : C'.geometric, ∀ y ∈ Y, t.1 (φ y) = φ ((x j).1 y) :=
    let ⟨t, ht, e⟩ := h.forth _ (x j).2; ⟨⟨t, ht⟩, e⟩
  choose x' hx' using forth
  obtain ⟨hunit, close⟩ := hH (values f x') fun i j => hf i _ _ (hx' j)
  have hli : LinearIndependent ℚ_[p] f :=
    .of_comp (LinearMap.funLeft _ _ x' ∘ₗ (cohomology C' p).subtype)
      (linearIndependent_rows_iff_isUnit.2 hunit)
  obtain ⟨e⟩ := hr.nonempty_equiv
  have := e.symm.finiteDimensional
  have hspan := hli.span_eq_top_of_card_eq_finrank'
    (hli.fintype_card_le_finrank.antisymm (by simpa [e.finrank_eq] using hrN))
  obtain ⟨b', rfl⟩ : ∃ b' : Module.Basis (Fin N) ℚ_[p] (cohomology C' p), ⇑b' = f :=
    ⟨_, Module.Basis.coe_mk hli hspan.ge⟩
  refine ⟨b', fun s t M M' hM hM' hst => close M ⟨s, (hR s M).1 hM⟩ M' fun i j => ?_⟩
  rw [mul_values hM, mul_values hM']
  refine hf i _ _ fun y hy => ?_
  have hy' := h.stable s.symm y hy
  have : t.symm (φ y) = φ (s.symm y) := by rw [t.symm_apply_eq, hst _ hy', s.apply_symm_apply]
  change t ((x' j).1 (t.symm (φ y))) = φ (s ((x j).1 (s.symm y)))
  rw [this, hx' j _ hy', hst _ (h.stable _ _ hy')]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
