import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.KernelRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Submodule
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)}
theorem gc_dom : IsDomain (PS p σ) := NoZeroDivisors.to_isDomain _
attribute [local instance] gc_dom
omit [Fintype n] [DecidableEq n] in
theorem continuous_coeff_entries_iff {D : X.Q → Matrix n n (PS p σ)} : (∀ k l I, Continuous fun q => D q k l I) ↔ Continuous D :=
  ⟨fun h => continuous_matrix fun k l => continuous_pi (h k l), fun h k l I => (continuous_apply I).comp (h.matrix_elem k l)⟩
variable (ρ) in
def gcD : Submodule (PS p σ) (X.Q → Matrix n n (PS p σ)) where
  carrier := {D | De ρ D}
  zero_mem' := ⟨continuous_coeff_entries_iff.2 continuous_const, by simp⟩
  add_mem' a b := ⟨continuous_coeff_entries_iff.2 ((continuous_coeff_entries_iff.1 a.1).add (continuous_coeff_entries_iff.1 b.1)), fun x y => by simp only [Pi.add_apply, a.2 x y, b.2 x y, add_mul, mul_add]; abel⟩
  smul_mem' c _ a := ⟨continuous_coeff_entries_iff.2 ((continuous_coeff_entries_iff.1 a.1).const_smul c), fun x y => by simp [a.2 x y]⟩
def gcA (f : IsIntegralResiduallyTrivial ρ) : Matrix n n (PS p σ) →ₗ[PS p σ] gcD ρ where
  toFun Z := ⟨fun q => Z * ρ q - ρ q * Z, have := continuous_coeff_entries_iff.1 fun k l I => (f k l I).1; continuous_coeff_entries_iff.2 ((continuous_const.mul this).sub (this.mul continuous_const)), fun x y => by simp only [map_mul]; noncomm_ring⟩
  map_add' _ _ := Subtype.ext (funext fun q => by simp only [coe_add, Pi.add_apply]; noncomm_ring)
  map_smul' _ _ := Subtype.ext (funext fun q => by simp [smul_sub])
theorem inn_iff_mem_saturation_range (f : IsIntegralResiduallyTrivial ρ) (D : gcD ρ) : IsInnerUpToScalar ρ D ↔ D ∈ gcSat (gcA f).range :=
  ⟨fun ⟨s, Z, a, b⟩ => ⟨s, a, Z, Subtype.ext (funext b).symm⟩, fun ⟨s, a, Z, b⟩ => ⟨s, Z, a, congrFun (congrArg (·.1) b).symm⟩⟩
variable [Nonempty n]
theorem gc_t (f : IsIntegralResiduallyTrivial ρ) {E} (e : De ρ E) (T : AddSubgroup (PS p σ)) (c : IsClosed (T : Set (PS p σ))) (h : ∀ i, ∃ t ∈ T, E (X.z i) = t • ρ (X.z i)) (q) : ∃ t ∈ T, E q = t • ρ q := by
  obtain ⟨o⟩ : Nonempty n := inferInstance
  have e1 : E 1 = 0 := by simpa using e.2 1 1
  have := continuous_coeff_entries_iff.1 fun k l I => (f k l I).1
  have := continuous_coeff_entries_iff.1 e.1
  have u : Continuous fun q => (E q * ρ q⁻¹) o o := Continuous.matrix_elem (by fun_prop) o o
  refine mem_of_isClosed_of_generators_mem₄ ⟨⟨⟨{q | ∃ t ∈ T, E q = t • ρ q}, fun {x y} ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s + t, T.add_mem a c, by simp [e.2, b, d, add_smul]⟩⟩, 0, T.zero_mem, by simp [e1]⟩,
    fun {x} ⟨s, a, b⟩ => ⟨-s, T.neg_mem a, ?_⟩⟩ ?_ h q
  · have := congrArg (· * ρ x⁻¹) (e.2 x⁻¹ x)
    simpa [e1, b, add_mul, mul_assoc, ← map_mul, add_eq_zero_iff_eq_neg] using this.symm
  · convert (c.preimage u).inter (isClosed_eq (f := E) (g := fun q => (E q * ρ q⁻¹) o o • ρ q) this (by fun_prop)) using 1
    refine Set.ext fun q => ⟨fun ⟨t, a, b⟩ => ?_, fun a => ⟨_, a⟩⟩
    have : (E q * ρ q⁻¹) o o = t := by simp [b, ← map_mul]
    subst this
    exact ⟨a, b⟩
theorem gc_zero (f : IsIntegralResiduallyTrivial ρ) {E} (e : De ρ E) (h : ∀ i, E (X.z i) = 0) : E = 0 := funext fun q => by
  obtain ⟨t, rfl, a⟩ := gc_t f e ⊥ isClosed_singleton (fun i => ⟨0, rfl, by simp [h]⟩) q
  simpa using a
theorem gc_sc (f : IsIntegralResiduallyTrivial ρ) (s : HasScalarCommutant₂ ρ) (Z) (h : ∀ i, Z * ρ (X.z i) = ρ (X.z i) * Z) : ∃ s, Z = scalar n s :=
  s Z fun q => sub_eq_zero.1 (congrFun (gc_zero f (gcA f Z).2 fun i => sub_eq_zero.2 (h i)) q)
omit [Nonempty n] in
theorem vl_eq_comp_generators_and_rel_eq_one {A : Type} [CommRing A] (r : X.Q →* Matrix n n A) : vl (r.toHomUnits ∘ X.a) (r.toHomUnits ∘ X.b) = r ∘ X.z ∧ rel (r.toHomUnits ∘ X.a) (r.toHomUnits ∘ X.b) = 1 :=
  ⟨funext (by rintro (_ | _) <;> rfl), by rw [← ProSigmaSurfaceGroups.map_surfaceRel, X.sf.2.1, map_one]⟩
variable (ρ) in
def restrictToGenerators : gcD ρ →ₗ[PS p σ] X.I → Matrix n n (PS p σ) := LinearMap.funLeft _ _ X.z ∘ₗ (gcD ρ).subtype
theorem gc_inj (f : IsIntegralResiduallyTrivial ρ) : Function.Injective (restrictToGenerators ρ) := (injective_iff_map_eq_zero _).2 fun D h => Subtype.ext (gc_zero f D.2 (congrFun h))
variable [Finite σ]
theorem gc_ran (rp : FamiliesDerivationsFromGenerators) (lk : LinearisedRelationProperties) (f : IsIntegralResiduallyTrivial ρ) : (restrictToGenerators ρ).range = (relationLinearisationMap lk (ρ.toHomUnits ∘ X.a) (ρ.toHomUnits ∘ X.b)).ker := Submodule.ext fun ξ => by
  refine .trans ?_ ((((lk _ n _ _ _).2.2.2.2.2 (vl_eq_comp_generators_and_rel_eq_one ρ).2).1 ξ).trans ((vl_eq_comp_generators_and_rel_eq_one ρ).1 ▸ ((rp.2 p X σ n ρ f).2.2.2.2 ξ).symm)).symm
  exact ⟨fun ⟨D, e⟩ => ⟨D, ⟨D.2, e⟩, fun E a => congrArg (·.1) (gc_inj f (a₁ := ⟨E, a.1⟩) (a.2.trans e.symm))⟩, fun ⟨D, a, _⟩ => ⟨⟨D, a.1⟩, a.2⟩⟩
theorem exists_linear_dF_range_le_ker (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) (ck : CupProductAlgebra) (f : IsIntegralResiduallyTrivial ρ) : ∃ Φ : gcD ρ →ₗ[PS p σ] GeometricWordSpace X × GeometricWordSpace X → PS p σ, (∀ D w, Φ D w = dF ρ w.1 w.2 D) ∧ (gcA f).range ≤ Φ.ker := by
  choose L e using fun w : GeometricWordSpace X => (ev_ev an w).exists_linearMap_coeffwise_eq (σ := σ) (n := n)
  have c := fun w : GeometricWordSpace X × GeometricWordSpace X => ((ck _ n X.g).2.1 (ρ ∘ X.z) (cw (ev w.1) ρ ∘ X.z) (cw (ev w.2) ρ ∘ X.z) fun i => (ρ.toHomUnits _).isUnit).2.2.2.2.2
  let R w : gcD ρ →ₗ[PS p σ] X.I → Matrix n n (PS p σ) := LinearMap.funLeft _ _ X.z ∘ₗ evL (L w) ∘ₗ (gcD ρ).subtype
  refine ⟨.pi fun w => IsLinearMap.mk' _ (c w).1 ∘ₗ .pi ![restrictToGenerators ρ, R w.1, R w.2], fun D w => ?_, ?_⟩
  · rw [dF, (e _ _ ((rep_and_derivation_mem_evM rp f).2 _ D.2)).1, (e _ _ ((rep_and_derivation_mem_evM rp f).2 _ D.2)).1]
    rfl
  rintro _ ⟨Z, rfl⟩
  have : ∀ w, R w (gcA f Z) = fun i => Z * (cw (ev w) ρ ∘ X.z) i - (cw (ev w) ρ ∘ X.z) i * Z := fun w => funext fun i => by
    show evL (L w) ((fun q => Z * ρ q) - fun q => ρ q * Z) _ = _
    have a := ev_l_mul (L w) ρ Z 1 (X.z i)
    have b := ev_l_mul (L w) ρ 1 Z (X.z i)
    simp only [mul_one, one_mul] at a b
    rw [map_sub, (e _ _ (rep_and_derivation_mem_evM rp f).1).1]
    exact congrArg₂ (· - ·) a b
  funext w
  have h := (c w).2.2 Z
  rw [← this, ← this] at h
  exact h
def matrixFamilyEntries₂ (A I n : Type) [CommRing A] : (I → Matrix n n A) →ₗ[A] I × n × n → A := ⟨⟨fun ξ x => ξ x.1 x.2.1 x.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem gc_e {A I n : Type} [CommRing A] : Function.Injective (matrixFamilyEntries₂ A I n) := fun _ _ h => funext fun i => Matrix.ext fun k l => congrFun h (i, k, l)
theorem gc_rk (rp : FamiliesDerivationsFromGenerators) (lk : LinearisedRelationProperties) (f : IsIntegralResiduallyTrivial ρ) (s : HasScalarCommutant₂ ρ) : Module.rank (PS p σ) (restrictToGenerators ρ).range = ((2 * X.g - 1) * Fintype.card n ^ 2 + 1 : ℕ) :=
  gc_ran rp lk f ▸ gc_rank lk (one_le_two.trans X.sf.1) (vl_eq_comp_generators_and_rel_eq_one ρ).2 ((vl_eq_comp_generators_and_rel_eq_one ρ).1 ▸ gc_sc f s)
omit [Nonempty n] in
theorem gc_res {A : Type} [CommRing A] (O : Subring A) (ρ : X.Q →* Matrix n n A) (f : ∀ q k l, ρ q k l ∈ O) : ∃ r : X.Q →* Matrix n n O, ∀ q, O.subtype.mapMatrix (r q) = ρ q :=
  ⟨⟨⟨fun q => of fun k l => ⟨ρ q k l, f q k l⟩, Matrix.ext fun k l => Subtype.ext (by simp [one_apply, apply_ite Subtype.val])⟩,
    fun x y => Matrix.ext fun k l => Subtype.ext (by simp [mul_apply])⟩, fun _ => rfl⟩
theorem gc_sub {A O : Type} [CommRing A] [CommRing O] [IsDomain O] (u : O →+* A) (i : Function.Injective u) (lk : LinearisedRelationProperties) {ρ : X.Q →* Matrix n n A} {r : X.Q →* Matrix n n O}
    (e : ∀ q, u.mapMatrix (r q) = ρ q) (s : ∀ Z, (∀ i, Z * ρ (X.z i) = ρ (X.z i) * Z) → ∃ s, Z = scalar n s) :
    ∃ (v : Fin ((2 * X.g - 1) * Fintype.card n ^ 2 + 1) → X.I → Matrix n n A) (t : _ → X.I × n × n),
    (∀ j, RelationDerivative (ρ.toHomUnits ∘ X.a) (ρ.toHomUnits ∘ X.b) (v j) = 0 ∧ ∀ m k l, v j m k l ∈ u.range) ∧ (of fun k j => matrixFamilyEntries₂ _ _ _ (v j) (t k)).det ≠ 0 := by
  have j : Function.Injective u.mapMatrix := (map_injective (m := n) (n := n) i :)
  have k := gc_rank lk (one_le_two.trans X.sf.1) (vl_eq_comp_generators_and_rel_eq_one r).2 fun Z z => by
    obtain ⟨o⟩ : Nonempty n := inferInstance
    obtain ⟨t, a⟩ := s (u.mapMatrix Z) fun i => by
      have := congrArg u.mapMatrix (z i)
      rwa [map_mul, map_mul, (vl_eq_comp_generators_and_rel_eq_one r).1, Function.comp, e] at this
    refine ⟨Z o o, j (a.trans ?_)⟩
    have : u (Z o o) = t := by simpa using congrFun₂ a o o
    ext1 k l
    by_cases k = l <;> simp [*]
  obtain ⟨v, t, a, b⟩ := (gc_span (matrixFamilyEntries₂ O X.I n) gc_e k _).1 (fun x m => ⟨1, one_ne_zero, smul_mem _ _ (subset_span m)⟩)
  refine ⟨fun j i => (v j i).map u, t, fun j => ⟨?_, fun m k l => ⟨_, rfl⟩⟩, fun c => b (i (by rw [u.map_det, map_zero, ← c]; congr 1))⟩
  rw [(lk _ n _ (r.toHomUnits ∘ X.a) (r.toHomUnits ∘ X.b)).2.2.1 _ u _ _ (fun i => by rw [(vl_eq_comp_generators_and_rel_eq_one r).1, (vl_eq_comp_generators_and_rel_eq_one ρ).1]; exact (e _).symm), show RelationDerivative _ _ _ = 0 from a j]
  exact map_zero u.mapMatrix
theorem gc_int (rp : FamiliesDerivationsFromGenerators) (lk : LinearisedRelationProperties) (f : IsIntegralResiduallyTrivial ρ) (s : HasScalarCommutant₂ ρ) : ⊤ ≤ gcSat (span (PS p σ) {D : gcD ρ | ∀ m k l I, ‖D.1 (X.z m) k l I‖ ≤ 1}) := by
  obtain ⟨r, e⟩ := gc_res (M.s3O p σ) ρ fun q k l I => ((f k l I).2 q).1
  obtain ⟨v, t, a, b⟩ := gc_sub _ Subtype.val_injective lk e (gc_sc f s)
  rw [Subring.range_subtype] at a
  choose D d using fun j => (gc_ran rp lk f).ge (a j).1
  obtain rfl : v = fun j => restrictToGenerators ρ (D j) := (funext d).symm
  refine ((gc_span (matrixFamilyEntries₂ _ _ _ ∘ₗ restrictToGenerators ρ) (gc_e.comp (gc_inj f)) (by rw [rank_top, ← rank_range_of_injective _ (gc_inj f), gc_rk rp lk f s]) ∅).2 D t (fun _ => mem_top) b).trans
    (gc_sat_le fun x m => ⟨1, one_ne_zero, smul_mem _ _ (span_mono ?_ m)⟩)
  rintro _ ⟨j, rfl⟩
  exact (a j).2
omit [Nonempty n] [Finite σ] in
theorem gc_mem (i) (ξ) : ξ ∈ span (PS p σ) {v : X.I → Matrix n n (PS p σ) | (∃ k l, ∀ m, v m = single k l 1 * ρ (X.z m) - ρ (X.z m) * single k l 1) ∨
    (∃ k, v = Pi.single k (ρ (X.z k))) ∨ ∃ w, HasLeadingTerm₃ w i 0 ∧ v = cw (ev w) ρ ∘ X.z} ↔ ∃ (Z : _) (t : X.I → PS p σ), ∃ u ∈ span (PS p σ) ((fun w => cw (ev w) ρ) '' {w | HasLeadingTerm₃ w i 0}),
      ∀ m, ξ m = Z * ρ (X.z m) - ρ (X.z m) * Z + t m • ρ (X.z m) + u (X.z m) := by
  refine ⟨fun h => ?_, fun ⟨Z, t, u, a, b⟩ => ?_⟩
  · induction h using span_induction with
    | mem x h =>
      rcases h with ⟨k, l, h⟩ | ⟨k, rfl⟩ | ⟨w, h, rfl⟩
      · exact ⟨single k l 1, 0, 0, zero_mem _, by simp [h]⟩
      · exact ⟨0, Pi.single k 1, 0, zero_mem _, fun m => by by_cases m = k <;> simp [*]⟩
      · exact ⟨0, 0, _, subset_span ⟨w, h, rfl⟩, by simp⟩
    | zero => exact ⟨0, 0, 0, zero_mem _, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨Z, t, u, a, c⟩ := a
      obtain ⟨Y, s, v, b, d⟩ := b
      exact ⟨Z + Y, t + s, u + v, add_mem a b, fun m => by simp only [Pi.add_apply, c, d, add_mul, mul_add, add_smul]; abel⟩
    | smul r x _ a =>
      obtain ⟨Z, t, u, a, c⟩ := a
      exact ⟨r • Z, r • t, r • u, smul_mem _ _ a, fun m => by simp [c, smul_sub, mul_smul]⟩
  rw [show ξ = ∑ k, ∑ l, Z k l • (fun m => single k l 1 * ρ (X.z m) - ρ (X.z m) * single k l 1) + ∑ k, t k • Pi.single k (ρ (X.z k)) +
    LinearMap.funLeft (PS p σ) _ X.z u from funext fun m => by
      simp only [b, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_sub, ← smul_mul_assoc _ (single _ _ _ : Matrix n n (PS p σ)), ← mul_smul_comm _ (ρ _), smul_single, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ← matrix_eq_sum_single, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl]
  refine add_mem (add_mem (sum_mem fun k _ => sum_mem fun l _ => smul_mem _ _ (subset_span (.inl ⟨k, l, fun _ => rfl⟩)))
    (sum_mem fun k _ => smul_mem _ _ (subset_span (.inr (.inl ⟨k, rfl⟩))))) ((map_span_le _ _ _).2 ?_ (mem_map_of_mem a))
  rintro _ ⟨w, h, rfl⟩
  exact subset_span (.inr (.inr ⟨w, h, rfl⟩))
omit [Nonempty n] in
theorem relationDerivative_single_vl_eq_zero {A : Type} [CommRing A] {g : ℕ} (α β : Fin g → GL n A) (k) : RelationDerivative α β (Pi.single k (vl α β k)) = 0 := Finset.sum_eq_zero fun i _ => by
  rcases k with k | k <;> by_cases i = k <;> simp [*, ad, vl, -Units.val_mul, -_root_.mul_inv_rev]
theorem gc : LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → LinearisedRelationProperties → CupProductAlgebra → GoodnessMinorCriterion := by
  intro an rp lk ck p _ X σ n _ _ _ _ ρ f i
  obtain ⟨Φ, a, b⟩ := exists_linear_dF_range_le_ker an rp ck f
  have k := fun s : HasScalarCommutant₂ ρ => gc_fun (N := (2 * X.g - 2) * Fintype.card n ^ 2 + 2) Φ b (by
    rw [← rank_range_of_injective _ (gc_inj f), gc_rk rp lk f s, ← Nat.cast_add, show 2 * X.g - 1 = 2 * X.g - 2 + 1 by have := X.sf.1; omega, add_one_mul]
    have : 0 < Fintype.card n ^ 2 := Nat.pow_pos Fintype.card_pos
    congr 1
    omega) (gc_cm (gcA f) fun Z => ⟨fun h => s Z fun q => sub_eq_zero.1 (congrFun (congrArg (·.1) h) q), by
      rintro ⟨t, rfl⟩
      exact Subtype.ext (funext fun q => sub_eq_zero.2 (scalar_commute t (fun _ => .all _ _) _).eq)⟩)
  simp only [a] at k
  have l : ∀ (c : GeometricWordSpace X →₀ PS p σ) q, (c.sum fun w x => x • cw (ev w) ρ q) = Finsupp.linearCombination (PS p σ) (fun w => cw (ev w) ρ) c q := fun c q => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨fun ⟨s, h⟩ => ⟨s, ?_, ?_⟩, fun ⟨s, ⟨D, w, w', c, d⟩, v, t, e, h⟩ => ⟨s, fun E u => ⟨fun z => ?_, ?_⟩⟩⟩
  · obtain ⟨D, w, c, d⟩ := (k s).1 _ (gc_int rp lk f s) fun D m => (inn_iff_mem_saturation_range f D).1 ((h D D.2).1 fun w w' => (a D (w, w')).symm.trans (congrFun m _))
    exact ⟨fun j => D j, _, _, fun j => ⟨(D j).2, fun _ => c j⟩, d⟩
  · obtain ⟨v, t, c, d⟩ := (gc_span _ gc_e (gc_rk rp lk f s) _).1 (by
      rintro _ ⟨D, rfl⟩
      obtain ⟨x, t, c, x0, y, r, Z, r0, e⟩ := (h D D.2).2
      refine ⟨r * x, mul_ne_zero r0 x0, (gc_mem (ρ := ρ) i _).2 ⟨Z, r • t ∘ X.z, _, smul_mem _ r ((Finsupp.mem_span_image_iff_linearCombination _).2 ⟨c, y, rfl⟩), fun m => ?_⟩⟩
      rw [← e, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← l, smul_eq_mul, mul_smul, mul_smul, ← smul_add, ← smul_add]
      exact congrArg _ (by simp [restrictToGenerators]; abel))
    exact ⟨v, t, d, c⟩
  · exact (inn_iff_mem_saturation_range f ⟨E, u⟩).2 ((k s).2 (fun j => ⟨D j, (c j).1⟩) (fun j => (w j, w' j)) d (funext fun w => (a _ w).trans (z _ _)))
  have de := (rp.2 p X σ n ρ f).2.1
  obtain ⟨x, x0, y⟩ := (gc_span _ gc_e (gc_rk rp lk f s) ∅).2 v t (fun j => by
    rcases h j with ⟨k, l, h⟩ | ⟨k, h⟩ | ⟨w, -, h⟩
    · exact ⟨gcA f (single k l 1), (funext h).symm⟩
    · rw [gc_ran rp lk f, h, show ρ (X.z k) = _ from (congrFun (vl_eq_comp_generators_and_rel_eq_one ρ).1 k).symm]
      exact relationDerivative_single_vl_eq_zero _ _ k
    · exact ⟨⟨_, de w⟩, h.symm⟩) e ⟨⟨E, u⟩, rfl⟩
  obtain ⟨Z, r, o, o1, o2⟩ := (gc_mem i _).1 (span_mono (Set.range_subset_iff.2 h) y)
  choose r _ o3 using gc_t f (sub_mem (sub_mem ((gcD ρ).smul_mem x u) (gcA f Z).2) (span_le.2 (by rintro _ ⟨w, -, rfl⟩; exact de w) o1)) ⊤ isClosed_univ fun m =>
    ⟨r m, trivial, (congrArg (· - _ - _) (o2 m)).trans (by simp [gcA]; abel)⟩
  obtain ⟨c, y, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 o1
  refine ⟨x, r, c, x0, y, 1, Z, one_ne_zero, fun q => ?_⟩
  simp only [one_smul, ← o3, l]
  simp [gcA]
  abel
end ProPGrothendieck.SurfaceGroupOuterActions.B
