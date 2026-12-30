import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Characters

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology IntermediateField
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra K X.Ω] [IsScalarTower ℚ_[p] K X.Ω] (L : IntermediateField K X.Ω)
def restrictScalarsToAut : (X.Ω ≃ₐ[L] X.Ω) →* X.Au := .mk' (fun g => (g.restrictScalars K).restrictScalars _) fun _ _ => rfl
def restrictScalarsToAutOnGe : Ge L →* X.Au := (restrictScalarsToAut L).comp (Ge L).subtype
def diC (D : CurveWithCusps X) : Set (ValuationSubring L) := (·.comap (algebraMap L X.Ω)) '' D.C
def curveStabilizer (D : CurveWithCusps X) : Subgroup X.Au := ⟨⟨⟨{g | D.NormalisesGroupAndCusps g}, fun {a b} u v => ⟨fun s => by rw [← v.1 s, ← u.1 (b * s * _)]; simp [mul_assoc], fun V => by rw [mul_smul, u.2, v.2]⟩⟩, by simp [CurveWithCusps.NormalisesGroupAndCusps]⟩,
  fun {a} u => ⟨fun s => by rw [← u.1]; simp [mul_assoc], fun V => by rw [← u.2, smul_inv_smul]⟩⟩
theorem geometric_le_curveStabilizer (D : CurveWithCusps X) : D.J ≤ curveStabilizer D := fun u m => ⟨fun s => (mul_mem_cancel_right (inv_mem m)).trans (mul_mem_cancel_left m), fun V => ⟨fun o => by simpa using (D.st _ o).2 _ (inv_mem m), fun o => (D.st _ o).2 _ m⟩⟩
theorem restrictScalarsToAutOnGe_injective : Function.Injective (restrictScalarsToAutOnGe L) := fun _ _ e => Subtype.ext (AlgEquiv.ext fun x => (DFunLike.congr_fun e x :))
variable {L} [Algebra.IsAlgebraic ℚ_[p] K]
theorem isAlgebraic_iff_mem_Cs {x : X.Ω} : IsAlgebraic K x ↔ x ∈ X.ConstantField₃ := ⟨fun a => isAlgebraic_padic_iff_mem_Cs.1 (a.restrictScalars _), fun a => (isAlgebraic_padic_iff_mem_Cs.2 a).tower_top K⟩
theorem Pl_iff_Pl_padic {V : X.ValuationRings} : IsPlaceTrivialOnConstants K V ↔ IsPlaceTrivialOnConstants ℚ_[p] V := by simp only [IsPlaceTrivialOnConstants, isAlgebraic_padic_iff_mem_Cs, isAlgebraic_iff_mem_Cs]
theorem restrictScalarsToAutOnGe_mem_fixing_constants (u : Ge L) : restrictScalarsToAutOnGe L u ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := mem_Fx_iff_forall_apply_eq.2 fun x a => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 x (isAlgebraic_iff_mem_Cs.2 a)
theorem range_adjoin_eq_Fx_union_Cs (S : Set X.Ω) : (restrictScalarsToAutOnGe (adjoin K S)).range = X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) := Subgroup.ext fun s => ⟨by
    rintro ⟨u, rfl⟩; exact mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (fun m => u.1.commutes ⟨x, subset_adjoin _ _ m⟩) (mem_Fx_iff_forall_apply_eq.1 (restrictScalarsToAutOnGe_mem_fixing_constants u) x), fun m =>
  ⟨⟨.ofRingEquiv (f := s.toRingEquiv) fun x => ringHom_eq_on_adjoin (f := (s : X.Ω →+* X.Ω)) (g := .id _) (fun c : K => mem_Fx_iff_forall_apply_eq.1 m _ (.inr (isAlgebraic_iff_mem_Cs.1 (isAlgebraic_algebraMap c)))) (fun z o => mem_Fx_iff_forall_apply_eq.1 m z (.inl o)) x x.2,
    (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => mem_Fx_iff_forall_apply_eq.1 m x (.inr (isAlgebraic_iff_mem_Cs.1 a))⟩, rfl⟩⟩
theorem inertia_iff_restrictScalarsToAutOnGe_smul_eq {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (u : Ge L) : (∀ x ∈ V, V.valuation (u.1 x - x) < 1) ↔ restrictScalarsToAutOnGe L u • V = V := ⟨fun h => smul_valuationSubring_eq_iff₂.2 fun x => (ProPGroupsOfCurves.mem_valuationSubring_iff_map_mem V (u.1 : X.Ω →+* X.Ω) h x).symm, fun h x m => by
  have a := ev_smul_apply_of_fixes_c v (fun a => mem_Fx_iff_forall_apply_eq.1 (restrictScalarsToAutOnGe_mem_fixing_constants u) _ ⟨a, rfl⟩) m
  have b := valuation_sub_placeValue_lt_one v ((smul_valuationSubring_eq_iff₂.1 h _).2 m)
  rw [h] at a
  have := V.valuation.map_sub_lt (a ▸ b) (valuation_sub_placeValue_lt_one v m)
  rwa [sub_sub_sub_cancel_right] at this⟩
theorem trdeg_ambient_eq_one : Algebra.trdeg K X.Ω = 1 := by
  have := trdeg_add_eq ℚ_[p] K (A := X.Ω)
  rwa [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), X.dim, trdeg_eq_zero (A := K), trdeg_eq_zero (A := Qb p), zero_add, zero_add] at this
variable [Algebra.IsAlgebraic L X.Ω]
theorem isOpen_comap_restrictScalarsToAutOnGe {H : Subgroup X.Au} (h : PadicSimpsonCocycles.AutomorphismCondition X (· ∈ H)) : IsOpen (H.comap (restrictScalarsToAutOnGe L) : Set (Ge L)) := h.elim fun _ a => Subgroup.isOpen_of_mem_nhds _ (g := 1)
  (((continuous_subtype_val.tendsto (1 : Ge L)).eventually ((eventually_all_finite a.1).2 fun y _ => RestrictedRamification.eventually_algEquiv_apply_eq₃ 1 y)).mono fun u e => a.2 _ (mem_Fx_iff_forall_apply_eq.2 fun x k => k.elim (e x) (mem_Fx_iff_forall_apply_eq.1 (restrictScalarsToAutOnGe_mem_fixing_constants u) x)))
variable {D : CurveWithCusps X} (j : (restrictScalarsToAutOnGe L).range = D.J) (n : ∀ g, D.NormalisesGroupAndCusps (restrictScalarsToAut L g))
include n
omit [Algebra.IsAlgebraic ℚ_[p] K] in
theorem comap_mem_cusps_iff (V : X.ValuationRings) : V.comap (algebraMap L X.Ω) ∈ diC L D ↔ V ∈ D.C := ⟨fun ⟨W, a, b⟩ => by
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.Ω).injective
  obtain ⟨g, e⟩ := exists_algEquiv_of_valuation_comap_eq L inferInstance W V b
  exact (smul_valuationSubring_eq_iff₂ (s := restrictScalarsToAut L g)).2 e ▸ ((n g).2 W).2 a, fun a => ⟨V, a, rfl⟩⟩
theorem mem_unramified_kernel_of_smul_eq_noncusp (P) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (c : V ∉ D.C) (u : Ge L) (e : restrictScalarsToAutOnGe L u • V = V) : u ∈ NuS L (diC L D) P :=
  Subgroup.mem_sInf.2 fun U h => h.2.2.2 V (Pl_iff_Pl_padic.2 v) (mt (comap_mem_cusps_iff n V).1 c) u ((inertia_iff_restrictScalarsToAutOnGe_smul_eq v u).2 e)
include j
omit [Algebra.IsAlgebraic ℚ_[p] K] [Algebra.IsAlgebraic L X.Ω] n in
theorem finite_comap_cusps : (diC L D).Finite := D.fin.elim fun T h => (h.1.image (·.comap (algebraMap L X.Ω))).subset (by
  rintro _ ⟨V, a, rfl⟩
  obtain ⟨s, b, c⟩ := h.2 V a
  obtain ⟨u, rfl⟩ := j.ge b
  exact ⟨_, c, ValuationSubring.ext _ _ fun x => (iff_of_eq (congrArg (· ∈ restrictScalarsToAutOnGe L u • V) (u.1.commutes x).symm)).trans apply_mem_smul_valuationSubring_iff⟩)
theorem unramified_kernel_le_comap_of_relIndex_prime_pow {H} (o : D.IsCoveringGroup H) (r : (H.subgroupOf D.J).Normal) {e} (i : H.relIndex D.J = p ^ e) : NuS L (diC L D) {p} ≤ H.comap (restrictScalarsToAutOnGe L) := sInf_le
  ⟨⟨fun u m g => by simpa using (show _ ∈ H from r.conj_mem ⟨_, j.le ⟨u, rfl⟩⟩ m ⟨_, j.le ⟨g, rfl⟩⟩)⟩, isOpen_comap_restrictScalarsToAutOnGe o.2.1, fun q a b => (Nat.prime_dvd_prime_iff_eq a hp.out).1 (a.dvd_of_dvd_pow (by rwa [Subgroup.index_comap, j, i] at b)),
    fun V v c u k => o.2.2 V (Pl_iff_Pl_padic.1 v) (mt (comap_mem_cusps_iff n V).2 c) _ (j.le ⟨u, rfl⟩) ((inertia_iff_restrictScalarsToAutOnGe_smul_eq (Pl_iff_Pl_padic.1 v) u).1 k)⟩
theorem exists_commutator_not_mem_NuS_of_Hy (h : D.IsHyperbolic₂) : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L (diC L D) {p} := by
  obtain ⟨H, o, r, ⟨e, i⟩, a, a1, b, b1, c⟩ := h p hp.out
  obtain ⟨a, rfl⟩ := j.ge a1
  obtain ⟨b, rfl⟩ := j.ge b1
  exact ⟨a, b, fun m => c (by simpa using unramified_kernel_le_comap_of_relIndex_prime_pow j n o r i m)⟩
theorem open_fixing_union_of_unramified_kernel_fixes (P) {T : Set X.Ω} (f : T.Finite) (le : L ≤ adjoin K T) (fx : ∀ s ∈ NuS L (diC L D) P, ∀ x ∈ adjoin K T, s.1 x = x) : D.IsCoveringGroup (X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) := by
  refine ⟨fun s m => ?_, ⟨T, f, fun _ => id⟩, fun V v c s m e => ?_⟩
  · obtain ⟨u, rfl⟩ := (range_adjoin_eq_Fx_union_Cs (K := K) T).ge m
    exact j.le ⟨⟨.ofRingEquiv (f := u.1.toRingEquiv) fun x => u.1.commutes ⟨x, le x.2⟩, (mem_Ge_iff_fixes_algebraic _ _).2 ((mem_Ge_iff_fixes_algebraic _ _).1 u.2)⟩, rfl⟩
  obtain ⟨u, rfl⟩ := j.ge m
  exact mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (fun o => fx u (mem_unramified_kernel_of_smul_eq_noncusp n P v c u e) x (subset_adjoin _ _ o)) (mem_Fx_iff_forall_apply_eq.1 (restrictScalarsToAutOnGe_mem_fixing_constants u) x)
end ProPGrothendieck.CurvesOverTowers
