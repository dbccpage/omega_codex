import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem exists_sy_eq_of_linear {C : Type} [Field C] {h : ℕ} (φ : (Ix h → C) → C) (H : ∀ (u : C) a b, φ (u • a + b) = u * φ a + φ b) : ∃ y, ∀ α, sy y α = φ α := by
  have z : φ 0 = 0 := by simpa using H 1 0 0
  let L : (Ix h → C) →ₗ[C] C := ⟨⟨φ, fun a b => by simpa using H 1 a b⟩, fun u a => by simpa [z] using H u a 0⟩
  refine ⟨Sum.elim (fun i => L (Pi.single (.inr i) 1)) fun i => -L (Pi.single (.inl i) 1), fun α => ?_⟩
  change _ = L α
  rw [LinearMap.pi_apply_eq_sum_univ, Fintype.sum_sum_type, sy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ j : Ix h, (fun k => if j = k then (1 : C) else 0) = Pi.single j 1 := fun j => by ext k; simp [Pi.single_apply, eq_comm]
  simp only [e, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]; ring
theorem exists_coordinates_on_span_finite {K E : Type} [Field K] [AddCommGroup E] [Module K E] (T : Set E) (hT : T.Finite) :
    ∃ (n : ℕ) (a : Fin n → E) (μ : Fin n → E →ₗ[K] K), ∀ z ∈ Submodule.span K T, z = ∑ i, μ i z • a i := by
  have := FiniteDimensional.span_of_finite K hT
  obtain ⟨W, hW⟩ := (Submodule.span K T).exists_isCompl
  let b := Module.finBasis K (Submodule.span K T)
  refine ⟨_, fun i => b i, fun i => (b.coord i).comp (Submodule.projectionOnto _ _ hW), fun z hz => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [this]
  simp [Submodule.projectionOnto_apply_left hW ⟨z, hz⟩]
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)}
theorem eq_of_ev_eq_off_finite (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hB : B.Finite) {G G' : X.Ω}
    (H : ∀ V ∈ X.PP t Bᶜ, G ∈ V ∧ G' ∈ V ∧ X.ev V G = X.ev V G') : G = G' := by
  by_contra n
  obtain ⟨-, a, b⟩ := (ev p X hp).2 t ht
  obtain ⟨z, h1, h2⟩ := ((b _ (sub_ne_zero.2 n)).and hB.compl_mem_cofinite).exists
  obtain ⟨V, hV⟩ := (a z).1
  obtain ⟨k1, k2, k3⟩ := H V ⟨hV.1, hV.2.1, by rw [show X.ev V t = z from hV.2.2]; exact h2⟩
  exact ((valuation_eq_one_iff_mem_and_ev_ne_zero hV.1).1 (h1 V hV)).2 (by rw [place_ev_sub hV.1 k1 k2, k3, sub_self])
theorem pl_of_pm_conjugation {V : X.ValuationRings} {w w' : X.Ω} (h : IsParameterWithDlog t B V w w') : IsPlaceTrivialOnConstants ℚ_[p] V := h.elim (·.1.1) (·.1)
theorem zC_eq_algebraMap (x : ℤ_[p]) : zC p x = ((algebraMap ℚ_[p] (Qb p) x : Qb p) : ℂ_[p]) := (IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) ℂ_[p] x)
theorem linear_form_eq_zC_mul_residue (hv : CornerIsLogarithmicForm) (hp : p ≠ 2) {J : Subgroup X.Au} {l : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1])) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) (hB : B.Nonempty) :
    (∃ T : Set ℂ_[p], T.Finite ∧ ∀ V ∈ X.PP t Bᶜ, cr X t 1 l V ∈ Submodule.span (Qb p) T) ∧ ∀ μ : ℂ_[p] →ₗ[Qb p] Qb p, ∃ G, ChartFunctionCondition t B J G ∧ (∀ V ∈ X.PP t Bᶜ, X.ev V G = μ (cr X t 1 l V)) ∧
      ∀ V (r : ℕ → X.Ω) w', IsParameterWithDlog t B V (r 0) w' → (∀ m, r (m + 1) ^ p = r m) → ∀ s ∈ J, ∀ x, s • V = V → X.Km r s x → (μ (l s) : ℂ_[p]) = zC p x * X.ev V (w' * G) := by
  obtain ⟨n, a, G, h1, h2, h3⟩ := hv p X hp t B J l h hJ hB
  have e : ∀ (z : ℂ_[p]) (y : Qb p), z * y = y • z := fun z y => by rw [mul_comm, Algebra.smul_def]; rfl
  refine ⟨⟨_, Set.finite_range a, fun V hV => ?_⟩, fun μ => ⟨∑ i, X.c (μ (a i)) * G i, ?_⟩⟩
  · rw [h2 V hV]
    exact sum_mem fun i _ => by rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have k : ∀ (V : X.ValuationRings) w, IsPlaceTrivialOnConstants ℚ_[p] V → (∀ i, w * G i ∈ V) → w * ∑ i, X.c (μ (a i)) * G i ∈ V ∧ X.ev V (w * ∑ i, X.c (μ (a i)) * G i) = μ (∑ i, a i * X.ev V (w * G i)) := fun V w v m => by
    have m' : ∀ i, X.c (μ (a i)) * (w * G i) ∈ V := fun i => mul_mem (c_mem_valuationSubring v _) (m i)
    simp only [Finset.mul_sum, mul_left_comm w]
    refine ⟨sum_mem fun i _ => m' i, ?_⟩
    rw [place_ev_sum v _ _ fun i _ => m' i, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [place_ev_c_mul v _ (m i), e, map_smul, smul_eq_mul, mul_comm]
  refine ⟨⟨fun s hs => ?_, fun V hV => ?_, fun V w w' m => (k V w' (pl_of_pm_conjugation m) fun i => (h1 i).2.2 V w w' m).1⟩, fun V hV => ?_, fun V r w' m hr s hs x e1 e2 => ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, (h1 i).1 s hs, mem_Fx_iff_forall_apply_eq.1 (h.2.2.1 hs) _ ⟨_, rfl⟩]
  · simpa using (k V 1 hV.1 fun i => by simpa using (h1 i).2.1 V hV).1
  · simpa [h2 V hV] using (k V 1 hV.1 fun i => by simpa using (h1 i).2.1 V hV).2
  · rw [h3 V r w' m hr s hs x e1 e2, (k V w' (pl_of_pm_conjugation m) fun i => (h1 i).2.2 V _ w' m).2, zC_eq_algebraMap, mul_comm, e, map_smul, smul_eq_mul, coe_Qb_mul]
theorem gm_of_rc_of_holds_on_subgroup {J : Subgroup X.Au} {n : ℕ} {ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) {P : X.Au → Prop} (k : ∀ s ∈ J, P s) : AutomorphismCondition X P :=
  (h.2.2.2.2.2.1 1 one_pos).imp fun _ a => ⟨a.1, fun s hs => k s (a.2 s hs).1⟩
theorem exists_roots_inertia_km_of_pm (km : KummerCocyclesFixedFields) (cg : InertiaGeneration) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {L : IntermediateField (Qb p) X.Ω} (hL : t ∈ L) (hG : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup L)) {V : X.ValuationRings} {w w' : X.Ω}
    (h : IsParameterWithDlog t B V w w') : ∃ r : ℕ → X.Ω, r 0 = w ∧ (∀ m, r (m + 1) ^ p = r m) ∧ ∃ s ∈ X.PointwiseFixingSubgroup L, ∃ e : ℕ, e ≠ 0 ∧ s • V = V ∧ X.Km r s e := by
  obtain ⟨r, r0, r1⟩ := (km p X hp).1 w
  obtain ⟨⟨u, hu⟩, ⟨s, hs⟩, k⟩ := cg p X hp L t hL ht hG V (pl_of_pm_conjugation h)
  obtain ⟨u0, k1, k2⟩ := k u hu
  have hw : w ∈ L ∧ w ≠ 0 ∧ V.valuation w < 1 := by
    rcases h with ⟨a, rfl, -⟩ | ⟨a, b, rfl, -⟩
    · exact ⟨sub_mem hL (L.algebraMap_mem _), fun e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 e).symm⟩), valuation_sub_placeValue_lt_one a.1 a.2.1⟩
    · exact ⟨inv_mem hL, inv_ne_zero fun e => b (e ▸ zero_mem V), Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr (by rwa [inv_inv]))⟩
  obtain ⟨j, hj⟩ := k1 w hw.1 hw.2.1
  have j0 : 0 < j := (zpow_lt_one_iff_right_of_lt_one₀ (zero_lt_iff.2 (by simpa)) hu.2.1).1 (hj ▸ hw.2.2)
  lift j to ℕ using j0.le
  exact ⟨r, r0, r1, s, hs.1, j, by omega, hs.2.1, (k2 w hw.1 j (by rw [hj, zpow_natCast])).1 s r hs r0 r1⟩
theorem cr_smul_eq_of_conj (hf : FieldNaturality) (cr' : CornerRules) (hp : p ≠ 2) {J : Subgroup X.Au} {l l' : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1])) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃))
    (e : ∀ g ∈ J, l (s⁻¹ * g * s) = l' g) {V : X.ValuationRings} (hV : V ∈ X.PP t Bᶜ) : cr X t 1 l' (s • V) = cr X t 1 l V := by
  have r : X.res s = 1 := res_eq_one_iff_fixes_Cs.2 (Fx_le_Fx_of_subset (Set.subset_insert _ _) hs)
  have := (hf p X hp t B J _ _ h V hV).2.1 s
  have o : ∀ A : Matrix (Fin 2) (Fin 2) ℂ_[p], A.map (X.res s • ·) = A := fun A => by
    ext i j; rw [Matrix.map_apply, r]; exact one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) _
  have c : X.χ s = 1 := by rw [ClosedCurveField.χ, MonoidHom.comp_apply, r, map_one]
  simp only [o] at this
  rw [c, Units.val_one, map_one, one_smul, (mem_Fx_insert_Cs_iff.1 hs).1, ((cr' p X hp t B J _ (smul_mem_PP_of_mem_Fx_insert_Cs hs hV)).1 _ _ (fun g => !![1, l' g; 0, 1])).1 (gm_of_rc_of_holds_on_subgroup h fun g hg => by rw [e g hg])] at this
  exact congrFun (congrFun this 0) 1
end
end ProPGrothendieck.PadicSimpsonCocycles
