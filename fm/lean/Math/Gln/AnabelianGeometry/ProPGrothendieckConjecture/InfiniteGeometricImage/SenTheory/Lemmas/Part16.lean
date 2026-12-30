import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueSum

noncomputable section
namespace ProPGrothendieck.SO.G
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix NormedSpace
open ProPGrothendieck.SurfaceGroupOuterActions (bc cH se_holds₂)
open scoped Kronecker
def SPf : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]),
  Continuous ρ → SurfaceGroupOuterActions.IsSenOperator ρ 0 → ∀ᶠ s in 𝓝 1, ρ s = 1
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (padicInertiaSubgroup p)} {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem algebraMap_mulVec_eq_baseChange_mulVec₂ (A : Matrix ι ι ℚ_[p]) (v : ι → ℚ_[p]) : (fun i => algebraMap _ ℂ_[p] ((A *ᵥ v) i)) = bc A *ᵥ fun i => algebraMap _ _ (v i) := funext fun i => RingHom.map_mulVec _ A v i
theorem eventually_fixed_of_senOperator_mulVec_eq_zero (sf : SPf) (hp : p ≠ 2) (o : IsOpen (H : Set (padicInertiaSubgroup p))) (τ : H →* Matrix ι ι ℚ_[p]) (c : Continuous τ) {Θ} (h : SurfaceGroupOuterActions.IsSenOperator τ Θ) {v : ι → ℚ_[p]}
    (z : Θ *ᵥ (fun i => algebraMap _ _ (v i)) = 0) : ∀ᶠ s in 𝓝 (1 : padicInertiaSubgroup p), ∀ m : s ∈ H, τ ⟨s, m⟩ *ᵥ v = v := by
  obtain ⟨ν, -, se⟩ := se_holds₂ p H hp o
  obtain ⟨U, hU⟩ := (se ι τ c).2
  rw [← ((se ι τ c).1 _).1 h] at hU
  let E : Submodule ℚ_[p] (ι → ℚ_[p]) := LinearMap.ker ((Θ.mulVecLin.restrictScalars ℚ_[p]) ∘ₗ (Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft ι)
  have mE : ∀ w, w ∈ E ↔ Θ *ᵥ (fun i => algebraMap _ _ (w i)) = 0 := fun _ => Iff.rfl
  have st : ∀ t ∈ U, ∀ w ∈ E, τ t *ᵥ w ∈ E := fun t m w k => by
    have : ∀ u ∈ Submodule.span ℂ_[p] {u | ∀ s ∈ U, bc (τ s) *ᵥ (fun i => s.1 • u i) = zC p (cH s) ^ (0 : ℤ) • u}, Θ *ᵥ bc (τ t) *ᵥ (fun i => t.1 • u i) = 0 := fun u k => by
      induction k using Submodule.span_induction with
      | zero => rw [show (fun i => t.1 • (0 : ι → ℂ_[p]) i) = 0 from funext fun _ => smul_zero t.1, mulVec_zero, mulVec_zero]
      | add a b _ _ i j => rw [show (fun i => t.1 • (a + b) i) = (fun i => t.1 • a i) + fun i => t.1 • b i from funext fun i => smul_add t.1 _ _, mulVec_add, mulVec_add, i, j, add_zero]
      | smul a b _ i => rw [show (fun i => t.1 • (a • b) i) = (t.1 • a) • fun i => t.1 • b i from funext fun i => smul_mul' t.1 _ _, mulVec_smul, mulVec_smul, i, smul_zero]
      | mem u k => simpa [k t m] using SurfaceGroupOuterActions.C.senEigenvectors_of_senTheoryOnInertia se_holds₂ p H ι τ Θ 0 u hp o c h (mem_of_superset (U.isOpen.mem_nhds U.one_mem) k)
    have := this _ (hU 0 _ (by rw [(mE w).1 k]; simp))
    rw [mE, algebraMap_mulVec_eq_baseChange_mulVec₂, ← this]
    congr 2
    exact funext fun i => (padicAbsGalois_smul_algebraMap t.1.1 _).symm
  obtain ⟨g, hg⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
  let π := LinearMap.toMatrix' (E.subtype ∘ₗ g)
  have p1 : ∀ w, π *ᵥ w ∈ E := fun w => by rw [LinearMap.toMatrix'_mulVec]; exact (g w).2
  have p2 : ∀ w ∈ E, π *ᵥ w = w := fun w m => by rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨w, m⟩)
  have p3 : π * π = π := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, p2 _ (p1 _)]
  let J := U.toSubgroup.map H.subtype
  have oJ : IsOpen (J : Set (padicInertiaSubgroup p)) := o.isOpenMap_subtype_val _ U.isOpen
  let i : J →* H := Subgroup.inclusion (Subgroup.map_subtype_le _)
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have p4 : ∀ s, π * (τ (i s) * π) = τ (i s) * π := fun s => ext_of_mulVec_single fun j => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    obtain ⟨t, m, e⟩ := s.2
    exact p2 _ (st _ (by rwa [show i s = t from Subtype.ext e.symm]) _ (p1 _))
  let ω : J →* Matrix ι ι ℚ_[p] := ⟨⟨fun s => τ (i s) * π + (1 - π), by simp⟩, fun s t => by
    simp only [map_mul, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, p3, p4]; abel⟩
  have cω : Continuous ω := ((c.comp ci).mul continuous_const).add continuous_const
  obtain ⟨μ, nt, sn⟩ := se_holds₂ p J hp oJ
  have e1 : Θ = μ ι (τ.comp i) := ((sn ι _ (c.comp ci)).1 _).1 (h.imp fun P k => ci.tendsto' 1 1 (map_one i) k)
  have e2 : 0 = μ ι 1 := ((sn ι 1 continuous_const).1 _).1 ⟨1, .of_forall fun s l _ _ => by
    simp [bc, Matrix.map_one (fun x : ℂ_[p] => s.1 • x) (smul_zero _) (smul_one _)]⟩
  have a1 := (nt.2 ι ι ω (τ.comp i) cω (c.comp ci)).1 π (.of_forall fun s => by
    show π * (_ + _) = τ (i s) * π
    rw [mul_add, p4, mul_sub, p3, mul_one, sub_self, add_zero])
  have a2 := (nt.2 ι ι ω 1 cω continuous_const).1 (1 - π) (.of_forall fun s => by
    show (1 - π) * (τ (i s) * π + (1 - π)) = 1 * (1 - π)
    simp only [mul_add, mul_sub, sub_mul, mul_one, one_mul, p3, p4]; abel)
  have a3 : Θ * bc π = 0 := Matrix.ext fun a b => Eq.trans (by simp [mulVec, mul_apply, dotProduct, Pi.single_apply]) (congrFun ((mE _).1 (p1 (Pi.single b 1))) a)
  rw [← e1, a3] at a1
  rw [← e2, zero_mul] at a2
  have a4 : μ ι ω = 0 := by
    have : bc π + bc (1 - π) = 1 := ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.map_add _ _).symm.trans (by simp)
    rw [← one_mul (μ ι ω), ← this, add_mul, a1, a2, add_zero]
  filter_upwards [oJ.isOpenMap_subtype_val.image_mem_nhds (sf p hp J oJ ι ω cω (((sn ι ω cω).1 _).2 a4.symm))]
  rintro _ ⟨s, k, rfl⟩ m
  have := congrArg (· *ᵥ v) k
  show τ (i s) *ᵥ v = v
  simpa [ω, add_mulVec, sub_mulVec, ← mulVec_mulVec, p2 v z] using this
theorem exists_pow_eq_of_senOperator_eq (sf : SPf) (hp : p ≠ 2) (o : IsOpen (H : Set (padicInertiaSubgroup p))) (σ τ : H →* Matrix ι ι ℚ_[p]) (c : Continuous σ) (d : Continuous τ) {Θ} (h : SurfaceGroupOuterActions.IsSenOperator σ Θ) (k : SurfaceGroupOuterActions.IsSenOperator τ Θ) (s : H) :
    ∃ N ≠ 0, σ s ^ N = τ s ^ N := by
  obtain ⟨ν, nt, se⟩ := se_holds₂ p H hp o
  let δ : H →* Matrix ι ι ℚ_[p] := ⟨⟨fun s => (τ s⁻¹)ᵀ, by simp⟩, fun s t => by simp⟩
  have cδ : Continuous δ := (d.comp continuous_inv).matrix_transpose
  let R (a : H →* Matrix ι ι ℚ_[p]) : H →* Matrix (ι × ι) (ι × ι) ℚ_[p] := ⟨⟨fun t => δ t ⊗ₖ a t, by simp⟩, fun s t => by simp only [map_mul, mul_kronecker_mul]⟩
  have cR : ∀ a : H →* Matrix ι ι ℚ_[p], Continuous a → Continuous (R a) := fun a q => continuous_matrix fun i j => (cδ.matrix_elem _ _).mul (q.matrix_elem _ _)
  have rv : ∀ a t, R a t *ᵥ vec 1 = vec (a t * τ t⁻¹) := fun a t => (kronecker_mulVec_vec _ _ _).trans (by simp [δ])
  have e : ν _ (R σ) = ν _ (R τ) := by
    rw [(nt.2 ι ι δ σ cδ c).2 _ fun _ => rfl, (nt.2 ι ι δ τ cδ d).2 _ fun _ => rfl, ← ((se ι σ c).1 _).1 h, ← ((se ι τ d).1 _).1 k]
  have z := SurfaceGroupOuterActions.C.senEigenvectors_of_senTheoryOnInertia se_holds₂ p H _ (R τ) _ 0 (fun i => algebraMap _ _ (vec (1 : Matrix ι ι ℚ_[p]) i)) hp o (cR τ d) (((se _ _ (cR τ d)).1 _).2 rfl) (.of_forall fun t => by
    simp only [show ∀ x, t.1 • algebraMap ℚ_[p] ℂ_[p] x = algebraMap ℚ_[p] ℂ_[p] x from padicAbsGalois_smul_algebraMap t.1.1, ← algebraMap_mulVec_eq_baseChange_mulVec₂, rv, ← map_mul, mul_inv_cancel, map_one, zpow_zero, one_smul])
  rw [← e, Int.cast_zero, zero_smul] at z
  have q := continuous_subtype_val.tendsto' (1 : H) 1 rfl (eventually_fixed_of_senOperator_mulVec_eq_zero sf hp o (R σ) (cR σ c) (((se _ _ (cR σ c)).1 _).2 rfl) z)
  have : CompactSpace (padicInertiaSubgroup p) := padicInertiaSubgroup_compact p
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  have := Subgroup.quotient_finite_of_isOpen (σ.eqLocus τ) (Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset q fun t m => by
    have := congrArg (· * τ t) (vec_inj.1 ((rv σ t).symm.trans (m t.2)))
    show σ t = τ t
    simpa [mul_assoc, ← map_mul] using this))
  obtain ⟨N, n, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := σ.eqLocus τ) Subgroup.index_ne_zero_of_finite s
  exact ⟨N, n.ne', by rw [← map_pow, ← map_pow]; exact m⟩
theorem matrix_eq_of_pow_eq_of_dvd_sub_one (hp : p ≠ 2) {A B : Matrix ι ι ℤ_[p]} (a : ∀ i j, (p : ℤ_[p]) ∣ (A - 1) i j) (b : ∀ i j, (p : ℤ_[p]) ∣ (B - 1) i j) {N : ℕ} (n : N ≠ 0)
    (e : PadicInt.Coe.ringHom.mapMatrix A ^ N = PadicInt.Coe.ringHom.mapMatrix B ^ N) : A = B := by
  have ex := SenTheoryCharts.ex_holds₂ p (SenTheoryCharts.Mx ι ℚ_[p]) hp (SenTheoryCharts.Mx.one_le (by simp))
  have lg : ∀ A : Matrix ι ι ℤ_[p], (∀ i j, (p : ℤ_[p]) ∣ (A - 1) i j) → ∃ x : SenTheoryCharts.Mx ι ℚ_[p], ‖x‖ ≤ (p : ℝ)⁻¹ ∧ exp x = PadicInt.Coe.ringHom.mapMatrix A := fun A a =>
    ex.2 _ ((SenTheoryCharts.Mx.le_iff _ (by positivity)).2 fun i j => by
      have := (PadicInt.Coe.ringHom (p := p)).mapMatrix.map_sub A 1
      rw [map_one] at this
      exact (congrArg norm (congrFun (congrFun this.symm i) j)).trans_le (SenTheoryCharts.norm_coe_le_inv_prime_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd _).2 (a i j))))
  have pw : ∀ x : SenTheoryCharts.Mx ι ℚ_[p], ‖x‖ ≤ (p : ℝ)⁻¹ → ∀ k : ℕ, ‖k • x‖ ≤ (p : ℝ)⁻¹ ∧ exp (k • x) = exp x ^ k := fun x m k => ⟨(IsUltrametricDist.norm_nsmul_le _ _).trans m, by
    induction k with
    | zero => simp
    | succ k i => rw [succ_nsmul, (ex.1 _ _ ((IsUltrametricDist.norm_nsmul_le _ _).trans m) m).2.2 ((Commute.refl x).smul_left k), i, pow_succ]⟩
  obtain ⟨x, x1, x2⟩ := lg A a
  obtain ⟨y, y1, y2⟩ := lg B b
  have := (ex.1 _ _ (pw x x1 N).1 (pw y y1 N).1).2.1
  rw [(pw x x1 N).2, (pw y y1 N).2, show exp x ^ N = exp y ^ N by rw [x2, y2]; exact e, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℚ_[p],
    ← Nat.cast_smul_eq_nsmul ℚ_[p]] at this
  rw [smul_right_injective _ (Nat.cast_ne_zero.2 n) this, y2] at x2
  exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun x2 i) j).symm
section
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {S : Set X.Ω} {n : ℕ} {ρ : X.Au → Matrix (Fin n) (Fin n) ℤ_[p]}
theorem exists_inertia_rep_at_point (hp : p ≠ 2) (tS : t ∈ S) (r : X.IsFixingGroupRep S ρ) (u : X.IsUnramifiedAtPlaces S ρ t (X.PP t Bᶜ)) {V} (m : V ∈ X.PP t Bᶜ) {Θ} (h : X.IsSenOperatorAt ρ V Θ) (hH : ∀ σ ∈ H, ∃ s ∈ X.PointwiseFixingSubgroup S, s • V = V ∧ X.res s = σ) :
    ∃ τ : H →* Matrix (Fin n) (Fin n) ℚ_[p], Continuous τ ∧ SurfaceGroupOuterActions.IsSenOperator τ Θ ∧ ∀ σ : H, ∀ s ∈ X.PointwiseFixingSubgroup S, s • V = V → X.res s = σ → τ σ = PadicInt.Coe.ringHom.mapMatrix (ρ s) := by
  have w : ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ s' ∈ X.PointwiseFixingSubgroup S, s • V = V → s' • V = V → X.res s = X.res s' → ρ s = ρ s' := fun s a s' b c d e => by
    have k := mul_mem (inv_mem b) a
    have := (u V m (s'⁻¹ * s) (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 k t tS, fun x => mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 (by simp [e])) _ ⟨x, rfl⟩⟩) (by rw [mul_smul, c, inv_smul_eq_iff, d])).2
    rw [← mul_inv_cancel_left s' s, r.2.2.1 _ b _ k, this, mul_one]
  choose f f1 f2 f3 using fun σ : H => hH σ σ.2
  let τ : H →* Matrix (Fin n) (Fin n) ℚ_[p] := ⟨⟨fun σ => PadicInt.Coe.ringHom.mapMatrix (ρ (f σ)), by rw [w _ (f1 1) 1 (one_mem _) (f2 1) (one_smul _ _) (by simp [f3]), r.2.1, map_one]⟩, fun a b => by
    dsimp only
    rw [← map_mul, ← r.2.2.1 _ (f1 a) _ (f1 b), w _ (f1 _) _ (mul_mem (f1 a) (f1 b)) (f2 _) (by rw [mul_smul, f2, f2]) (by simp [f3])]⟩
  have q : ∀ σ : H, ∀ s ∈ X.PointwiseFixingSubgroup S, s • V = V → X.res s = σ → τ σ = PadicInt.Coe.ringHom.mapMatrix (ρ s) := fun σ s a b c => congrArg (PadicInt.Coe.ringHom (p := p)).mapMatrix (w _ (f1 σ) s a (f2 σ) b ((f3 σ).trans c.symm))
  have ev : ∀ T : Set X.Ω, T.Finite → ∀ᶠ σ : H in 𝓝 1, ∃ s ∈ X.PointwiseFixingSubgroup T, s • V = V ∧ X.res s = σ ∧ τ σ = PadicInt.Coe.ringHom.mapMatrix (ρ s) := fun T k => by
    obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V m.1).2.2.2 _ (r.1.union k)
    filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : H) 1 rfl (U.isOpen.mem_nhds U.one_mem)] with σ a
    obtain ⟨s, b, c, d⟩ := hU _ a
    exact ⟨s, Fx_le_Fx_of_subset Set.subset_union_right b, c, d, q σ s (Fx_le_Fx_of_subset Set.subset_union_left b) c d⟩
  refine ⟨τ, continuous_of_continuousAt_one τ (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_), ?_, q⟩
  · obtain ⟨T, k, l⟩ := r.2.2.2 ε e
    refine (ev T k).mono fun σ ⟨s, a, _, _, d⟩ => mem_closedBall_iff_norm.2 ?_
    rw [d, map_one, ← map_one (PadicInt.Coe.ringHom (p := p)).mapMatrix, ← Matrix.sub_apply, ← map_sub]
    exact l s a i j
  · obtain ⟨P, T, k, l⟩ := h
    refine ⟨P, (ev T k).mono fun σ ⟨s, a, b, c, d⟩ x y z => ?_⟩
    have := l s a b x y (z.trans (by rw [ClosedCurveField.χ, MonoidHom.comp_apply, c]; rfl))
    rw [c] at this
    rw [d]
    exact this
end
open scoped Pointwise in
theorem senTheory_third_statement_of_variant (sf : SPf) (rg : FieldIndependentFormsConstant) : InertiaActsAlikeAtAllPoints := by
  intro p _ X hp t B S n ρ tr fB tS r u z V hV
  let k := (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])})).mapMatrix (m := Fin n)
  have hk : ∀ m, k m = 1 ↔ ∀ i j, (p : ℤ_[p]) ∣ (m - 1) i j := fun m => by
    rw [← map_one k, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
    exact forall₂_congr fun i j => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have iv : ∀ s ∈ X.PointwiseFixingSubgroup S, ρ s * ρ s⁻¹ = 1 := fun s a => by rw [← r.2.2.1 _ a _ (inv_mem a), mul_inv_cancel, r.2.1]
  let U : Subgroup X.Au := ⟨⟨⟨{s | s ∈ X.PointwiseFixingSubgroup S ∧ k (ρ s) = 1}, fun a b => ⟨mul_mem a.1 b.1, by rw [r.2.2.1 _ a.1 _ b.1, map_mul, a.2, b.2, one_mul]⟩⟩, one_mem _, by rw [r.2.1, map_one]⟩,
    fun {s} a => ⟨inv_mem a.1, by simpa [a.2] using congrArg k (iv s a.1)⟩⟩
  obtain ⟨T0, f0, h0⟩ := r.2.2.2 (1 / 2) one_half_pos
  obtain ⟨T, fT, e, -⟩ := SenTheoryCharts.exists_finite_eq_Fx_union SenTheoryCharts.ev_holds₂ hp tr tS f0 (U := U) (fun s a => ⟨SenTheoryCharts.Fx_le_Fx_of_subset Set.subset_union_left a, (hk _).2 fun i j =>
    (PadicInt.norm_lt_one_iff_dvd _).1 ((h0 s (SenTheoryCharts.Fx_le_Fx_of_subset Set.subset_union_right a) i j).trans_lt one_half_lt_one)⟩) fun s a => a.1
  refine ⟨S ∪ T, Set.subset_union_left, r.1.union fT, fun W m s a b => ⟨e ▸ ⟨(u W m s a b).1, by rw [(u W m s a b).2, map_one]⟩, (u W m s a b).2⟩, fun s' a b c => ?_⟩
  rw [← e] at a ⊢
  have key : ∀ W ∈ X.PP t Bᶜ, ∀ s ∈ U, s • W = W → X.res s = X.res s' → ρ s = ρ s' := fun W m s a' b' c' => by
    obtain ⟨Θ, h, -⟩ := (SenTheoryCharts.wi_holds₂ p X hp n S ρ t B r tr fB u V hV).1
    obtain ⟨Ξ, h', -⟩ := (SenTheoryCharts.wi_holds₂ p X hp n S ρ t B r tr fB u W m).1
    obtain rfl : Θ = Ξ := Matrix.ext fun i j => by
      simpa using rg p X hp t B S n ρ tr fB tS r u (.X (i, j)) (fun V m Θ β _ => by rw [z V m, smul_zero, add_zero]) V hV W m Θ Ξ h h'
    let D (V : X.ValuationRings) := ((X.PointwiseFixingSubgroup S ⊓ MulAction.stabilizer _ V).map X.res).comap (padicInertiaSubgroup p).subtype
    have o : ∀ V ∈ X.PP t Bᶜ, IsOpen (D V : Set (padicInertiaSubgroup p)) := fun V m => by
      obtain ⟨O, q⟩ := ((SenTheoryCharts.ev_holds₂ p X hp).1 V m.1).2.2.2 _ r.1
      exact Subgroup.isOpen_mono (H₁ := O.toSubgroup.comap (padicInertiaSubgroup p).subtype) (fun σ l => (q _ l).imp fun s l => ⟨⟨l.1, l.2.1⟩, l.2.2⟩) (O.isOpen.preimage continuous_subtype_val)
    obtain ⟨σ, c1, c2, c3⟩ := exists_inertia_rep_at_point (H := D V ⊓ D W) hp tS r u m h' fun σ l => l.2.imp fun s l => ⟨l.1.1, l.1.2, l.2⟩
    obtain ⟨τ, d1, d2, d3⟩ := exists_inertia_rep_at_point (H := D V ⊓ D W) hp tS r u hV h fun σ l => l.1.imp fun s l => ⟨l.1.1, l.1.2, l.2⟩
    let x : (D V ⊓ D W :) := ⟨⟨X.res s', SenTheoryCharts.mem_padicInertiaSubgroup_of_norm_sub_lt_one c⟩, ⟨s', ⟨a.1, b⟩, rfl⟩, s, ⟨a'.1, b'⟩, c'⟩
    obtain ⟨N, n0, q⟩ := exists_pow_eq_of_senOperator_eq sf hp ((o V hV).inter (o W m)) σ τ c1 d1 c2 d2 x
    rw [c3 x s a'.1 b' c', d3 x s' a.1 b rfl] at q
    exact matrix_eq_of_pow_eq_of_dvd_sub_one hp ((hk _).1 a'.2) ((hk _).1 a.2) n0 q
  refine ⟨fun g l => ?_, (hk _).1 a.2, key⟩
  have l1 := SenTheoryCharts.Fx_le_Fx_of_subset Set.subset_union_left l
  have l2 := SenTheoryCharts.res_eq_one_iff_fixes_Cs.2 (SenTheoryCharts.Fx_le_Fx_of_subset Set.subset_union_right l)
  have cj : ρ (g * s' * g⁻¹) = ρ g * ρ s' * ρ g⁻¹ := by rw [r.2.2.1 _ (mul_mem l1 a.1) _ (inv_mem l1), r.2.2.1 _ l1 _ a.1]
  have := key _ (SenTheoryCharts.smul_mem_PP_of_mem_Fx_insert_Cs (SenTheoryCharts.Fx_le_Fx_of_subset (Set.insert_subset (.inl tS) Set.subset_union_right) l) hV) (g * s' * g⁻¹)
    ⟨mul_mem (mul_mem l1 a.1) (inv_mem l1), by rw [cj, map_mul, map_mul, a.2, mul_one, ← map_mul, iv g l1, map_one]⟩ (by rw [mul_smul, mul_smul, inv_smul_smul, b]) (by simp [l2])
  show _ = _
  conv_rhs => rw [← this, cj, mul_assoc, mul_eq_one_comm.1 (iv g l1), mul_one]
end ProPGrothendieck.SO.G
