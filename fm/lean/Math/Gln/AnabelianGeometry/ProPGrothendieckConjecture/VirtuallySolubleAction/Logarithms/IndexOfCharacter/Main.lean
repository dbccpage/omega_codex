import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOfCharacter.ExtensionByZero

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
variable {U : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
theorem isMatrixOf_logarithm_at_finite_order (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (cr : ∀ W : Set Q, IsOpen W → 1 ∈ W → ∃ N : Subgroup Q, IsOpenCharacteristicSubgroup N ∧ (N : Set Q) ⊆ W) {k : MulAut Q} (ck : ∀ n : ℕ, Continuous ⇑(k ^ n))
    (cv : ∀ φ : Q → ℂ_[p], IsPolynomialAlongLayer φ → Continuous (lg k φ) ∧ ∀ y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ ((k ^ p ^ n) y) - φ y)) atTop (𝓝 (lg k φ y))) :
    ∃ d, ∀ n, ∃ L : Matrix _ _ (SurfacePowerSeriesRing p h), ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ ψ, ψ = ev.toMonoidHom.comp χ → ψ ∈ FiniteOrderCharacters₂ p U → ψ ^ p ^ n = 1 → isMatrixOfScaledOperator x ψ (p ^ (n + d)) (lg k) (L.map ev) := by
  have ub := ub_of_uv hQ u
  choose F f1 f2 using (cocycle_determined_by_values_on_generators p2 hQ u).1
  have cf : ∀ y l, coeff (Finsupp.single l 1) (χ y) = constantCoeff (F y l) := fun y l => by
    rw [← sub_add_cancel (χ y) 1, ← f1, map_add, map_sum, Finset.sum_eq_single l (fun i _ n => X_dvd_iff.1 (dvd_mul_left _ _) _ (Finsupp.single_eq_of_ne n)) (by simp), coeff_one, if_neg (by simp), add_zero]
    simpa [X_def] using coeff_add_mul_monomial 0 (Finsupp.single l 1) (F y l) 1
  obtain ⟨c0, h0⟩ := (eventually_all.2 fun i => eventually_pow_prime_pow_apply_mem_open cr cv (u.1.isOpenMap_subtype_val (⋂ l, {y : U | ‖coeff (Finsupp.single l 1) (χ y) - (1 : Matrix _ _ ℤ_[p]) i l‖ < 1}) (isOpen_iInter_of_finite fun l =>
    isOpen_lt (((WithPiTopology.continuous_coeff _ _).comp u.2.2.1).sub continuous_const).norm continuous_const)) ⟨x i, Set.mem_iInter.2 fun l => by
      simp [u.2.2.2, coeff_one, coeff_index_single_X, one_apply, eq_comm], rfl⟩).exists
  let g : U →* U := ((k ^ p ^ c0).toMonoidHom.comp U.subtype).codRestrict U (mem_closed_subgroup_of_generators_mem₄ ub (U.comap _) ((U.isClosed_of_isOpen u.1).preimage ((ck _).comp continuous_subtype_val)) fun i => (h0 i).elim fun y e => show (k ^ p ^ c0) (x i) ∈ U from e.2 ▸ y.2)
  have cg : Continuous g := ((ck _).comp continuous_subtype_val).subtype_mk _
  have gi : ∀ r y, (g^[r] y : Q) = ((k ^ p ^ c0) ^ r) y := fun r y => by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply, ← ih]; rfl
  let J : Matrix _ _ (SurfacePowerSeriesRing p h) := fun i => F (g (x i))
  obtain ⟨σ, cσ, hσ⟩ := exists_continuous_eval_mvPowerSeries (fun i => ∑ j, J i j * X j) (by simp [-Fintype.sum_sum_type])
  have sχ : ∀ y, σ (χ y) = χ (g y) := mem_closed_subgroup_of_generators_mem₄ ub ((σ.toMonoidHom.comp χ).eqLocus (χ.comp g)) (isClosed_eq (cσ.comp u.2.2.1) (u.2.2.1.comp cg)) fun i => show σ (χ _) = χ (g _) by
    rw [u.2.2.2, map_add, map_one, hσ, f1, add_sub_cancel]
  obtain ⟨c1, h1⟩ := exists_iterate_vecMul_sub_mem₂ σ cσ J hσ fun i l => by
    obtain ⟨y, e, e'⟩ := h0 i
    obtain rfl : y = g (x i) := Subtype.ext e'
    have : ‖_‖ < 1 := Set.mem_iInter.1 e l
    rw [cf, PadicInt.norm_lt_one_iff_dvd] at this
    convert this using 1
    rw [Matrix.sub_apply, map_sub]
    simp [one_apply, apply_ite constantCoeff, J]
  have pr : ∀ i r (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]), Continuous ev → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∑ l, ev ((fun α => (σ ∘ α) ᵥ* J)^[r] (Pi.single i 1) l) * c (x l) = c (g^[r] (x i)) := fun i r => by
    induction r with
    | zero => intro ev _ c _; simp [Pi.single_apply, apply_ite ev, -Fintype.sum_sum_type]
    | succ r ih =>
      intro ev ce c m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine .trans ?_ (ih (ev.comp σ) (ce.comp cσ) (c ∘ g) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp cg, fun a b => by simp [(continuous_and_cocycle_of_mem_Zc₂ m).2, sχ]⟩))
      simp only [vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul, Function.comp_apply, f2 (g _) ev ce c m, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
  refine ⟨c1 + c0, fun n => ?_⟩
  let K : Ideal (SurfacePowerSeriesRing p h) := ⨅ ev ∈ {ev : SurfacePowerSeriesRing p h →+* ℂ_[p] | Continuous ev ∧ ∀ y, ev (χ y) ^ p ^ n = 1}, RingHom.ker ev
  have mK : ∀ {a}, a ∈ K ↔ ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], (Continuous ev ∧ ∀ y, ev (χ y) ^ p ^ n = 1) → ev a = 0 := by simp only [K, Ideal.mem_iInf]; rfl
  choose β hβ using fun j i => h1 n K (fun a m => mK.2 fun ev e => mK.1 m (ev.comp σ) ⟨e.1.comp cσ, fun y => (congrArg (ev · ^ p ^ n) (sχ y)).trans (e.2 _)⟩)
    (fun i => mK.2 fun ev e => by rw [← u.2.2.2, map_sub, map_pow, e.2, map_one, sub_self]) j (Pi.single i 1)
  have : CompactSpace (SurfacePowerSeriesRing p h) := Pi.compactSpace
  have : FirstCountableTopology (SurfacePowerSeriesRing p h) := inferInstanceAs (FirstCountableTopology (_ → ℤ_[p]))
  obtain ⟨L, s, ms, t⟩ := CompactSpace.tendsto_subseq β
  refine ⟨L, fun ev ce ψ e l o c m => ?_⟩
  obtain ⟨c', m', e'⟩ := exists_cocycle_log_extensionByZero cr cv u.1 l m
  refine ⟨c', m', e', funext fun i => ?_⟩
  have t1 := (((cv _ (Pq_odE_of_mem_cocycles cr u.1 l m)).2 (x i)).comp ((tendsto_add_atTop_nat (n + (c1 + c0))).comp ms.tendsto_atTop)).const_mul ((p : ℂ_[p]) ^ (n + (c1 + c0)))
  rw [e', extensionByZero_coe c'] at t1
  refine tendsto_nhds_unique t1 ((tendsto_finsetSum Finset.univ fun l _ => (((ce.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) l)).mul_const (c (x l)))).congr fun j => ?_)
  subst e
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have q := fun l => mK.1 (hβ (s j) i l) ev ⟨ce, DFunLike.congr_fun o⟩
  simp only [map_sub, map_mul, map_pow, map_natCast, sub_eq_zero] at q
  simp only [Function.comp_apply]
  rw [show k ^ p ^ (s j + (n + (c1 + c0))) = (k ^ p ^ c0) ^ p ^ (n + c1 + s j) by rw [← pow_mul, ← pow_add]; congr 2; ring, ← gi, extensionByZero_coe, extensionByZero_coe, ← pr i _ ev ce c m, show c (x i) = _ from (pr i 0 ev ce c m).symm, ← Finset.sum_sub_distrib]
  simp only [← sub_mul, Function.iterate_zero, id, q, mul_assoc, ← Finset.mul_sum]
  rw [pow_add _ (s j)]
  field_simp
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_isMatrixOfScaledOperator (E : (U →* ℂ_[p]) → SurfacePowerSeriesRing p h →+* ℂ_[p]) (θ : MulAut Q →₀ ℂ_[p]) (H : ∀ k ∈ θ.support, ∃ d, ∀ n, ∃ L : Matrix _ _ (SurfacePowerSeriesRing p h), ∀ ψ ∈ FiniteOrderCharacters₂ p U, ψ ^ p ^ n = 1 → isMatrixOfScaledOperator x ψ (p ^ (n + d)) (lg k) (L.map (E ψ))) :
    ∀ᶠ s in 𝓝 (0 : ℂ_[p]), ∀ n, ∃ N : Matrix _ _ (Subring.closure (odM E : Set ((U →* ℂ_[p]) → ℂ_[p]))), ∀ ψ ∈ FiniteOrderCharacters₂ p U, ψ ^ p ^ n = 1 → isMatrixOfScaledOperator x ψ (s * p ^ n) (lw θ) (N.map (·.1 ψ)) := by
  choose! d L hL using H
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ((eventually_all_finset θ.support).2 fun k _ => (ContinuousAt.eventually_lt (f := fun s : ℂ_[p] => ‖s * θ k / p ^ d k‖) (g := fun _ => 1) (by fun_prop) continuousAt_const (by simp))).mono fun s hs n =>
    ⟨.of fun i j => ⟨∑ k ∈ θ.support, fun ψ => s * θ k / p ^ d k * E ψ (L k n i j), sum_mem fun k m => Subring.subset_closure ⟨_, _, (hs k m).le, rfl⟩⟩, fun ψ l o c m => ?_⟩
  choose! c' h1 h2 h3 using fun k a => hL k a n ψ l o c m
  refine ⟨∑ k ∈ θ.support, θ k • c' k, sum_mem fun k a => Submodule.smul_mem _ _ (h1 k a), ?_, funext fun i => ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun k a => by rw [map_smul, ← h2 k a]
  · simp only [mulVec, dotProduct, map_apply, of_apply, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k a => ?_
    have := congrFun (h3 k a) i
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
    simp only [mul_assoc, ← Finset.mul_sum, ← this, pow_add]
    field_simp
theorem pow_four_mul_ix_eq_trace_commutator_sq (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (ce : Continuous ev) {ψ} (q : ψ = ev.toMonoidHom.comp χ) {e f : MulAut Q →₀ ℂ_[p]} {t M N} (t0 : t ≠ 0)
    (a : isMatrixOfScaledOperator x ψ t (lw e) M) (b : isMatrixOfScaledOperator x ψ t (lw f) N) : t ^ 4 * ix e f ψ = ((M * N - N * M) ^ 2).trace := by
  subst q
  obtain ⟨f1, f2⟩ := cocycle_determined_by_values_on_generators p2 hQ u
  let ι : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) →ₗ[ℂ_[p]] _ := LinearMap.funLeft _ _ x ∘ₗ Submodule.subtype _
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun c z => Subtype.ext (funext fun y => by
    obtain ⟨α, -, k⟩ := f1 y
    rw [k ev ce c c.2]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun z i))
  have r : ∀ {T M}, isMatrixOfScaledOperator x (ev.toMonoidHom.comp χ) t T M → ∀ c, M *ᵥ ι c ∈ LinearMap.range ι := fun a c => let ⟨c', m, _, e⟩ := a c c.2; ⟨t • ⟨c', m⟩, e⟩
  obtain ⟨A, h1, h2⟩ := exists_end_trace_sq_eq_commutator ι inj ⟨⟨mu (ev ∘ X), fun v w => by simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun _ _ => by ring⟩,
    fun s w => by simp only [mu, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
    (fun w => (f2 ev ce w).trans ⟨fun ⟨c, m, e⟩ => ⟨⟨c, m⟩, e⟩, fun ⟨c, e⟩ => ⟨c, c.2, e⟩⟩) M N (r a) (r b)
  have sp : ∀ c y, (((t ^ 2)⁻¹ • A) c).1 y = br (lw e) (lw f) (Function.extend (↑) c.1 0) y.1 := fun c y => by
    obtain ⟨c1, m1, e1, k1⟩ := a c c.2
    obtain ⟨c2, m2, e2, k2⟩ := b c c.2
    obtain ⟨c3, m3, e3, k3⟩ := a c2 m2
    obtain ⟨c4, m4, e4, k4⟩ := b c1 m1
    have : A c = t ^ 2 • ⟨c3 - c4, sub_mem m3 m4⟩ := inj (by
      rw [h1, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show N *ᵥ ι c = _ from k2.symm, show M *ᵥ ι c = _ from k1.symm, mulVec_smul, mulVec_smul, ← k3, ← k4, ← smul_sub, ← smul_sub, smul_smul, ← pow_two]; rfl)
    show _ = (lw e (lw f (odE U c)) - lw f (lw e (odE U c))) y
    rw [e1, e2, e3, e4, ← map_sub, extensionByZero_coe, LinearMap.smul_apply, this, inv_smul_smul₀ (pow_ne_zero _ t0)]
  have := Classical.epsilon_spec (p := fun A : Module.End ℂ_[p] (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) => ∀ c y, (A c).1 y = br (lw e) (lw f) (Function.extend (↑) c.1 0) y.1) ⟨_, sp⟩
  rw [ix, show Classical.epsilon _ = (t ^ 2)⁻¹ • A from LinearMap.ext fun c => Subtype.ext (funext fun y => (this c y).trans (sp c y).symm), smul_pow, map_smul, h2, smul_eq_mul]
  field_simp
  convert rfl
omit hp in
theorem indexHasOrderFour_of_nodalCurveReduction (lG : LogarithmsOnPolynomialFunctions) : IndexHasOrderFour := by
  intro p hp Q _ _ _ _ _ _ g a b G p2 hQ sf h4 h5 E _ _ _ _ κ cκ sm e f U ef o i hi
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G p2 hQ sf h4 h5 U o
  obtain ⟨V, hV⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  have q := fun ψ (l : ψ ∈ FiniteOrderCharacters₂ p U) => hV ψ (IsLocallyConstant.continuous l)
  have H : ∀ k ∈ κ.range, ∃ d, ∀ n, ∃ L : Matrix _ _ (SurfacePowerSeriesRing p h), ∀ ψ ∈ FiniteOrderCharacters₂ p U, ψ ^ p ^ n = 1 → isMatrixOfScaledOperator x ψ (p ^ (n + d)) (lg k) (L.map (V ψ)) := fun k m =>
    (isMatrixOf_logarithm_at_finite_order p2 hQ u (fun _ => exists_Cr_subgroup_subset_open hQ sf) (fun n => (pow_mem m n).elim fun z e => e ▸ (sm z).1) fun φ v => by
      obtain ⟨W, ρ, L, w1, -, w2, w3, -⟩ := lG p Q g a b G p2 hQ sf h4 h5 E κ cκ sm {φ} (by simpa using v)
      obtain ⟨-, w4, w5⟩ := w3 ⟨k, m⟩ ⟨φ, w1 φ (by simp)⟩
      exact ⟨w4 ▸ (w2 _ (L _ _).2).1, w5⟩).imp fun d H n => (H n).imp fun L H ψ l => H _ (q ψ l).1 ψ (MonoidHom.ext (q ψ l).2).symm l
  obtain ⟨s, ⟨h1, h2⟩, s0⟩ := ((((exists_isMatrixOfScaledOperator V e fun k m => H k (ef k (Finset.mem_union_left _ m))).and (exists_isMatrixOfScaledOperator V f fun k m => H k (ef k (Finset.mem_union_right _ m)))).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  refine ⟨(‖s‖ ^ 4)⁻¹, fun n y S hS => ?_⟩
  obtain ⟨M, hM⟩ := h1 n
  obtain ⟨N, hN⟩ := h2 n
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have := norm_sum_characters_mul_card_le_one V (ub_of_uv hQ u) hV hS (mul_mem ((M * N - N * M) ^ 2).trace.2 (Subring.subset_closure ⟨1, χ y, by simp, rfl⟩))
  rw [Finset.sum_congr rfl (g := fun ψ => (s * p ^ n) ^ 4 * (i ψ * ψ y)) fun ψ m => ?_, ← Finset.mul_sum, norm_mul, norm_pow, norm_mul, norm_pow, MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄, mul_assoc] at this
  · have s1 : 0 < ‖s‖ := norm_pos_iff.2 s0
    refine ((le_div_iff₀' (by positivity)).2 this).trans_eq ?_
    rw [pow_mul', inv_pow]
    field_simp
  · obtain ⟨l, o⟩ := (hS ψ).1 m
    let v := (Pi.evalRingHom _ ψ).comp (Subring.closure (odM V : Set ((U →* ℂ_[p]) → ℂ_[p]))).subtype
    rw [← mul_assoc, ← hi ψ l, pow_four_mul_ix_eq_trace_commutator_sq p2 hQ u (q ψ l).1 (MonoidHom.ext (q ψ l).2).symm (mul_ne_zero s0 (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))) (hM ψ l o) (hN ψ l o), Pi.mul_apply, (q ψ l).2, one_mul]
    congr 1
    show v _ = ((v.mapMatrix M * v.mapMatrix N - v.mapMatrix N * v.mapMatrix M) ^ 2).trace
    rw [← map_mul, ← map_mul, ← map_sub, ← map_pow]
    exact map_sum v _ _
end ProPGrothendieck.VirtuallySolubleAction
