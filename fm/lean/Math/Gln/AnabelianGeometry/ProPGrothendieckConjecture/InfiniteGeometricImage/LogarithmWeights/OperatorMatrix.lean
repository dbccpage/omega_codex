import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LogarithmMatrix

noncomputable section
namespace ProPGrothendieck.SO.P
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
variable {h : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_logarithmMatrixRelation_weightedLog (E : (U →* ℂ_[p]) → SurfacePowerSeriesRing p h →+* ℂ_[p]) (θ : MulAut Q →₀ ℂ_[p]) (H : ∀ k ∈ θ.support, ∃ d e, ∀ n, ∃ (L : Matrix _ _ (SurfacePowerSeriesRing p h)) (l : SurfacePowerSeriesRing p h), ∀ ψ ∈ FiniteOrderCharacters₂ p U, ψ ^ p ^ n = 1 → logarithmMatrixRelation x ψ (p ^ (n + d)) (lg k) (L.map (E ψ)) (E ψ l) e) :
    ∃ e, ∀ᶠ s in 𝓝 (0 : ℂ_[p]), ∀ n, ∃ (N : Matrix _ _ (Subring.closure (odM E : Set ((U →* ℂ_[p]) → ℂ_[p])))) (l : Subring.closure (odM E : Set ((U →* ℂ_[p]) → ℂ_[p]))),
      ∀ ψ ∈ FiniteOrderCharacters₂ p U, ψ ^ p ^ n = 1 → logarithmMatrixRelation x ψ (s * p ^ n) (lw θ) (N.map (·.1 ψ)) (l.1 ψ) e := by
  choose! d e L l hL using H
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨∑ k ∈ θ.support, θ k * e k, ((eventually_all_finset θ.support).2 fun k _ => (ContinuousAt.eventually_lt (f := fun s : ℂ_[p] => ‖s * θ k / p ^ d k‖) (g := fun _ => 1) (by fun_prop) continuousAt_const (by simp))).mono fun s hs n =>
    ⟨.of fun i j => ⟨∑ k ∈ θ.support, fun ψ => s * θ k / p ^ d k * E ψ (L k n i j), sum_mem fun k m => Subring.subset_closure ⟨_, _, (hs k m).le, rfl⟩⟩,
      ⟨∑ k ∈ θ.support, fun ψ => s * θ k / p ^ d k * E ψ (l k n), sum_mem fun k m => Subring.subset_closure ⟨_, _, (hs k m).le, rfl⟩⟩, fun ψ l o => ⟨fun c m => ?_, fun w => ?_, fun z => ?_⟩⟩⟩
  · choose! c' h1 h2 h3 using fun k a => (hL k a n ψ l o).1 c m
    refine ⟨∑ k ∈ θ.support, θ k • c' k, sum_mem fun k a => Submodule.smul_mem _ _ (h1 k a), ?_, funext fun i => ?_⟩
    · rw [map_sum]
      exact Finset.sum_congr rfl fun k a => by rw [map_smul, ← h2 k a]
    simp only [mulVec, dotProduct, map_apply, of_apply, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k a => ?_
    have := congrFun (h3 k a) i
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
    simp only [mul_assoc, ← Finset.mul_sum, ← this, pow_add]
    field_simp
  · rw [show Matrix.map _ _ = ∑ k ∈ θ.support, (s * θ k / p ^ d k) • (L k n).map (E ψ) from Matrix.ext fun i j => by simp [Matrix.sum_apply], sum_mulVec, ← koszulMap_eq_mu, map_sum]
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k a => by rw [smul_mulVec, map_smul, koszulMap_eq_mu, (hL k a n ψ l o).2.1, smul_eq_mul, mul_assoc _ (E ψ _)]
  · simp only [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k a => by rw [(hL k a n ψ l o).2.2 z, pow_add]; field_simp
theorem pow_mul_tj_eq_trace_pow_sub (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (ce : Continuous ev) {ψ} (q : ψ = ev.toMonoidHom.comp χ) {θ : MulAut Q →₀ ℂ_[p]} {t N s e} (t0 : t ≠ 0)
    (a : logarithmMatrixRelation x ψ t (lw θ) N s e) (j : ℕ) : t ^ j * tj θ e j ψ = (N ^ j).trace - s ^ j := by
  subst q
  obtain ⟨f1, f2⟩ := cocycle_determined_by_values_on_generators p2 hQ u
  let ι : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) →ₗ[ℂ_[p]] _ := LinearMap.funLeft _ _ x ∘ₗ Submodule.subtype _
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun c z => Subtype.ext (funext fun y => by
    obtain ⟨α, -, k⟩ := f1 y
    rw [k ev ce c c.2]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun z i))
  have ex : (fun i => (ev.toMonoidHom.comp χ) (x i) - 1) = ev ∘ X := funext fun i => by simp [u.2.2.2]
  obtain ⟨a1, a2, a3⟩ := a
  simp only [ex, ← koszulMap_eq_mu] at a2
  have T := fun j => exists_restrict_ker_trace_eq ι inj (kaPhi (ev ∘ X)) (fun w => by rw [koszulMap_eq_mu]; exact (f2 ev ce w).trans ⟨fun ⟨c, m, e⟩ => ⟨⟨c, m⟩, e⟩, fun ⟨c, e⟩ => ⟨c, c.2, e⟩⟩) (N ^ j) (s := s ^ j) fun w => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ', ← mulVec_mulVec, a2, i, pow_succ', mul_assoc]
  obtain ⟨A, h1, -⟩ := T 1
  obtain ⟨B, h2, h3⟩ := T j
  obtain rfl : B = A ^ j := LinearMap.ext fun c => inj ((h2 c).trans (by
    clear h2 h3
    induction j with
    | zero => exact one_mulVec _
    | succ j i => rw [pow_succ', pow_succ', ← mulVec_mulVec, i, Module.End.mul_apply, h1, pow_one]))
  have sp : ∀ c y, ((t⁻¹ • A) c).1 y = lw θ (Function.extend (↑) c.1 0) y.1 := fun c y => by
    obtain ⟨c1, m1, e1, k1⟩ := a1 c c.2
    have : A c = t • ⟨c1, m1⟩ := inj (by rw [h1, pow_one]; exact k1.symm)
    show _ = lw θ (odE U c) y
    rw [e1, extensionByZero_coe, LinearMap.smul_apply, this, inv_smul_smul₀ t0]
  have := Classical.epsilon_spec (p := fun A : Module.End ℂ_[p] (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) => ∀ c y, (A c).1 y = lw θ (Function.extend (↑) c.1 0) y.1) ⟨_, sp⟩
  rw [tj, show Classical.epsilon _ = t⁻¹ • A from LinearMap.ext fun c => Subtype.ext (funext fun y => (this c y).trans (sp c y).symm), smul_pow, map_smul, h3, smul_eq_mul, mul_sub, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ t0)]
  have i : kaPhi (ev ∘ X) = 0 ↔ ev.toMonoidHom.comp χ = 1 := ⟨fun o => MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u) (MonoidHom.eqLocus _ 1) (isClosed_eq (ce.comp u.2.2.1) continuous_const) fun i => sub_eq_zero.1 ((congrFun ex i).trans (by
    have := fun w => (koszulMap_eq_mu _ w).symm.trans (LinearMap.congr_fun o w)
    rcases i with i | i
    exacts [by simpa [mu, Pi.single_apply] using this (Pi.single (.inr i) 1), by simpa [mu, Pi.single_apply] using this (Pi.single (.inl i) 1)]))), fun o => LinearMap.ext fun w => by
      rw [koszulMap_eq_mu, ← ex, o]; simp [mu]⟩
  by_cases o : ev.toMonoidHom.comp χ = 1
  · rw [if_pos (i.2 o), if_pos o, a3 o, mul_pow, sub_zero]
  · rw [if_neg (mt i.1 o), if_neg o, mul_zero, sub_zero]
theorem pow_le_card_torsion_characters (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {n : ℕ} {S : Finset (U →* ℂ_[p])} (hS : ∀ ψ, ψ ∈ S ↔ ψ ∈ FiniteOrderCharacters₂ p U ∧ ψ ^ p ^ n = 1) : p ^ (n * 3) ≤ S.card := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨ω, o⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  have w : ∀ a : ℕ, (ω ^ a) ^ p ^ n = 1 := fun a => by rw [pow_right_comm, o.pow_eq_one, one_pow]
  choose ev e1 e2 _ using fun a : Fin h ⊕ Fin h → Fin (p ^ n) => exists_continuous_eval_hasSum (fun i => ω ^ (a i).1 - 1) fun i => HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (by rw [w]; simp)
  have e3 : ∀ a i, ev a (χ (x i)) = ω ^ (a i).1 := fun a i => by simp [u.2.2.2, e2]
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) (fun a => (ev a).toMonoidHom.comp χ) (fun a _ => (hS _).2 (by
    have c : Continuous ((ev a).toMonoidHom.comp χ) := (e1 a).comp u.2.2.1
    have z : ∀ y, ev a (χ y) ^ p ^ n = 1 := mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u) (MonoidHom.eqLocus (((ev a).toMonoidHom.comp χ) ^ p ^ n) 1) (isClosed_eq (c.pow _) continuous_const) fun i => (congrArg (· ^ p ^ n) (e3 a i)).trans (w _)
    have := (Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).finite_toSet.to_subtype
    exact ⟨((IsLocallyConstant.iff_continuous _).2 (c.subtype_mk (p := (· ∈ Polynomial.nthRoots (p ^ n) (1 : ℂ_[p]))) fun y => (Polynomial.mem_nthRoots (NeZero.pos _)).2 (z y))).comp Subtype.val, MonoidHom.ext z⟩))
    fun a _ b _ e => funext fun i => Fin.ext (o.pow_inj (a i).2 (b i).2 ((e3 a i).symm.trans ((DFunLike.congr_fun e (x i)).trans (e3 b i))))
  refine le_trans ?_ this
  have := u.2.1.1
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, ← pow_mul]
  exact Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_left _ (by omega))
omit hp in
theorem auxiliary_reduction_of (lG : LogarithmsOnPolynomialFunctions) : MomentDifferencesInfiniteSupport := by
  intro p hp Q _ _ _ _ _ _ g a b G p2 hQ sf h4 h5 E _ _ _ _ κ cκ sm θ f U ef o
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G p2 hQ sf h4 h5 U o
  have ub := ub_of_uv hQ u
  have fv := fv_holds₂ ub
  obtain ⟨V, hV⟩ := exists_evaluation_universalCharacter ub
  have q := fun ψ (l : ψ ∈ FiniteOrderCharacters₂ p U) => hV ψ (IsLocallyConstant.continuous l)
  obtain ⟨e, he⟩ := exists_logarithmMatrixRelation_weightedLog (x := x) V θ fun k m => by
    have m := ef k (Finset.mem_union_left _ m)
    exact (exists_logarithmMatrixRelation_log p2 hQ u (fun _ => exists_Cr_subgroup_subset_open hQ sf) (fun n => (pow_mem m n).elim fun z e => e ▸ (sm z).1) fun φ v => by
      obtain ⟨W, ρ, L, w1, -, w2, w3, -⟩ := lG p Q g a b G p2 hQ sf h4 h5 E κ cκ sm {φ} (by simpa using v)
      obtain ⟨-, w4, w5⟩ := w3 ⟨k, m⟩ ⟨φ, w1 φ (by simp)⟩
      exact ⟨w4 ▸ (w2 _ (L _ _).2).1, w5⟩).imp fun d H => H.imp fun e H n => (H n).imp fun L H => H.imp fun l H ψ c => H _ (q ψ c).1 ψ (MonoidHom.ext (q ψ c).2).symm c
  obtain ⟨r, h1, r0⟩ := ((he.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  refine ⟨e, fun j j2 s hs fin => by_contra fun ne => ?_⟩
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have hS : ∀ n ψ, ψ ∈ (finite_finiteOrderCharacters_pow_eq_one fv n).toFinset ↔ ψ ∈ FiniteOrderCharacters₂ p U ∧ ψ ^ p ^ n = 1 := fun n ψ => Set.Finite.mem_toFinset _
  have lim : ∀ y, Tendsto (fun n => ∑ ψ ∈ (finite_finiteOrderCharacters_pow_eq_one fv n).toFinset, tj θ e j ψ * ψ y) atTop (𝓝 0) := fun y => by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).const_mul (‖r‖ ^ j)⁻¹)
    obtain ⟨N, l, hN⟩ := h1 n
    have := norm_sum_characters_mul_card_le_one V ub hV (hS n) (mul_mem ((N ^ j).trace - l ^ j).2 (Subring.subset_closure ⟨1, χ y, by simp, rfl⟩))
    rw [Finset.sum_congr rfl (g := fun ψ => (r * p ^ n) ^ j * (tj θ e j ψ * ψ y)) fun ψ m => ?_, ← Finset.mul_sum, norm_mul, norm_pow, norm_mul, norm_pow, MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄] at this
    · have s1 : 0 < ‖r‖ := norm_pos_iff.2 r0
      have c : (p : ℝ) ^ (n * j) * p ^ n ≤ (finite_finiteOrderCharacters_pow_eq_one fv n).toFinset.card := by
        rw [← pow_add]; exact (pow_le_pow_right₀ p1.le (show _ ≤ n * 3 by nlinarith)).trans (by exact_mod_cast pow_le_card_torsion_characters hQ u (hS n))
      have := (mul_le_mul_of_nonneg_left c (by positivity)).trans this
      rw [mul_pow, ← pow_mul, inv_pow] at this
      rw [← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
      refine le_of_eq_of_le ?_ this
      field_simp
    · obtain ⟨c, o⟩ := (hS n ψ).1 m
      let v := (Pi.evalRingHom _ ψ).comp (Subring.closure (odM V : Set ((U →* ℂ_[p]) → ℂ_[p]))).subtype
      rw [← mul_assoc, pow_mul_tj_eq_trace_pow_sub p2 hQ u (q ψ c).1 (MonoidHom.ext (q ψ c).2).symm (mul_ne_zero r0 (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))) (hN ψ c o), Pi.mul_apply, (q ψ c).2, one_mul]
      congr 1
      show v ((N ^ j).trace - l ^ j) = (v.mapMatrix N ^ j).trace - v l ^ j
      rw [← map_pow, ← map_pow, map_sub]
      exact congrArg (· - _) (map_sum v _ _)
  have s0 : ∀ y, s y ≠ 0 := fun y => ((Group.isUnit y).map s).ne_zero
  refine ne (sub_eq_zero.1 ((congrArg (fun t => tj θ e j t - _) (one_mul s).symm).trans (linearIndependent_iff'.1 (linearIndependent_monoidHom U ℂ_[p]) fin.toFinset (fun t => tj θ e j (t * s) - tj θ e j t)
    (funext fun y => mul_left_cancel₀ (s0 y) ?_) 1 (fin.mem_toFinset.2 ⟨IsLocallyConstant.const 1, by rwa [one_mul]⟩))))
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (by simpa using (lim y).sub ((lim y).const_mul (s y)))
    (((eventually_pow_prime_pow_eq_one fv hs).and ((eventually_all_finset fin.toFinset).2 fun t m => eventually_pow_prime_pow_eq_one fv (fin.mem_toFinset.1 m).1)).mono fun n c => ?_)
  have m : ∀ t ∈ (finite_finiteOrderCharacters_pow_eq_one fv n).toFinset, t * s ∈ (finite_finiteOrderCharacters_pow_eq_one fv n).toFinset := fun t a => (hS n _).2 ⟨IsLocallyConstant.mul ((hS n t).1 a).1 hs, by rw [mul_pow, ((hS n t).1 a).2, c.1, one_mul]⟩
  have i : ∀ t t' : U →* ℂ_[p], t * s = t' * s → t = t' := fun t t' e => MonoidHom.ext fun y => mul_right_cancel₀ (s0 y) (DFunLike.congr_fun e y)
  beta_reduce
  nth_rw 1 [← Finset.sum_bij (fun t _ => t * s) m (fun t _ t' _ => i t t') (fun t a => (Finset.surj_on_of_inj_on_of_card_le (fun t _ => t * s) m (fun t t' _ _ => i t t') le_rfl t a).imp fun _ o => o.imp fun _ => Eq.symm) fun _ _ => rfl]
  rw [Finset.sum_apply, Finset.sum_subset (fun t a => (hS n t).2 ⟨(fin.mem_toFinset.1 a).1, c.2 t a⟩) fun t a b => by
    simp [not_not.1 fun o => b (fin.mem_toFinset.2 ⟨((hS n t).1 a).1, o⟩)], Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by simp only [Pi.smul_apply, smul_eq_mul, MonoidHom.mul_apply]; ring
end ProPGrothendieck.SO.P
