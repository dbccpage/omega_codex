import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.SingleLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Part02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.S
open ProPGrothendieck.IR
open Module LinearMap
open Function (Injective Surjective)
open scoped Classical
open Polynomial in
theorem s2_nil {K W : Type} [Field K] [CharZero K] [AddCommGroup W] [Module K W] [Module.Finite K W] {A : End K W} {a : K} (h : ∀ k, trace K W (A ^ k * A) = a * trace K W (A ^ k)) : ∃ j : ℕ, (A ^ 1 - a • 1) ^ j = 0 := by
  obtain ⟨q, e, o⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ A.charpoly_monic.ne_zero a
  generalize rootMultiplicity a _ = j at e
  obtain ⟨u, v, s⟩ := ((irreducible_X_sub_C a).coprime_iff_not_dvd.2 o).pow_left (m := j + 1)
  have z : ∀ f, aeval A (f * ((X - C a) ^ j * q)) = 0 := fun f => by rw [← e, map_mul, aeval_self_charpoly, mul_zero]
  have t : ∀ f : K[X], trace K W (aeval A (f * (X - C a))) = 0 := fun f => f.induction_on' (fun f g s t => by rw [add_mul, map_add, map_add, s, t, add_zero]) fun n c => by
    simp [aeval_monomial, mul_sub, Algebra.algebraMap_eq_smul_one, pow_succ, h, mul_assoc]
  have i : IsIdempotentElem (aeval A (u * (X - C a) ^ j * (X - C a))) := (sub_eq_zero.1 (by rw [← map_mul, ← map_sub, ← z (u * v * (X - C a))]; congr 1; linear_combination -(u * (X - C a) ^ (j + 1)) * s)).symm
  have := (LinearMap.IsIdempotentElem.isProj_range _ i).trace
  rw [t, eq_comm, Nat.cast_eq_zero, Submodule.finrank_eq_zero, range_eq_bot] at this
  refine ⟨j, ?_⟩
  rw [show A ^ 1 - a • 1 = aeval A (X - C a) by simp [Algebra.algebraMap_eq_smul_one], ← map_pow, show (X - C a) ^ j = (X - C a) ^ j * (u * (X - C a) ^ j * (X - C a)) + v * ((X - C a) ^ j * q) by linear_combination -(X - C a) ^ j * s, map_add, z, map_mul, this, mul_zero, add_zero]
section
variable {p : ℕ} [hp : Fact p.Prime] {V G : Type} [Group V] [TopologicalSpace V] [Group G] [TopologicalSpace G] {ψ : V →* ℂ_[p]} {κ : G →* MulAut V} (cκ : Continuous fun z : G × V => κ z.1 z.2) {g g' : G} {a : ℂ_[p]}
omit [TopologicalSpace V] [TopologicalSpace G] in
variable (ψ κ) in
def characterStabilizer₆ : Subgroup G := ⟨⟨⟨{g | ψ ∘ κ g = ψ}, fun {g g'} s t => funext fun y => by simpa using (congrFun s _).trans (congrFun t y)⟩, by simp⟩, fun {g} s => funext fun y => by simpa using (congrFun s (κ g⁻¹ y)).symm⟩
def stabilizerCohomologyAction (e : g ∈ characterStabilizer₆ ψ κ) : End ℂ_[p] (IR.TwistedFirstCohomology ψ) := Submodule.mapQ _ _ (lfF (cκ.comp (.prodMk_right g)) e) fun _ m => let ⟨a, q⟩ := Submodule.mem_span_singleton.1 m
  Submodule.mem_span_singleton.2 ⟨a, funext fun y => (congrArg (fun t => a * (t - 1)) (congrFun e y)).symm.trans (congrFun q _)⟩
theorem eq_trace_stabilizerCohomologyAction (e : g ∈ characterStabilizer₆ ψ κ) : tz ψ (κ g) = trace _ _ (stabilizerCohomologyAction cκ e) := congrArg _ (LinearMap.ext fun v => v.inductionOn fun c => let ⟨_, q, t⟩ := Classical.epsilon_spec (p := IsActionOnCohomology ψ (κ g)) ⟨stabilizerCohomologyAction cκ e, fun c => ⟨lfF (cκ.comp (.prodMk_right g)) e c, rfl, rfl⟩⟩ c
  t.trans (congrArg _ (Subtype.ext q)))
theorem s2_mu (e : g ∈ characterStabilizer₆ ψ κ) (e' : g' ∈ characterStabilizer₆ ψ κ) : stabilizerCohomologyAction cκ (mul_mem e e') = stabilizerCohomologyAction cκ e' * stabilizerCohomologyAction cκ e := LinearMap.ext fun v => v.inductionOn fun c => congrArg Submodule.Quotient.mk (Subtype.ext (funext fun y => congrArg c.1 congr($(map_mul κ g g') y)))
theorem s2_1 : stabilizerCohomologyAction cκ (one_mem (characterStabilizer₆ ψ κ)) = 1 := LinearMap.ext fun v => v.inductionOn fun c => congrArg Submodule.Quotient.mk (Subtype.ext (funext fun y => congrArg c.1 congr($(map_one κ) y)))
variable (rk : 2 ≤ finrank ℂ_[p] (ContinuousTwistedCocycles ψ))
include cκ rk
theorem hasSingleRootOnClasses_of_isScalar (h : IsScalarOnSimpleParts ψ κ g a) : HasSingleRootOnClasses ψ (κ g) a := by
  have := Module.finite_of_finrank_pos (two_pos.trans_le rk)
  have e : g ∈ characterStabilizer₆ ψ κ := h.1
  have k : ∀ n : ℕ, stabilizerCohomologyAction cκ (pow_mem e n) = stabilizerCohomologyAction cκ e ^ n := fun n => n.rec (by simpa using s2_1 cκ) fun n i => by simpa only [pow_succ, i, ← pow_mul_comm'] using s2_mu cκ (pow_mem e n) e
  obtain ⟨j, q⟩ := s2_nil (A := stabilizerCohomologyAction cκ e) (a := a) fun n => by rw [← k, ← s2_mu, ← eq_trace_stabilizerCohomologyAction, ← eq_trace_stabilizerCohomologyAction, h.2 _ (pow_mem e n)]
  refine ue_iff_nilpotent_mod_bc.2 ⟨e, fun c m => ⟨j, ?_⟩⟩
  rw [← pow_one (funLeft ..)]
  exact (pow_sub_smul_pow_apply_intertwiner (ι := (ContinuousTwistedCocycles ψ).subtype) (F := lfF (cκ.comp (.prodMk_right g)) e) (J := funLeft _ _ (κ g)) rfl a 1 j ⟨c, m⟩).symm ▸ (Submodule.Quotient.mk_eq_zero ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ))).1 ((pow_sub_smul_pow_apply_intertwiner (ι := Submodule.mkQ _) (J := stabilizerCohomologyAction cκ e) rfl a 1 j ⟨c, m⟩).symm.trans congr($q _))
theorem s2_S [IsTopologicalGroup G] (cψ : Continuous ψ) : ∃ S : Subgroup G, IsClosed (S : Set G) ∧ (∀ g, g ∈ S ↔ ∃ a, IsScalarOnSimpleParts ψ κ g a) ∧ ∀ ν ∈ characterStabilizer₆ ψ κ, ∀ s ∈ S, ν * s * ν⁻¹ ∈ S := by
  have := Module.finite_of_finrank_pos (two_pos.trans_le rk)
  have t1 : tz ψ (κ 1) ≠ 0 := by
    rw [eq_trace_stabilizerCohomologyAction cκ (one_mem _), s2_1, trace_one, Nat.cast_ne_zero]
    have q := ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).finrank_quotient_add_finrank
    have := ((Submodule.finrank_map_subtype_eq ..).symm.trans_le (Submodule.finrank_mono (Submodule.map_comap_le (ContinuousTwistedCocycles ψ).subtype (ℂ_[p] ∙ fun u => ψ u - 1)))).trans ((finrank_span_le_card _).trans_eq (by simp : _ = 1))
    exact fun o => (rk.trans (q.ge.trans ((congrArg (· + _) o).trans (zero_add _)).le)).not_gt (this.trans_lt one_lt_two)
  have cm : ∀ {g g'}, g ∈ characterStabilizer₆ ψ κ → g' ∈ characterStabilizer₆ ψ κ → tz ψ (κ (g * g')) = tz ψ (κ (g' * g)) := fun e e' => by rw [eq_trace_stabilizerCohomologyAction cκ (mul_mem e e'), eq_trace_stabilizerCohomologyAction cκ (mul_mem e' e), s2_mu cκ e e', s2_mu cκ e' e, trace_mul_comm]
  have ct : ∀ g' ∈ characterStabilizer₆ ψ κ, ContinuousOn (fun g => tz ψ (κ (g * g'))) (characterStabilizer₆ ψ κ) := fun g' e => continuousOn_iff_continuous_domRestrict.2 (by
    let b := finBasis ℂ_[p] (IR.TwistedFirstCohomology ψ)
    choose c hc using fun i => Submodule.mkQ_surjective _ (b i)
    refine (continuous_finsetSum .univ fun i _ => (b.coord i ∘ₗ Submodule.mkQ _).continuous_of_finiteDimensional.comp (f := fun g : characterStabilizer₆ ψ κ => lfF (cκ.comp (.prodMk_right _)) (mul_mem g.2 e) (c i))
      (.subtype_mk (continuous_pi fun y => (mem_zc_iff_continuous_cocycle₂.1 (c i).2).1.comp (cκ.comp (.prodMk (by fun_prop) continuous_const))) _)).congr fun g => ((eq_trace_stabilizerCohomologyAction cκ (mul_mem g.2 e)).trans ?_).symm
    rw [trace_eq_matrix_trace _ b]; exact Finset.sum_congr rfl fun i _ => (toMatrix_apply ..).trans (hc i ▸ rfl))
  refine ⟨⟨⟨⟨{g | ∃ a, IsScalarOnSimpleParts ψ κ g a}, fun {g g'} ⟨a, s⟩ ⟨b, t⟩ => ⟨a * b, (characterStabilizer₆ ψ κ).mul_mem s.1 t.1, fun u e => by rw [mul_assoc, s.2 _ ((characterStabilizer₆ ψ κ).mul_mem t.1 e), t.2 u e, mul_assoc]⟩⟩, 1, (characterStabilizer₆ ψ κ).one_mem, by simp⟩,
    fun {g} ⟨a, s⟩ => have i := (characterStabilizer₆ ψ κ).inv_mem s.1; ⟨a⁻¹, i, fun u e => (eq_inv_mul_iff_mul_eq₀ (left_ne_zero_of_mul (s.2 _ i ▸ (mul_inv_cancel g).symm ▸ t1))).2 (by rw [← s.2 _ ((characterStabilizer₆ ψ κ).mul_mem i e), mul_inv_cancel_left])⟩⟩, ?_, fun _ => .rfl,
    fun ν e s ⟨a, t⟩ => have t' : s ∈ characterStabilizer₆ ψ κ := t.1; ⟨a, mul_mem (mul_mem e t') (inv_mem e), fun u (o : u ∈ characterStabilizer₆ ψ κ) => have i := mul_mem (inv_mem e) o
      by rw [mul_assoc, mul_assoc, cm e (mul_mem t' i), mul_assoc, t.2 _ (mul_mem i e), cm i e, mul_inv_cancel_left]⟩⟩
  convert isClosed_iInter fun u : characterStabilizer₆ ψ κ => (isClosed_eq (continuous_pi fun y => cψ.comp (cκ.comp (.prodMk_left y))) continuous_const).isClosed_eq (ct _ u.2) (((ct 1 (one_mem _)).div_const (tz ψ (κ 1))).mul (continuousOn_const (c := tz ψ (κ u)))) using 1
  exact Set.ext fun g => ⟨fun ⟨a, s⟩ => Set.mem_iInter.2 fun u => ⟨s.1, (s.2 u u.2).trans (congrArg (· * _) (eq_div_of_mul_eq t1 (s.2 1 (characterStabilizer₆ ψ κ).one_mem).symm))⟩, fun o => ⟨_, (Set.mem_iInter.1 o 1).1, fun u e => (Set.mem_iInter.1 o ⟨u, e⟩).2⟩⟩
end
theorem s2_of (lf : LF) (dc : ClosedMatrixGroupDescendingChain) : S2 := by
  intro p hp V _ _ _ _ h r τ x p2 h13 r0 cτ su dn rk G _ _ _ _ κ J J0 cκ kτ Y
  by_contra! sc
  have r2 : ∀ ψ ∈ DiscFiniteOrderPoints τ, 2 ≤ finrank ℂ_[p] (ContinuousTwistedCocycles ψ) := fun ψ m => by rw [rk ψ m]; split_ifs <;> omega
  choose! S S1 S2 S3 using fun ψ (m : ψ ∈ DiscFiniteOrderPoints τ) => s2_S cκ (r2 ψ m) (let ⟨n, q⟩ := m; continuous_of_continuousAt_one ψ (continuousAt_const.congr ((Filter.eventually_all.2 fun i => (((continuous_apply i).comp cτ).tendsto' 1 0 (congrFun (map_one τ) i)).eventually
    (Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 hp.out.pos) _))).mono fun y o => (q y fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (mem_closedBall_zero_iff.1 (o i)))).symm)))
  choose y hy using fun j => su (.ofAdd (Pi.single j 1))
  have k : ∀ g z, (τ (κ g z)).toAdd = (Matrix.of fun i j => (τ (κ g (y j))).toAdd i).mulVec (τ z).toAdd := fun g z => by
    generalize hM : Matrix.of _ = M
    let K := MonoidHom.eqLocus (τ.comp (κ g).toMonoidHom) (M.mulVecLin.toAddMonoidHom.toMultiplicative.comp τ)
    obtain ⟨w, m, e⟩ : τ z ∈ K.map τ := (DenseRange.piMap fun _ => PadicInt.denseRange_natCast).induction_on (p := (Multiplicative.ofAdd · ∈ K.map τ)) _
      ((isClosed_eq (cτ.comp (cκ.comp (.prodMk_right g))) (continuous_const.matrix_mulVec cτ)).isCompact.image cτ).isClosed fun a => by
        rw [pi_eq_sum_univ' (Pi.map _ a), ofAdd_sum]
        exact prod_mem fun j _ => by rw [Pi.map_apply, Nat.cast_smul_eq_nsmul, ofAdd_nsmul]; exact (K.map τ).pow_mem ⟨y j, show _ = M.mulVec (τ (y j)).toAdd by rw [hy, ← hM]; ext; simp; rfl, hy j⟩ _
    rw [← e, show τ (κ g z) = τ (κ g w) by simpa [mul_inv_eq_one] using kτ g (z * w⁻¹) (by simp [e])]; exact m
  obtain ⟨_, ⟨T, rfl⟩, mi⟩ := dc p h G ⟨⟨fun g => .of fun i j => (τ (κ g (y j))).toAdd i, by ext; simp [hy, Matrix.one_apply, Pi.single_apply]⟩, fun g g' => Matrix.ext fun i j => (congrArg (fun e : MulAut V => (τ (e (y j))).toAdd i) (map_mul κ g g')).trans (congrFun (k g _) i)⟩
    (.range fun T : {T : Finset (V →* ℂ_[p]) // ↑T ⊆ DiscFiniteOrderPoints τ} => ⨅ ψ : T.1, S ψ) (continuous_matrix fun i j => (continuous_apply i).comp (cτ.comp (cκ.comp (.prodMk_left _)))) ⟨_, ⟨∅, by simp⟩, rfl⟩
    (Set.forall_mem_range.2 fun T => by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun ψ => S1 _ (T.2 ψ.2))
  obtain ⟨g, c, co, s1, s2⟩ := Y T T.2
  have u1 := hasSingleRootOnClasses_of_isScalar cκ (r2 1 ⟨0, fun _ _ => rfl⟩) s1
  refine co (lf p V h r τ x p2 h13 r0 cτ su dn rk (κ g) c (cκ.comp (.prodMk_right g)) (kτ g) u1 fun ψ m => (eq_or_ne ψ 1).elim (fun o => ⟨1, one_ne_zero, _, o ▸ (pow_one (κ g)).symm ▸ u1⟩) fun o => ?_)
  obtain ⟨n, n0, s, t, e⟩ := mi _ ⟨⟨insert ψ T, by simp [Set.insert_subset_iff, m, T.2]⟩, rfl⟩ (le_iInf fun χ => iInf_le_of_le ⟨χ, Finset.mem_insert_of_mem χ.2⟩ le_rfl) g (Subgroup.mem_iInf.2 fun χ => (S2 _ (T.2 χ.2) g).2 (s2 _ χ.2))
  replace t : s ∈ S ψ := Subgroup.mem_iInf.1 t ⟨ψ, Finset.mem_insert_self ..⟩
  obtain ⟨ν, q⟩ : ∃ ν, g ^ n = ν * s := ⟨_, (inv_mul_cancel_right _ s).symm⟩
  have ν1 : τ ∘ κ ν = τ := funext ((κ s).surjective.forall.2 fun z => Multiplicative.toAdd.injective (by simpa [q] using (k (g ^ n) z).trans ((congrArg (Matrix.mulVec · _) e).trans (k s z).symm)))
  have ν2 : ν ∈ characterStabilizer₆ ψ κ := funext fun z => by
    have := m.choose_spec (κ ν z * z⁻¹) (by simp [show τ (κ ν z) = _ from congrFun ν1 z])
    rw [Function.comp_apply, ← inv_mul_cancel_right (κ ν z) z, map_mul, this, one_mul]
  obtain ⟨a, ha⟩ := sc ψ m o ν ν1
  have w : ∀ j : ℕ, (ν * s) ^ j * (ν ^ j)⁻¹ ∈ S ψ := fun j => j.rec (by simp) fun j i => by simpa [pow_succ', mul_assoc] using S3 ψ m ν ν2 _ (mul_mem t i)
  obtain ⟨b, hb⟩ := (S2 ψ m _).1 (mul_mem (w J) ((S2 ψ m _).2 ⟨a, pow_mem ν2 J, fun u (i : u ∈ characterStabilizer₆ ψ κ) => by
    rw [eq_trace_stabilizerCohomologyAction cκ (mul_mem (pow_mem ν2 J) i), s2_mu cκ (pow_mem ν2 J) i, eq_trace_stabilizerCohomologyAction cκ i, show stabilizerCohomologyAction cκ (pow_mem ν2 J) = a • 1 from LinearMap.ext fun v => v.inductionOn fun c => (Submodule.Quotient.eq _).2 (ha c c.2)]; simp⟩))
  rw [inv_mul_cancel_right, ← q, ← pow_mul] at hb
  exact ⟨_, mul_ne_zero n0 J0, b, map_pow κ g _ ▸ hasSingleRootOnClasses_of_isScalar cκ (r2 ψ m) hb⟩
theorem s2_holds : S2 := s2_of single_level_statement_holds closedMatrixGroupDescendingChain_holds
end ProPGrothendieck.MonodromyTensorLemmas.S
