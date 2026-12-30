import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.LogarithmConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
section
variable {Q : Type} [Group Q] {N : Subgroup Q} {I : Type} [Fintype I] {e : I → Q → ℂ_[p]} {w : I → ℕ} {d : ℕ} {f : Fin d → Q → ℂ_[p]} {a : Matrix (Fin d) I ℂ_[p]}
theorem p4_gal (σ : padicAbsGaloisGroup p) {J : Type} (a : Matrix J I ℂ_[p]) (v : I → ℂ_[p]) : σ • (a *ᵥ v) = (σ • a) *ᵥ (σ • v) := funext fun j =>
  RingHom.map_mulVec (MulSemiringAction.toRingHom _ _ σ) a v j
theorem p4_wt (tt : TT) (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) (w1 : ∀ i, w i ≤ 1) (ind : ∀ v : I → ℂ_[p], (∀ u ∈ N, ∑ i, v i * e i u = 0) → v = 0) (i : P4I N f) (r : P4R N e f a)
    {k : X.Au → MulAut Q} (h : ∀ᶠ s in nearOneFilter₂ X, (∀ u ∈ N, k s u ∈ N ∧ ∀ i, e i (k s u) = e1χ (X.res s) ^ w i * X.res s • e i u) ∧ ∃ R, P4R N f (fun j => X.res s • f j) R)
    (h' : ∀ᶠ s in nearOneFilter₂ X, ∃ M, P4R N f (fun j => f j ∘ k s) M) (W : Submodule ℂ_[p] (Fin d → ℂ_[p])) (hW : ∀ v, v ∈ W ↔ ∀ i, w i = 1 → (v ᵥ* a) i = 0) :
    ∃ (β : ℂ_[p]) (m : ℕ), β ≠ 0 ∧ Module.finrank ℂ_[p] W + m = d ∧ ∀ᶠ s in nearOneFilter₂ X, ∀ M, P4R N f (fun j => f j ∘ k s) M → X.res s • β * M.det = e1χ (X.res s) ^ m * β := by
  obtain ⟨u, hu, d0⟩ := i
  obtain ⟨P, hP⟩ : ∃ P, P = (Matrix.of fun j k => f j (u k)).det := ⟨_, rfl⟩
  have key : ∀ᶠ s in nearOneFilter₂ X, ∀ M, P4R N f (fun j => f j ∘ k s) M → ∃ M' : Matrix (Fin d) (Fin d) ℂ_[p], (∀ i, (X.res s • aᵀ i) ᵥ* M' = e1χ (X.res s) ^ w i • aᵀ i) ∧ M'.det * X.res s • P = M.det * P :=
    h.mono fun s ⟨h1, R, h2⟩ M h3 => by
    have e1 : X.res s • P = R.det * P := by
      rw [hP, ← Matrix.det_mul, ← p4_at h2 hu]
      exact (MulSemiringAction.toRingHom _ _ (X.res s)).map_det _
    have R0 : IsUnit R.det := (left_ne_zero_of_mul (e1 ▸ (smul_ne_zero_iff_ne _).2 (hP ▸ d0))).isUnit
    refine ⟨(M * R⁻¹)ᵀ, fun i => funext fun j => ?_, by
      rw [e1, Matrix.det_transpose, Matrix.det_mul, mul_assoc, ← mul_assoc _ R.det, Matrix.det_nonsing_inv_mul_det _ R0, one_mul]⟩
    have := congrFun (ind ((X.res s)⁻¹ • fun i => (M * R⁻¹ * X.res s • a) j i - e1χ (X.res s) ^ w i * a j i) fun v hv => ?_) i
    · rw [Matrix.vecMul_transpose]
      have := (map_eq_zero (galoisExtendCompletion (X.res s)⁻¹)).1 this
      rw [sub_eq_zero] at this
      exact this
    have q1 : f j (k s v) = _ := congrFun (r _ (h1 v hv).1) j
    have q2 : f j (k s v) = _ := congrFun (h3 v hv) j
    have q3 : (fun j => f j v) = R⁻¹ *ᵥ (X.res s • fun j => f j v) := by
      rw [show (X.res s • fun j => f j v) = _ from h2 v hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ R0, Matrix.one_mulVec]
    rw [q3, r v hv, p4_gal, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, q1] at q2
    rw [← map_eq_zero (galoisExtendCompletion (X.res s)), map_sum]
    simp only [Pi.smul_apply, map_mul, show ∀ y : ℂ_[p], galoisExtendCompletion (X.res s) ((X.res s)⁻¹ • y) = y from smul_inv_smul (X.res s), sub_mul, Finset.sum_sub_distrib]
    refine sub_eq_zero.2 (q2.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    beta_reduce
    rw [(h1 v hv).2, padicAbsGalois_smul_def]; ring
  obtain ⟨U, hU⟩ := e1_U hp ht (key.and h')
  obtain ⟨β, m, b0, dm, q⟩ := e1_lin tt hp aᵀ w w1 (fun v hv => Matrix.eq_zero_of_vecMul_eq_zero d0 (by
      rw [p4_at r hu, ← Matrix.vecMul_vecMul, show v ᵥ* a = 0 from funext fun i => (dotProduct_comm _ _).trans (hv i), Matrix.zero_vecMul])) U
    (fun σ hσ => let ⟨s, ⟨a, M, b⟩, c⟩ := hU σ hσ; let ⟨M', d, _⟩ := a M b; ⟨M', c ▸ d⟩) W fun v => (hW v).trans (by simp only [dotProduct_comm _ v]; rfl)
  rw [← hP] at d0
  refine ⟨β / P, m, div_ne_zero b0 d0, dm, key.mono fun s h M b => ?_⟩
  obtain ⟨M', c1, c2⟩ := h M b
  have : X.res s • P ≠ 0 := (map_ne_zero (galoisExtendCompletion _)).2 d0
  rw [e1_div, div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff this d0]
  linear_combination (X.res s • P) * q _ _ c1 - (X.res s • β) * c2
end
variable {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {N : OpenNormalSubgroup Y.Q} {ψ c : Y.Q → ℂ_[p]} {d h : ℕ} {b : Fin d → Y.Q → ℂ_[p]} {x : Ix h → Y.Q} {κ : MulAut Y.Q} (A : Cu X Y.Q)
variable (O N ψ b) in
def P4B : Prop := (∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (b j)) ∧ P4I N.toSubgroup b ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∃ v : Fin d → ℂ_[p], ∀ u ∈ N, c u = ∑ j, v j * b j u
theorem p4_gm (hN : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {c' : Y.Q → ℂ_[p]} (e : ∀ u ∈ N, c u = c' u) : A.bz ψ c = A.bz 1 c' :=
  ((co_holds p X Y.odd _ _ _ Y.Q _ A.mp N.toOpenSubgroup).2 ψ _ (d1_mono (fun u hu => (hN u hu).1) z fun _ _ => rfl)).1 1 _ (fun u hu => (hN u hu).2) e
theorem p4_B {I : Type} [Fintype I] {e : I → Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (ind : ∀ v : I → ℂ_[p], (∀ u ∈ N, ∑ i, v i * e i u = 0) → v = 0)
    (sp : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∃ a : I → ℂ_[p], ∀ u ∈ N, c u = ∑ i, a i * e i u) : ∃ (d : ℕ) (b : Fin d → Y.Q → ℂ_[p]), P4B O N ψ b := by
  let H : Submodule ℂ_[p] (I → ℂ_[p]) := Submodule.ofLinearComb {a | ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ ∀ u ∈ N, c u = ∑ i, a i * e i u} ⟨0, 0, z, by simp⟩ (by
    rintro _ ⟨c, hc, k⟩ _ ⟨c', hc', k'⟩ s t
    exact ⟨_, d1_lin s hc (d1_lin t hc' z), fun u hu => by simp [k u hu, k' u hu, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]⟩)
  let β := Module.finBasis ℂ_[p] H
  choose b h1 h2 using fun j => (β j).2
  have k : ∀ (v : _ → ℂ_[p]), ∀ u ∈ N, ∑ j, v j * b j u = ∑ i, (∑ j, v j • β j).1 i * e i u := fun v u hu => by
    simp only [h2 _ u hu, Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  refine ⟨_, b, h1, p4_I fun v hv => funext (Fintype.linearIndependent_iff.1 β.linearIndependent v (Subtype.ext (ind _ fun u hu => (k v u hu).symm.trans (hv u hu)))), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := sp c hc
  exact ⟨β.repr ⟨a, c, hc, ha⟩, fun u hu => by rw [k _ u hu, β.sum_repr, ha u hu]⟩
theorem p4_dim (sy : Y.IsSurfaceSystemOf O x) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hN : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) {u₀ : Y.Q} (m : u₀ ∈ O) (ne : ψ u₀ ≠ 1) (B : P4B O N ψ b) (W : Submodule ℂ_[p] (Fin d → ℂ_[p]))
    (hW : ∀ v, v ∈ W ↔ A.bz 1 (fun u => ∑ j, v j * b j u) = 0) : Module.finrank ℂ_[p] W + 1 = Module.finrank ℂ_[p] (A.KernelCocycleValues O x ψ) := by
  let Φ : (W × ℂ_[p]) →ₗ[ℂ_[p]] (Ix h → ℂ_[p]) := ((Fintype.linearCombination ℂ_[p] fun j => b j ∘ x) ∘ₗ W.subtype).coprod (LinearMap.toSpanSingleton _ _ ((ψ - 1) ∘ x))
  let γ := fun (v : Fin d → ℂ_[p]) (t : ℂ_[p]) => t • (ψ - 1) + fun u => ∑ j, v j * b j u
  have zc : ∀ v t, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (γ v t) := fun v t => d1_lin t (e1_bd z) (e1_sum z B.1 v)
  have hΦ : ∀ y, Φ y = γ y.1 y.2 ∘ x := fun y => funext fun i => by simp [Φ, γ, Fintype.linearCombination_apply, add_comm]
  clear_value Φ
  have gN : ∀ v t, ∀ u ∈ N, γ v t u = ∑ j, v j * b j u := fun v t u hu => by simp [γ, (hN u hu).2]
  have n0 := sub_ne_zero.2 ne
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun ⟨⟨v, hv⟩, t⟩ k => by
    have := ((((weightCriterion_sy_holds p Y O).2 h x sy).2.2.1 _ _ _ _ (zc v t) z rfl).2 ((hΦ (⟨v, hv⟩, t)).symm.trans k))
    obtain ⟨u, hu, d0⟩ := B.2.1
    obtain rfl := Matrix.eq_zero_of_vecMul_eq_zero d0 (v := v) (funext fun k => (gN v t _ (hu k)).symm.trans (this (hN _ (hu k)).1))
    obtain rfl : t = 0 := by simpa [γ, n0] using this m
    rfl
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : A.KernelCocycleValues O x ψ = LinearMap.range Φ := le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨c, hc, rfl, k⟩
    obtain ⟨v, hv⟩ := B.2.2 c hc
    obtain ⟨-, y, e, -⟩ := sy
    refine ⟨(⟨v, (hW v).2 ((p4_gm A hN hc hv).symm.trans k)⟩, (c u₀ - γ v 0 u₀) / (ψ u₀ - 1)), (hΦ _).trans (funext fun i => ?_)⟩
    have := e1_inj (d1_lin (-1) hc (zc v ((c u₀ - γ v 0 u₀) / (ψ u₀ - 1)))) N.toSubgroup (fun u hu => by simp [gN _ _ u hu, hv u hu]) m ne (by simp [γ, n0]) (x i) (e i ▸ (y i).2)
    exact (neg_add_eq_zero.1 (by simpa using this)).symm)) (by
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span ⟨_, zc _ _, (hΦ y).symm, (p4_gm A hN (zc _ _) (gN _ _)).trans ((hW _).1 y.1.2)⟩)
  rw [this, LinearMap.finrank_range_of_inj inj, Module.finrank_prod, Module.finrank_self]
theorem differenceQuotient_converges_of_cocycle (p1 : P1) (S : NodalCurveWithGroup p Y.Q Y.g) (sy : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (k : ActsTriviallyOnFrattiniQuotient p O κ) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {δ : ℝ} (d1 : δ < 1) (hδ : ∀ u ∈ O, ‖ψ u - 1‖ ≤ δ) : P4C O κ c := fun u hu => by
  obtain ⟨M, hM⟩ := (p1 p Y S O h x sy ch κ k).2 δ d1
  obtain ⟨C, hC⟩ := (O.isClosed_of_isOpen sy.1).isCompact.exists_bound_of_continuousOn z.2.1
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℂ_[p] C
  have a0 : 0 < ‖a‖ := ((norm_nonneg _).trans (hC u hu)).trans_lt ha
  have := hM κ k ψ _ (d1_lin a⁻¹ z (e1_z0 z)) (fun u hu => ⟨hδ u hu, by
    simpa [inv_mul_le_iff₀ a0] using (hC u hu).trans ha.le⟩) u hu
  generalize lg κ (a⁻¹ • c + 0) u = l at this
  refine tendsto_nhds_limUnder ⟨a * l, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun n => ‖a‖ * M * ‖(p : ℂ_[p]) ^ n‖) (fun _ => norm_nonneg _) (fun n => ?_) (by
    simpa using (p4_p0 (p := p)).norm.const_mul (‖a‖ * M)))⟩
  have e : ‖(p : ℂ_[p]) ^ n‖ = ((p : ℝ) ^ n)⁻¹ := by
    rw [norm_pow, ← map_natCast (zC p), e1_iso.norm_map_of_map_zero (map_zero _), PadicInt.norm_p, inv_pow]
  have p0 : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have := (this n).1
  have a1 := norm_pos_iff.1 a0
  have a2 := prime_pow_ne_zero_padicComplex (p := p) n
  rw [show ((p : ℂ_[p]) ^ n)⁻¹ * (c ((κ ^ p ^ n) u) - c u) - a * l = a * (((a⁻¹ • c + 0) ((κ ^ p ^ n) u) - (a⁻¹ • c + 0) u - p ^ n * l) * ((p : ℂ_[p]) ^ n)⁻¹) by
    simp only [add_zero, Pi.smul_apply, smul_eq_mul]; field_simp, norm_mul, norm_mul, norm_inv, e, inv_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ a0.le
  rwa [le_mul_inv_iff₀ p0, mul_assoc, ← pow_add, ← two_mul]
theorem continuous_mulAut_pow₉ (k : Continuous κ) (n : ℕ) : Continuous (κ ^ n : MulAut Y.Q) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => rw [pow_succ]; exact ih.comp k
theorem cocycle_comp_continuous_mulAut (k : Continuous κ) (ch : SubgroupLayerCondition O) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ∘ κ) (c ∘ κ) :=
  have m := fun u hu => (ch κ k u).2 hu
  ⟨z.1.comp k.continuousOn m, z.2.1.comp k.continuousOn m, by simp [z.2.2.1], fun a ha b hb => by simpa using z.2.2.2 _ (m a ha) _ (m b hb)⟩
theorem p4_fix (sy : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (k : Continuous κ) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {j : ℕ} (o : ∀ u ∈ O, ψ u ^ p ^ j = 1) (cv : P4C O κ (ψ - 1)) : ∀ᶠ n in atTop, E1k O ψ (κ ^ p ^ n) := by
  have f : {x : ℂ_[p] | x ^ p ^ j = 1}.Finite := by
    classical
    exact (Polynomial.nthRoots (p ^ j) (1 : ℂ_[p])).toFinset.finite_toSet.subset fun x hx => by simpa [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos j)] using hx
  have xm : ∀ i, x i ∈ O := fun i => let ⟨y, e, _⟩ := sy.2; e i ▸ (y i).2
  refine (eventually_all.2 fun i => ((p4_to cv _ (xm i)).add_const 1).eventually ((f.sdiff (t := {ψ (x i)})).isClosed.isOpen_compl.mem_nhds (by simp))).mono fun n hn => ?_
  have m := ch _ (continuous_mulAut_pow₉ k (p ^ n))
  refine ⟨continuous_mulAut_pow₉ k _, fun u hu => ⟨(m u).2 hu, ((((weightCriterion_sy_holds p Y O).2 h x sy).2.2.1 _ _ _ _ (cocycle_comp_continuous_mulAut (continuous_mulAut_pow₉ k _) ch z) z (funext fun i => ?_)).1 hu)⟩⟩
  simpa [o _ ((m _).2 (xm i))] using hn i
end ProPGrothendieck.HyperbolicCurves
