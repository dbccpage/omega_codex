import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CocycleFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.FirstOrderTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.UniversalCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.FreeLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.Strictness

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Topology
section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {ι : Type} [Fintype ι]
omit [CompleteSpace K] [Fintype ι] in
theorem wf_line (g : MvPolynomial ι K) (α β : ι → K) (H : {t : K | MvPolynomial.eval (α + t • β) g = 0}.Infinite) (t : K) : MvPolynomial.eval (α + t • β) g = 0 := by
  have e : ∀ t : K, (MvPolynomial.aeval (fun i => Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X) g).eval t = MvPolynomial.eval (α + t • β) g := fun t => by
    clear H
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b s u => simp [s, u]
    | mul_X a i s => simp [s, mul_comm t]
  rw [← e, Polynomial.eq_zero_of_infinite_isRoot _ (H.mono fun t m => (e t).trans m), Polynomial.eval_zero]
theorem wf_baire {I : Type} [Countable I] (f : I → (ι → K) →ₗ[K] K) (H : ∀ i, ∃ β, f i β ≠ 0) : ∃ β, ∀ i, f i β ≠ 0 := by
  by_contra! o
  obtain ⟨i, m⟩ := nonempty_interior_of_iUnion_of_closed (f := fun i => (LinearMap.ker (f i) : Set (ι → K))) (fun i => Submodule.closed_of_finiteDimensional _)
    (Set.eq_univ_of_forall fun β => Set.mem_iUnion.2 (o β))
  obtain ⟨β, k⟩ := H i
  exact k (show β ∈ LinearMap.ker (f i) from Submodule.eq_top_of_nonempty_interior' _ m ▸ trivial)
theorem wf_poly (n m : ℕ → (ι → K) →ₗ[K] K) (g : MvPolynomial ι K) (α : ι → K) (g0 : MvPolynomial.eval α g ≠ 0) (n0 : ∀ k, n k α ≠ 0) (ex : ∀ k, ∃ β, n k β = 0 ∧ m k β ≠ 0)
    (H : ∀ k β, ‖β‖ ≤ 1 → n k β = 0 → m k β ≠ 0 → MvPolynomial.eval β g = 0) : ∃ k j, k ≠ j ∧ ∀ β, n k α * n j β = n j α * n k β := by
  replace H : ∀ k β, n k β = 0 → m k β ≠ 0 → MvPolynomial.eval β g = 0 := fun k β a b => by
    have c : {t : K | ‖t • β‖ < 1} ∈ 𝓝 (0 : K) := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    simpa using wf_line g 0 β (((infinite_of_mem_nhds _ c).sdiff (Set.finite_singleton 0)).mono fun t s => by
      simpa using H k _ s.1.le (by simp [a]) (by simpa [b] using s.2)) 1
  by_contra! o
  obtain ⟨β, b⟩ := wf_baire (I := ℕ ⊕ ℕ ⊕ {k : ℕ × ℕ // k.1 ≠ k.2}) (Sum.elim n (Sum.elim (fun k => m k α • n k - n k α • m k) fun k => n k.1.1 α • n k.1.2 - n k.1.2 α • n k.1.1)) (by
    rintro (k | k | ⟨⟨k, j⟩, c⟩)
    · exact ⟨α, n0 k⟩
    · exact (ex k).imp fun β c => by simp [c, n0]
    · exact (o k j c).imp fun β c => by simpa [sub_eq_zero] using c)
  have b1 : ∀ k, n k β ≠ 0 := fun k => b (.inl k)
  refine g0 ((congrArg (MvPolynomial.eval · g) (by simp)).trans (wf_line g α β (Set.infinite_of_injective_forall_mem (f := fun k => -(n k α / n k β)) (fun k j c => by_contra fun d => b (.inr (.inr ⟨(k, j), d⟩)) ?_) fun k => H k _ ?_ fun c => b (.inr (.inl k)) ?_) 0))
  · have := b1 k
    have := b1 j
    simp only [neg_inj] at c
    field_simp at c
    simp only [Sum.elim_inr, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination c
  · simp [b1]
  · have := b1 k
    simp only [map_add, map_smul, smul_eq_mul] at c
    field_simp at c
    simp only [Sum.elim_inr, Sum.elim_inl, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination c
omit [CompleteSpace K] in
theorem wf_stab [DecidableEq ι] (S : Submodule K (ι → K)) (T : Set (Matrix ι ι K)) (t : Submodule.span K T = ⊤) (H : ∀ M ∈ T, S ≤ S.map M.vecMulLinear) (d : Module.finrank K S < Fintype.card ι) : S = ⊥ := by
  have a : ∀ M ∈ Submodule.span K T, ∀ v ∈ S, v ᵥ* M ∈ S := fun M b v c => by
    induction b using Submodule.span_induction with
    | mem M b => exact (Submodule.eq_of_le_of_finrank_le (H M b) (Submodule.finrank_map_le _ _)).ge ⟨v, c, rfl⟩
    | zero => simp
    | add _ _ _ _ a b => rw [Matrix.vecMul_add]; exact add_mem a b
    | smul _ _ _ a => rw [Matrix.vecMul_smul]; exact S.smul_mem _ a
  by_contra o
  obtain ⟨v, c, e⟩ := (Submodule.ne_bot_iff _).1 o
  obtain ⟨j, f⟩ := Function.ne_iff.1 e
  obtain rfl : S = ⊤ := eq_top_iff.2 fun w _ => by
    have := a (Matrix.vecMulVec (Pi.single j 1) w) (t ▸ trivial) v c
    rw [Matrix.vecMul_vecMulVec, dotProduct_single_one] at this
    exact (S.smul_mem_iff f).1 this
  simp at d
end
variable {p : ℕ} [Fact p.Prime]
theorem wf_der (hp : p ≠ 2) {s t A B : ℂ_[p]} {M : ℝ} (H : ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → ‖(exp (z * s) - 1) * A - (exp (z * t) - 1) * B‖ ≤ M * ‖z ^ 2‖) : s * A - t * B = 0 := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans (rw_p1 (p := p)))
  have a : HasDerivAt (exp : ℂ_[p] → ℂ_[p]) 1 0 := by
    have := (hasFDerivAt_exp_zero_of_radius_pos (𝕂 := ℚ_[p]) (𝔸 := ℂ_[p]) (ex_ball (x := (0 : ℂ_[p])) hp (by simp)).pos).isLittleO
    exact hasDerivAt_iff_isLittleO.2 (by simpa using this)
  have b : ∀ s : ℂ_[p], HasDerivAt (fun z => exp (z * s) - 1) s 0 := fun s => by
    exact ((HasDerivAt.comp (h := (· * s)) 0 (by simpa using a) (hasDerivAt_mul_const s)).sub_const 1).congr_deriv (one_mul s)
  refine (((b s).mul_const A).sub ((b t).mul_const B)).unique (hasDerivAt_iff_isLittleO.2 ?_)
  have c := Asymptotics.IsBigO.of_bound M (mem_of_superset (Metric.ball_mem_nhds (0 : ℂ_[p]) p0) fun z m => H z (mem_ball_zero_iff.1 m))
  simpa using c.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q}
theorem wf_cl (o : IsOpen (O : Set Q)) {ψ c : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {z g y w : Q} (e : z = g * y * g⁻¹) (m : z ∈ O) (a : ψ z = 1) (b : c z = 0) (k : w ∈ (Subgroup.zpowers y).topologicalClosure) : c (g * w * g⁻¹) = 0 := by
  let H : Subgroup Q :=
    { carrier := O ∩ (fun u => (ψ u, c u)) ⁻¹' {(1, 0)}
      one_mem' := ⟨O.one_mem, Prod.ext h.2.2.1 (twistedCocycle_one_eq_zero h)⟩
      mul_mem' := fun {u v} s t => ⟨mul_mem s.1 t.1, by
        have := h.2.2.2 u s.1 v t.1
        simp_all⟩
      inv_mem' := fun {u} s => ⟨inv_mem s.1, by
        have := dp_inv h s.1
        simp_all⟩ }
  have cl : IsClosed (H : Set Q) := (h.1.prodMk h.2.1).preimage_isClosed_of_isClosed (O.isClosed_of_isOpen o) isClosed_singleton
  have := Subgroup.topologicalClosure_minimal _ (t := H.comap (MulAut.conj g).toMonoidHom) ((Subgroup.zpowers_le).2 (e ▸ ⟨m, Prod.ext a b⟩ : g * y * g⁻¹ ∈ H))
    (cl.preimage (show Continuous fun u => g * u * g⁻¹ by fun_prop)) k
  exact congrArg Prod.snd this.2
omit [IsTopologicalGroup Q] in
theorem wf_tr {u v w : Q} (n : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l ∧ l v ≠ 0) (a : IsProportionalOnHoms p O u v) (b : IsProportionalOnHoms p O v w) : IsProportionalOnHoms p O u w := fun l m s t => by
  obtain ⟨k, z, n⟩ := n
  refine mul_left_cancel₀ (mul_ne_zero n n) ?_
  linear_combination (k v * m w) * a l k s z + (k u * l v) * b k m z t - (k v * l w) * a m k t z - (k u * m v) * b k l z s
variable {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h}
theorem wf_kill [CompactSpace Q] [T2Space Q] (H : analyticCocycleFamilyData p O x i) (en : EnumeratesComplementOfPair₂ i e) (o : IsOpen (O : Set Q)) (i0 : O.index ≠ 0) (ir : O.index < r) {N : Set (MulAut Q)} (tv : ∀ n ∈ N, IsTrivialOnHoms p O n) {y : Q} (ny : IsSeenByHom p O y)
    (hy : ∀ n ∈ N, ∃ q, q * n y * q⁻¹ ∈ (Subgroup.zpowers y).topologicalClosure) {ψ : CharacterSpace₂ p O} (so : MatricesSpanTop O x i e N ψ) (k : ∀ u ∈ O, IsProportionalOnHoms p O u y → ψ.1 u = 1) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c) : c y = 0 := by
  classical
  have := O.fintypeOfIndexNeZero i0
  have cc : ∀ g : Q, Continuous (MulAut.conj g) := fun g => show Continuous fun u => g * u * g⁻¹ by fun_prop
  have yO : ∀ g : Q, g * y * g⁻¹ ∈ O := fun g => (H.ch _ (cc g) y).2 ny.1
  have d := sub_ne_zero.2 so.1
  have zk := fun j => H.U.k ψ.2.1 i (e j)
  let v : Q → Fin r → ℂ_[p] := fun u j => kc O x i ψ.1 (e j) u
  let f : Q → Fin r → ℂ_[p] := fun g => if IsProportionalOnHoms p O (g * y * g⁻¹) y then v (g * y * g⁻¹) else 0
  let S := Submodule.span ℂ_[p] (Set.range fun q : Q ⧸ O => f q.out⁻¹)
  have mem : ∀ g, IsProportionalOnHoms p O (g * y * g⁻¹) y → v (g * y * g⁻¹) ∈ S := fun g a => by
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul O g⁻¹
    have m : f (g⁻¹ * b)⁻¹ ∈ S := hb ▸ Submodule.subset_span ⟨_, rfl⟩
    have s : g * y * g⁻¹ = b * ((g⁻¹ * b)⁻¹ * y * (g⁻¹ * b)⁻¹⁻¹) * (b : Q)⁻¹ := by group
    have t := yO (g⁻¹ * b)⁻¹
    have a' : IsProportionalOnHoms p O ((g⁻¹ * b)⁻¹ * y * (g⁻¹ * b)⁻¹⁻¹) y := fun l m s' t' => by
      rw [← additive_cocycle_conj s' b.2 t, ← additive_cocycle_conj t' b.2 t, ← s]; exact a l m s' t'
    simp only [f, if_pos a'] at m
    have := k _ t a'
    rw [s]
    generalize (g⁻¹ * b)⁻¹ * y * (g⁻¹ * b)⁻¹⁻¹ = u at m t this
    convert S.smul_mem (ψ.1 b) m using 1
    funext j
    have c := dp_inv (zk j) b.2
    change _ = ψ.1 b * kc O x i ψ.1 (e j) u
    simp only [v, ((zk j).2.2.2 _ (mul_mem b.2 t) _ (inv_mem b.2)).2, (zk j).2.2.2 _ b.2 _ t, this, c.2]
    linear_combination -(kc O x i ψ.1 (e j) b) * c.1
  have s0 : S = ⊥ := by
    refine wf_stab S _ so.2 ?_ ((finrank_range_le_card _).trans_lt (by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card]))
    rintro _ ⟨n, nN, rfl⟩
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, rfl⟩
    beta_reduce
    generalize q.out⁻¹ = g
    simp only [f]
    split_ifs with a
    swap
    · exact zero_mem _
    obtain ⟨q, hq⟩ := hy n nN
    have t := tv n nN
    have s : n g * q⁻¹ * (q * n y * q⁻¹) * (n g * q⁻¹)⁻¹ = n (g * y * g⁻¹) := by simp only [map_mul, map_inv]; group
    have b : IsProportionalOnHoms p O (n g * q⁻¹ * y * (n g * q⁻¹)⁻¹) y := by
      obtain ⟨l, l1, l2⟩ := ny.2
      refine wf_tr ⟨_, dp_comp H.ch (cc g⁻¹) l1, by simpa [mul_assoc] using l2⟩ (fun l m s' t' => ?_) a
      have := wf_cl o (dp_lin (l (n g * q⁻¹ * y * (n g * q⁻¹)⁻¹)) (m (n g * q⁻¹ * y * (n g * q⁻¹)⁻¹)) t' s') rfl (yO _) rfl (by ring) hq
      rw [s, t.2 _ s' _ (yO g), t.2 _ t' _ (yO g)] at this
      linear_combination this
    have m : v (n (g * y * g⁻¹)) ∈ S := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).1 fun φ m => by
      have := fun u => φ.pi_apply_eq_sum_univ (v u)
      simp only [smul_eq_mul, mul_comm (v _ _)] at this
      rw [this, ← s]
      exact wf_cl o (dp_sum _ _ z zk) rfl (yO _) (k _ (yO _) b) ((this _).symm.trans ((Submodule.mem_dualAnnihilator φ).1 m _ (mem _ b))) hq
    refine (Submodule.smul_mem_iff _ (pow_ne_zero 2 d)).1 ⟨_, m, funext fun j => ?_⟩
    have w := character_comp_eq_of_tv H t ψ
    have z' := dp_comp H.ch (dp_sym t.1) (zk j)
    rw [show ψ.1 ∘ n.symm = ψ.1 by ext u; simpa using (congrFun w (n.symm u)).symm] at z'
    have := cocycle_eq_sum_coordinates_mul_koszulCocycle H.U en z' ((H.ch n t.1 _).2 (yO g))
    rw [show ψ.1 (n _) = 1 from (congrFun w _).trans (k _ (yO g) a), Function.comp_apply, n.symm_apply_apply] at this
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, my_apply, w, mul_comm (v _ _)]
    refine this.symm.trans ?_
    simp only [v, Pi.smul_apply, smul_eq_mul]; ring
  have a : IsProportionalOnHoms p O y y := fun _ _ _ _ => rfl
  have b := mem 1
  rw [s0, one_mul, inv_one, mul_one] at b
  have := cocycle_eq_sum_coordinates_mul_koszulCocycle H.U en z ny.1
  simp only [show ∀ j, kc O x i ψ.1 (e j) y = 0 from congrFun (show v y = 0 from b a), k y ny.1 a] at this
  simpa [d] using this
end ProPGrothendieck.HyperbolicCurves
