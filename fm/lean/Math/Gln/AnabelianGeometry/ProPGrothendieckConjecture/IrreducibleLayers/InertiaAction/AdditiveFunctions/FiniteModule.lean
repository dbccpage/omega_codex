import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime]
theorem sen_operator_comm_semilinear {H : Subgroup (padicInertiaSubgroup p)} (hp : p ≠ 2) (o : IsOpen (H : Set (padicInertiaSubgroup p))) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : H →* Matrix ι ι ℚ_[p]} (c : Continuous ρ) {Θ} (h : SurfaceGroupOuterActions.IsSenOperator ρ Θ) (e : H) :
    Θ * bc (ρ e) = bc (ρ e) * Θ.map (e.1 • ·) := by
  obtain ⟨Ξ, -, sn⟩ := SurfaceGroupOuterActions.se_holds₂ p H hp o
  let m (s : H) : Matrix ι ι ℂ_[p] →+* Matrix ι ι ℂ_[p] := (MulSemiringAction.toRingHom H ℂ_[p] s).mapMatrix
  have ls := SenTheoryCharts.act_smul (p := p) (SenTheoryCharts.Od_inertiaCyclotomicChar_of_isOpen hp H o).iso
  have m1 : ∀ s t x, m (s * t) x = m s (m t x) := fun s t x => Matrix.ext fun i j => mul_smul s t (x i j)
  have m2 : ∀ s, Continuous (m s) := fun s => continuous_id.matrix_map (continuous_const_smul s.1.1)
  have m3 : ∀ s x, m s (bc x) = bc x := fun s x => Matrix.ext fun i j => by
    show s • algebraMap ℚ_[p] ℂ_[p] (x i j) = algebraMap ℚ_[p] ℂ_[p] (x i j)
    rw [Algebra.algebraMap_eq_smul_one]
    exact (ls s _ 1).trans (congrArg _ (smul_one s))
  have m4 : ∀ s (a : ℚ_[p]) x, m s (a • x) = a • m s x := fun s a x => Matrix.ext fun i j => ls s a (x i j)
  have m5 : ∀ x, m e (exp x) = exp (m e x) := fun x => by
    rw [exp_eq_tsum ℚ_[p]]
    refine (Function.LeftInverse.map_tsum _ (m2 e) (m2 e⁻¹) fun y => Matrix.ext fun i j => inv_smul_smul e (y i j)).trans ?_
    simp only [m4, map_pow]
  let b : H →* Matrix ι ι ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ
  let U := b.toHomUnits e
  have a : U.1 * m e Θ * U⁻¹.1 * U = U * m e Θ := Units.inv_mul_cancel_right _ _
  refine Eq.trans (congrArg (· * U.1) ((((sn ι ρ c).1 _).1 h).trans (((sn ι ρ c).1 _).1 ?_).symm)) a
  obtain ⟨P, h⟩ := h
  refine ⟨U * Units.map (m e).toMonoidHom P, ((Continuous.tendsto' (f := fun s : H => e⁻¹ * s * e) (by fun_prop) 1 1 (by simp)).eventually h).mono fun s h l l1 l2 => ?_⟩
  have z : ∀ x : Matrix ι ι ℂ_[p], zC p l • x = (l : ℚ_[p]) • x := fun x => Matrix.ext fun i j => (Algebra.smul_def (l : ℚ_[p]) (x i j)).symm
  have k : b (e⁻¹ * s * e) * m (e⁻¹ * s * e) P = exp ((l : ℚ_[p]) • Θ) * P := z _ ▸ h l l1 (l2.trans (by simp [SurfaceGroupOuterActions.cH]))
  have u : exp ((l : ℚ_[p]) • (U.1 * m e Θ * U⁻¹.1)) * b e = b e * exp ((l : ℚ_[p]) • m e Θ) := (SenTheoryCharts.exp_smul_mul_unit_eq_unit_mul_exp_smul (E := SenTheoryCharts.Mx ι ℂ_[p]) U a (l : ℚ_[p]) :)
  have m6 : ∀ s t, m s (b t) = b t := fun s t => m3 s _
  show b s * m s (b e * m e P) = _ * (b e * m e P)
  rw [z, ← mul_assoc (exp _), u, ← m4, ← m5, mul_assoc, ← map_mul (m e), ← k, map_mul (m e), map_mul (m s), m6, m6, ← m1, ← m1, ← mul_assoc, ← mul_assoc, ← map_mul b, ← map_mul b]
  simp only [mul_assoc, mul_inv_cancel_left]
variable {Y : InertiaTripod p}
theorem continuous_tau_inv_apply (y : Y.T) : Continuous fun e : Y.H => Y.τ e⁻¹ y := Y.ct.1.comp (continuous_inv.prodMk continuous_const)
theorem exists_stable_openNormalSubgroup_le (N : OpenNormalSubgroup Y.T) : ∃ N' : OpenNormalSubgroup Y.T, ∀ y ∈ N', y ∈ N ∧ ∀ e, Y.τ e y ∈ N' := by
  have : CompactSpace Y.H := isCompact_iff_compactSpace.1 (Y.H.isClosed_of_isOpen Y.op).isCompact
  let M : Subgroup Y.T := ⨅ e, N.toSubgroup.comap (Y.τ e).toMonoidHom
  have m : ∀ y, y ∈ M ↔ ∀ e, Y.τ e y ∈ N := fun y => Subgroup.mem_iInf
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Y.T)) (P := fun y e => Y.τ e y ∈ N) fun e _ =>
    ((Y.ct.1.comp continuous_swap).tendsto' _ 1 (by simp)).eventually_mem N.toOpenSubgroup.mem_nhds_one
  exact ⟨⟨⟨M, M.isOpen_of_mem_nhds (this.mono fun y h => (m y).2 fun e => h e trivial)⟩, Subgroup.normal_iInf_normal fun e => N.isNormal'.comap _⟩,
    fun y h => ⟨by simpa using (m y).1 h 1, fun e => (m _).2 fun e' => by simpa using (m y).1 h (e' * e)⟩⟩
theorem exists_finite_module_containing_additive_functions (tr : TripodTreeStatement) (N : OpenNormalSubgroup Y.T) : ∃ (m : ℕ) (φ : Y.T → Fin m → ℚ_[p]) (ρ : Y.H →* Matrix (Fin m) (Fin m) ℚ_[p]), Continuous ρ ∧ Continuous φ ∧
    (∀ e y, φ (Y.τ e⁻¹ y) = φ y ᵥ* ρ e) ∧ ∀ F, Zn N F → ∃ c, F = fun y => algebraMap _ ℂ_[p] ∘ φ y ⬝ᵥ c := by
  classical
  obtain ⟨M, hM⟩ := exists_stable_openNormalSubgroup_le N
  have := M.isNormal'
  have : Finite (Y.T ⧸ M.toSubgroup) := M.toSubgroup.quotient_finite_of_isOpen M.isOpen
  obtain ⟨m, ⟨κ⟩⟩ := Finite.exists_equiv_fin (Fin 2 × Y.T ⧸ M.toSubgroup)
  have q : ∀ n ∈ M, ∀ y, ((n * y : Y.T) : Y.T ⧸ M.toSubgroup) = y := fun n h y => by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 h, one_mul]
  have t := fun c : Fin m → ℂ_[p] => tr p Y M (fun i y => c (κ (i, y))) fun i n h y => by simp only [q n h]
  have ie := algebraMap_isometry ℚ_[p] ℂ_[p]
  choose G g1 g2 using fun k => (t (Pi.single k 1)).1.exists
  choose φ hφ using fun y k => (t (Pi.single k 1)).2 _ (g1 k) (g2 k) (algebraMap ℚ_[p] ℂ_[p]).range.toAddSubgroup ie.isClosedEmbedding.isClosed_range (fun i y => by
    rw [Pi.single_apply]; split_ifs; exacts [one_mem (algebraMap ℚ_[p] ℂ_[p]).range, zero_mem _]) y
  have cφ : Continuous φ := continuous_pi fun k => ie.isEmbedding.continuous_iff.2 ((g1 k).1.congr fun y => (hφ y k).symm)
  let u (k) := (κ.symm k).2.out
  let v (k) := u k * Y.x (κ.symm k).1.castSucc
  have ex : ∀ F, Zn M F → F = fun y => algebraMap _ ℂ_[p] ∘ φ y ⬝ᵥ fun k => F (v k) - F (u k) := fun F z => (t fun k => F (v k) - F (u k)).1.unique ⟨z, fun i y => by
      have a := z.2.2 _ (M.isNormal'.mem_comm (QuotientGroup.eq.1 (QuotientGroup.out_eq' (y : Y.T ⧸ M.toSubgroup))))
      have b := a ((y : Y.T ⧸ M.toSubgroup).out * Y.x i.castSucc)
      replace a := a (y : Y.T ⧸ M.toSubgroup).out
      simp only [u, v, κ.symm_apply_apply, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at a b ⊢
      linear_combination b - a⟩ (by
    simp only [dotProduct, Function.comp, hφ]
    exact ⟨⟨continuous_finsetSum _ fun k _ => (g1 k).1.mul continuous_const, by simp [(g1 _).2.1], fun n h y => by simp only [(g1 _).2.2 n h, add_mul, Finset.sum_add_distrib]⟩,
      fun i y => by simp [g2, add_mul, Finset.sum_add_distrib, Pi.single_apply]⟩)
  let r (e : Y.H) : Matrix (Fin m) (Fin m) ℚ_[p] := of fun j => φ (Y.τ e⁻¹ (v j)) - φ (Y.τ e⁻¹ (u j))
  have hr : ∀ e y, φ (Y.τ e⁻¹ y) = φ y ᵥ* r e := fun e y => funext fun k => ie.injective (by
    have := congrFun (ex (fun y => G k (Y.τ e⁻¹ y)) ⟨(g1 k).1.comp (Y.ct.1.comp (continuous_const.prodMk continuous_id)), by simp [(g1 _).2.1], fun n h y =>
      (congrArg (G k) (map_mul _ _ _)).trans ((g1 k).2.2 _ ((hM n h).2 _) _)⟩) y
    simpa only [vecMul, dotProduct, Function.comp, map_sum, map_mul, map_sub, r, of_apply, Pi.sub_apply, hφ] using this)
  refine ⟨m, φ, ⟨⟨r, Matrix.ext fun j k => ie.injective ?_⟩, fun e e' => funext fun j => ?_⟩, continuous_pi fun j => (cφ.comp (continuous_tau_inv_apply _)).sub (cφ.comp (continuous_tau_inv_apply _)), cφ, hr,
    fun F z => ⟨_, ex F ⟨z.1, z.2.1, fun n h => z.2.2 n (hM n h).1⟩⟩⟩
  · simp [-map_inv, r, hφ, v, g2, u, one_apply, Pi.single_apply, apply_ite (algebraMap ℚ_[p] ℂ_[p])]
  · show φ _ - φ _ = (φ _ - φ _) ᵥ* r e'
    rw [sub_vecMul, ← hr, ← hr, _root_.mul_inv_rev, map_mul Y.τ]
    rfl
theorem statement_of_hypotheses (_ : K1) (tr : TripodTreeStatement) : DK := by
  intro p _ Y δ dz N F z
  obtain ⟨m, φ, ρ, cρ, cφ, hφ, ex⟩ := exists_finite_module_containing_additive_functions tr N
  have g : ∀ {f h : Y.H → ℂ_[p]}, f =ᶠ[𝓝 1] h → δ f = δ h := fun {f h} e => sub_eq_zero.1 ((map_sub δ f h).symm.trans (dz.1 _ (e.mono fun _ => sub_eq_zero.2)))
  have ev : ∀ q : Y.T, ∀ᶠ e in 𝓝 (1 : Y.H), Y.τ e⁻¹ q * q⁻¹ ∈ N := fun q => (((continuous_tau_inv_apply q).mul continuous_const).tendsto' _ 1 (by simp [-map_inv])).eventually_mem N.toOpenSubgroup.mem_nhds_one
  have d : ∀ F y, TripodInducedOperator δ F y = δ fun e => F (Y.τ e⁻¹ y) := fun _ _ => rfl
  have s : ∀ (c : Fin m → ℂ_[p]) y, (fun e => algebraMap _ ℂ_[p] ∘ φ (Y.τ e⁻¹ y) ⬝ᵥ c) = ∑ j, ∑ k, (algebraMap _ _ (φ y j) * c k) • fun e => algebraMap _ ℂ_[p] (ρ e j k) := fun c y => funext fun e => by
    simp only [hφ, vecMul, dotProduct, Function.comp, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_right_comm]
    exact Finset.sum_comm
  have a : ∀ c, (TripodInducedOperator δ fun y => algebraMap _ ℂ_[p] ∘ φ y ⬝ᵥ c) = fun y => algebraMap _ ℂ_[p] ∘ φ y ⬝ᵥ mz δ ρ *ᵥ c := fun c => funext fun y => by
    rw [d, s]
    simp only [map_sum, map_smul, mulVec, dotProduct, Function.comp, mz, of_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _
  refine ⟨fun y => ?_, ⟨?_, ?_, fun n h y => ?_⟩, fun q y => ?_, fun e => ?_⟩
  · obtain ⟨c, rfl⟩ := ex F z
    rw [s]
    exact sum_mem fun j _ => sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ρ, j, k, ⟨⊤, cρ.continuousOn, map_one ρ, fun a _ b _ => map_mul ρ a b⟩, .rfl⟩)
  · obtain ⟨c, rfl⟩ := ex F z
    rw [a]
    exact (continuous_pi fun k => (continuous_algebraMap _ _).comp ((continuous_apply k).comp cφ)).dotProduct continuous_const
  · exact dz.1 _ (.of_forall fun e => (congrArg F (map_one _)).trans z.2.1)
  · rw [d, d, d, ← map_add]
    exact g ((ev n).mono fun e o => (congrArg F (map_mul _ _ _)).trans (z.2.2 _ (by simpa using mul_mem o h) _))
  · rw [d, d, d, ← map_sub]
    refine g ((ev q).mono fun e o => ?_)
    have b := z.2.2 _ o (q * Y.τ e⁻¹ y)
    have b' := z.2.2 _ o q
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, Pi.sub_apply, map_mul] at b b' ⊢
    linear_combination b' - b
  obtain ⟨c, rfl⟩ := ex F z
  have ls := SenTheoryCharts.act_smul (p := p) (SenTheoryCharts.Od_inertiaCyclotomicChar_of_isOpen Y.odd Y.H Y.op).iso e
  have b : ∀ (c : Fin m → ℂ_[p]) y, e.1 • (algebraMap _ ℂ_[p] ∘ φ (Y.τ e⁻¹ y) ⬝ᵥ c) = algebraMap _ ℂ_[p] ∘ φ y ⬝ᵥ bc (ρ e) *ᵥ fun k => e.1 • c k := fun c y => by
    rw [dotProduct_mulVec, show (algebraMap _ ℂ_[p] ∘ φ y) ᵥ* bc (ρ e) = algebraMap _ ℂ_[p] ∘ φ (Y.τ e⁻¹ y) from funext fun k => hφ e y ▸ (RingHom.map_vecMul _ _ _ k).symm]
    simp only [dotProduct, Function.comp, ← Algebra.smul_def]
    exact (Finset.smul_sum (r := e)).trans (Finset.sum_congr rfl fun k _ => ls _ _)
  simp only [a, b, mulVec_mulVec, sen_operator_comm_semilinear Y.odd Y.op cρ (dz.2.2 _ ρ cρ) e]
  refine funext fun y => congrArg _ ((mulVec_mulVec _ _ _).symm.trans (congrArg _ (funext fun k => ?_)))
  exact (RingHom.map_mulVec (MulSemiringAction.toRingHom Y.H ℂ_[p] e) _ c k).symm
end ProPGrothendieck.IR.J2
