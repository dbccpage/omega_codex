import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.InverseCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Filter Topology NormedSpace
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical commutatorElement
variable {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2)
include p2
theorem h3_ab {A Γ : Type} [NormedRing A] [NormedAlgebra ℂ_[p] A] [IsUltrametricDist A] [CompleteSpace A] (o : ‖(1 : A)‖ ≤ 1) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] (F : Γ →* A) (c : Continuous F)
    (L : Γ → A) (t : ∀ g, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (F (g ^ p ^ n) - 1)) atTop (𝓝 (L g))) (h : ∀ a b, Commute (L a) (L b)) : ∃ m, derivedSeries Γ m ≤ F.ker := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] A
  replace t : ∀ g, Tendsto (fun n : ℕ => ((p : ℚ_[p]) ^ n)⁻¹ • (F (g ^ p ^ n) - 1)) atTop (𝓝 (L g)) := fun g => (t g).congr fun n => by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_pow, ← map_inv₀]; rfl
  have E := SenTheoryCharts.ex_holds₂ p A p2 o
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have m : ∀ a b, ‖F a - 1‖ < (p : ℝ)⁻¹ → ‖F b - 1‖ < (p : ℝ)⁻¹ → ‖F (a * b) - 1‖ < (p : ℝ)⁻¹ := fun a b u v => by
    have : ‖F a‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max (F a - 1) 1).trans (max_le (u.le.trans (inv_le_one_of_one_le₀ p1.le)) o)
    rw [map_mul, show F a * F b - 1 = F a * (F b - 1) + (F a - 1) by noncomm_ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) this)).trans_lt v) u)
  let D : Subgroup Γ := ⟨⟨⟨{g | ‖F g - 1‖ < (p : ℝ)⁻¹ ∧ ‖F g⁻¹ - 1‖ < (p : ℝ)⁻¹}, fun u v => ⟨m _ _ u.1 v.1, by rw [mul_inv_rev]; exact m _ _ v.2 u.2⟩⟩, by simpa using hp.out.pos⟩, fun u => ⟨u.2, by simpa using u.1⟩⟩
  have := D.quotient_finite_of_isOpen ((isOpen_lt (c.sub continuous_const).norm continuous_const).and (isOpen_lt ((c.comp continuous_inv).sub continuous_const).norm continuous_const))
  have ex : ∀ g ∈ D, ‖L g‖ ≤ (p : ℝ)⁻¹ ∧ exp (L g) = F g := fun g u => by
    obtain ⟨x, a, b⟩ := E.2 _ u.1.le
    have w (k : ℕ) : exp (k • x) = F (g ^ k) := by
      induction k with
      | zero => simp
      | succ k i => rw [pow_succ, map_mul, ← i, ← b, succ_nsmul, (E.1 _ _ ((IsUltrametricDist.norm_nsmul_le x k).trans a) a).2.2 ((Commute.refl x).smul_left k)]
    have := (hasFDerivAt_exp_zero_of_radius_pos (𝕂 := ℚ_[p]) (𝔸 := A) (by simpa using SenTheoryCharts.ex_ball p2 (x := (0 : A)) (by simp))).lim x (c := fun j : ℕ => ((p : ℚ_[p]) ^ j)⁻¹) (l := atTop)
      (by simpa using tendsto_pow_atTop_atTop_of_one_lt p1)
    simp only [inv_inv, zero_add, exp_zero, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, w] at this t
    rw [tendsto_nhds_unique (t g) this]
    exact ⟨a, b⟩
  have t1 : ∀ g, Tendsto (fun n : ℕ => F (g ^ p ^ n)) atTop (𝓝 1) := fun g => by
    simpa [smul_smul, hp.out.ne_zero, -map_pow] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).smul (t g)).add_const 1
  exact (exists_derivedSeries_le_ker_of_filtration p F.toHomUnits (fun j => if j = 0 then D else F.ker) D.index_ne_zero_of_finite (fun j => Subgroup.commutator_le.2 fun a u b v => by
      have : Commute (F a) (F b) := by
        split_ifs at u v
        · rw [← (ex a u).2, ← (ex b v).2, Commute, SemiconjBy, ← (E.1 _ _ (ex a u).1 (ex b v).1).2.2 (h a b), ← (E.1 _ _ (ex b v).1 (ex a u).1).2.2 (h b a), add_comm]
        · rw [show F a = 1 from u]; exact .one_left _
      show F _ = 1
      rw [commutatorElement_def, map_mul, map_mul, map_mul, this, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_right, mul_inv_cancel, map_one])
    (fun k => Units.isEmbedding_embedProduct.tendsto_nhds_iff.2 ((t1 k).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp ((t1 k⁻¹).congr fun n => by rw [inv_pow]; rfl)))) (d := 1)
    fun k u => Units.ext u).imp fun m l k u => (congrArg Units.val (l u) : F k = 1)
theorem h3_rep {W Γ : Type} [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] (σ : Representation ℂ_[p] Γ W) (L : Γ → End ℂ_[p] W)
    (c : ∀ (f : Dual ℂ_[p] W) u, (Continuous fun g => f (σ g u)) ∧ ∀ g, Tendsto (fun n : ℕ => f (((p : ℂ_[p]) ^ n)⁻¹ • (σ (g ^ p ^ n) u - u))) atTop (𝓝 (f (L g u)))) (h : ∀ a b, Commute (L a) (L b)) :
    Group.IsSolvable σ.toHomUnits.range := by
  let β := finBasis ℂ_[p] W
  let Ψ := (Matrix.toLinAlgEquiv' (R := ℂ_[p]) (n := Fin (finrank ℂ_[p] W))).trans (End.toContinuousLinearMap _)
  have cΨ : Continuous Ψ := Ψ.toLinearMap.continuous_of_finiteDimensional
  let Φ := (LinearMap.toMatrixAlgEquiv β).trans Ψ
  have e : ∀ a, Φ a = Ψ (.of fun i j => β.coord i (a (β j))) := fun a => congrArg Ψ (Matrix.ext fun i j => LinearMap.toMatrix_apply β β a i j)
  have : IsUltrametricDist ((Fin (finrank ℂ_[p] W) → ℂ_[p]) →L[ℂ_[p]] Fin (finrank ℂ_[p] W) → ℂ_[p]) := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun a b =>
    ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun x => (IsUltrametricDist.norm_add_le_max _ _).trans (by
      rw [max_mul_of_nonneg _ _ (norm_nonneg _)]; exact max_le_max (a.le_opNorm x) (b.le_opNorm x))
  obtain ⟨m, hm⟩ := h3_ab p2 ContinuousLinearMap.norm_id_le (Φ.toMonoidHom.comp σ) ((cΨ.comp (continuous_pi fun i => continuous_pi fun j => (c (β.coord i) (β j)).1)).congr fun g => (e _).symm) (Φ ∘ L) (fun g => by
    refine ((cΨ.tendsto' _ _ (e _).symm).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (c (β.coord i) (β j)).2 g)).congr fun n => (e (((p : ℂ_[p]) ^ n)⁻¹ • (σ (g ^ p ^ n) - 1))).symm.trans ?_
    rw [map_smul, map_sub, map_one]; rfl) fun a b => (h a b).map Φ
  exact ⟨m, by
    rw [← map_derivedSeries_eq σ.toHomUnits.rangeRestrict_surjective, Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict]
    exact fun k u => Units.ext (Φ.injective ((hm u).trans (map_one _).symm))⟩
omit p2 hp
theorem derivedSeries_sub_mem_span_brackets (n : ℕ) : ∃ D, ∀ (p : ℕ) [Fact p.Prime] (V Γ : Type) [AddCommGroup V] [Module ℂ_[p] V] [FiniteDimensional ℂ_[p] V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ_[p] V] [T2Space V]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] (ρ : Representation ℂ_[p] Γ V) (A : Γ → V → V), p ≠ 2 → finrank ℂ_[p] V ≤ n → (∀ v, Continuous (ρ · v)) →
    (∀ k v, Tendsto (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ • (ρ (k ^ p ^ j) v - v)) atTop (𝓝 (A k v))) → ∀ k ∈ derivedSeries Γ D, ∀ v, ρ k v - v ∈ span ℂ_[p] {w | ∃ k k' v, w = A k (A k' v) - A k' (A k v)} := by
  obtain ⟨D, hD⟩ := soluble_linear_derived_length_bounded n
  refine ⟨D, fun p _ V Γ _ _ _ _ _ _ _ _ _ _ _ ρ A h1 fr cc t k m v => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A' : Γ → End ℂ_[p] V, (fun k => ⇑(A' k)) = A := ⟨fun k => linearMapOfTendsto (A k) (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ • (ρ (k ^ p ^ j) - 1)) (tendsto_pi_nhds.2 (t k)), rfl⟩
  have cj : ∀ h k v, ρ h (A k v) = A (h * k * h⁻¹) (ρ h v) := fun h k v => tendsto_nhds_unique (((ρ h).continuous_of_finiteDimensional.tendsto _).comp (t k v)) ((t _ _).congr fun j => by
    rw [conj_pow, ← End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Function.comp, map_smul, map_sub, End.mul_apply])
  let T := span ℂ_[p] {w | ∃ k k' v, w = A k (A k' v) - A k' (A k v)}
  have sT : ∀ h, T ≤ T.comap (ρ h) := fun h => span_le.2 (by rintro _ ⟨k, k', v, rfl⟩; exact subset_span ⟨_, _, _, by rw [map_sub, cj, cj, cj, cj]⟩)
  have aT : ∀ h, T ≤ T.comap (A h) := fun h v m => T.closed_of_finiteDimensional.mem_of_tendsto (t h v) (.of_forall fun j => smul_mem _ _ (sub_mem (sT _ m) m))
  have := h3_rep h1 (ρ.quotient T sT) (fun h => T.mapQ T (A h) (aT h)) (fun f => T.mkQ_surjective.forall.2 fun v =>
    have c := (f ∘ₗ T.mkQ).continuous_of_finiteDimensional
    ⟨c.comp (cc v), fun h => (c.tendsto _).comp (t h v)⟩) fun x y => LinearMap.ext (T.mkQ_surjective.forall.2 fun v => (Submodule.Quotient.eq T).2 (subset_span ⟨x, y, v, rfl⟩))
  exact (Submodule.Quotient.eq T).1 (DFunLike.congr_fun (hD _ (V ⧸ T) _ ((Units.coeHom _).comp (ρ.quotient T sT).toHomUnits.range.subtype) ((finrank_quotient_le T).trans fr) _
    (map_derivedSeries_le_derivedSeries (ρ.quotient T sT).toHomUnits.rangeRestrict D ⟨_, m, rfl⟩)) (T.mkQ v))
theorem isPolynomialAlongLayer_of_additive {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {N O : Subgroup Q} (l : N ≤ O) (cr : IsOpenCharacteristicSubgroup N) {v : Q → ℂ_[p]} (h : IsZeroExtendedHom O v) : IsPolynomialAlongLayer v := by
  obtain ⟨u1, u2, u3⟩ := h
  refine ⟨u1, N, 2, cr, fun s e m => ?_⟩
  obtain ⟨x, z, rfl⟩ := List.length_eq_two.1 e
  have s := l (m x (by simp))
  have t := l (m z (by simp))
  ext y
  by_cases q : y ∈ O
  · simp [SurfaceGroupOuterActions.IteratedDifference₂, u3, s, t, q, mul_mem]
  · simp [SurfaceGroupOuterActions.IteratedDifference₂, u2, O.mul_mem_cancel_left, s, t, q]
theorem deep_moves_hom_mem_span_brackets (lg' : LogarithmsOnPolynomialFunctions) (n : ℕ) : ∃ D, ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ K ≤ G, ∀ (O : Subgroup Q) (V : Submodule ℂ_[p] (Q → ℂ_[p])), IsOpen (O : Set Q) → FiniteDimensional ℂ_[p] V → finrank ℂ_[p] V ≤ n →
    (∀ l ∈ V, IsZeroExtendedHom O l ∧ ∀ k ∈ K, l ∘ k ∈ V) → ∀ k ∈ dr K D, ∀ l ∈ V, l ∘ k - l ∈ span ℂ_[p] {l' | ∃ k ∈ G, ∃ k' ∈ G, ∃ m, IsZeroExtendedHom O m ∧ l' = br (lg k) (lg k') m} := by
  obtain ⟨D, hD⟩ := derivedSeries_sub_mem_span_brackets n
  refine ⟨D, ?_⟩
  intro p hp Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 K le O V o _ fr st
  obtain ⟨N, l, cr⟩ := exists_characteristic_le_of_isOpen (SurfaceGroupOuterActions.M.mk_dense h2 h3) o
  have cl := V.closed_of_finiteDimensional
  have cc : ∀ l ∈ V, Continuous fun e => l ∘ κ e := fun l m => continuous_pi fun y => (st l m).1.1.comp (h6.comp (.prodMk_left y))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup E, ∀ e, e ∈ Γ ↔ ∀ l ∈ V, l ∘ κ e ∈ V ∧ l ∘ κ e⁻¹ ∈ V := ⟨⟨⟨⟨{e | ∀ l ∈ V, l ∘ κ e ∈ V ∧ l ∘ κ e⁻¹ ∈ V}, fun {s t} u v l m => by
    rw [mul_inv_rev, map_mul, map_mul]
    exact ⟨(v _ (u l m).1).1, (u _ (v l m).2).2⟩⟩, by simp [-map_inv]⟩, fun u l m => by rw [inv_inv]; exact (u l m).symm⟩, fun _ => .rfl⟩
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    convert isClosed_biInter (s := (V : Set (Q → ℂ_[p]))) fun l m => (cl.preimage (cc l m)).inter (cl.preimage ((cc l m).comp continuous_inv)) using 1
    exact Set.ext fun e => by rw [Set.mem_iInter₂]; exact hΓ e))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation ℂ_[p] Γ V, ∀ k v, (ρ k v).1 = v.1 ∘ κ k.1⁻¹ :=
    ⟨⟨⟨fun k => (LinearMap.funLeft _ _ (κ k.1⁻¹)).restrict fun φ m => ((hΓ _).1 k.2 φ m).2, by ext; simp [LinearMap.funLeft]⟩, fun x y => by ext; simp [LinearMap.funLeft]⟩, fun _ _ => rfl⟩
  have t0 : ∀ (k : Γ) (v : V), Tendsto (fun j : ℕ => (((p : ℂ_[p]) ^ j)⁻¹ • (ρ (k ^ p ^ j) v - v)).1) atTop (𝓝 (lg (κ k.1⁻¹) v.1)) := fun k v => tendsto_pi_nhds.2 fun y => by
    obtain ⟨W', _, _, a, -, -, b, -⟩ := lg' p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 {v.1} fun _ m => Finset.mem_singleton.1 m ▸ isPolynomialAlongLayer_of_additive l cr (st _ v.2).1
    refine ((b ⟨_, k.1⁻¹, rfl⟩ ⟨_, a _ (Finset.mem_singleton_self _)⟩).2.2 y).congr fun j => ?_
    rw [coe_smul, Submodule.coe_sub, hρ, Subgroup.coe_pow, ← inv_pow k.1, map_pow κ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Function.comp]
  obtain ⟨A, hA⟩ : ∃ A : Γ → V → V, ∀ k v, (A k v).1 = lg (κ k.1⁻¹) v.1 := ⟨fun k v => ⟨_, cl.mem_of_tendsto (t0 k v) (.of_forall fun j => Subtype.prop _)⟩, fun _ _ => rfl⟩
  have dl : ∀ d, dr K d ≤ (derivedSeries Γ d).map (κ.comp Γ.subtype) := fun d => by
    induction d with
    | zero =>
      rw [dr_zero]
      intro k m
      obtain ⟨e, rfl⟩ := le m
      exact ⟨⟨e, (hΓ e).2 fun l u => ⟨(st l u).2 _ m, (st l u).2 _ (by rw [map_inv]; exact inv_mem m)⟩⟩, trivial, rfl⟩
    | succ d i => rw [dr_succ, derivedSeries_succ, Subgroup.map_commutator]; exact Subgroup.commutator_mono i i
  intro k m v u
  obtain ⟨k, m', rfl⟩ := dl D m
  have q := mem_map_of_mem (f := V.subtype) (hD p V Γ ρ A h1 fr (fun v => continuous_induced_rng.2 (((cc _ v.2).comp continuous_subtype_val.inv).congr fun k => (hρ k v).symm))
    (fun k v => tendsto_subtype_rng.2 (by rw [hA]; exact t0 k v)) _ (inv_mem m') ⟨v, u⟩)
  rw [map_span, subtype_apply, Submodule.coe_sub, hρ, Subgroup.coe_inv, inv_inv] at q
  refine span_mono ?_ q
  rintro _ ⟨_, ⟨x, y, w, rfl⟩, rfl⟩
  exact ⟨_, ⟨x.1⁻¹, rfl⟩, _, ⟨y.1⁻¹, rfl⟩, _, (st _ w.2).1, by rw [subtype_apply, Submodule.coe_sub, hA, hA, hA, hA, br]⟩
end ProPGrothendieck.VirtuallySolubleAction
