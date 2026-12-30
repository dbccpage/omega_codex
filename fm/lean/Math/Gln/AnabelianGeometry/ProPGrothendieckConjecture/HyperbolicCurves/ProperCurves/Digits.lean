import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.AugmentationIdealBounds
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.DualNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q}
theorem mem_of_homs_vanish_or_dvd_of_commutators_mem (sy : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) : ∃ (z : Ix h → O) (l : Ix h → O →* Multiplicative ℤ_[p]), (∀ i, x i = z i) ∧ (∀ i, Continuous (l i) ∧ ∀ k, (l i (z k)).toAdd = if i = k then 1 else 0) ∧
    (∀ x : _ → ℤ_[p], ∃ q, ∀ i, (l i q).toAdd = x i) ∧ ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ x y : O, x * y * x⁻¹ * y⁻¹ ∈ D) → ∀ q,
      ((∀ i, (l i q).toAdd = 0) ∨ (∀ x : O, x ^ p ∈ D) ∧ ∀ i, (p : ℤ_[p]) ∣ (l i q).toAdd) → q ∈ D := by
  obtain ⟨o, z, e, sf⟩ := sy
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  obtain ⟨l, a, b, -, -, c⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p O h _ _ (fun N n _ => exists_index_eq_p_pow_openSubgroup ⟨⟨O, o⟩, ⟨fun u hu q => (ch (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 hu⟩⟩ Y.pro ⟨N, n⟩) sf
  exact ⟨z, l, e, fun i => ⟨(a i).1, fun k => by have := (a i).2 k; cases k <;> exact this⟩, b, c⟩
theorem exists_trivialOnFrattini_precomposeEnd_pow_eq (sy : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) {κ : MulAut Y.Q} (s : ActsTriviallyOnFrattiniQuotient p O κ) : ∃ e : O →* O, isTrivialOnFrattiniQuotient p e ∧ ∀ (c : Y.Q → ℂ_[p]) n (u : O), (precomposeEnd e ^ n) (fun v : O => c v) u = c ((κ ^ n) u) := by
  classical
  obtain ⟨_, l, -, a, -, b⟩ := mem_of_homs_vanish_or_dvd_of_commutators_mem sy ch
  let e : O →* O := (κ.toMonoidHom.comp O.subtype).codRestrict O fun u => (s.2.1 u).2 u.2
  refine ⟨e, ⟨(s.1.comp continuous_subtype_val).subtype_mk _, fun D d1 d2 d3 q => b D d1 d2 _ (.inr ⟨d3, fun i => ?_⟩)⟩, fun c n => ?_⟩
  · have iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ norm_zC₂
    let L : Y.Q → ℂ_[p] := fun u => if m : u ∈ O then zC p (l i ⟨u, m⟩).toAdd else 0
    have hL : ∀ u : O, L u = zC p (l i u).toAdd := fun u => dif_pos u.2
    obtain ⟨v, m, k⟩ := s.2.2 q q.2
    have := k L ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 ((iso.continuous.comp (continuous_toAdd.comp (a i).1)).congr fun u => (hL u).symm), rfl, fun u m v n =>
      ⟨(mul_one _).symm, (hL (⟨u, m⟩ * ⟨v, n⟩)).trans (by rw [map_mul, toAdd_mul, map_add, ← hL, ← hL, Pi.one_apply, one_mul])⟩⟩
    refine ⟨(l i ⟨v, m⟩).toAdd, iso.injective ?_⟩
    rw [map_div, toAdd_div, map_sub, map_mul, map_natCast, ← hL, ← hL, ← hL]
    exact sub_eq_of_eq_add' this
  · induction n with
    | zero => exact fun _ => rfl
    | succ n i => exact fun u => by rw [pow_succ', pow_succ]; exact i (e u)
theorem hasAugmentationPowerBound_of_cocycle {δ : ℝ} (d : 0 < δ) {ψ c : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (b : ∀ u ∈ O, ‖ψ u - 1‖ ≤ δ ∧ ‖c u‖ ≤ 1) : hasAugmentationPowerBound (δ⁻¹ + 1) δ fun v : O => c v := by
  refine ⟨z.2.1.domRestrict, fun l y => ?_⟩
  obtain ⟨α, β, a1, a2, e⟩ : ∃ α β : ℂ_[p], ‖α‖ ≤ δ⁻¹ * δ ^ l.length ∧ ‖β‖ ≤ δ ^ l.length ∧ ∀ y : O, IteratedDifference₂ l (fun v : O => c v) y = α + β * c y := by
    induction l with
    | nil => exact ⟨0, 1, by simpa using d.le, by simp, fun y => by simp [IteratedDifference₂]⟩
    | cons u l i =>
      obtain ⟨α, β, -, a2, e⟩ := i
      refine ⟨β * c u, β * (ψ u - 1), ?_, ?_, fun y => by simp only [IteratedDifference₂, e, Subgroup.coe_mul, (z.2.2.2 _ u.2 _ y.2).2]; ring⟩
      · rw [norm_mul, List.length_cons, pow_succ', inv_mul_cancel_left₀ d.ne']
        exact (mul_le_of_le_one_right (norm_nonneg _) (b _ u.2).2).trans a2
      · rw [norm_mul, List.length_cons, pow_succ]
        exact mul_le_mul a2 (b _ u.2).1 (norm_nonneg _) (by positivity)
  rw [e, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add a1 ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (b _ y.2).2).trans a2)))
theorem differenceQuotient_sub_log_rate_le (sy : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (δ : ℝ) (d : δ < 1) : ∃ M : ℝ, ∀ κ κ', ActsTriviallyOnFrattiniQuotient p O κ → ActsTriviallyOnFrattiniQuotient p O κ' → ∀ (ψ : _ → ℂ_[p]) c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (∀ u ∈ O, ‖ψ u - 1‖ ≤ δ ∧ ‖c u‖ ≤ 1) → ∀ u ∈ O, ∀ k : ℕ,
    ‖((p : ℂ_[p]) ^ k)⁻¹ * (c ((κ' ^ p ^ k) u) - c u) - lg κ' c u‖ * p ^ k ≤ M ∧ ‖lg κ c ((κ' ^ p ^ k) u) - lg κ c u‖ * p ^ k ≤ M := by
  have ⟨p0, p1⟩ := SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  wlog r : ‖(p : ℂ_[p])‖ ≤ δ generalizing δ
  · obtain ⟨M, b⟩ := this _ p1 le_rfl
    exact ⟨M, fun κ κ' s s' ψ c z w => b κ κ' s s' ψ c z fun u m => ⟨(w u m).1.trans (not_le.1 r).le, (w u m).2⟩⟩
  obtain ⟨C, C', H⟩ := p1_log (G := O) d r
  refine ⟨max (C' * (δ⁻¹ + 1)) (C * (C * (δ⁻¹ + 1))), fun κ κ' s s' ψ c z w u m k => ?_⟩
  have a := hasAugmentationPowerBound_of_cocycle ((norm_pos_iff.2 p0).trans_le r) z w
  have K : ∀ {κ : MulAut Y.Q}, ActsTriviallyOnFrattiniQuotient p O κ → _ := fun {κ} s => (exists_trivialOnFrattini_precomposeEnd_pow_eq sy ch s).imp fun e he => And.intro he.2 (And.intro (H e he.1).1 ((H e he.1).2 _ _
    (fun k (v : O) => ((p : ℂ_[p]) ^ k)⁻¹ * (c ((κ ^ p ^ k) v) - c v)) a fun k => funext fun v => by rw [← he.2 c]; rfl))
  obtain ⟨-, -, -, b, -⟩ := K s
  obtain ⟨e, e1, e2, -, e3⟩ := K s'
  have q : (0 : ℝ) < p ^ k := pow_pos (one_pos.trans rw_p1) k
  have t := (e2 k _ _ b).2 [] ⟨u, m⟩
  have t' := e3 k ⟨u, m⟩
  rw [padicComplex_norm_prime₆, inv_pow] at t t'
  refine ⟨((le_mul_inv_iff₀ q).1 t').trans (le_max_left _ _), ((le_mul_inv_iff₀ q).1 ?_).trans (le_max_right _ _)⟩
  rw [← e1 (lg κ c) _ ⟨u, m⟩]
  exact t.trans_eq (by simp only [List.length_nil]; ring)
theorem exists_digit_expansion_characters (sy : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (m : ℕ) : ∃ A : (Ix h → Fin (p ^ m)) → O, (∀ b (ψ : CharacterSpace₂ p O), ψ.1 (A b) = ∏ i, ψ.1 (x i) ^ (b i : ℕ)) ∧
    ∀ u : O, ∃ (b : _) (v : O), ∀ ψ : CharacterSpace₂ p O, ψ.1 u = ψ.1 (A b) * ψ.1 v ^ p ^ m := by
  classical
  obtain ⟨z, l, e, a, s, k⟩ := mem_of_homs_vanish_or_dvd_of_commutators_mem sy ch
  let t : O →* (CharacterSpace₂ p O → ℂ_[p]) := ⟨⟨fun a ψ => ψ.1 a, funext fun ψ => ψ.2.1.2.2.1⟩, fun a c => funext fun ψ => (ψ.2.1.2.2.2 _ a.2 _ c.2).1⟩
  choose A hA using fun b : Ix h → Fin (p ^ m) => prod_mem (S := MonoidHom.mrange (t.prod (MonoidHom.pi l))) (t := Finset.univ) fun i _ => pow_mem (MonoidHom.mem_mrange.2 ⟨z i, rfl⟩) (b i : ℕ)
  refine ⟨A, fun b ψ => (congrFun (congrArg Prod.fst (hA b)) ψ).trans (by simp [Prod.fst_prod, t, e]), fun u => ?_⟩
  choose γ hγ using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec m (l i u).toAdd)
  obtain ⟨v, hv⟩ := s γ
  let b : Ix h → Fin (p ^ m) := fun i => ⟨_, PadicInt.appr_lt (l i u).toAdd m⟩
  have := k t.ker (isClosed_eq (continuous_pi fun ψ => ψ.2.1.1.domRestrict) continuous_const) (fun x y => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (t x), ← map_mul, mul_assoc, ← map_mul, ← map_mul]; simp) (u / (A b * v ^ p ^ m)) (.inl fun i => by
    have : (l i (A b)).toAdd = (b i : ℕ) := (congrArg toAdd (congrFun (congrArg Prod.snd (hA b)) i)).trans (by simp [Prod.snd_prod, toAdd_prod, (a i).2, -Fintype.sum_sum_type, -Fintype.prod_sum_type])
    rw [map_div, map_mul, map_pow, toAdd_div, toAdd_mul, toAdd_pow, this, hv, nsmul_eq_mul, Nat.cast_pow]
    linear_combination hγ i)
  have w := map_mul t (u / (A b * v ^ p ^ m)) (A b * v ^ p ^ m)
  rw [div_mul_cancel, this, one_mul, map_mul, map_pow] at w
  exact ⟨b, v, congrFun w⟩
end ProPGrothendieck.HyperbolicCurves
