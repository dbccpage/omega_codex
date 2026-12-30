import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ClosedSubalgebra.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.Uniqueness

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PowerSeries Topology
variable {p : ℕ} [Fact p.Prime] {ζ ζ' : ℕ → Qb p} {g : padicAbsGaloisGroup p × padicAbsGaloisGroup p}
section
attribute [local instance high] ratSMulPadicComplex ratModulePadicComplex
theorem fixes_rootsOfUnity_of_kummerExponentsMatch (z : IsCompatibleRootsOfUnity₃ p ζ) (z' : IsCompatibleRootsOfUnity₃ p ζ') {x x'} (h : KummerExponentsMatch ζ ζ' g x x') : (∀ m, g.1 (ζ m) = ζ m) ∧ ∀ m, g.2 (ζ' m) = ζ' m := by
  obtain ⟨_, a, k, k'⟩ := h.exists
  exact ⟨fun m => (algebraMap (Qb p) ℂ_[p]).injective ((padicAbsGalois_smul_coe _ _).symm.trans ((smul_eq_self_of_Ka z k).2 m)), fun m => (algebraMap (Qb p) ℂ_[p]).injective ((padicAbsGalois_smul_coe _ _).symm.trans ((smul_eq_self_of_Ka z' k').2 m))⟩
theorem kl_g (p2 : p ≠ 2) (z : IsCompatibleRootsOfUnity₃ p ζ) {σ : padicAbsGaloisGroup p} (f : ∀ m, σ (ζ m) = ζ m) : ∃ (F : Submodule ℚ_[p] ℂ_[p]) (k : F →ₗ[ℚ_[p]] ℚ_[p]), IsClosed (F : Set ℂ_[p]) ∧ Continuous k ∧
    ∀ v (a : ℤ_[p]), ‖v‖ ≤ (p : ℝ)⁻¹ → (HasKummerExponent ζ σ (exp v) a ↔ ∃ h : v ∈ F, k ⟨v, h⟩ = a) := by
  obtain ⟨F, κ, c, m, κc, h⟩ := exists_continuous_kummer_exponent_map p2 z f
  have sm (q : ℚ_[p]) {v} (a : v ∈ F) : q • v ∈ F := (m _).2 (by rw [Algebra.smul_def, padicComplex_galois_smul_mul₂, (m v).1 a, padicAbsGalois_smul_algebraMap])
  refine ⟨⟨F.toAddSubmonoid, sm⟩, ⟨⟨κ, κ.map_add⟩, fun q v => (Padic.denseRange_ratCast p).induction_on q (isClosed_eq (κc.comp (Continuous.subtype_mk (continuous_id.smul continuous_const) _)) (continuous_id.smul continuous_const)) fun r => ?_⟩, c, κc, fun v a n => ⟨fun k => ?_, fun q => q.elim fun u e => ?_⟩⟩
  rotate_right
  · exact (congrArg κ (Subtype.ext (by simp [Algebra.smul_def]))).trans ((κ.map_smul r v).trans (by simp [Algebra.smul_def]))
  · obtain ⟨u, b, kb, e⟩ := h v n (smul_eq_self_of_Ka z k).1
    exact ⟨u, e.trans (congrArg _ (((kummerExponentsExist_holds p p2 p).2 ζ z σ _).1 f k.1 (smul_eq_self_of_Ka z k).1 |>.unique kb k))⟩
  · obtain ⟨_, b, kb, e'⟩ := h v n ((act_exp ex_holds₂ p2 norm_one.le norm_padicAbsGalois_smul σ n).trans (congrArg exp ((m v).1 u)))
    rwa [show a = b from Subtype.ext (e.symm.trans e')]
end
theorem kl_L (p2 : p ≠ 2) (z : IsCompatibleRootsOfUnity₃ p ζ) (z' : IsCompatibleRootsOfUnity₃ p ζ') (f : ∀ m, g.1 (ζ m) = ζ m) (f' : ∀ m, g.2 (ζ' m) = ζ' m) : ∃ L : Submodule ℚ_[p] (ℚ_[p] × ℂ_[p] × ℂ_[p]), IsClosed (L : Set (ℚ_[p] × ℂ_[p] × ℂ_[p])) ∧ (∀ x x', (0, x, x') ∈ L ↔ KummerExponentsMatch ζ ζ' g x x') ∧
    ∀ x x' (u u' : ℤ_[p]), ‖x‖ ≤ (p : ℝ)⁻¹ → ‖x'‖ ≤ (p : ℝ)⁻¹ → HasKummerExponent ζ g.1 (exp x) u → HasKummerExponent ζ' g.2 (exp x') u' → (((u - u' : ℤ_[p]) : ℚ_[p]), x, x') ∈ L := by
  obtain ⟨F, κ, c, κc, h⟩ := kl_g p2 z f
  obtain ⟨F', κ', c', κc', h'⟩ := kl_g p2 z' f'
  let L := (LinearMap.eqLocus (.fst ℚ_[p] ℚ_[p] (F × F')) ((κ.coprod (-κ')) ∘ₗ .snd _ _ _)).map (LinearMap.id.prodMap (F.subtype.prodMap F'.subtype))
  have k x x' (u u' : ℤ_[p]) (n : ‖x‖ ≤ (p : ℝ)⁻¹) (n' : ‖x'‖ ≤ (p : ℝ)⁻¹) (a : HasKummerExponent ζ g.1 (exp x) u) (a' : HasKummerExponent ζ' g.2 (exp x') u') : (((u - u' : ℤ_[p]) : ℚ_[p]), x, x') ∈ L := by
    obtain ⟨m, e⟩ := (h _ _ n).1 a
    obtain ⟨m', e'⟩ := (h' _ _ n').1 a'
    exact ⟨(((u - u' : ℤ_[p]) : ℚ_[p]), ⟨x, m⟩, ⟨x', m'⟩), by simp [e, e', sub_eq_add_neg], rfl⟩
  refine ⟨L, (IsClosedEmbedding.id.prodMap (c.isClosedEmbedding_subtypeVal.prodMap c'.isClosedEmbedding_subtypeVal)).isClosedMap _ (isClosed_eq continuous_fst ((κc.comp continuous_snd.fst).add (κc'.comp continuous_snd.snd).neg)), fun x x' => ⟨?_, fun a => ?_⟩, k⟩
  · rintro ⟨⟨_, y, y'⟩, e, ⟨⟩⟩
    have e : κ y = κ' y' := add_neg_eq_zero.1 (Eq.symm e)
    filter_upwards [eventually_norm_prime_pow_mul_lt y.1, eventually_norm_prime_pow_mul_lt y'.1, ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const (κ y)).norm.eventually_le_const (by simp : _ < (1 : ℝ))] with j a b c
    have s (v : ℂ_[p]) : (p : ℂ_[p]) ^ j * v = (p : ℚ_[p]) ^ j • v := by simp [Algebra.smul_def]
    exact ⟨⟨_, c⟩, (h _ _ a.le).2 (s _ ▸ ⟨_, κ.map_smul _ y⟩), (h' _ _ b.le).2 (s _ ▸ ⟨_, (κ'.map_smul _ y').trans (congrArg _ e.symm)⟩)⟩
  · obtain ⟨j, ⟨u, a, a'⟩, n, n'⟩ := (a.and ((eventually_norm_prime_pow_mul_lt x).and (eventually_norm_prime_pow_mul_lt x'))).exists
    exact (L.smul_mem_iff (pow_ne_zero j (NeZero.ne (p : ℚ_[p])))).1 (by simpa [Algebra.smul_def (A := ℂ_[p])] using k _ _ _ _ n.le n'.le a a')
theorem kl_0 (z : IsCompatibleRootsOfUnity₃ p ζ) (z' : IsCompatibleRootsOfUnity₃ p ζ') {x} (h : KummerExponentsMatch ζ ζ' g x 0) : KummerExponentsMatch ζ ζ (g.1, 1) x 0 := h.mono fun j ⟨a, k, k'⟩ => by
  rw [mul_zero, exp_zero] at k' ⊢
  obtain rfl : a = 0 := PadicInt.ext_of_toZModPow.1 fun m => (toZModPow_eq_zero_of_hasKummerExponent_of_smul_eq z' k' (one_pow _) (map_one (galoisExtendCompletion _))).trans (map_zero _).symm
  exact ⟨0, k, one_ne_zero, fun m y _ => (instMulSemiringActionAbsGaloisPadicComplex.one_smul y).trans (by simp)⟩
theorem mem_closed_submodule_of_list_prod_mem {I : Type} {x : I → ℂ_[p]} (F : Submodule ℚ_[p] ℂ_[p]) (c : IsClosed (F : Set ℂ_[p])) (h : ∀ s : List I, (s.map x).prod ∈ F) : ∀ v ∈ ClosedSubfieldGeneratedBy x, v ∈ F := fun v m => by
  let A := (Algebra.adjoin ℚ_[p] (Set.range x)).topologicalClosure
  let A' : Subalgebra ℚ ℂ_[p] := ⟨A.toSubsemiring, fun q => by simpa using A.algebraMap_mem q⟩
  have cl : IsClosed (A' : Set ℂ_[p]) := Subalgebra.isClosed_topologicalClosure _
  refine closure_minimal (s := (Algebra.adjoin ℚ_[p] (Set.range x) : Set ℂ_[p])) (fun y hy => Submodule.span_le.2 (fun y hy => ?_) ((Algebra.adjoin_eq_span ℚ_[p] _).le hy)) c
    (Subfield.topologicalClosure_minimal _ (t := (A'.toIntermediateField (inv_mem_of_isClosed_subalgebra _ cl)).toSubfield) (Subfield.closure_le.2 fun y k => Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin k)) cl m)
  obtain ⟨s, hs, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
  obtain ⟨s, rfl⟩ := (Set.range_list_map x).ge hs
  exact h s
def HasCoeffNormBound (f : ℂ_[p]⟦X⟧) (M : ℝ) : Prop := ∀ j, ‖coeff j f‖ ≤ M
variable {f h : ℂ_[p]⟦X⟧} {M N : ℝ}
theorem HasCoeffNormBound.z (a : HasCoeffNormBound f M) : 0 ≤ M := (norm_nonneg _).trans (a 0)
theorem HasCoeffNormBound.mo (a : HasCoeffNormBound f M) (l : M ≤ N) : HasCoeffNormBound f N := fun j => (a j).trans l
theorem HasCoeffNormBound.mul (a : HasCoeffNormBound f M) (b : HasCoeffNormBound h N) : HasCoeffNormBound (f * h) (M * N) := fun j => coeff_mul j f h ▸ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a.z b.z) fun _ _ => (norm_mul _ _).trans_le (mul_le_mul (a _) (b _) (norm_nonneg _) a.z)
theorem HasCoeffNormBound.add (a : HasCoeffNormBound f M) (b : HasCoeffNormBound h M) : HasCoeffNormBound (f + h) M := fun j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a j) (b j))
theorem coeffNormBound_C (c : ℂ_[p]) : HasCoeffNormBound (C c) ‖c‖ := fun j => by rw [coeff_C]; split_ifs <;> simp
theorem coeffNormBound_one : HasCoeffNormBound (1 : ℂ_[p]⟦X⟧) 1 := by simpa using coeffNormBound_C (1 : ℂ_[p])
theorem HasCoeffNormBound.pow (a : HasCoeffNormBound f M) (n : ℕ) : HasCoeffNormBound (f ^ n) (M ^ n) := n.rec (by simpa using coeffNormBound_one) fun n i => by rw [pow_succ, pow_succ]; exact i.mul a
theorem coeffNormBound_sum {ι : Type} (s : Finset ι) {f : ι → ℂ_[p]⟦X⟧} (z : 0 ≤ M) (a : ∀ i ∈ s, HasCoeffNormBound (f i) M) : HasCoeffNormBound (∑ i ∈ s, f i) M := Finset.sum_induction _ (HasCoeffNormBound · M) (fun _ _ => HasCoeffNormBound.add) (fun _ => by simpa) a
theorem Nb_one_of_Nb_sub_one (a : HasCoeffNormBound (f - 1) M) (l : M ≤ 1) : HasCoeffNormBound f 1 := sub_add_cancel f 1 ▸ (a.mo l).add coeffNormBound_one
theorem Nb_mul_sub_one (a : HasCoeffNormBound (f - 1) M) (b : HasCoeffNormBound (h - 1) M) (l : M ≤ 1) : HasCoeffNormBound (f * h - 1) M := by
  rw [show f * h - 1 = f * (h - 1) + (f - 1) by ring]; exact (one_mul M ▸ (Nb_one_of_Nb_sub_one a l).mul b).add a
theorem coeffNormBound_pow_sub_one (a : HasCoeffNormBound (f - 1) M) (l : M ≤ 1) (n : ℕ) : HasCoeffNormBound (f ^ n - 1) M := n.rec (fun _ => by simpa using a.z) fun n i => pow_succ f n ▸ Nb_mul_sub_one i a l
theorem Nb_pow_pow_sub_one (a : HasCoeffNormBound (f - 1) M) (l : M ≤ 1) (q : (p : ℝ)⁻¹ ≤ M) (j : ℕ) : HasCoeffNormBound (f ^ p ^ j - 1) (M ^ j) := by
  induction j with
  | zero => simpa using a.mo l
  | succ j ih =>
    rw [pow_succ, pow_mul, ← geom_sum_mul, pow_succ', show ∑ i ∈ Finset.range p, (f ^ p ^ j) ^ i = ∑ i ∈ Finset.range p, (f ^ (p ^ j * i) - 1) + C (p : ℂ_[p]) by simp [pow_mul]]
    exact ((coeffNormBound_sum _ a.z fun i _ => coeffNormBound_pow_sub_one a l _).add ((coeffNormBound_C _).mo (padicComplex_norm_prime₄.trans_le q))).mul ih
theorem coeffNormBound_one_of_mul_eq_one (a : HasCoeffNormBound (f - 1) M) (l : M < 1) (e : h * f = 1) : HasCoeffNormBound h 1 := fun j => by
  obtain ⟨i, m, k⟩ := (Finset.range (j + 1)).exists_max_image (fun i => ‖coeff i h‖) ⟨j, by simp⟩
  refine (k j (by simp)).trans (not_lt.1 fun q => ?_)
  have : ‖coeff i (h * (f - 1))‖ ≤ ‖coeff i h‖ * M := coeff_mul i h _ ▸ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg _) a.z) fun x u => (norm_mul _ _).trans_le
    (mul_le_mul (k _ (by simp at m u ⊢; omega)) (a _) (norm_nonneg _) (norm_nonneg _))
  rw [mul_sub, e, mul_one, map_sub, norm_sub_eq_max_of_norm_ne_norm ((coeffNormBound_one i).trans_lt q).ne] at this
  nlinarith [le_of_max_le_right this]
def TateSubalgebra (p : ℕ) [Fact p.Prime] : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧ where
  carrier := {f | Tendsto (coeff · f) atTop (𝓝 0)}
  add_mem' a b := by simpa using a.add b
  algebraMap_mem' c := tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun j l => (coeff_C_of_ne_zero (by omega)).symm⟩)
  mul_mem' {f h} a b := NormedAddGroup.tendsto_nhds_zero.2 fun ε e => by
    obtain ⟨M, M0, m⟩ := (Metric.isBounded_range_of_tendsto _ a).union (Metric.isBounded_range_of_tendsto _ b) |>.exists_pos_norm_le
    obtain ⟨N, k⟩ := eventually_atTop.1 ((NormedAddGroup.tendsto_nhds_zero.1 a (ε / 2 / M) (by positivity)).and (NormedAddGroup.tendsto_nhds_zero.1 b (ε / 2 / M) (by positivity)))
    refine eventually_atTop.2 ⟨N + N, fun j l => lt_of_le_of_lt (coeff_mul j f h ▸ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos e).le fun x u => (norm_mul _ _).trans_le ?_) (half_lt_self e)⟩
    by_cases q : N ≤ x.1
    · exact (mul_le_mul (k _ q).1.le (m _ (.inr ⟨_, rfl⟩)) (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
    · exact (mul_le_mul (m _ (.inl ⟨_, rfl⟩)) (k _ (by simp at u; omega)).2.le (norm_nonneg _) M0.le).trans_eq (by field_simp)
theorem exists_Nb_of_mem_Ta (a : f ∈ TateSubalgebra p) : ∃ M > 0, HasCoeffNormBound f M := (Metric.isBounded_range_of_tendsto _ a).exists_pos_norm_le.imp fun _ m => ⟨m.1, fun _ => m.2 _ ⟨_, rfl⟩⟩
theorem exists_lt_coeffNormBound_of_mem_tateAlgebra (a : f ∈ TateSubalgebra p) (l : ∀ j, ‖coeff j f‖ < M) : ∃ N < M, HasCoeffNormBound f N := by
  have M0 := (norm_nonneg _).trans_lt (l 0)
  obtain ⟨N, k⟩ := eventually_atTop.1 (NormedAddGroup.tendsto_nhds_zero.1 a _ (half_pos M0))
  obtain ⟨i, -, m⟩ := (Finset.range (N + 1)).exists_max_image (fun i => ‖coeff i f‖) ⟨0, by simp⟩
  exact ⟨_, max_lt (l i) (half_lt_self M0), fun j => (le_total j N).elim (fun q => le_max_of_le_left (m j (by simp; omega))) fun q => le_max_of_le_right (k j q).le⟩
theorem mem_tateAlgebra_of_mul_eq_one (t : f ∈ TateSubalgebra p) (a : HasCoeffNormBound (f - 1) M) (l : M < 1) (e : h * f = 1) : h ∈ TateSubalgebra p := NormedAddGroup.tendsto_nhds_zero.2 fun ε e0 => by
  obtain ⟨n, k⟩ := exists_pow_lt_of_lt_one e0 l
  have : h = ∑ i ∈ Finset.range n, (1 - f) ^ i + h * (-1) ^ n * (f - 1) ^ n := by
    rw [mul_assoc, ← mul_pow, neg_one_mul, neg_sub]; linear_combination -h * mul_neg_geom_sum (1 - f) n + (∑ i ∈ Finset.range n, (1 - f) ^ i) * e
  refine (NormedAddGroup.tendsto_nhds_zero.1 (sum_mem fun i (_ : i ∈ Finset.range n) => pow_mem (sub_mem (one_mem (TateSubalgebra p)) t) i) ε e0).mono fun j q => ?_
  rw [this, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt q (((((coeffNormBound_one_of_mul_eq_one a l e).mul (HasCoeffNormBound.pow (M := 1) (fun j => by simpa using coeffNormBound_one j) n)).mul (a.pow n)) j).trans_lt (by simpa)))
end ProPGrothendieck.CurvesOverTowers
