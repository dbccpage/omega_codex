import Gln.GaussianModel.QuaternionForms.Ramification.ClassicalTheorems
import Gln.AutomorphicForms.UnramifiedPlaces.Hermite.Defs

noncomputable section
namespace UnramifiedPlaces
open QuaternionForms QuaternionForms.Local QuaternionForms.Local.Fields QuaternionForms.WeilGroup Polynomial
open scoped Topology IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]

theorem eventually_mem_adjoin (z : 𝕂) : ∀ᶠ x in 𝓝 z, z ∈ ℚ_[p]⟮x⟯ := by
  have i (x : 𝕂) : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have : ∀ᶠ y in 𝓝 z, ∀ x' ∈ (minpoly ℚ_[p] z).rootSet 𝕂, z ≠ x' → ‖z - y‖ < ‖z - x'‖ := (rootSet_finite ..).eventually_all.2 fun x' _ =>
    Filter.eventually_imp_distrib_left.2 fun n => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [sub_eq_zero])
  exact this.mono fun y h => IsKrasner.krasner (minpoly.irreducible (i z)).separable (IsAlgClosed.splits _) (i _)
    fun x' k => h x' ((isConjRoot_iff_mem_minpoly_rootSet (i z)).1 k)

theorem exists_radius (S : Finset 𝕂) {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, δ ≤ ε ∧ ∀ z ∈ S, ∀ x, ‖x - z‖ < δ → z ∈ ℚ_[p]⟮x⟯ := by
  have : ∀ᶠ h in 𝓝 (0 : 𝕂), ∀ z ∈ S, z ∈ ℚ_[p]⟮z + h⟯ := (Filter.eventually_all_finset S).2 fun z _ =>
    ((show Continuous fun h : 𝕂 => z + h by fun_prop).tendsto' 0 z (add_zero z)).eventually (eventually_mem_adjoin z)
  obtain ⟨δ, a, b⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min δ ε, lt_min a pos, min_le_right _ _, fun z m x l => ?_⟩
  have := b (y := x - z) (by rw [dist_zero_right]; exact l.trans_le (min_le_left _ _)) z m
  rwa [add_sub_cancel] at this

def monicOf {d : ℕ} (c : Fin d → ℚ_[p]) : Polynomial 𝕂 := X ^ d + ∑ i : Fin d, C (algebraMap ℚ_[p] 𝕂 (c i)) * X ^ (i : ℕ)

theorem monic_monicOf {d : ℕ} (c : Fin d → ℚ_[p]) : (monicOf c).Monic := monic_X_pow_add (degree_sum_fin_lt _)

theorem natDegree_monicOf {d : ℕ} (c : Fin d → ℚ_[p]) : (monicOf c).natDegree = d := by
  rw [monicOf, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _), natDegree_X_pow]

theorem eval_monicOf {d : ℕ} (c : Fin d → ℚ_[p]) (x : 𝕂) : (monicOf c).eval x = x ^ d + ∑ i : Fin d, algebraMap ℚ_[p] 𝕂 (c i) * x ^ (i : ℕ) := by
  rw [monicOf, ← coe_evalRingHom]; simp only [map_add, map_sum, map_mul, map_pow, coe_evalRingHom, eval_X, eval_C]

theorem norm_eval_sub {d : ℕ} (c e : Fin d → ℚ_[p]) {x : 𝕂} (l : ‖x‖ ≤ 1) : ‖(monicOf c).eval x - (monicOf e).eval x‖ ≤ ‖c - e‖ := by
  rw [eval_monicOf, eval_monicOf, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [← sub_mul, ← map_sub]
  exact mul_le' (by rw [norm_algebraMap']; exact norm_le_pi_norm (c - e) i) (pow_le l _)

theorem eval_minpoly (x : 𝕂) : (monicOf fun i : Fin (minpoly ℚ_[p] x).natDegree => (minpoly ℚ_[p] x).coeff i).eval x = 0 := by
  have e := congrArg (aeval x) (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)).as_sum
  rw [minpoly.aeval, Finset.sum_range] at e
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at e
  rw [eval_monicOf]; exact e.symm

theorem exists_cover (d : ℕ) {ε : ℝ} (pos : 0 < ε) : ∃ S : Set 𝕂, S.Finite ∧
    ∀ x : 𝕂, (minpoly ℚ_[p] x).natDegree = d → ‖x‖ ≤ 1 → ∃ z ∈ S, ‖x - z‖ < ε ∧ z ∈ ℚ_[p]⟮x⟯ := by
  classical
  choose δ a b k using fun c : Fin d → ℚ_[p] => exists_radius (monicOf c).roots.toFinset pos
  obtain ⟨t, -, h⟩ := (isCompact_closedBall (0 : Fin d → ℚ_[p]) 1).elim_nhds_subcover (fun c => Metric.ball c (δ c ^ d))
    fun c _ => Metric.ball_mem_nhds c (pow_pos (a c) d)
  refine ⟨(t.biUnion fun c => (monicOf c).roots.toFinset : Finset 𝕂), Finset.finite_toSet _, fun x e l => ?_⟩
  subst e
  have le := (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x))).1 l
  have m : (fun i : Fin (minpoly ℚ_[p] x).natDegree => (minpoly ℚ_[p] x).coeff i) ∈ Metric.closedBall 0 1 :=
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => le i)
  obtain ⟨c, ct, near⟩ := Set.mem_iUnion₂.1 (h m)
  have small := (norm_eval_sub c _ l).trans_lt (mem_ball_iff_norm'.1 near)
  rw [eval_minpoly, sub_zero] at small
  obtain ⟨z, r, n⟩ := exists_root_near (x := x) (monic_monicOf c) (a c).le (by rwa [natDegree_monicOf])
  have mz : z ∈ (monicOf c).roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots (monic_monicOf c).ne_zero).2 r)
  exact ⟨z, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨c, ct, mz⟩), n.trans_le (b c), k c z mz x n⟩

theorem exists_field_ge (n : ℕ) : ∃ L : IntermediateField ℚ_[p] 𝕂, FiniteDimensional ℚ_[p] L ∧
    ∀ E : IntermediateField ℚ_[p] 𝕂, FiniteDimensional ℚ_[p] E → Module.finrank ℚ_[p] E ≤ n → E ≤ L := by
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℚ_[p] 1
  obtain ⟨b, hb⟩ := NormedField.exists_lt_norm ℚ_[p] ‖a‖
  have pos : 0 < ‖b‖ := (norm_nonneg a).trans_lt hb
  choose S fin h using fun d => exists_cover (p := p) d (inv_pos.2 pos)
  have : Finite (⋃ d ∈ Set.Iic n, S d) := ((Set.finite_Iic n).biUnion fun d _ => fin d).to_subtype
  obtain ⟨L, fd, sub⟩ : ∃ L : IntermediateField ℚ_[p] 𝕂, FiniteDimensional ℚ_[p] L ∧ (⋃ d ∈ Set.Iic n, S d) ⊆ L :=
    ⟨_, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, IntermediateField.subset_adjoin _ _⟩
  refine ⟨L, fd, fun E _ le y m => by_contra fun no => ?_⟩
  let V : Submodule ℚ_[p] 𝕂 := Subalgebra.toSubmodule E.toSubalgebra
  let T : Submodule ℚ_[p] 𝕂 := Subalgebra.toSubmodule L.toSubalgebra
  have : FiniteDimensional ℚ_[p] T := fd
  have cl : IsClosed (T.comap V.subtype : Set V) := T.closed_of_finiteDimensional.preimage continuous_subtype_val
  obtain ⟨x, l, far⟩ := riesz_lemma_of_norm_lt ha hb cl ⟨⟨y, m⟩, no⟩
  have l : ‖(x : 𝕂)‖ ≤ ‖b‖ := l
  have mx : b⁻¹ • (x : 𝕂) ∈ E := V.smul_mem _ x.2
  have dx : (minpoly ℚ_[p] (b⁻¹ • (x : 𝕂))).natDegree ≤ n := by
    have := minpoly.natDegree_le (A := ℚ_[p]) (⟨_, mx⟩ : E)
    rw [IntermediateField.minpoly_eq] at this
    exact this.trans le
  obtain ⟨z, s, near, mz⟩ := h _ (b⁻¹ • (x : 𝕂)) rfl (by rw [norm_smul, norm_inv]; exact inv_mul_le_one_of_le₀ l pos.le)
  have zE : z ∈ V := IntermediateField.adjoin_simple_le_iff.2 mx mz
  have zL : z ∈ T := sub (Set.mem_biUnion dx s)
  have big : 1 ≤ ‖(x : 𝕂) - b • z‖ := far ⟨b • z, V.smul_mem b zE⟩ (T.smul_mem b zL)
  have e : (x : 𝕂) - b • z = b • (b⁻¹ • (x : 𝕂) - z) := by rw [smul_sub, smul_inv_smul₀ (norm_pos_iff.1 pos)]
  rw [e, norm_smul] at big
  have := mul_lt_mul_of_pos_left near pos
  rw [mul_inv_cancel₀ pos.ne'] at this
  exact absurd big (not_le.2 this)

theorem exists_normal_subset {A : Set (PadicAbsoluteGaloisGroup p)} (o : IsOpen A) (m : 1 ∈ A) :
    ∃ U : Subgroup (PadicAbsoluteGaloisGroup p), U.Normal ∧ IsOpen (U : Set (PadicAbsoluteGaloisGroup p)) ∧ (U : Set (PadicAbsoluteGaloisGroup p)) ⊆ A :=
  have ⟨U, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  ⟨U.toSubgroup, U.isNormal', U.isOpen', h⟩

variable (p) in
theorem krasner_finiteness_absoluteGaloisGroup : FinitelyManyOpenNormalSubgroups₂ (PadicAbsoluteGaloisGroup p) := fun n z => by
  obtain ⟨L, _, h⟩ := exists_field_ge (p := p) n
  obtain ⟨N, _, o, s⟩ := exists_normal_subset (p := p) L.fixingSubgroup_isOpen L.fixingSubgroup.one_mem
  have := N.quotient_finite_of_isOpen o
  refine (Set.finite_range (Subgroup.comap (QuotientGroup.mk' N))).subset fun U ⟨_, u, d⟩ => ⟨_, Subgroup.comap_map_eq_self ?_⟩
  have e : (IntermediateField.fixedField U).fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen u⟩
  have r : Module.finrank ℚ_[p] (IntermediateField.fixedField U) = U.index := by rw [IntermediateField.finrank_eq_fixingSubgroup_index, e]
  have le := h _ (.of_finrank_pos (r ▸ Nat.pos_of_dvd_of_pos d (Nat.pos_of_ne_zero z))) (r ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero z) d)
  rw [QuotientGroup.ker_mk']
  exact fun g m => e.le (IntermediateField.fixingSubgroup_le le (s m))

theorem exists_inertia_le {K : Subgroup 𝕎} (o : IsOpen (K : Set 𝕎)) :
    ∃ U : Subgroup (PadicAbsoluteGaloisGroup p), U.Normal ∧ IsOpen (U : Set (PadicAbsoluteGaloisGroup p)) ∧ ∀ w, deg w = 0 → gal w ∈ U → w ∈ K := by
  have : T2Space (PadicAbsoluteGaloisGroup p) := krullTopology_t2
  have c : IsClosed (gal '' ((𝕀 : Set 𝕎) \ K)) := ((isCompact_inertia.diff o).image continuous_gal).isClosed
  obtain ⟨U, a, b, s⟩ := exists_normal_subset c.isOpen_compl fun ⟨w, m, e⟩ =>
    m.2 (by rw [gal_injective (e.trans (map_one _).symm)]; exact K.one_mem)
  exact ⟨U, a, b, fun w d m => by_contra fun no => s m ⟨w, ⟨d, no⟩, rfl⟩⟩

theorem exists_unramified {f : ℕ} (pos : 0 < f) : ∃ t : 𝕂, (∀ w : 𝕎, deg w = f → gal w t = t) ∧
    ∀ w : 𝕎, 0 ≤ deg w → deg w < f → gal w t = t → deg w = 0 := by
  have q := one_lt_q (p := p) pos
  have : NeZero (p ^ f - 1) := ⟨by omega⟩
  obtain ⟨t, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot 𝕂 (p ^ f - 1)
  have k : Teich t := teich_iff.2 (.inr ⟨_, not_dvd_pred pos, h.1⟩)
  refine ⟨t, fun w d => ?_, fun w a b e => ?_⟩
  · rw [← smul_def, k.smul d, show p ^ f = p ^ f - 1 + 1 by omega, pow_succ, h.1, one_mul]
  obtain ⟨_ | r, d⟩ := Int.eq_ofNat_of_zero_le a
  · exact d
  have one := one_lt_q (p := p) r.add_one_pos
  have lt : p ^ (r + 1) < p ^ f := Nat.pow_lt_pow_right hp.1.one_lt (by omega)
  have := Nat.le_of_dvd (by omega) (h.dvd_of_pow_eq_one _ (pow_pred ((k.smul d).symm.trans e) (h.ne_zero (by omega))))
  omega

theorem exists_fixing {U : Subgroup (PadicAbsoluteGaloisGroup p)} (u : IsOpen (U : Set (PadicAbsoluteGaloisGroup p))) (t : 𝕂) :
    ∃ B : Subgroup (PadicAbsoluteGaloisGroup p), IsOpen (B : Set (PadicAbsoluteGaloisGroup p)) ∧ ∀ σ : PadicAbsoluteGaloisGroup p, σ ∈ B ↔ σ ∈ U ∧ σ t = t := by
  refine ⟨U ⊓ MulAction.stabilizer (PadicAbsoluteGaloisGroup p) t, ?_, fun σ => Subgroup.mem_inf⟩
  rw [Subgroup.coe_inf]; exact u.inter (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) t)

theorem deg_emod {g : 𝕎} {f : ℤ} (dg : deg g = f) (w : 𝕎) : deg (g ^ (-(deg w / f)) * w) = deg w % f := by
  rw [deg_mul, deg_zpow, dg, Int.emod_def]; ring

theorem gal_mem {B : Subgroup (PadicAbsoluteGaloisGroup p)} {g w : 𝕎} (a : gal g ∈ B) (b : gal w ∈ B) (k : ℤ) : gal (g ^ k * w) ∈ B := by
  rw [map_mul, map_zpow]; exact B.mul_mem (B.zpow_mem a k) b

theorem exists_comap_le {K : Subgroup 𝕎} [K.Normal] (o : IsOpen (K : Set 𝕎)) (z : K.index ≠ 0) :
    ∃ V : Subgroup (PadicAbsoluteGaloisGroup p), V.Normal ∧ IsOpen (V : Set (PadicAbsoluteGaloisGroup p)) ∧ ∀ w, gal w ∈ V → w ∈ K := by
  obtain ⟨U, _, u, h⟩ := exists_inertia_le o
  have := U.quotient_finite_of_isOpen u
  have pos : 0 < K.index * U.index := Nat.pos_of_ne_zero (mul_ne_zero z Subgroup.index_ne_zero_of_finite)
  obtain ⟨t, a, b⟩ := exists_unramified (p := p) pos
  obtain ⟨θ, d⟩ := deg_surjective (p := p) 1
  obtain ⟨f, g, pos, dg, gK, gU, b⟩ : ∃ (f : ℤ) (g : 𝕎), 0 < f ∧ deg g = f ∧ g ∈ K ∧ (gal g ∈ U ∧ gal g t = t) ∧
      ∀ w : 𝕎, 0 ≤ deg w → deg w < f → gal w t = t → deg w = 0 := by
    have e : deg (θ ^ (K.index * U.index)) = (K.index * U.index : ℕ) := by rw [deg_pow, d, mul_one]
    refine ⟨_, _, Int.natCast_pos.2 pos, e, ?_, ⟨?_, a _ e⟩, b⟩
    · rw [pow_mul]; exact K.pow_mem (K.pow_index_mem θ) _
    · rw [pow_mul, map_pow]; exact U.pow_index_mem _
  obtain ⟨B, bo, hB⟩ := exists_fixing u t
  obtain ⟨V, n, v, s⟩ := exists_normal_subset bo (SetLike.mem_coe.2 B.one_mem)
  refine ⟨V, n, v, fun w m => ?_⟩
  have k := (hB _).1 (gal_mem ((hB _).2 gU) (SetLike.mem_coe.1 (s (SetLike.mem_coe.2 m))) (-(deg w / f)))
  have lo := (Int.emod_nonneg (deg w) pos.ne').trans_eq (deg_emod dg w).symm
  have hi := (deg_emod dg w).trans_lt (Int.emod_lt_of_pos (deg w) pos)
  exact (K.mul_mem_cancel_left (K.zpow_mem gK _)).1 (h _ (b _ lo hi k.2) k.1)

theorem krasner_finiteness_weilGroup (p : ℕ) [Fact p.Prime] : FinitelyManyOpenNormalSubgroups₂ (QuaternionForms.WeilGroup p) := (krasner_finiteness_absoluteGaloisGroup p).of_comap gal fun K n o z => by
  obtain ⟨V, _, v, h⟩ := exists_comap_le o z
  have s : Function.Surjective ((QuotientGroup.mk' V).comp gal) := fun q => by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective V q
    obtain ⟨w, m⟩ := (denseRange_gal (p := p)).exists_mem_open (v.preimage (show Continuous fun τ : PadicAbsoluteGaloisGroup p => τ⁻¹ * σ by fun_prop))
      ⟨σ, show σ⁻¹ * σ ∈ V by rw [inv_mul_cancel]; exact V.one_mem⟩
    exact ⟨w, QuotientGroup.eq.2 m⟩
  have k : ((QuotientGroup.mk' V).comp gal).ker ≤ K := fun w m => h w ((QuotientGroup.eq_one_iff _).1 m)
  refine ⟨(K.map ((QuotientGroup.mk' V).comp gal)).comap (QuotientGroup.mk' V), (n.map _ s).comap _, Subgroup.isOpen_mono ?_ v, ?_, ?_⟩
  · exact (QuotientGroup.ker_mk' V).ge.trans (Subgroup.ker_le_comap _ _)
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective V), K.index_map_eq s k]
  · rw [Subgroup.comap_comap, Subgroup.comap_map_eq_self k]

end UnramifiedPlaces
