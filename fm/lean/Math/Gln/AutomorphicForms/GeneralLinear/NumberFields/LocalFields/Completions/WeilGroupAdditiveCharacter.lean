import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.PadicEmbeddings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.IntermediateWeilGroups

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top SolubleGlobalisation
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Deligne (Weil)
namespace AdditiveCharacterIndependence
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {v : Pl K} {v' : Pl K'} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {t' : K' →+* PadicAlgCl p}

omit [NumberField K] in
theorem mem_weil {w : WeilGroup p} : w ∈ Weil t ↔ ∀ x, w • t x = t x := by simp [Weil, Subgroup.mem_iInf]
theorem mem_iff {ι : kv v →+* PadicAlgCl p} (c : Continuous ι) (h : ∀ x, ι (algebraMap K (kv v) x) = t x) {w : WeilGroup p} : w ∈ Weil t ↔ ∀ y, w • ι y = ι y := by
  refine mem_weil.trans ⟨fun k y => ?_, fun k x => h x ▸ k _⟩
  have cw := (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom _ _ w) (QuaternionForms.Local.Fields.norm_act w)).continuous
  exact (v.denseRange_algebraMap (K := K)).induction_on y (isClosed_eq (cw.comp c) c) fun x => h x ▸ k x

theorem q_eq (h : PlaceOf t v) (h' : PlaceOf t' v') (e : Weil t = Weil t') : q v = q v' := by
  have := s_Ra_adelesLocallyCompact K
  have := s_Ra_adelesLocallyCompact K'
  obtain ⟨d, g, m, hg⟩ := Pairs.s_degrees K p t v h
  obtain ⟨d', g', m', hg'⟩ := Pairs.s_degrees K' p t' v' h'
  have := Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 (hg' ▸ d g' (e.ge m'))) (Int.natCast_dvd_natCast.1 (hg ▸ d' g (e.le m)))
  exact congrArg Nat.cast ((Twisted.DecompositionGroups₂.norm_eq h).trans (this ▸ (Twisted.DecompositionGroups₂.norm_eq h').symm))

theorem norm_zpow' {x : kv v} (h : x ≠ 0) : ∃ j : ℤ, ‖x‖ = q v ^ j :=
  ⟨_, (((adelic_analysis_basis_statement K).nrm v x).2.1 (-WithZero.log (Valued.v x))).1 (by simp [h])⟩
theorem norm_q (v : Pl K) : ∃ x : kv v, ‖x‖ = q v :=
  have ⟨x, h⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (- -1)); ⟨x, by simpa using (((adelic_analysis_basis_statement K).nrm v x).2.1 _).1 h⟩

theorem norm_eq (e : kv v ≃+* kv v') (hq : q v = q v') (h : ∀ x y, ‖e x‖ ≤ ‖e y‖ ↔ ‖x‖ ≤ ‖y‖) (x) : ‖e x‖ = ‖x‖ := by
  have q1 : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  obtain ⟨a, ha⟩ := norm_q v
  obtain ⟨b, hb⟩ := e.surjective.exists.1 (norm_q v')
  obtain ⟨i, hi⟩ := norm_zpow' (x := e a) (by rintro z; simp [e.map_eq_zero_iff.1 z] at ha; linarith)
  have k {y} (y0 : y ≠ 0) : ∃ j : ℤ, ‖y‖ = q v ^ j ∧ ‖e y‖ = q v ^ (i * j) := by
    obtain ⟨j, hj⟩ := norm_zpow' y0
    have : ‖y‖ = ‖a ^ j‖ := by rw [norm_zpow, ha, hj]
    exact ⟨j, hj, by rw [le_antisymm ((h _ _).2 this.le) ((h _ _).2 this.ge), map_zpow₀, norm_zpow, hi, _root_.zpow_mul, hq]⟩
  obtain ⟨j, -, hj⟩ := k (y := b) (by rintro rfl; simp at hb; linarith)
  obtain rfl : i = 1 := Int.eq_one_of_mul_eq_one_right ((one_le_zpow_iff_right₀ q1).1 (by simpa [hi, hq] using (h 1 a).2 (by simp [ha, q1.le])))
    (zpow_right_injective₀ (zero_lt_one.trans q1) q1.ne' (hj.symm.trans (by simp [hb, hq])))
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  obtain ⟨j, l, r⟩ := k x0
  rw [l, r, one_mul]

theorem trace (h : PlaceOf t v) {H} (hH : Weil t = H) [Fintype (WeilGroup p ⧸ H)] {ξ : K} (o : ∀ u ≠ v, ‖algebraMap K (kv u) ξ‖ ≤ 1) {y} (hy : ‖t ξ - y‖ ≤ 1) :
    ‖(Algebra.trace ℚ K ξ : PadicAlgCl p) - ∑ c : WeilGroup p ⧸ H, c.out • y‖ ≤ 1 := by
  subst hH
  have := s_Ra_adelesLocallyCompact K
  have f (s) := (Deligne.s_fields K p t).2.1 s v h
  have : ∑ c : WeilGroup p ⧸ Weil t, c.out • t ξ = ∑ s : K →ₐ[ℚ] PadicAlgCl p with PlaceOf s.toRingHom v, s ξ := by
    refine Finset.sum_bij (fun c _ => (move c.out t).toRatAlgHom) (fun c _ => Finset.mem_filter.2 ⟨by simp, (f _).2 ⟨_, rfl⟩⟩) (fun c _ c' _ e => ?_) (fun s hs => ?_) fun _ _ => rfl
    · rw [← c.out_eq, ← c'.out_eq]
      exact QuotientGroup.eq.2 (mem_weil.2 fun x => by rw [mul_smul, inv_smul_eq_iff]; exact (DFunLike.congr_fun e x).symm)
    · obtain ⟨w, e⟩ := (f _).1 (Finset.mem_filter.1 hs).2
      obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul (Weil t) w
      refine ⟨w, by simp, AlgHom.ext fun x => ?_⟩
      change (w : WeilGroup p ⧸ Weil t).out • t x = _
      rw [hg, mul_smul, mem_weil.1 g.2]
      exact DFunLike.congr_fun e x
  rw [show (Algebra.trace ℚ K ξ : PadicAlgCl p) = _ from trace_eq_sum_embeddings (K := ℚ) (x := ξ) (PadicAlgCl p),
    ← Finset.sum_filter_add_sum_filter_not _ fun s : K →ₐ[ℚ] PadicAlgCl p => PlaceOf s.toRingHom v, ← this, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s hs => ?_
  · rwa [← smul_sub, QuaternionForms.Local.Fields.norm_act]
  · obtain ⟨u, hu⟩ := PlaceOfEmbedding₆.place s.toRingHom
    exact norm_le hu (o u fun e => (Finset.mem_filter.1 hs).2 (e ▸ hu))

theorem value {ι : kv v →+* PadicAlgCl p} (c : Continuous ι) (h : ∀ x, ι (algebraMap K (kv v) x) = t x) {H} (hH : Weil t = H) [Fintype (WeilGroup p ⧸ H)] (x : kv v) :
    ∃ r : ℚ, psi (ev v x) = exp (2 * Real.pi * I * (-r)) ∧ (∀ᶠ n in atTop, ∃ z : ℤ, z = (p : ℕ) ^ n * r) ∧ ‖(r : PadicAlgCl p) - ∑ c : WeilGroup p ⧸ H, c.out • ι x‖ ≤ 1 := by
  have B := adelic_analysis_basis_statement K
  obtain ⟨ξ, hξ⟩ : ∃ ξ : K, IsIntegralAdele₂ (ev v x - algebraMap K _ ξ) :=
    have ⟨ξ, hξ, _⟩ := (adelic_analysis_strong_approximation K).1 (ev v x); ⟨-ξ, by rw [map_neg, sub_neg_eq_add, add_comm]; exact hξ.2⟩
  have o (u) (hu : u ≠ v) : ‖algebraMap K (kv u) ξ‖ ≤ 1 := by simpa [(B.ev v x).2.2 u hu, (B.alg ξ).2.1] using hξ u
  have hv : ‖x - algebraMap K (kv v) ξ‖ ≤ 1 := by simpa [(B.ev v x).2.1, (B.alg ξ).2.1] using hξ v
  have pl := place c h
  refine ⟨Algebra.trace ℚ K ξ, ?_, ?_, trace pl hH o ?_⟩
  · rw [Proofs₂.AdelicAdditiveCharacter₃.psi_eq B hξ, map_sub, (B.ev v x).1, (B.alg ξ).1, zero_sub, ee, map_neg, Proofs₂.AdelicFourierDifferent.tr_mix]; simp
  · have p1 : ‖((p : ℕ) : kv v)‖ < 1 := by simpa using (norm_lt _).2 ((pl (p : ℕ)).2 (by simpa using QuaternionForms.Weil.Numbers.norm_prime_lt (p := p)))
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p1).mul_const ‖algebraMap K (kv v) ξ‖).eventually_lt_const (u := 1) (by simp)] with n hn
    obtain ⟨a, ha⟩ := (B.alg ((p : ℕ) ^ n * ξ)).2.2.1 fun u => by
      rw [(B.alg _).2.1, map_mul, norm_mul]
      rcases eq_or_ne u v with rfl | hu
      · simpa using hn.le
      · exact (mul_le_of_le_one_right (norm_nonneg _) (o u hu)).trans (by simpa using FinitePlace.norm_le_one K u ((p : ℕ) ^ n : 𝓞 K))
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (R := ℤ) a.isIntegral_coe)
    exact ⟨z, hz.trans (by rw [← smul_eq_mul, ← map_smul]; simp [ha, Algebra.smul_def])⟩
  · rwa [norm_sub_rev, ← norm_one (α := kv v), ← le_iff c (small v), map_one, norm_one, map_sub, h] at hv

theorem int {r : ℚ} {n : ℕ} {z : ℤ} (e : z = (p : ℕ) ^ n * r) (h : ‖(r : PadicAlgCl p)‖ ≤ 1) : ∃ k : ℤ, r = k := by
  have p0 : ((p : ℕ) : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 p.2.ne_zero)
  have : ‖(r : ℚ_[p])‖ ≤ 1 := by simpa [← PadicAlgCl.norm_extends] using h
  obtain ⟨k, hk⟩ := (Padic.norm_int_le_pow_iff_dvd (p := p) z n).1 (by
    rw [← Rat.cast_intCast, e]; simpa using mul_le_of_le_one_right (by positivity) this)
  exact ⟨k, mul_left_cancel₀ p0 (e.symm.trans (by simp [hk]))⟩
end AdditiveCharacterIndependence
open AdditiveCharacterIndependence

theorem s_additive {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (v : Pl K) {p : Nat.Primes} (t : K →+* PadicAlgCl p) : St_additive v t := by
  intro K' _ _ t' v' e ⟨ι, c', c, h', h⟩
  replace c : Continuous (ι.comp e.toRingHom) := c
  have w : Weil t = Weil t' := Subgroup.ext fun g => by rw [mem_iff c h, mem_iff c' h', e.surjective.forall]; rfl
  have hq := q_eq (place c h) (place c' h') w
  refine ⟨w, hq, fun x => ⟨norm_eq e hq (fun x y => (le_iff c' (small v') _ _).symm.trans (le_iff c (small v) x y)) x, ?_⟩⟩
  have := (Deligne.s_fields K p t).1
  have := Fintype.ofFinite (WeilGroup p ⧸ Weil t)
  obtain ⟨r, a, b, d⟩ := value c h rfl x
  obtain ⟨r', a', b', d'⟩ := value c' h' w.symm (e x)
  obtain ⟨n, ⟨z, hz⟩, z', hz'⟩ := (b.and b').exists
  obtain ⟨k, hk⟩ := int (r := r - r') (n := n) (z := z - z') (by rw [Int.cast_sub, hz, hz', mul_sub]) (by
    rw [Rat.cast_sub, ← sub_sub_sub_cancel_right, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d ((norm_neg _).trans_le d')))
  rw [a, a', exp_eq_exp_iff_exists_int]
  exact ⟨k, by rw [eq_add_of_sub_eq hk]; push_cast; ring⟩

end GeneralLinearForms.LocalBijection
