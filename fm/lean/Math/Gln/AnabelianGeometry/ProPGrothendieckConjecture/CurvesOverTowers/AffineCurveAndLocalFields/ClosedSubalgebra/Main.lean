import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ClosedSubalgebra.GaloisGraph

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace Filter Topology
variable {p : ℕ} [Fact p.Prime]
attribute [local instance high] ratSMulPadicComplex ratModulePadicComplex
theorem tendsto_exp_difference_quotient (p2 : p ≠ 2) (l : ℂ_[p]) : Tendsto (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ * (exp ((p : ℂ_[p]) ^ j * l) - 1)) atTop (𝓝 l) := by
  have := (hasFDerivAt_exp_zero_of_radius_pos (𝕂 := ℚ_[p]) (𝔸 := ℂ_[p]) (by simpa using ex_ball p2 (x := (0 : ℂ_[p])) (by simp))).lim l (c := fun j : ℕ => ((p : ℚ_[p]) ^ j)⁻¹) (l := atTop)
    (by simpa using tendsto_pow_atTop_atTop_of_one_lt (r := (p : ℝ)) (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  simpa [Algebra.smul_def] using this
theorem eventually_norm_prime_pow_mul_lt (l : ℂ_[p]) : ∀ᶠ j : ℕ in atTop, ‖(p : ℂ_[p]) ^ j * l‖ < (p : ℝ)⁻¹ :=
  (tendsto_prime_pow_zero.mul_const l).norm.eventually_lt_const (by simpa using (Fact.out : p.Prime).pos)
theorem exists_continuous_kummer_exponent_map (p2 : p ≠ 2) {ζ : ℕ → Qb p} (z : IsCompatibleRootsOfUnity₃ p ζ) {σ : padicAbsGaloisGroup p} (f : ∀ m, σ (ζ m) = ζ m) : ∃ (F : Submodule ℚ ℂ_[p]) (k : F →ₗ[ℚ] ℚ_[p]), IsClosed (F : Set ℂ_[p]) ∧ (∀ v, v ∈ F ↔ σ • v = v) ∧ Continuous k ∧
    ∀ v, ‖v‖ ≤ (p : ℝ)⁻¹ → σ • exp v = exp v → ∃ (h : v ∈ F) (a : ℤ_[p]), HasKummerExponent ζ σ (exp v) a ∧ k ⟨v, h⟩ = a := by
  have K := (kummerExponentsExist_holds p p2 p).2 ζ z σ
  have E := (ex_holds₂ p ℂ_[p] p2 norm_one.le).1
  have A {y : ℂ_[p]} (h : ‖y‖ ≤ (p : ℝ)⁻¹) : σ • exp y = exp (σ • y) := act_exp ex_holds₂ p2 norm_one.le norm_padicAbsGalois_smul σ h
  let F := LinearMap.eqLocus (galoisExtendCompletion σ).toAddMonoidHom.toRatLinearMap LinearMap.id
  have ex (v : F) (h : ‖v.1‖ ≤ (p : ℝ)⁻¹) := (K (exp v.1)).1 f (exp_unit ex_holds₂ p2 norm_one.le h).ne_zero ((A h).trans (congrArg exp v.2))
  let B : Submodule ℤ F := ⟨⟨⟨{v | ‖v.1‖ ≤ (p : ℝ)⁻¹}, fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)⟩, by simp⟩, fun n v h => (IsUltrametricDist.norm_zsmul_le v.1 n).trans h⟩
  choose κ hκ using fun v : B => (ex v.1 v.2).exists
  let κ' : B →+ ℚ_[p] := AddMonoidHom.mk' (fun v => κ v) fun a b => by
    rw [(ex _ (a + b).2).unique (hκ _) ((E _ _ a.2 b.2).2.2 (.all _ _) ▸ ((K _).2 _ _ (hκ a)).1 _ (hκ b))]; rfl
  obtain ⟨k, hk⟩ := (Module.Baer.of_divisible ℚ_[p]).extension_property_addMonoidHom B.subtype.toAddMonoidHom B.subtype_injective κ'
  have kb (v : B) : k v.1 = κ v := DFunLike.congr_fun hk v
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨F, k.toRatLinearMap, isClosed_eq (galoisExtendCompletion_continuous σ) continuous_id, fun _ => Iff.rfl, continuous_of_continuousAt_zero k (Metric.continuousAt_iff.2 fun ε hε => ?_), fun v h e => ?_⟩
  · obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨(p ^ (n + 1))⁻¹, by positivity, fun v hv => ?_⟩
    rw [dist_zero_right] at hv
    have b : v ∈ B := hv.le.trans (inv_anti₀ (by positivity) (le_self_pow₀ p1.le n.succ_ne_zero))
    rw [map_zero, dist_zero_right, kb ⟨v, b⟩]
    refine lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (Ideal.mem_span_singleton.2 (((K _).2 _ 0 (hκ ⟨v, b⟩)).2.2.1 rfl n ?_))) hn
    rw [exp_norm ex_holds₂ p2 norm_one.le b, ← le_div_iff₀ (by positivity), one_div]; exact hv.le
  · have fl : σ • v = v := sub_eq_zero.1 (norm_eq_zero.1 (by rw [← (E _ _ (by rwa [norm_padicAbsGalois_smul]) h).2.1, ← A h, e, sub_self, norm_zero]))
    exact ⟨fl, _, hκ ⟨⟨v, fl⟩, h⟩, kb ⟨⟨v, fl⟩, h⟩⟩
theorem mul_prod_mul_pow_mem_closed_subalgebra {D M : Type} [CommRing D] [Algebra ℚ D] [TopologicalSpace D] [IsTopologicalRing D] (L : Submodule ℚ D) (c : IsClosed (L : Set D)) (ℓ ι : M → D) (U : Set M) (t : ℕ → ℕ) (t0 : ∀ j, t j ≠ 0) (u : ∀ a ∈ U, ℓ a * ι a = 1)
    (st : ∀ a ∈ U, ∀ e, ℓ e * ι a ∈ L ∧ ∃ b : ℕ → M, (∀ᶠ j in atTop, b j ∈ U) ∧ (∀ j, ℓ (b j) = ℓ a + t j * ℓ e) ∧ Tendsto (fun j => ι (b j)) atTop (𝓝 (ι a))) (s : List M) (e₀ : M) : ∀ a ∈ U, ℓ e₀ * (s.map ℓ).prod * ι a ^ (s.length + 1) ∈ L := by
  have sat {n : ℕ} (h : n ≠ 0) {z : D} (m : n * z ∈ L) : z ∈ L := (L.smul_mem_iff (Nat.cast_ne_zero.2 h : (n : ℚ) ≠ 0)).1 (by rwa [Algebra.smul_def, map_natCast])
  induction s with
  | nil => exact fun a h => by simpa using (st a h e₀).1
  | cons e s ih =>
    intro a h
    obtain ⟨b, bU, bl, bt⟩ := (st a h e).2
    have T : Tendsto (fun j => ℓ e₀ * (s.map ℓ).prod * ℓ e * ι a * (ι (b j) * ∑ i ∈ Finset.range (s.length + 1), ι a ^ i * ι (b j) ^ (s.length + 1 - 1 - i))) atTop _ :=
      (bt.mul (tendsto_finsetSum _ fun i _ => (bt.pow _).const_mul _)).const_mul _
    have := c.mem_of_tendsto T (bU.mono fun j hj => sat (t0 j) (by
      convert L.sub_mem (ih a h) (ih _ hj) using 1
      have : ι a - ι (b j) = t j * ℓ e * ι a * ι (b j) := by linear_combination ι (b j) * u a h - ι a * u _ hj + ι a * ι (b j) * bl j
      rw [← mul_sub, ← (Commute.all _ _).geom_sum₂_mul, this]; ring))
    rw [geom_sum₂_self] at this
    refine sat s.length.succ_ne_zero (Set.mem_of_eq_of_mem ?_ this)
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel, Nat.succ_eq_add_one]; ring
theorem exists_log_mem_Ec (p2 : p ≠ 2) {I : Type} {x : I → ℂ_[p]} {σ : padicAbsGaloisGroup p} (f : ∀ i, σ • x i = x i) {u : ℂ_[p]} (h : u ∈ ClosedSubfieldGeneratedBy x) (n : ‖u - 1‖ * p ≤ 1) : ∃ v ∈ ClosedSubfieldGeneratedBy x, ‖v‖ ≤ (p : ℝ)⁻¹ ∧ exp v = u ∧ σ • u = u := by
  obtain ⟨v, nv, rfl⟩ := (ex_holds₂ p ℂ_[p] p2 norm_one.le).2 u (by rwa [← one_div, le_div_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos)])
  refine ⟨v, (Subfield.isClosed_topologicalClosure _).mem_of_tendsto (tendsto_exp_difference_quotient p2 v) (.of_forall fun j => mul_mem (inv_mem (pow_mem (natCast_mem _ _) _)) (sub_mem ?_ (one_mem _))), nv, rfl, ?_⟩
  · rw [← Nat.cast_pow, ← nsmul_eq_mul, ← padicComplex_exp_pow_eq_exp_nsmul p2 nv]; exact pow_mem h _
  · exact Subfield.topologicalClosure_minimal _ (t := (galoisExtendCompletion σ).eqLocusField (RingHom.id _)) (Subfield.closure_le.2 (Set.range_subset_iff.2 f)) (isClosed_eq (galoisExtendCompletion_continuous σ) continuous_id) h
theorem exists_exp_eq_one_add_tendsto (p2 : p ≠ 2) (w : ℂ_[p]) : ∃ v : ℕ → ℂ_[p], (∀ᶠ j in atTop, ‖v j‖ ≤ (p : ℝ)⁻¹ ∧ exp (v j) = 1 + p ^ j * w) ∧ Tendsto (fun j => ((p : ℚ) ^ j)⁻¹ • v j) atTop (𝓝 w) := by
  have E := ex_holds₂ p ℂ_[p] p2 norm_one.le
  obtain ⟨v, hv⟩ := ((eventually_norm_prime_pow_mul_lt w).mono fun j h => E.2 (1 + p ^ j * w) (by simpa using h.le)).choice
  refine ⟨v, hv, tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_exp_difference_quotient p2 w)).congr' ((hv.and (eventually_norm_prime_pow_mul_lt w)).mono fun j ⟨h, k⟩ => ?_))⟩
  have n : (p : ℂ_[p]) ^ j ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have e (y : ℂ_[p]) : ((p : ℂ_[p]) ^ j)⁻¹ * y - w = ((p : ℂ_[p]) ^ j)⁻¹ * (y - p ^ j * w) := by field_simp
  simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, e, norm_mul]
  rw [← (E.1 _ _ h.1 k.le).2.1, h.2, sub_sub, norm_sub_rev]
theorem SU_holds : SU := by
  intro p _ p2 d x x' ζ ζ' c S k β z z' nd nd' b b' H
  have K := (kummerExponentsExist_holds p p2 p).2
  have zc : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  let ℓ : (Fin d → ℤ_[p]) → ℂ_[p] × ℂ_[p] := fun a => (∑ i, zC p (a i) * x i, ∑ i, zC p (a i) * x' i)
  have lc : Continuous ℓ := by fun_prop
  have lβ : ℓ β = 1 := Prod.ext b b'
  let U := {a : Fin d → ℤ_[p] | ‖a - β‖ * p ^ k < 1 ∧ (ℓ a).1 ≠ 0 ∧ (ℓ a).2 ≠ 0}
  have Uo : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).and ((isOpen_ne_fun lc.fst continuous_const).and (isOpen_ne_fun lc.snd continuous_const))
  let A := (Algebra.adjoin ℚ (Set.range ℓ)).topologicalClosure
  have Ac : IsClosed (A : Set (ℂ_[p] × ℂ_[p])) := Subalgebra.isClosed_topologicalClosure _
  have mx i : (x i, x' i) ∈ A := Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨Pi.single i 1, by simp [ℓ, Pi.single_apply]⟩)
  have fx {σ : padicAbsGaloisGroup p} {y : Fin d → ℂ_[p]} (h : ∀ i, σ • y i = y i) (a : Fin d → ℤ_[p]) : galoisExtendCompletion σ (∑ i, zC p (a i) * y i) = ∑ i, zC p (a i) * y i := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (padicComplex_galois_smul_mul₂ σ _ _).trans (by rw [h]; exact congrArg (· * _) (padicAbsGalois_smul_algebraMap σ _))
  have key (g) (hg : g ∈ S) (v v') (m : (v, v') ∈ A) (n : ‖v‖ ≤ (p : ℝ)⁻¹) (n' : ‖v'‖ ≤ (p : ℝ)⁻¹) (e : g.1 • exp v = exp v) (e' : g.2 • exp v' = exp v') : HasKummerExponent ζ g.1 (exp v) (0 : ℤ_[p]) ↔ HasKummerExponent ζ' g.2 (exp v') (0 : ℤ_[p]) := by
    obtain ⟨f, f1⟩ := nd.1 _ ⟨g, hg, rfl⟩
    obtain ⟨f', f2⟩ := nd'.1 _ ⟨g, hg, rfl⟩
    obtain ⟨F, κ, Fc, -, κc, hκ⟩ := exists_continuous_kummer_exponent_map p2 z f
    obtain ⟨F', κ', Fc', -, κc', hκ'⟩ := exists_continuous_kummer_exponent_map p2 z' f'
    let L := (LinearMap.eqLocus (κ ∘ₗ .fst ℚ F F') ((c.1 : ℚ_[p]) • κ' ∘ₗ .snd ℚ F F')).map (F.subtype.prodMap F'.subtype)
    have Lc : IsClosed (L : Set (ℂ_[p] × ℂ_[p])) := (Fc.isClosedEmbedding_subtypeVal.prodMap Fc'.isClosedEmbedding_subtypeVal).isClosedMap _ (isClosed_eq (κc.comp continuous_fst) ((κc'.comp continuous_snd).const_smul _))
    have al := mul_prod_mul_pow_mem_closed_subalgebra L Lc ℓ (fun a => (ℓ a)⁻¹) U (p ^ ·) (fun j => NeZero.ne _) (fun a h => Prod.ext (mul_inv_cancel₀ h.2.1) (mul_inv_cancel₀ h.2.2)) fun a h ε => by
      have T : Tendsto (fun j : ℕ => a + (p : ℤ_[p]) ^ j • ε) atTop (𝓝 a) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.norm_natCast_lt_one_iff.2 (dvd_refl p))).smul_const ε).const_add a
      have ev := T.eventually (Uo.mem_nhds h)
      have bl (j : ℕ) : ℓ (a + (p : ℤ_[p]) ^ j • ε) = ℓ a + (p ^ j : ℕ) * ℓ ε := by ext <;> simp [ℓ, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      refine ⟨?_, _, ev, bl, (((lc.fst.tendsto a).comp T).inv₀ h.2.1).prodMk_nhds (((lc.snd.tendsto a).comp T).inv₀ h.2.2)⟩
      obtain ⟨w, hw, tw⟩ := exists_exp_eq_one_add_tendsto p2 ((ℓ ε).1 * (ℓ a).1⁻¹)
      obtain ⟨w', hw', tw'⟩ := exists_exp_eq_one_add_tendsto p2 ((ℓ ε).2 * (ℓ a).2⁻¹)
      refine Lc.mem_of_tendsto (tw.prodMk_nhds tw') ((ev.and (hw.and hw')).mono fun j ⟨hj, q, q'⟩ => L.smul_mem _ (x := (w j, w' j)) ?_)
      obtain ⟨m, u, ku, r⟩ := hκ _ q.1 (by simp only [q.2, padicAbsGalois_smul_def, map_add, map_mul, map_one, map_pow, map_natCast, map_inv₀, ℓ, fx f1])
      obtain ⟨m', u', ku', r'⟩ := hκ' _ q'.1 (by simp only [q'.2, padicAbsGalois_smul_def, map_add, map_mul, map_one, map_pow, map_natCast, map_inv₀, ℓ, fx f2])
      obtain ⟨s, ks, -⟩ := (K ζ z g.1 _).1 f h.2.1 (fx f1 a)
      obtain ⟨s', ks', -⟩ := (K ζ' z' g.2 _).1 f' h.2.2 (fx f2 a)
      have e1 := H g hg a h.1.le s s' ks ks'
      have e2 := H g hg _ hj.1.le (s + u) (s' + u') (by
        convert ((K ζ z g.1 _).2 s u ks).1 _ ku using 1
        rw [q.2]; refine (congrArg Prod.fst (bl j)).trans ?_; have := h.2.1; simp; field_simp) (by
        convert ((K ζ' z' g.2 _).2 s' u' ks').1 _ ku' using 1
        rw [q'.2]; refine (congrArg Prod.snd (bl j)).trans ?_; have := h.2.2; simp; field_simp)
      refine ⟨(⟨_, m⟩, ⟨_, m'⟩), r.trans (Eq.trans ?_ (congrArg ((c.1 : ℚ_[p]) * ·) r'.symm)), rfl⟩
      exact congrArg Subtype.val (show u = c * u' by linear_combination e2 - e1)
    have AL : (v, v') ∈ L := closure_minimal (s := ((Algebra.adjoin ℚ (Set.range ℓ) : Subalgebra ℚ (ℂ_[p] × ℂ_[p])) : Set (ℂ_[p] × ℂ_[p]))) (fun y hy => Submodule.span_le.2 (fun y hy => by
      obtain ⟨s, hs, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
      obtain ⟨s, rfl⟩ := (Set.range_list_map ℓ).ge hs
      simpa [lβ] using al s β β ⟨by simp, by simp [lβ], by simp [lβ]⟩) ((Algebra.adjoin_eq_span ℚ _).le hy)) Lc m
    obtain ⟨⟨⟨y, hy⟩, y', hy'⟩, r, eq⟩ := AL
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨_, u, ku, q⟩ := hκ _ n e
    obtain ⟨_, u', ku', q'⟩ := hκ' _ n' e'
    have uu : u = c * u' := Subtype.ext (q.symm.trans (r.trans (congrArg ((c.1 : ℚ_[p]) * ·) q')))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rwa [← c.mul_right_eq_zero.1 (uu.symm.trans (((K ζ z g.1 _).1 f ku.1 e).unique ku h))]
    · rwa [uu, ((K ζ' z' g.2 _).1 f' ku'.1 e').unique ku' h, mul_zero] at ku
  have one {ζ : ℕ → Qb p} {σ : padicAbsGaloisGroup p} (z : IsCompatibleRootsOfUnity₃ p ζ) (f : ∀ m, σ (ζ m) = ζ m) : σ • exp (0 : ℂ_[p]) = exp 0 ∧ HasKummerExponent ζ σ (exp 0) (0 : ℤ_[p]) := by
    rw [exp_zero]
    obtain ⟨a, h, -⟩ := (K ζ z σ 1).1 f one_ne_zero (map_one (galoisExtendCompletion σ))
    exact ⟨map_one (galoisExtendCompletion σ), PadicInt.ext_of_toZModPow.1 (fun m => (toZModPow_eq_zero_of_hasKummerExponent_of_smul_eq z h (one_pow _) (map_one (galoisExtendCompletion σ))).trans (map_zero _).symm) ▸ h⟩
  obtain ⟨τ, h⟩ := exists_galois_smul_fst_eq_snd_of_norm_eq A Ac fun y hy => le_antisymm (not_lt.1 fun l => by
    obtain ⟨_, ⟨g, hg, rfl⟩, u, m, n, ne⟩ := nd'.2
    obtain ⟨v, mv, nv, rfl, e⟩ := exists_log_mem_Ec p2 (nd'.1 _ ⟨g, hg, rfl⟩).2 m n
    have o := one z (nd.1 _ ⟨g, hg, rfl⟩).1
    exact ne ((key g hg 0 v (prod_zero_mem_closed_subalgebra_of_norm_snd_lt (A.comap ((AlgHom.snd ℚ _ _).prod (AlgHom.fst ℚ _ _))) (Ac.preimage continuous_swap) mx (z := y.swap) hy l v mv) (by simp) nv o.1 e).1 o.2)) (not_lt.1 fun l => by
    obtain ⟨_, ⟨g, hg, rfl⟩, u, m, n, ne⟩ := nd.2
    obtain ⟨v, mv, nv, rfl, e⟩ := exists_log_mem_Ec p2 (nd.1 _ ⟨g, hg, rfl⟩).2 m n
    have o := one z' (nd'.1 _ ⟨g, hg, rfl⟩).1
    exact ne ((key g hg v 0 (prod_zero_mem_closed_subalgebra_of_norm_snd_lt A Ac mx hy l v mv) nv (by simp) e o.1).2 o.2))
  exact ⟨τ, fun i => h _ (mx i)⟩
end ProPGrothendieck.CurvesOverTowers
