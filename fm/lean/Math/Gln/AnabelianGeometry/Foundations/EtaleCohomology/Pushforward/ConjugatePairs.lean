import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.RealTraces
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardConjugate
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ RealPushforwardRoots RealPushforwardPurity RealPushforwardTrace
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A] {Λ : Subring (PadicAlgCl l)}
variable (l) in
def TotallyRealSumPairs : AddSubgroup (PadicAlgCl l × PadicAlgCl l) where
  carrier := {x | IsAlgebraic ℚ x.1 ∧ ∀ io : PadicAlgCl l →+* ℂ, (io (x.1 + x.2)).im = 0}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun io => by
    have h1 := ha.2 io; have h2 := hb.2 io
    simp at h1 h2 ⊢; linarith⟩
  zero_mem' := ⟨isAlgebraic_zero, by simp⟩
  neg_mem' := fun {a} ha => ⟨ha.1.neg, fun io => by
    have h1 := ha.2 io
    simp at h1 ⊢; linarith⟩
theorem trace_trace_inv_mem_conjugatePairs {d : ℕ} (M : GL (Fin d) (PadicAlgCl l)) (h : ∀ io : PadicAlgCl l →+* ℂ, ∀ x ∈ M.val.charpoly.roots, ‖io x‖ = 1) : (M.val.trace, M⁻¹.val.trace) ∈ TotallyRealSumPairs l := by
  rw [trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, roots_inv]
  generalize M.val.charpoly.roots = B at h
  induction B using Multiset.induction_on with
  | empty => exact zero_mem _
  | cons x B ih =>
    have h1 : (x, x⁻¹) ∈ TotallyRealSumPairs l := ⟨alg_abs fun io => h io x (by simp), fun io => by
      rw [map_add, map_inv₀, Complex.inv_eq_conj (h io x (by simp))]; simp⟩
    simpa using add_mem h1 (ih fun io y hy => h io y (by simp [hy]))
theorem trace_dual_trace_mem_conjugatePairs (hp : Pts) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {R : LadicGaloisSystem l A} (hu : R.Unr kb ka a) (hR : ∀ io, R.Pure kb ka a io 0) {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) :
    (R.tr n z, (du R).tr n z) ∈ TotallyRealSumPairs l := by
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
  rw [tr_eq hp hb h hu hz.1 hg, tr_eq hp hb h (unr_du hu) hz.1 hg, dual_trace_eq_trace_inv, map_inv _ g⁻¹]
  exact trace_trace_inv_mem_conjugatePairs _ fun io => (pure_iff hp hb h hu).1 (hR io) n hn z hz.1 g hg
theorem fin (hp : Pts) (hb : Base ka kb l) [Algebra.FiniteType ka A] (a : A) {n} (hn : 1 ≤ n) : (RationalPointsOfBasicOpen ka kb a n).Finite := by
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := ka) (S := A))
  obtain ⟨C, h⟩ := (hp ka kb l A hb inferInstance).2.1 d hd
  exact (h n hn).1.subset fun z hz => ⟨by simp, hz.2⟩
theorem dual_simple {R : LadicGaloisSystem l A} (h : R.Simple) : (du R).Simple := ⟨h.1, by
  have := congrArg (Submodule.map (transposeLinearEquiv (Fin R.d) (Fin R.d) (PadicAlgCl l) (PadicAlgCl l)).toLinearMap) h.2
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at this
  refine eq_top_iff.2 (this.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨g⁻¹, rfl⟩⟩
theorem mem_cofix {R : LadicGaloisSystem l A} {H v} : v ∈ R.cofix H ↔ ∀ g ∈ H, v ᵥ* (R.ρ g).val = v := by simp [LadicGaloisSystem.cofix]
theorem cofix_bot {R : LadicGaloisSystem l A} (h : R.Simple) (H : Subgroup (FractionFieldGaloisGroup A)) [hH : H.Normal] (hn : ¬ ∀ g ∈ H, R.ρ g = 1) : R.cofix H = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  by_contra h0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h0 : v ≠ 0)
  have h1 : ∀ M ∈ Submodule.span (PadicAlgCl l) (Set.range fun g => (R.ρ g).val), v ᵥ* M ∈ R.cofix H := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      refine mem_cofix.2 fun n hn => ?_
      conv_rhs => rw [← mem_cofix.1 hv _ (hH.conj_mem _ hn g)]
      simp only [vecMul_vecMul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]
    | zero => simp
    | add x y _ _ hx hy => rw [vecMul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [vecMul_smul]; exact Submodule.smul_mem _ _ hx
  refine hn fun g hg => Units.ext ?_
  ext s t
  have := congrFun (mem_cofix.1 (h1 (single j s (v j)⁻¹) (by rw [h.2]; trivial)) g hg) t
  have e : v ᵥ* single j s (v j)⁻¹ = Pi.single s 1 := by
    ext k; simp [vecMul, dotProduct, Matrix.single, Pi.single_apply, ite_and, mul_inv_cancel₀ hj, eq_comm]
  rw [e] at this
  simpa [Pi.single_apply, one_apply, eq_comm] using this
theorem trace_vecMulLinear {K : Type} [Field K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K) : LinearMap.trace K _ M.vecMulLinear = M.trace := by
  rw [← trace_transpose, ← Matrix.trace_toLin'_eq]; congr 1; ext i j; simp
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ka B] [Algebra A B] [IsScalarTower ka A B]
theorem p1 (hp : Pts) (h1 : PushforwardRelDimOne) {b : B} {R : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} (h : PushforwardHypotheses ka kb b R e) (hs : R.Simple) (r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A) (hr : ∀ g x, g (e x) = e (r g x)) :
    ∃ (a : A) (R1 R2 : LadicGaloisSystem l A), Nice ka A a ∧ R1.Unr kb ka a ∧ R2.Unr kb ka a ∧
    (∀ n, 1 ≤ n → ∀ u ∈ RationalPointsOfBasicOpen ka kb a n, ∑ᶠ z ∈ {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, z (algebraMap A B x) = u x}, R.tr n z = R2.tr n u - R1.tr n u) ∧
    ∀ u : A →ₐ[ka] kb, u a ≠ 0 → (∃ z : B →ₐ[ka] kb, z b ≠ 0 ∧ ∀ x, z (algebraMap A B x) = u x) ∧ ∀ n g, Frb u n (r g) →
      R2.tr n u = if ∀ g ∈ r.ker, R.ρ g = 1 then Nat.card ka ^ n • (R.ρ g⁻¹).val.trace else 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h
  obtain ⟨a, R1, R2, a1, a2, a3, ⟨i, cy, c1, c2⟩, a4, a5⟩ := h1 ka kb l A B b R e f1 f2 f3 f4 f5 f6 f7
  have hk : {g : FractionFieldGaloisGroup B | ∀ x, g (e x) = e x} = r.ker := by
    ext g; simp [hr, AlgEquiv.ext_iff, e.injective.eq_iff]
  refine ⟨a, R1, R2, a1, a2, a3, fun n hn u hu => ?_, fun u hu => ⟨?_, fun n g hg => ?_⟩⟩
  · simpa only [Set.mem_setOf_eq, RationalPointsOfBasicOpen, and_assoc, LadicGaloisSystem.tr] using a4 n hn u hu.1 hu.2
  · obtain ⟨Q, -, q1, q2, -⟩ := a5 u hu
    by_contra hn
    exact q1 ((q2 b).2 fun z hz hz' => (hn ⟨z, hz, hz'⟩).elim)
  rw [tr_eq hp f1 a1 a3 hu hg]
  split_ifs with ht
  · have hT : R.cofix {g : FractionFieldGaloisGroup B | ∀ x, g (e x) = e x} = ⊤ := eq_top_iff.2 fun v _ => mem_cofix.2 fun g hg => by rw [ht g (hk ▸ hg :)]; simp
    let j := i.trans (LinearEquiv.ofTop _ hT)
    have : (R.ρ g⁻¹).val.vecMulLinear = j.conj ((cy (r g⁻¹)).val • (R2.ρ (r g⁻¹)).val.vecMulLinear) := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨v, rfl⟩ := j.surjective v
      simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.smul_apply, map_smul]
      exact (c2 _ _ (hr g⁻¹) v).symm
    rw [← trace_vecMulLinear (R.ρ g⁻¹).val, this, LinearMap.trace_conj', map_smul, trace_vecMulLinear, map_inv r, nsmul_eq_mul, Nat.cast_pow, ← c1 n u _ hg, map_inv cy]
    simp
  · have hT : R.cofix {g : FractionFieldGaloisGroup B | ∀ x, g (e x) = e x} = ⊥ := by rw [hk]; exact cofix_bot hs _ ht
    have := i.finrank_eq
    rw [hT, finrank_bot, Module.finrank_fin_fun] at this
    have : IsEmpty (Fin R2.d) := by rw [this]; infer_instance
    simp [trace]
theorem push1 (hp : Pts) (hl : Lin) (hn : Nrm) (hre : Real) (hr : Rst) (h1 : PushforwardRelDimOne) {b : B} {R : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} (h : PushforwardHypotheses ka kb b R e) (hR : R.IsNormalizedPureSystem ka kb b)
    (hi : Function.Injective (algebraMap A B)) :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n (u : A →ₐ[ka] kb) => ∑ᶠ z ∈ {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, z (algebraMap A B x) = u x}, R.tr n z := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := id h
  have := f3.2.1
  have := f1.1
  obtain ⟨r, -, r1, r2, -⟩ := (hr ka kb A B (IsScalarTower.toAlgHom ka A B) hi).2 e f4
  obtain ⟨a, R1, R2, a1, a2, a3, a4, a5⟩ := p1 hp h1 h hR.1 r r1
  obtain ⟨a', R1', R2', b1, b2, b3, b4, b5⟩ := p1 hp h1 (R := du R) ⟨f1, f2, f3, f4, f5, f6, unr_du f7⟩ (dual_simple hR.1) r r1
  have d1 := dvd_mul_right a a'
  have d2 := dvd_mul_left a' a
  have hN := nice a1 d1 (mul_ne_zero a1.1 b1.1)
  have c2 : ∀ n, 1 ≤ n → ∀ u ∈ RationalPointsOfBasicOpen ka kb (a * a') n, (R2.tr n u, R2'.tr n u) ∈ TotallyRealSumPairs l := fun n hn u hu => by
    obtain ⟨g0, hg⟩ := exists_Frb_of_mem_PQ hp f1 hN hu
    obtain ⟨g, hg'⟩ := f6 g0
    obtain rfl : r g = g0 := AlgEquiv.ext fun x => e.injective ((r1 g x).symm.trans (hg' x))
    obtain ⟨⟨z, hz, hzu⟩, a5⟩ := a5 u (ne_of d1 hu.1)
    rw [a5 n g hg, (b5 u (ne_of d2 hu.1)).2 n g hg]
    simp only [dual_apply_eq_one_iff]
    split_ifs with ht
    swap
    · exact zero_mem _
    rw [dual_trace_eq_trace_inv, map_inv _ g⁻¹]
    refine nsmul_mem (trace_trace_inv_mem_conjugatePairs _ fun io x hx => ?_) (Nat.card ka ^ n)
    obtain ⟨m, hm, hzm⟩ := ex_rat f1 z
    obtain ⟨g', hg'⟩ := exists_Frb_of_mem_PQ hp f1 f3 (z := z) ⟨hz, mul_comm m n ▸ rat_mul hzm n⟩
    have e1 : z.comp (IsScalarTower.toAlgHom ka A B) = u := AlgHom.ext hzu
    have := roots_of (R.ρ g'⁻¹) _ (nz (R.ρ g⁻¹ ^ m)) fun k _ => by
      have h1 := a5 _ _ (e1 ▸ ((r2 _).2 _).2 z (frobenius_pow₂ hg' k))
      rw [a5 _ ((g ^ m) ^ k) (by rw [map_pow, map_pow]; exact frobenius_pow₂ (frobenius_pow₂ hg m) k), if_pos ht, if_pos ht, nsmul_eq_mul, nsmul_eq_mul] at h1
      rw [← tr_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, ← map_pow, inv_pow, inv_pow, inv_pow]
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ Nat.card_pos.ne')) h1).symm
    have := (pure_iff hp f1 f3 f7).1 (hR.2.2.2 io) _ (Nat.mul_pos hn hm) z hz g' hg' (x ^ m) (by
      rw [this, Units.val_pow_eq_pow_val, roots_pow]; exact Multiset.mem_map_of_mem (· ^ m) hx)
    rw [map_pow, norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  have c1 : ∀ n, 1 ≤ n → ∀ u ∈ RationalPointsOfBasicOpen ka kb (a * a') n, (R1.tr n u, R1'.tr n u) ∈ TotallyRealSumPairs l := fun n hn u hu => by
    have hf : {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, z (algebraMap A B x) = u x}.Finite := (fin hp f1 b hn).subset fun z hz => hz.1
    have e1 := a4 n hn u ⟨ne_of d1 hu.1, hu.2⟩
    have e2 := b4 n hn u ⟨ne_of d2 hu.1, hu.2⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at e1 e2
    have := sub_mem (c2 n hn u hu) (sum_mem (t := hf.toFinset) fun z hz => trace_dual_trace_mem_conjugatePairs hp f1 f3 f7 hR.2.2.2 hn (hf.mem_toFinset.1 hz).1)
    rw [← prod_mk_sum, e1, e2] at this
    simpa using this
  refine RealPushforwardPurity.congr (add (real hp hl hn hre f1 hN (unr_mono d1 a3) (unr_mono d2 b3) (fun io n hn z hz => (c2 n hn z hz).2 io) fun n hn z hz => (c2 n hn z hz).1)
    (smul (real hp hl hn hre f1 hN (unr_mono d1 a2) (unr_mono d2 b2) (fun io n hn z hz => (c1 n hn z hz).2 io) fun n hn z hz => (c1 n hn z hz).1) (-1) one_ne_zero
      isAlgebraic_one)) a1.1 fun n hn u hu => ?_
  rw [a4 n hn u hu]; simp [sub_eq_add_neg]
theorem push0 (hp : Pts) (hl : Lin) (hn : Nrm) (hre : Real) (h0 : PushforwardRelDimZero) (hb : Base ka kb l) [Algebra.FiniteType ka A] {b : B} (h : Nice ka B b) {R : LadicGaloisSystem l B} (hR : R.IsNormalizedPureSystem ka kb b)
    (hi : Function.Injective (algebraMap A B)) (ha : Algebra.IsAlgebraic A B) :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n (u : A →ₐ[ka] kb) => ∑ᶠ z ∈ {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, z (algebraMap A B x) = u x}, R.tr n z := by
  obtain ⟨a, R', a1, a2, a3, a4⟩ := h0 ka kb l A B b R hb inferInstance h hi ha hR.2.2.1
  have c := fun n hn z hz => trace_dual_trace_mem_conjugatePairs hp hb a1 a2 (fun io => a3 io 0 (hR.2.2.2 io)) (n := n) hn (z := z) hz
  exact RealPushforwardPurity.congr (real hp hl hn hre hb a1 a2 (unr_du a2) (fun io n hn z hz => (c n hn z hz).2 io) fun n hn z hz => (c n hn z hz).1) a1.1 a4
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardConjugate
