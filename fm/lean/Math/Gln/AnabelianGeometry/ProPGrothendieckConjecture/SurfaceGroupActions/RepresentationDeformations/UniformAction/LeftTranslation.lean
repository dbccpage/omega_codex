import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open Matrix
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem exists_projection_norm_le {n : Type} [Fintype n] (m : ℕ) : ∀ W : Submodule K (n → K), Module.finrank K W = m →
    ∃ π : (n → K) →ₗ[K] (n → K), (∀ x, π x ∈ W) ∧ (∀ x ∈ W, π x = x) ∧ ∀ x, ‖π x‖ ≤ ‖x‖ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro W hW
  by_cases h0 : W = ⊥
  · refine ⟨0, fun x => W.zero_mem, fun x hx => ?_, fun x => by simp⟩
    rw [h0] at hx; simpa using ((Submodule.mem_bot K).1 hx).symm
  obtain ⟨w0, hw0, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have : Nonempty n := by
    by_contra h
    exact hne (funext fun i => (h ⟨i⟩).elim)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w0 i‖
  have hi0 : w0 i ≠ 0 := fun h => hne (funext fun k => by
    have := hi k
    rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 this)
  set w : n → K := (w0 i)⁻¹ • w0 with hw
  have hwW : w ∈ W := W.smul_mem _ hw0
  have hwi : w i = 1 := by simp [hw, hi0]
  have hwn : ‖w‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    rw [hw, Pi.smul_apply, norm_smul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hi k) (norm_nonneg _)
  let W' : Submodule K (n → K) := W ⊓ LinearMap.ker (LinearMap.proj i)
  have hlt : W' < W := lt_of_le_of_ne inf_le_left fun h => by
    have : w ∈ W' := h ▸ hwW
    have := this.2
    simp [hwi] at this
  obtain ⟨π, h1, h2, h3⟩ := ih _ (hW ▸ Submodule.finrank_lt_finrank_of_lt hlt) W' rfl
  let a : (n → K) →ₗ[K] (n → K) := (LinearMap.proj i : (n → K) →ₗ[K] K).smulRight w
  have ha : ∀ x, a x = x i • w := fun x => rfl
  have han : ∀ x, ‖a x‖ ≤ ‖x‖ := fun x => by
    rw [ha, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hwn).trans (norm_le_pi_norm x i)
  refine ⟨a + π ∘ₗ (LinearMap.id - a), fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · exact W.add_mem (W.smul_mem _ hwW) (h1 _).1
  · have : x - a x ∈ W' := ⟨W.sub_mem hx (W.smul_mem _ hwW), by simp [ha, hwi]⟩
    show a x + π (x - a x) = x
    rw [h2 _ this]; abel
  · show ‖a x + π (x - a x)‖ ≤ ‖x‖
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (han x) ((h3 _).trans ?_))
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (by rw [norm_neg]; exact han x))

omit [IsUltrametricDist K] in
theorem trace_eq_add_of_exact₂ {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W] (i : U →ₗ[K] V) (d : V →ₗ[K] W)
    (hi : Function.Injective i) (hd : Function.Surjective d) (h : ∀ x, x ∈ i.range ↔ d x = 0)
    (a : U →ₗ[K] U) (b : V →ₗ[K] V) (c : W →ₗ[K] W) (hab : ∀ x, b (i x) = i (a x)) (hbc : ∀ x, d (b x) = c (d x)) :
    LinearMap.trace K V b = LinearMap.trace K U a + LinearMap.trace K W c := by
  obtain ⟨l, hl⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨s, hs⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hd)
  have hl' : ∀ x, l (i x) = x := fun x => LinearMap.congr_fun hl x
  have hs' : ∀ x, d (s x) = x := fun x => LinearMap.congr_fun hs x
  have hdi : ∀ x, d (i x) = 0 := fun x => (h _).1 ⟨x, rfl⟩
  let l' : V →ₗ[K] U := l ∘ₗ (LinearMap.id - s ∘ₗ d)
  have e : b = (b ∘ₗ i) ∘ₗ l' + (b ∘ₗ s) ∘ₗ d := by
    ext x
    obtain ⟨y, hy⟩ := (h (x - s (d x))).2 (by simp [hs'])
    show b x = b (i (l (x - s (d x)))) + b (s (d x))
    rw [← hy, hl', hy, ← map_add, sub_add_cancel]
  have e1 : l' ∘ₗ (b ∘ₗ i) = a := by
    ext x
    show l (b (i x) - s (d (b (i x)))) = a x
    rw [hab, hdi, map_zero, sub_zero, hl']
  have e2 : d ∘ₗ (b ∘ₗ s) = c := by
    ext x
    show d (b (s x)) = c x
    rw [hbc, hs']
  rw [e, map_add, LinearMap.trace_comp_comm' l', LinearMap.trace_comp_comm' d, e1, e2]

variable {F J : Type} [Group F] [Fintype F] [Fintype J]
variable (K J) in
def leftTranslationMap (q : F) : (F × J → K) →ₗ[K] (F × J → K) := LinearMap.funLeft K K fun y => (q⁻¹ * y.1, y.2)
omit [IsUltrametricDist K] [Fintype F] [Fintype J] in
theorem leftTranslationMap_apply (q : F) (c : F × J → K) (x k) : leftTranslationMap K J q c (x, k) = c (q⁻¹ * x, k) := rfl
omit [IsUltrametricDist K] in
theorem leftTranslationMap_norm (q : F) (c : F × J → K) : ‖leftTranslationMap K J q c‖ ≤ ‖c‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm c _

theorem exists_equivariant_extension_norm_le {U : Type} [AddCommGroup U] [Module K U] (i t : U →ₗ[K] (F × J → K)) (ρ : F → U → U) (B : ℝ) (hB : 0 ≤ B)
    (hi : ∀ q u, i (ρ q u) = leftTranslationMap K J q (i u)) (ht : ∀ q u, t (ρ q u) = leftTranslationMap K J q (t u)) (hn : ∀ u, ‖t u‖ ≤ B * ‖i u‖) :
    ∃ e : (F × J → K) →ₗ[K] (F × J → K), (∀ u, e (i u) = t u) ∧ (∀ q c, e (leftTranslationMap K J q c) = leftTranslationMap K J q (e c)) ∧ ∀ c, ‖e c‖ ≤ B * ‖c‖ := by
  obtain ⟨π, h1, h2, h3⟩ := exists_projection_norm_le _ i.range rfl
  obtain ⟨s, hs⟩ := i.rangeRestrict.exists_rightInverse_of_surjective i.range_rangeRestrict
  let σ : (F × J → K) →ₗ[K] U := s ∘ₗ π.codRestrict _ h1
  have hσ : ∀ c, i (σ c) = π c := fun c => congrArg Subtype.val (LinearMap.congr_fun hs (π.codRestrict _ h1 c))
  have hg : ∀ u, t (σ (i u)) = t u := fun u => by
    have := hn (σ (i u) - u)
    rw [map_sub i, hσ, h2 _ ⟨u, rfl⟩, sub_self, norm_zero, mul_zero, norm_le_zero_iff, map_sub] at this
    exact sub_eq_zero.1 this
  refine ⟨LinearMap.pi fun y => LinearMap.proj (1, y.2) ∘ₗ t ∘ₗ σ ∘ₗ leftTranslationMap K J y.1⁻¹, fun u => ?_, fun q c => ?_, fun c => ?_⟩
  · funext ⟨x, k⟩
    show t (σ (leftTranslationMap K J x⁻¹ (i u))) (1, k) = _
    rw [← hi, hg, ht, leftTranslationMap_apply]; simp
  · funext ⟨x, k⟩
    show t (σ (leftTranslationMap K J x⁻¹ (leftTranslationMap K J q c))) (1, k) = t (σ (leftTranslationMap K J (q⁻¹ * x)⁻¹ c)) (1, k)
    refine congrArg (fun z => t (σ z) (1, k)) ?_
    funext ⟨y, l⟩
    simp [leftTranslationMap_apply, mul_assoc]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨x, k⟩ => ?_
    show ‖t (σ (leftTranslationMap K J x⁻¹ c)) (1, k)‖ ≤ _
    refine (norm_le_pi_norm _ _).trans ((hn _).trans (mul_le_mul_of_nonneg_left ?_ hB))
    rw [hσ]
    exact (h3 _).trans (leftTranslationMap_norm _ _)

theorem norm_trace_le_card_mul_of_equivariant (Z : Subgroup F) (e : (F × J → K) →ₗ[K] (F × J → K)) (B : ℝ) (hB : 0 ≤ B)
    (he : ∀ z ∈ Z, ∀ c, e (leftTranslationMap K J z c) = leftTranslationMap K J z (e c)) (hn : ∀ c, ‖e c‖ ≤ B * ‖c‖) :
    ‖LinearMap.trace K _ e‖ ≤ ‖(Nat.card Z : K)‖ * B := by
  classical
  let g : F → K := fun x => ∑ k, e (Pi.single (x, k) 1) (x, k)
  have h1 : LinearMap.trace K _ e = ∑ x, g x := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K _), Matrix.trace, Fintype.sum_prod_type]
    simp [g, LinearMap.toMatrix'_apply]
  have h2 : ∀ z ∈ Z, ∀ x, g (z * x) = g x := fun z hz x => Finset.sum_congr rfl fun k _ => by
    have : (Pi.single (z * x, k) 1 : F × J → K) = leftTranslationMap K J z (Pi.single (x, k) 1) := by
      funext ⟨y, l⟩
      simp [leftTranslationMap_apply, Pi.single_apply, inv_mul_eq_iff_eq_mul]
    rw [this, he z hz, leftTranslationMap_apply, inv_mul_cancel_left]
  have h3 : ∀ x, ‖g x‖ ≤ B := fun x => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun k _ => by
    refine (norm_le_pi_norm _ _).trans ((hn _).trans ?_)
    rw [Pi.norm_single, norm_one, mul_one]
  obtain ⟨S, hS, -⟩ := Subgroup.exists_isComplement_right Z 1
  have h4 : ∑ x, g x = (Nat.card Z : K) * ∑ s : S, g s := by
    rw [← Function.Bijective.sum_comp hS g, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun (z : (Z : Set F)) _ => Finset.sum_congr rfl fun (s : S) _ => h2 z z.2 s]
    simp
  rw [h1, h4, norm_mul]
  exact mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun s _ => h3 s) (norm_nonneg _)

theorem norm_trace_leftTranslationMap_comp_pow_le (e : (F × J → K) →ₗ[K] (F × J → K)) (B : ℝ) (hB : 0 ≤ B)
    (he : ∀ z c, e (leftTranslationMap K J z c) = leftTranslationMap K J z (e c)) (hn : ∀ c, ‖e c‖ ≤ B * ‖c‖) (q : F) (j : ℕ) :
    ‖LinearMap.trace K _ (leftTranslationMap K J q ∘ₗ e ^ j)‖ ≤ ‖(Nat.card (Subgroup.centralizer {q}) : K)‖ * B ^ j := by
  have h : (∀ z c, (e ^ j) (leftTranslationMap K J z c) = leftTranslationMap K J z ((e ^ j) c)) ∧ ∀ c, ‖(e ^ j) c‖ ≤ B ^ j * ‖c‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine ⟨fun z c => ?_, fun c => ?_⟩
      · rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih.1, he]
      · rw [pow_succ', pow_succ', Module.End.mul_apply, mul_assoc]
        exact (hn _).trans (mul_le_mul_of_nonneg_left (ih.2 c) hB)
  refine norm_trace_le_card_mul_of_equivariant _ _ _ (by positivity) (fun z hz c => ?_) fun c => (leftTranslationMap_norm _ _).trans (h.2 c)
  have hz' : z * q = q * z := Subgroup.mem_centralizer_singleton_iff.1 hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h.1]
  funext ⟨x, k⟩
  simp only [leftTranslationMap_apply, ← mul_assoc, ← _root_.mul_inv_rev, hz']

variable (K) in
def translatedCochainDifferential (u v : J → F) : (F × J → K) →ₗ[K] (F × Unit → K) :=
  LinearMap.pi fun y => ∑ k, ((LinearMap.proj (y.1 * u k, k) : (F × J → K) →ₗ[K] K) - (LinearMap.proj (y.1 * v k, k) : (F × J → K) →ₗ[K] K))
omit [IsUltrametricDist K] [Fintype F] in
theorem translatedCochainDifferential_apply (u v : J → F) (c : F × J → K) (y) : translatedCochainDifferential K u v c y = ∑ k, (c (y.1 * u k, k) - c (y.1 * v k, k)) := by
  simp [translatedCochainDifferential]
theorem translatedCochainDifferential_norm (u v : J → F) (c : F × J → K) : ‖translatedCochainDifferential K u v c‖ ≤ ‖c‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun y => ?_
  rw [translatedCochainDifferential_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_le_pi_norm c _) (by rw [norm_neg]; exact norm_le_pi_norm c _))
omit [IsUltrametricDist K] [Fintype F] in
theorem cochainDifferential_two_leftTranslationMap (u v : J → F) (q : F) (c : F × J → K) : translatedCochainDifferential K u v (leftTranslationMap K J q c) = leftTranslationMap K Unit q (translatedCochainDifferential K u v c) := by
  funext ⟨x, k⟩
  simp [translatedCochainDifferential_apply, leftTranslationMap_apply, mul_assoc]
omit [IsUltrametricDist K] in
theorem translatedCochainDifferential_sum (u v : J → F) (c : F × J → K) : ∑ x, translatedCochainDifferential K u v c (x, ()) = 0 := by
  simp only [translatedCochainDifferential_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.mulRight (u k)) fun x => c (x, k)).trans (Equiv.sum_comp (Equiv.mulRight (v k)) fun x => c (x, k)).symm

theorem exists_cochainDifferential_eq_norm_le (u v : J → F) (h : Subgroup.closure (Set.range fun k => u k * (v k)⁻¹) = ⊤) (a : F × Unit → K) (ha : ∑ x, a (x, ()) = 0) :
    ∃ c, ‖c‖ ≤ ‖a‖ ∧ translatedCochainDifferential K u v c = a := by
  classical
  have H : ∀ w : F, ∀ x : F, ∃ c, ‖c‖ ≤ 1 ∧ translatedCochainDifferential K u v c = Pi.single (x, ()) 1 - Pi.single (x * w, ()) 1 := fun w => by
    have hw : w ∈ Subgroup.closure (Set.range fun k => u k * (v k)⁻¹) := h ▸ Subgroup.mem_top w
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      refine fun x => ⟨Pi.single (x * u k, k) 1, by rw [Pi.norm_single, norm_one], ?_⟩
      funext ⟨y, o⟩
      rw [translatedCochainDifferential_apply, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
      simp [Pi.single_apply, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    | one => exact fun x => ⟨0, by simp, by simp⟩
    | mul w w' _ _ h1 h2 =>
      intro x
      obtain ⟨c, hc, e⟩ := h1 x
      obtain ⟨c', hc', e'⟩ := h2 (x * w)
      refine ⟨c + c', (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc hc'), ?_⟩
      rw [map_add, e, e', mul_assoc]; abel
    | inv w _ h1 =>
      intro x
      obtain ⟨c, hc, e⟩ := h1 (x * w⁻¹)
      refine ⟨-c, by rwa [norm_neg], ?_⟩
      rw [map_neg, e, inv_mul_cancel_right]; abel
  choose c hc e using fun w => H w 1
  refine ⟨∑ w, (-a (w, ())) • c w, IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun w _ => ?_, ?_⟩
  · rw [norm_smul, norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hc w)).trans (norm_le_pi_norm a _)
  · simp only [map_sum, map_smul, e, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.sum_neg_distrib, ha]
    funext ⟨y, o⟩
    simp [Finset.sum_apply, Pi.single_apply]

theorem hs_holds : HS := by
  intro p _ F I ι _ _ _ _ _ u v r θ i B hc hi hr hq hθ hB hn
  classical
  set d := translatedCochainDifferential ℂ_[p] u v with hd
  have hr' : ∀ c, c ∈ i.range ↔ d c = 0 := fun c => by
    rw [hr]
    exact ⟨fun h => funext fun y => (translatedCochainDifferential_apply u v c y).trans (h y.1), fun h x => (translatedCochainDifferential_apply u v c (x, ())).symm.trans (congrFun h _)⟩
  have hq' : ∀ q w, i (r q *ᵥ w) = leftTranslationMap ℂ_[p] I q (i w) := fun q w => funext fun y => hq q w y.1 y.2
  obtain ⟨e1, a1, b1, c1⟩ := exists_equivariant_extension_norm_le i (i ∘ₗ toLin' θ) (fun q w => r q *ᵥ w) B hB hq'
    (fun q w => by
      show i (θ *ᵥ (r q *ᵥ w)) = leftTranslationMap ℂ_[p] I q (i (θ *ᵥ w))
      rw [← hq', mulVec_mulVec, mulVec_mulVec, (hθ q).eq]) hn
  obtain ⟨e2, a2, b2, c2⟩ := exists_equivariant_extension_norm_le d (d ∘ₗ e1) (fun q c => leftTranslationMap ℂ_[p] I q c) B hB (cochainDifferential_two_leftTranslationMap u v)
    (fun q c => by
      show d (e1 _) = leftTranslationMap ℂ_[p] Unit q (d (e1 c))
      rw [b1, cochainDifferential_two_leftTranslationMap]) fun c => by
      obtain ⟨c', h1, h2⟩ := exists_cochainDifferential_eq_norm_le u v hc (d c) (translatedCochainDifferential_sum u v c)
      obtain ⟨w, hw⟩ := (hr' (c - c')).2 (by rw [map_sub, sub_eq_zero]; exact h2.symm)
      have : d (e1 (c - c')) = 0 := by rw [← hw, a1]; exact (hr' _).1 ⟨_, rfl⟩
      rw [map_sub, map_sub, sub_eq_zero] at this
      show ‖d (e1 c)‖ ≤ _
      rw [this]
      exact (translatedCochainDifferential_norm u v _).trans ((c1 _).trans (mul_le_mul_of_nonneg_left h1 hB))
  let s : (F × Unit → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ∑ x, LinearMap.proj (x, ())
  have hs : ∀ a, s a = ∑ x, a (x, ()) := fun a => by simp [s]
  have hsd : ∀ a, a ∈ d.range ↔ s a = 0 := fun a => ⟨by rintro ⟨c, rfl⟩; rw [hs]; exact translatedCochainDifferential_sum u v c,
    fun h => (exists_cochainDifferential_eq_norm_le u v hc a (hs a ▸ h)).imp fun _ h => h.2⟩
  let δ : F × Unit → ℂ_[p] := Pi.single (1, ()) 1
  have hδ : s δ = 1 := by simp [hs, δ, Pi.single_apply]
  have hε : ∀ a, s (e2 a) = s (e2 δ) * s a := fun a => by
    obtain ⟨c, h⟩ := (hsd (a - s a • δ)).2 (by simp [hδ])
    have : s (e2 (a - s a • δ)) = 0 := by rw [← h, a2]; exact (hsd _).1 ⟨_, rfl⟩
    rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero, smul_eq_mul, mul_comm] at this
    exact this
  refine ⟨s (e2 δ), fun q j => ?_⟩
  have H : (∀ w, (e1 ^ j) (i w) = i (θ ^ j *ᵥ w)) ∧ (∀ c, (e2 ^ j) (d c) = d ((e1 ^ j) c)) ∧ ∀ a, s ((e2 ^ j) a) = s (e2 δ) ^ j * s a := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine ⟨fun w => ?_, fun c => ?_, fun a => ?_⟩
      · rw [pow_succ', pow_succ', Module.End.mul_apply, ih.1, a1, ← mulVec_mulVec]; rfl
      · rw [pow_succ', pow_succ', Module.End.mul_apply, ih.2.1, a2]; rfl
      · rw [pow_succ', pow_succ', Module.End.mul_apply, hε, ih.2.2, mul_assoc]
  have hm : ∀ c, (leftTranslationMap ℂ_[p] Unit q ∘ₗ e2 ^ j) (d c) = d ((leftTranslationMap ℂ_[p] I q ∘ₗ e1 ^ j) c) := fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, H.2.1, cochainDifferential_two_leftTranslationMap]
  have hm' : ∀ a ∈ d.range, (leftTranslationMap ℂ_[p] Unit q ∘ₗ e2 ^ j) a ∈ d.range := by
    rintro _ ⟨c, rfl⟩
    exact ⟨_, (hm c).symm⟩
  have t1 := trace_eq_add_of_exact₂ i d.rangeRestrict hi d.surjective_rangeRestrict (fun x => by rw [hr', Subtype.ext_iff]; rfl)
    (toLin' (r q * θ ^ j)) (leftTranslationMap ℂ_[p] I q ∘ₗ e1 ^ j) (LinearMap.restrict _ hm')
    (fun w => by rw [LinearMap.comp_apply, H.1, ← hq', mulVec_mulVec]; rfl) fun c => Subtype.ext (hm c).symm
  have t2 := trace_eq_add_of_exact₂ d.range.subtype s Subtype.val_injective (fun z => ⟨z • δ, by simp [hδ]⟩) (fun x => by rw [Submodule.range_subtype, hsd])
    (LinearMap.restrict _ hm') (leftTranslationMap ℂ_[p] Unit q ∘ₗ e2 ^ j) (s (e2 δ) ^ j • LinearMap.id) (fun _ => rfl) fun a => by
      show s (leftTranslationMap ℂ_[p] Unit q ((e2 ^ j) a)) = s (e2 δ) ^ j * s a
      rw [← H.2.2, hs, hs]
      exact Equiv.sum_comp (Equiv.mulLeft q⁻¹) fun x => (e2 ^ j) a (x, ())
  rw [trace_toLin'_eq] at t1
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one] at t2
  have : (r q * θ ^ j).trace - s (e2 δ) ^ j = LinearMap.trace _ _ (leftTranslationMap ℂ_[p] I q ∘ₗ e1 ^ j) + -LinearMap.trace _ _ (leftTranslationMap ℂ_[p] Unit q ∘ₗ e2 ^ j) := by
    rw [t1, t2]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_trace_leftTranslationMap_comp_pow_le e1 B hB b1 c1 q j) (by rw [norm_neg]; exact norm_trace_leftTranslationMap_comp_pow_le e2 B hB b2 c2 q j))
end ProPGrothendieck.SurfaceGroupOuterActions.C
