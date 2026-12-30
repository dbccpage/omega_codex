import Gln.AnabelianGeometry.PadicSection.Basic.Ultrametric
import Gln.AnabelianGeometry.PadicSection.Index.MattuckDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
open Filter Topology
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]

section Chart
variable {E : Type} [NormedAddCommGroup E] {c : E → G} {n : ℕ} {r : ℝ}

private theorem eventually_forall_norm_le {P : E → Prop} (h : ∀ᶠ a in 𝓝 0, P a) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ a, ‖a‖ ≤ r → P a :=
  (eventually_closedBall_subset h).mono fun _ hr _ ha => hr (mem_closedBall_zero_iff.2 ha)

private theorem eventually_norm_le (hr : 0 < r) : ∀ᶠ a : E in 𝓝 0, ‖a‖ ≤ r :=
  tendsto_norm_zero.eventually_le_const hr

variable (p) in
private structure IsSmallBall (c : E → G) (n : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  injective : ∀ a b, ‖a‖ ≤ r → ‖b‖ ≤ r → c a = c b → a = b
  add : ∀ a b, ‖a‖ ≤ r → ‖b‖ ≤ r → ∃ d, c (a + d) = c a + c b ∧ ‖d‖ ≤ ‖b‖
  nsmul : ∀ a, ‖a‖ ≤ r → ∃ b, c b = n • c a ∧ ‖b‖ = ‖(n : ℚ_[p])‖ * ‖a‖

private theorem IsSmallBall.pow_nsmul (h : IsSmallBall p c n r) {a : E} (ha : ‖a‖ ≤ r) (m : ℕ) :
    ∃ b, c b = n ^ m • c a ∧ ‖b‖ ≤ r ∧ ‖b‖ = ‖(n : ℚ_[p])‖ ^ m * ‖a‖ := by
  induction m with
  | zero => exact ⟨a, by simp, ha, by simp⟩
  | succ m ih =>
    obtain ⟨b, h1, h2, h3⟩ := ih
    obtain ⟨d, h4, h5⟩ := h.nsmul b h2
    refine ⟨d, by rw [h4, h1, pow_succ', mul_smul], ?_, by rw [h5, h3]; ring⟩
    exact h5.trans_le <| (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ n)).trans h2

variable [IsUltrametricDist E]

private theorem norm_eq_of_norm_sub_le {a b : E} (h : ‖a - b‖ ≤ 2⁻¹ * ‖b‖) : ‖a‖ = ‖b‖ := by
  by_contra hne
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]),
    norm_neg, max_le_iff] at h
  exact hne (by linarith [h.1, h.2, norm_nonneg a, norm_nonneg b])

private theorem IsSmallBall.norm_sub_le (h : IsSmallBall p c n r) {a b z : E} (ha : ‖a‖ ≤ r)
    (hb : ‖b‖ ≤ r) (hz : ‖z‖ ≤ r) {m : ℕ} (he : c a - c b = n ^ m • c z) :
    ‖a - b‖ ≤ ‖(n : ℚ_[p])‖ ^ m * r := by
  obtain ⟨w, h1, h2, h3⟩ := h.pow_nsmul hz m
  obtain ⟨d, h4, h5⟩ := h.add b w hb h2
  rw [h1, ← he, add_sub_cancel] at h4
  rw [← h.injective _ _ (norm_add_le_of_both hb (h5.trans h2)) ha h4, add_sub_cancel_left]
  exact h5.trans (by rw [h3]; gcongr)

variable [NormedSpace ℚ_[p] E]

private theorem eventually_add (hc : IsGroupChart ℚ_[p] c) :
    ∀ᶠ q : E × E in 𝓝 0, ∃ d, c (q.1 + d) = c q.1 + c q.2 ∧ ‖d‖ ≤ ‖q.2‖ := by
  obtain ⟨s, h0, hd, he⟩ := hc.law
  have t1 : Tendsto (fun q : E × E => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
  have t2 : Tendsto (fun q : E × E => (q.1, (0 : E))) (𝓝 0) (𝓝 0) :=
    t1.prodMk_nhds tendsto_const_nhds
  filter_upwards [he, t2.eventually he,
    (((tendsto_zero_of_hasStrictFDerivAt h0 hd).comp t2).prodMk_nhds t1).eventually hc.injective,
    (tendsto_id.prodMk_nhds t2).eventually (hd.isLittleO.def (c := 2⁻¹) (by norm_num))]
    with q h1 h2 h3 h4
  have h5 : s (q.1, 0) = q.1 := h3 (by simpa [hc.map_zero] using h2)
  refine ⟨s q - q.1, by rwa [add_sub_cancel], (norm_eq_of_norm_sub_le ?_).le⟩
  simpa [h5, Prod.norm_def] using h4

private theorem eventually_nsmul (hc : IsGroupChart ℚ_[p] c) (hn : n ≠ 0) :
    ∀ᶠ a in 𝓝 0, ∃ b, c b = n • c a ∧ ‖b‖ = ‖(n : ℚ_[p])‖ * ‖a‖ := by
  obtain ⟨φ, h0, hd, he⟩ := hc.sum (Finset.range n) fun _ => hasChartDeriv_self c
  have hpos : 0 < 2⁻¹ * ‖(n : ℚ_[p])‖ := by simpa using hn
  filter_upwards [he, hd.hasFDerivAt.isLittleO.def hpos] with a h1 h2
  refine ⟨φ a, by simpa using h1, ?_⟩
  rw [← norm_smul]
  refine norm_eq_of_norm_sub_le ?_
  rw [norm_smul, Nat.cast_smul_eq_nsmul]
  simpa [h0, mul_assoc] using h2

private theorem exists_isSmallBall (hc : IsGroupChart ℚ_[p] c) (hn : n ≠ 0) :
    ∃ r, IsSmallBall p c n r := by
  obtain ⟨r, hr, h1, h2⟩ := ((eventually_forall_norm_le (hc.injective.and (eventually_add hc))).and
    (eventually_forall_norm_le (eventually_nsmul hc hn))).exists_gt
  exact ⟨r, hr, fun a b ha hb => (h1 (a, b) (max_le ha hb)).1,
    fun a b ha hb => (h1 (a, b) (max_le ha hb)).2, h2⟩

private theorem IsSmallBall.exists_subgroup [CompleteSpace E] (h : IsSmallBall p c n r)
    (hc : IsGroupChart ℚ_[p] c) :
    ∃ U : AddSubgroup G, (∀ᶠ a in 𝓝 0, c a ∈ U) ∧ ∀ x ∈ U, ∃ a, ‖a‖ ≤ r ∧ c a = x := by
  let S : AddSubmonoid G :=
    { carrier := {x | ∃ a, ‖a‖ ≤ r ∧ c a = x}
      zero_mem' := ⟨0, by simpa using h.pos.le, hc.map_zero⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        obtain ⟨d, h1, h2⟩ := h.add a b ha hb
        exact ⟨_, norm_add_le_of_both ha (h2.trans hb), h1⟩ }
  refine ⟨⟨S ⊓ -S, fun hx => ⟨hx.2, by simpa using hx.1⟩⟩, ?_, fun x hx => hx.1⟩
  obtain ⟨s, h0, hd, he⟩ := hc.law
  have hmap := (hasStrictFDerivAt_fst.prodMk hd).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 fun q => ⟨(q.1, q.2 - q.1), by simp⟩)
  have hev : ∀ᶠ q : E × E in 𝓝 ((0 : E × E).1, s 0), c q.2 - c q.1 ∈ S := by
    rw [← hmap, eventually_map]
    filter_upwards [he, eventually_norm_le h.pos] with q h1 h2
    exact ⟨q.2, (norm_snd_le q).trans h2, by rw [h1, add_sub_cancel_left]⟩
  filter_upwards [hev.curry_nhds, eventually_norm_le h.pos] with a h1 h2
  exact ⟨⟨a, h2, rfl⟩, by simpa [h0, hc.map_zero] using h1.self_of_nhds⟩

private theorem eq_of_norm_sub_le {m : ℕ} {i j : Fin (p ^ m)}
    (h : ‖((i : ℕ) - (j : ℕ) : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ m) : i = j := by
  have hdvd := (Padic.norm_int_le_pow_iff_dvd (p := p) ((i : ℕ) - (j : ℕ)) m).1 (by simpa using h)
  exact Fin.ext ((Nat.modEq_iff_dvd.2 (mod_cast hdvd)).eq_of_lt_of_lt j.2 i.2).symm

private theorem IsSmallBall.hasGrowth (h : IsSmallBall p c p r) {V : AddSubgroup G}
    (hV : ∀ x ∈ V, ∃ a, ‖a‖ ≤ r ∧ c a = x) {I : Type} [Fintype I] {f : (I → ℚ_[p]) → G}
    {L : (I → ℚ_[p]) →L[ℚ_[p]] E} (hf : HasChartDeriv c f L) (hL : Function.Injective L)
    (hfV : ∀ᶠ t in 𝓝 0, f t ∈ V) : HasGrowth p (Fintype.card I) V := by
  classical
  obtain ⟨φ, h0, hd, he⟩ := hf
  obtain ⟨K, hK, hbound⟩ := (hd.isTheta_sub (LinearMap.isClosedEmbedding_of_injective
    (f := L.toLinearMap) (LinearMap.ker_eq_bot.2 hL)).isInducing).2.exists_pos
  have hp : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.2 (NeZero.ne _)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le (Padic.norm_p_lt_one (p := p))
  obtain ⟨k, h1, h2, h3⟩ := (hlim.eventually ((eventually_forall_norm_le (he.and (hfV.and
    ((tendsto_zero_of_hasStrictFDerivAt h0 hd).eventually (eventually_norm_le h.pos))))).and
    ((eventually_forall_norm_le hbound.bound).and
      (eventually_le_nhds (inv_pos.2 (mul_pos hK h.pos)))))).exists
  refine ⟨k + k, fun m => ?_⟩
  let e : Fin (p ^ (m * Fintype.card I)) ≃ (I → Fin (p ^ m)) :=
    Fintype.equivOfCardEq (by simp [pow_mul])
  let t : (I → Fin (p ^ m)) → I → ℚ_[p] := fun a i => (p : ℚ_[p]) ^ k * (a i : ℕ)
  have ht : ∀ a, ‖t a‖ ≤ ‖(p : ℚ_[p])‖ ^ k := fun a =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)
  refine ⟨fun a => f (t (e a)), fun a => (h1 _ (ht _)).2.1, fun a b z hz hab => ?_⟩
  obtain ⟨z, hzr, rfl⟩ := hV z hz
  obtain ⟨ha, -, har⟩ := h1 _ (ht (e a))
  obtain ⟨hb, -, hbr⟩ := h1 _ (ht (e b))
  have hclose := h.norm_sub_le har hbr hzr (by rw [ha, hb]; exact hab)
  refine e.injective <| funext fun i => eq_of_norm_sub_le <| le_of_mul_le_mul_left ?_ (pow_pos hp k)
  have hr := h.pos
  calc _ = ‖(t (e a) - t (e b)) i‖ := by rw [← norm_pow, ← norm_mul, mul_sub]; rfl
    _ ≤ K * ‖φ (t (e a)) - φ (t (e b))‖ :=
      (norm_le_pi_norm _ i).trans (h2 (t (e a), t (e b)) (max_le (ht _) (ht _)))
    _ ≤ K * (‖(p : ℚ_[p])‖ ^ m * (‖(p : ℚ_[p])‖ ^ k * (K * r)⁻¹) * r) := by
      grw [hclose, ← h3, pow_add, pow_add]
    _ = _ := by field_simp

end Chart

omit [AddCommGroup G] in
private theorem restrictScalars {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    [NormedSpace ℚ_[p] E] [IsScalarTower ℚ_[p] ℂ_[p] E] [NormedAddCommGroup F] [NormedSpace ℂ_[p] F]
    [NormedSpace ℚ_[p] F] [IsScalarTower ℚ_[p] ℂ_[p] F] {c : E → G} {f : F → G}
    {L : F →L[ℂ_[p]] E} (h : HasChartDeriv c f L) : HasChartDeriv c f (L.restrictScalars ℚ_[p]) :=
  h.imp fun _ h => ⟨h.1, h.2.1.restrictScalars _, h.2.2⟩

private theorem exists_immersion {g : ℕ} {c : (Fin g → ℂ_[p]) → G} (hc : IsGroupChart ℚ_[p] c)
    {Γ : Subgroup (AbsGalois p)} (hΓ : IsOpen (Γ : Set (AbsGalois p))) {A : AddSubgroup G}
    (hA : Submodule.span ℂ_[p] (rationalTangents c Γ A) = ⊤) :
    ∃ (f : (Fin Γ.index × Fin g → ℚ_[p]) → G) (L : _ →L[ℚ_[p]] _),
      HasChartDeriv c f L ∧ Function.Injective L ∧ ∀ᶠ t in 𝓝 0, f t ∈ A := by
  have hv := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] (rationalTangents c Γ A)
  rw [hA, finrank_top, Module.finrank_fin_fun] at hv
  obtain ⟨v, hv, -, hli⟩ := hv
  choose f hf hfA using hv
  let k := IntermediateField.fixedField Γ
  have hk : k.fixingSubgroup = Γ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Γ, Γ.isClosed_of_isOpen hΓ⟩
  have : FiniteDimensional ℚ_[p] k := (InfiniteGalois.isOpen_iff_finite k).1 (by rwa [hk])
  let b := Module.finBasisOfFinrankEq ℚ_[p] k (n := Γ.index)
    (by rw [IntermediateField.finrank_eq_fixingSubgroup_index, hk])
  let j : k →ₐ[ℚ_[p]] ℂ_[p] := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp k.val
  refine ⟨_, _, hc.sum Finset.univ fun i : Fin Γ.index × Fin g =>
    (restrictScalars (hf i.2)).comp_linear
      ((ContinuousLinearMap.proj i : (Fin Γ.index × Fin g → ℚ_[p]) →L[ℚ_[p]] ℚ_[p]).smulRight
        (j (b i.1))), ?_, ?_⟩
  · have hb := b.linearIndependent.map' j.toLinearMap (LinearMap.ker_eq_bot.2 j.injective)
    refine (injective_iff_map_eq_zero _).2 fun t ht => funext ?_
    exact Fintype.linearIndependent_iff.1 (linearIndependent_smul hb hli) t (by simpa using ht)
  · refine (eventually_all.2 fun i => ?_).mono fun t ht => sum_mem fun i _ => ht i
    have hlim : Tendsto (fun t : Fin Γ.index × Fin g → ℚ_[p] => t i • (b i.1 : PadicAlgCl p))
        (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)
    filter_upwards [hlim.eventually (hfA i.2)] with t ht
    change f i.2 (t i • j.toLinearMap (b i.1)) ∈ A
    rw [← j.toLinearMap.map_smul]
    exact ht fun γ hγ => (t i • b i.1).2 ⟨γ, hγ⟩

theorem exists_smallSubgroup {g : ℕ} {c : (Fin g → ℂ_[p]) → G} (hc : IsGroupChart ℂ_[p] c)
    {Γ : Subgroup (AbsGalois p)} (hΓ : IsOpen (Γ : Set (AbsGalois p))) {A : AddSubgroup G}
    (hA : Submodule.span ℂ_[p] (rationalTangents c Γ A) = ⊤) {n : ℕ} (hn : n.Prime) :
    ∃ U : AddSubgroup G, (∀ᶠ a in 𝓝 0, c a ∈ U) ∧ (∀ x ∈ U, n • x = 0 → x = 0) ∧
      HasGrowth n (g * wildDegree Γ n) (A ⊓ U) := by
  have hc' : IsGroupChart ℚ_[p] c := ⟨hc.map_zero, hc.injective, restrictScalars hc.law⟩
  obtain ⟨r, h⟩ := exists_isSmallBall hc' hn.ne_zero
  obtain ⟨U, hU, hUr⟩ := h.exists_subgroup hc'
  refine ⟨U, hU, fun x hx hnx => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hUr x hx
    obtain ⟨b, h1, h2, h3⟩ := h.pow_nsmul ha 1
    obtain rfl := h.injective b 0 h2 (by simpa using h.pos.le)
      (by rw [h1, pow_one, hnx, hc.map_zero])
    obtain rfl : a = 0 := by simpa [hn.ne_zero] using h3
    exact hc.map_zero
  · unfold wildDegree
    split_ifs with hnp
    · subst hnp
      obtain ⟨f, L, hf, hL, hfA⟩ := exists_immersion hc' hΓ hA
      simpa [mul_comm] using h.hasGrowth (V := A ⊓ U) (fun x hx => hUr x hx.2) hf hL
        (hfA.and (hf.eventually_mem hU))
    · exact ⟨0, fun m => ⟨fun _ => 0, fun _ => zero_mem _,
        fun i j _ _ _ => Subsingleton.elim (α := Fin 1) i j⟩⟩

end MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
