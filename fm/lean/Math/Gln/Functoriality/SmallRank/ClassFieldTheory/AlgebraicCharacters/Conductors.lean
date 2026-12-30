import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdeleInclusion
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory.F WeilDeligneTheory.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
lemma exists_place_above₅ (c : K →+* L) (v : HeightOneSpectrum (𝓞 K)) : ∃ w, F.PlaceLiesOverAlong₂ c v w := by
  have s := finrank_sum (c := c) v
  by_contra! h
  have : IsEmpty (PlacesOverHom c v) := ⟨fun w => h _ (mem_placesOverHom.1 w.2)⟩
  let _ := c.toAlgebra
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  rw [Finset.univ_eq_empty, Finset.sum_empty] at s
  exact Module.finrank_pos.ne s
lemma infinite_heightOneSpectrum₂ : Infinite (HeightOneSpectrum (𝓞 K)) := by
  let c := algebraMap ℚ K
  have : Infinite (HeightOneSpectrum (𝓞 ℚ)) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).infinite_iff.2 inferInstance
  exact Infinite.of_surjective (und c) fun v => (exists_place_above₅ c v).imp fun _ => placeUnder_eq_of_liesOver₂
lemma tendsto_localIdele_units_one : Tendsto (fun i : Σ v : HeightOneSpectrum (𝓞 K), CompletionUnits v => atF i.1 i.2.1)
    (comap Sigma.fst cofinite) (𝓝 1) := by
  have key : ∀ y : (Σ v : HeightOneSpectrum (𝓞 K), CompletionUnits v) → IdeleGroup₄ K, (∀ i : Σ v : HeightOneSpectrum (𝓞 K), CompletionUnits v, ∃ b ∈ CompletionUnits i.1, y i = atF i.1 b) →
      Tendsto (fun i => (y i).2.val) (comap Sigma.fst cofinite) (𝓝 1) := fun y h =>
    tend_int (fun i v => by
        obtain ⟨b, hb, e⟩ := h i
        rw [← coe_ideleComponent₃, e]
        by_cases hv : v = i.1
        · subst hv; rw [(localIdele_spec _ _).self]; exact (mem_completionUnits_iff_valued.1 hb).le
        · rw [(localIdele_spec _ _).ne hv]; simp)
      (fun v => (map_one Valued.v).le) fun v => ((eventually_cofinite_ne v).comap Sigma.fst).mono fun i hi => by
        obtain ⟨b, hb, e⟩ := h i
        rw [← coe_ideleComponent₃, e, (localIdele_spec _ _).ne hi.symm]; rfl
  refine (Prod.tendsto_iff _ _).2 ⟨by simp only [localIdele_fst₃]; exact tendsto_const_nhds, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  exact Tendsto.prodMk_nhds (key _ fun i => ⟨_, i.2.2, rfl⟩) ((MulOpposite.continuous_op.tendsto _).comp
    (key (fun i => (atF i.1 i.2.1)⁻¹) fun i => ⟨_, inv_mem i.2.2, (map_inv _ _).symm⟩))
lemma exists_cond {η : IdeleGroup₄ K →* (Ql l)ˣ} (h : Continuous η) (S : Finset (HeightOneSpectrum (𝓞 K))) {m : ℕ}
    (m0 : 0 < m) (e : ∀ v ∉ S, ∀ b ∈ CompletionUnits v, η (atF v b) ^ m = 1) (v₀) : ∃ t : IdeleGroup₄ K, (∀ v, 0 ≤ od (evI v t)) ∧
      0 < od (evI v₀ t) ∧ ∀ v ∉ S, ∀ b ∈ PrincipalUnits₅ v (-od (evI v t)), η (atF v b) = 1 := by
  have : NeZero m := ⟨m0.ne'⟩
  have f : ((rootsOfUnity m (Ql l) : Set (Ql l)ˣ) \ {1}).Finite :=
    Set.Finite.sdiff (inferInstanceAs (Finite (rootsOfUnity m (Ql l))))
  have h1 := eventually_comap.1 (tendsto_localIdele_units_one.eventually ((f.isClosed.isOpen_compl.preimage h).mem_nhds (x := 1) (by simp)))
  have h2 : ∀ v : HeightOneSpectrum (𝓞 K), ∃ t : (FinitePlaceCompletion v)ˣ, 0 < od t ∧ ∀ b ∈ PrincipalUnits₅ v (-od t), ∃ y ∈ CompletionUnits v, b = y ^ m :=
    fun v => by
      obtain ⟨n, hn⟩ := exists_principalUnits_subset (pow_nhds v m0.ne')
      obtain ⟨π, hπ⟩ := ex_pi v
      have e : od (π ^ max 1 (-n)) = max 1 (-n) := by rw [completion_ord_zpow, hπ, mul_one]
      refine ⟨π ^ max 1 (-n), by omega, fun b hb => ?_⟩
      obtain ⟨y, rfl⟩ := hn ⟨hb.1, hb.2.trans (exp_le_exp.2 (by omega))⟩
      have := mem_completionUnits_iff_valued.2 hb.1
      rw [mem_completionUnits_iff_ord, ← zpow_natCast, completion_ord_zpow] at this
      exact ⟨y, (mul_eq_zero.1 this).resolve_left (by omega), rfl⟩
  choose t t1 t2 using h2
  let T := insert v₀ (eventually_cofinite.1 h1).toFinset
  obtain ⟨y, hy⟩ := exists_unit (E := K) (fun v => if v ∈ T then t v else 1)
    (fun v => by split_ifs; exacts [(t v).ne_zero, one_ne_zero])
    (T.eventually_cofinite_notMem.mono fun v hv => by simp [hv])
  have ev : ∀ v, evI v ((1, y) : IdeleGroup₄ K) = if v ∈ T then t v else 1 := fun v => Units.ext (by
    rw [coe_ideleComponent₃, hy]; split_ifs <;> rfl)
  refine ⟨(1, y), fun v => ?_, by rw [ev, if_pos (Finset.mem_insert_self _ _)]; exact t1 _, fun v hv b hb => ?_⟩
  · rw [ev]; split_ifs
    exacts [(t1 v).le, by simp [od]]
  rw [ev] at hb
  split_ifs at hb with c
  · obtain ⟨y, hy, rfl⟩ := t2 v b hb
    rw [map_pow, map_pow, e v hv y hy]
  · by_contra hn
    refine c (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 fun H => ?_))
    exact H ⟨v, b, mem_completionUnits_iff_valued.2 hb.1⟩ rfl ⟨e v hv b (mem_completionUnits_iff_valued.2 hb.1), hn⟩
lemma exists_aux (B : Finset (HeightOneSpectrum (𝓞 L))) : ∃ w ∉ B, ∀ ζ : L,
    (∀ u : HeightOneSpectrum (𝓞 L), u.valuation L ζ ≤ 1) → (∀ φ : L →+* ℂ, ‖φ ζ‖ ≤ 1) →
      w.valuation L (ζ - 1) < 1 → ζ = 1 := by
  have := infinite_heightOneSpectrum₂ (K := L)
  have h : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in cofinite, ∀ ζ ∈ {x : L | IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ 1},
      ζ ≠ 1 → w.valuation L (ζ - 1) = 1 :=
    (eventually_all_finite (Embeddings.finite_of_norm_le L ℂ 1)).2 fun ζ _ => by
      by_cases e : ζ = 1
      · simp [e]
      · exact (val_one_ae (sub_ne_zero.2 e)).mono fun _ h _ => h
  obtain ⟨w, a, b⟩ := (B.eventually_cofinite_notMem.and h).exists
  refine ⟨w, a, fun ζ h1 h2 h3 => by_contra fun hn => h3.ne (b ζ ⟨?_, h2⟩ hn)⟩
  obtain ⟨x, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L ζ h1
  exact x.isIntegral_coe
lemma mem_principalUnits_of_map_mem {c : K →+* L} {v w} (h : F.PlaceLiesOverAlong₂ c v w) {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex c f) {a t : (FinitePlaceCompletion v)ˣ}
    (ha : un f a ∈ PrincipalUnits₅ w (-od (un f t))) : a ∈ PrincipalUnits₅ v (-od t) := by
  obtain ⟨e, e0, he⟩ := hf.val h
  have h1 : Valued.v (f a) = 1 := ha.1
  have h2 : Valued.v (f a - 1) ≤ Valued.v (f t) := ha.2.trans_eq (completion_valued_eq_exp_neg_ord₂ (un f t)).symm
  rw [← map_one f, ← map_sub, he, he] at h2
  rw [he] at h1
  exact ⟨(pow_eq_one_iff_of_nonneg zero_le e0).1 h1, (le_of_pow_le_pow_left₀ e0 zero_le h2).trans_eq (completion_valued_eq_exp_neg_ord₂ t)⟩
lemma exists_ord_map_eq_mul {c : K →+* L} {v w} (h : F.PlaceLiesOverAlong₂ c v w) {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex c f) :
    ∃ e : ℤ, 0 < e ∧ ∀ t, od (un f t) = e * od t := by
  obtain ⟨e, e0, he⟩ := hf.val h
  exact ⟨e, by omega, fun t => completion_ord_eq_iff.2 ((he t).trans (by rw [completion_valued_eq_exp_neg_ord₂, ← WithZero.exp_nsmul]; simp))⟩
end WeilDeligneTheory.A
