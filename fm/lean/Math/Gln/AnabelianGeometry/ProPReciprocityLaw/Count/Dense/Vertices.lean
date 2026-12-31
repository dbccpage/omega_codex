import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Goursat
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Tangent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Dense
open Filter Matrix

variable {l r : ℕ} {K Γ V : Type} [NormedField K] [IsUltrametricDist K] [Group Γ] [DecidableEq V]
  [Fact l.Prime] [Algebra ℤ_[l] K] [NormSMulClass ℤ_[l] K] [Fintype V]
  {ρ : V → Γ →* Mat r K} {G : ℕ → Subgroup Γ} {F : Filter ℕ} {s : ℕ → ℝ}

def IsCombination (ρ : V → Γ → Mat r K) (G : Subgroup Γ) (J : Set V) (u : V)
    (T : Module.End K (Mat r K)) (C : ℝ) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (γ : Fin t → Γ), (∀ x, γ x ∈ G ∧ ‖c x‖ ≤ C ∧ ∀ v ∉ J, ρ v (γ x) = 1) ∧
    ∀ v ∈ J, ∀ X : Mat r K, X.trace = 0 →
      ∑ x, c x • (ρ v (γ x) * X * (ρ v (γ x))⁻¹) = if v = u then T X else 0

variable (hs : Tendsto s F atTop) (hρ : ∀ v, IsCongruence l (ρ v))
include hρ

lemma eventually_isSpanned_traceless : ∀ᶠ C in atTop, ∀ G : Subgroup Γ, ∀ γ ∈ G,
    IsSpanned l ρ G C fun v => traceless (log l (ρ v γ)) := by
  obtain ⟨B, hB, h0⟩ := ((eventually_all.2 fun v => (hρ v).eventually_norm_le).and
    (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B / ‖(r : K)‖)] with C h1 hC G γ hγ
  refine ((isSpanned_log hγ).mono h1).sub (Y := fun v => ((log l (ρ v γ)).trace / r) • 1) ?_
  rw [← Finset.univ_sum_single (fun v => _ • (1 : Mat r K)), ← one_mul C]
  refine .sum fun v => ?_
  rw [Pi.single_smul]
  refine (isSpanned_single v).smul (le_trans ?_ hC)
  rw [norm_div]
  gcongr
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun a _ => (hB v γ a a).2

section moving
variable {J : Set V} {u : V} (hu : u ∈ J) (h : ∀ T : Module.End K (Mat r K), (∀ X, (T X).trace = 0) →
  ∃ Θ : ℕ, ∀ᶠ j in F, IsCombination (ρ ·) (G j) J u T (s j ^ Θ))
include hs hu h

omit [Fintype V] in
lemma exists_one_le_norm_log (hr : 2 ≤ r) : ∃ Θ : ℕ, ∀ᶠ j in F, ∃ δ ∈ G j, (∀ v ∉ J, ρ v δ = 1) ∧
    ∃ a b, a ≠ b ∧ 1 ≤ s j ^ Θ * ‖log l (ρ u δ) a b‖ := by
  have := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin r)
  obtain ⟨Θ, hΘ⟩ := h ((entryLinearMap K K b a).smulRight (single a b 1)) (by simp [hab])
  refine ⟨Θ + 2, ?_⟩
  filter_upwards [hΘ, hs.eventually (hρ u).eventually_norm_le, hs.eventually (hρ u).eventually_norm_le_log,
    hs.eventually_ge_atTop 0] with j ⟨t, c, γ, hγ, e⟩ hbound hlog h0
  have h1 : ∑ x, c x * (ρ u (γ x) a b * ρ u (γ x)⁻¹ a b) = 1 := by
    simpa [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and, inv_map_eq] using
      congrFun₂ (e u hu (single b a 1) (by simp [hab.symm])) a b
  obtain ⟨x, -, hx⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_of_sum_ne_zero (h1.trans_ne one_ne_zero))
    fun x => c x * (ρ u (γ x) a b * ρ u (γ x)⁻¹ a b)
  obtain ⟨a', ha', hle⟩ := hlog (γ x) a b hab
  grw [h1, norm_one, norm_mul, norm_mul, (hγ x).2.1, hle, (hbound _ a b).1] at hx
  exact ⟨γ x, (hγ x).1, (hγ x).2.2, a', b, ha', hx.trans_eq (by ring)⟩

theorem single_mem_tangent [CharZero K] (hr : 2 ≤ r) (Y : Mat r K) :
    Pi.single u Y ∈ tangent l ρ G hs := by
  have hr0 : (r : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← traceless_add Y, Pi.single_add, Pi.single_smul]
  refine add_mem ?_ (Submodule.smul_mem _ _ (single_one_mem_tangent u))
  obtain ⟨Θ, hΘ⟩ := exists_common_exponent hs (P := fun (w : Fin r × Fin r) j =>
    IsCombination (ρ ·) (G j) J u ((entryLinearMap K K w.1 w.2).smulRight (traceless Y)))
    (fun w => h _ (by simp [trace_traceless hr0]))
    fun _ _ _ _ ⟨t, c, γ, h, e⟩ hC => ⟨t, c, γ, fun x => ⟨(h x).1, (h x).2.1.trans hC, (h x).2.2⟩, e⟩
  obtain ⟨Θ', hΘ'⟩ := exists_one_le_norm_log hs hρ hu h hr
  refine ⟨Θ + 1 + Θ', ?_⟩
  filter_upwards [hΘ, hΘ', hs.eventually (eventually_isSpanned_traceless hρ)] with
    j hj ⟨δ, hδ, htriv, a, b, hab, hle⟩ hspan
  obtain ⟨t, c, γ, hγ, e⟩ := hj (a, b)
  rw [pow_add, pow_succ']
  refine .of_smul ?_ hle
  convert IsSpanned.sum fun x =>
    (hspan _ _ (mul_mem (mul_mem (hγ x).1 hδ) (inv_mem (hγ x).1))).smul (hγ x).2.1 using 1
  funext v
  have (γ : Γ) : traceless (log l (ρ v (γ * δ * γ⁻¹))) =
      ρ v γ * traceless (log l (ρ v δ)) * (ρ v γ)⁻¹ := by
    rw [(hρ v).log_conj, traceless, traceless, trace_mul_cycle, inv_map_eq]
    simp [mul_sub, sub_mul, ← map_mul]
  simp only [Finset.sum_apply, Pi.smul_apply, this]
  by_cases hv : v ∈ J
  · rw [e v hv _ (trace_traceless hr0 _)]
    by_cases e : v = u <;> simp [e, traceless, hab]
  · simp [htriv v hv, traceless, (ne_of_mem_of_not_mem hu hv).symm]

end moving

theorem tangent_eq_top [CharZero K] (hr : 2 ≤ r) {Δ W : Type} [Group Δ] [Finite W] {E : Filter Δ}
    {H : Subgroup Δ} (hH : ∀ᶠ σ in E, σ ∈ H) {π : W → Δ → Mat r K}
    (hπ : ∀ w, ∃ π' : H →* Mat r K, IsCongruence l π' ∧ ∀ σ : H, π w σ = π' σ)
    (hfull : ∀ w, IsFull E (π w)) (hlink : Pairwise fun v w => ¬IsLinked E (π v) (π w))
    {e : W → V} (he : e.Injective) (hconst : ∀ σ ∈ H, ∃ Θ : ℕ, ∀ᶠ j in F, ∃ m : ℕ, 0 < m ∧ m ≤ s j ^ Θ ∧
      ∃ γ ∈ G j, ∀ w, ρ (e w) γ = π w σ ^ m)
    (hrest : ∀ v ∉ Set.range e, ∀ Y, Pi.single v Y ∈ tangent l ρ G hs) : tangent l ρ G hs = ⊤ := by
  classical
  have := Fintype.ofFinite W
  choose π' hπ' hππ' using hπ
  let L : Submodule K (W → Mat r K) :=
    .span K (Set.range (fun σ w => log l (π' w σ)) ∪ Set.range (Pi.single · 1))
  have hlog (σ) : (fun w => log l (π' w σ)) ∈ L := Submodule.subset_span (.inl ⟨σ, rfl⟩)
  have hone (w) : Pi.single w 1 ∈ L := Submodule.subset_span (.inr ⟨w, rfl⟩)
  have hinv : IsInvariant E π L := hH.mono fun σ hσ => by
    lift σ to H using hσ
    simp only [hππ', inv_map_eq]
    refine ⟨fun w => (Group.isUnit σ).map _, ?_⟩
    change L ≤ L.comap (LinearMap.mulLeftRight K ((π' · σ), (π' · σ⁻¹)))
    refine Submodule.span_le.2 ?_
    rintro _ (⟨σ', rfl⟩ | ⟨w, rfl⟩)
    · have := hlog (σ * σ' * σ⁻¹)
      simp only [(hπ' _).log_conj] at this
      exact this
    · simpa [← Pi.single_mul_right, ← Pi.single_mul_left, ← map_mul] using hone w
  have htop : L = ⊤ := hinv.eq_top (Nat.cast_ne_zero.2 (by omega)) hfull hlink hone fun w => by
    obtain ⟨σ, hd, hσ⟩ := ((frequently_not_isDiag hr (hfull w)).and_eventually hH).exists
    lift σ to H using hσ
    refine ⟨_, hlog σ, fun h0 => hd fun a b hab => ?_⟩
    obtain ⟨C, hC⟩ := (hπ' w).eventually_norm_le_log.exists
    obtain ⟨c, hcb, hc⟩ := hC σ a b hab
    have : log l (π' w σ) c b = 0 := by simpa [traceless, hcb] using congrFun₂ h0 c b
    simpa [this, hππ'] using hc
  have hle : L ≤ (tangent l ρ G hs).map (LinearMap.funLeft K _ e) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨σ, rfl⟩ | ⟨w, rfl⟩)
    · obtain ⟨Θ, hΘ⟩ := exists_uniform (J := (Set.range e)ᶜ) hrest
      obtain ⟨Θ', hΘ'⟩ := hconst σ σ.2
      refine ⟨e.extend (fun w => log l (π' w σ)) 0, ⟨Θ + Θ', ?_⟩, funext fun w => by simp [he.extend_apply]⟩
      filter_upwards [hΘ, hΘ', hs.eventually (eventually_all.2 fun v => (hρ v).eventually_norm_le),
        hs.eventually_ge_atTop 1] with j hj ⟨m, hm, hms, γ, hγ, hγσ⟩ hbound h1
      rw [pow_add]
      refine .of_smul (c := m) ?_ (by grw [← hms, ← one_le_mul_norm_natCast l hm])
      rw [← sub_sub_cancel (fun v => log l (ρ v γ)) (_ • _)]
      refine ((isSpanned_log hγ).mono (one_le_pow₀ h1)).sub (hj _ (fun v hv => ?_) fun v hv a b => ?_)
      · obtain ⟨w, rfl⟩ := not_not.1 hv
        simp [he.extend_apply, hγσ, hππ', (hπ' w).log_pow]
      · simp [Function.extend_apply' _ _ v hv, hbound]
    · exact ⟨_, single_one_mem_tangent (e w), funext fun w' => by simp [Pi.single_apply, he.eq_iff]⟩
  refine Submodule.eq_top_iff'.2 fun Y => ?_
  obtain ⟨X, hX, hXY⟩ := hle (htop.ge (Submodule.mem_top (x := Y ∘ e)))
  rw [← Submodule.sub_mem_iff_left _ hX, ← Finset.univ_sum_single (Y - X)]
  refine sum_mem fun v _ => ?_
  by_cases hv : v ∈ Set.range e
  · obtain ⟨w, rfl⟩ := hv
    simp [show X (e w) = Y (e w) from congrFun hXY w]
  · exact hrest v hv _

end MainClauses.AnabelianReciprocity.ProP.Count.Dense
