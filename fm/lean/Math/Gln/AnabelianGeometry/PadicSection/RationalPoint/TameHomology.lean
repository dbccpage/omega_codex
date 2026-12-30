import Gln.AnabelianGeometry.PadicSection.RationalPoint.TameInertia
import Gln.AnabelianGeometry.PadicSection.RationalPoint.TameHomologyBasis

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent Topology Filter
open AbsoluteGrothendieck.L0 (chi)
open AbsoluteGrothendieck.FreeProPHodgeTateWeights (isContinuousHomToCp)

variable {p : ℕ} [Fact p.Prime] {P E₂ E n : Type} [Group P] [TopologicalSpace P] [Group E₂]
  [TopologicalSpace E₂] [Group E] [TopologicalSpace E] {V : Subgroup P} [Fintype n] [DecidableEq n]

theorem HomologyBasis.twist_eq_iff (b : HomologyBasis p V n) {f : V →* V} (hf : Continuous f)
    {ψ : V → ℂ_[p]} (hψ : isContinuousHomToCp p V ψ) (k : ℕ) (σ : padicAbsGaloisGroup p) :
    twist (b.matrix f) k σ (ψ ∘ b.elem) = ψ ∘ b.elem ↔ ∀ y, chi p σ ^ k * σ • ψ (f y) = ψ y := by
  have h : isContinuousHomToCp p V fun y => chi p σ ^ k * σ • ψ (f y) :=
    ⟨continuous_const.mul ((continuous_const_smul σ).comp (hψ.1.comp hf)),
      fun _ _ => by simp only [map_mul, hψ.2, padicGalois_smul_add, mul_add]⟩
  have e : twist (b.matrix f) k σ (ψ ∘ b.elem) = (fun y => chi p σ ^ k * σ • ψ (f y)) ∘ b.elem := by
    funext i
    rw [Function.comp_apply, ← b.sum_eq ψ hψ (f _)]
    exact congrArg (chi p σ ^ k * ·)
      (Finset.smul_sum.trans (Finset.sum_congr rfl fun _ _ => smul_padic_smul _ _ _)).symm
  rw [e]
  exact ⟨fun a => congrFun ((b.constr_eq h).symm.trans (a ▸ b.constr_eq hψ)),
    fun a => funext fun _ => a _⟩

theorem exists_isRepOn_range (q : E₂ →* E) (hq : IsOpenMap q) (R : E₂ →* Matrix n n ℚ_[p])
    (hR : Continuous R) (h : ∀ e, q e = 1 → R e = 1) :
    ∃ r, IsRepOn q.range r ∧ ∀ e, r (q e) = R e := by
  have hf : Function.FactorsThrough R q := fun a b e => by
    rw [← mul_inv_cancel_left a b, map_mul, h (a⁻¹ * b) (by simp [e]), mul_one]
  have e := hf.extend_apply 1
  refine ⟨Function.extend q R 1, ⟨hq.isOpen_range, ?_, by simpa using e 1, ?_⟩, e⟩
  · rintro _ ⟨a, rfl⟩
    refine ContinuousAt.continuousWithinAt (Tendsto.mono_left ?_ (hq.nhds_le a))
    simpa only [tendsto_map'_iff, Function.comp_def, e] using hR.tendsto a
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, e, e, e, map_mul]

variable [IsTopologicalGroup E₂] [CompactSpace E₂] [TotallyDisconnectedSpace E₂]

theorem HomologyBasis.exists_monodromy (b : HomologyBasis p V n) (hV : IsOpen (V : Set P))
    (j : P →* E₂) (hj : IsEmbedding j) (q : E₂ →* E) (hq : IsOpenMap q)
    (hex : ∀ e, q e = 1 ↔ ∃ u, j u = e) :
    ∃ (N : Subgroup E) (r : E → Matrix n n ℚ_[p]), IsRepOn N r ∧
      ∀ᶠ e in 𝓝 1, ∀ ψ, isContinuousHomToCp p V ψ → ∀ (k : ℕ) (σ : padicAbsGaloisGroup p),
        twist (r (q e)) k σ (ψ ∘ b.elem) = ψ ∘ b.elem ↔ ∀ (u : V) (y : P), j y = e * j u * e⁻¹ →
          ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = chi p σ ^ k * σ • ψ u := by
  have hV1 := hV.eventually_mem V.one_mem
  rw [hj.nhds_eq_comap, eventually_comap, map_one] at hV1
  obtain ⟨O, hO⟩ := ProPGrothendieck.SenTheoryCharts.exists_openNormalSubgroup_of_eventually_nhds_one hV1
  have hjV : IsEmbedding fun u : V => j u := hj.comp .subtypeVal
  have hconj (e : O.toSubgroup) (u : V) : ∃ y : V, j y = e.1⁻¹ * j u * e := by
    obtain ⟨y, hy⟩ := (hex (e.1⁻¹ * (j u * e * (j u)⁻¹))).1 (by simp [(hex _).2 ⟨u, rfl⟩])
    have := hO _ (O.mul_mem (O.inv_mem e.2) (O.isNormal'.conj_mem _ e.2 (j u))) y hy
    exact ⟨⟨y, this⟩ * u, by simp [hy, mul_assoc]⟩
  choose c hc using hconj
  have hcont : Continuous fun z : O.toSubgroup × V => c z.1 z.2 := by
    have := hj.continuous
    simp only [hjV.continuous_iff, Function.comp_def, hc]
    fun_prop
  let f (e) : V →* V := .mk' (c e) fun u v => hjV.injective (by simp [hc, mul_assoc])
  have hf (e) : Continuous (f e) := hcont.comp (.prodMk_right e)
  have hone (e : O.toSubgroup) (he : q e = 1) : b.matrix (c e) = 1 := by
    obtain ⟨v, hv⟩ := (hex _).1 he
    exact b.matrix_eq_one ⟨v, hO _ e.2 v hv⟩ fun u => hjV.injective (by simp [hc, hv, mul_assoc])
  have hmul (e e') : c (e * e') = c e' ∘ c e := funext fun u => hjV.injective (by simp [hc, mul_assoc])
  obtain ⟨r, hr, hrq⟩ := exists_isRepOn_range (q.comp O.toSubgroup.subtype)
    (hq.comp O.isOpen.isOpenMap_subtype_val)
    ⟨⟨fun e => b.matrix (c e), hone 1 (map_one q)⟩,
      fun e e' => (congrArg _ (hmul e e')).trans (b.matrix_comp _ (f e') (hf e'))⟩
    (continuous_matrix fun i l => (b.continuous l).comp (hcont.comp (.prodMk_left (b.elem i)))) hone
  refine ⟨_, r, hr, (O.isOpen.eventually_mem O.one_mem).mono fun e he ψ hψ k σ => ?_⟩
  lift e to O.toSubgroup using he
  rw [show r (q e) = b.matrix (f e) from hrq e, b.twist_eq_iff (hf e) hψ]
  refine ⟨fun h u y hy => ?_, fun h y => (h (c e y) y (by simp [hc, mul_assoc])).2.symm⟩
  obtain rfl : y = c e⁻¹ u := hj.injective (by simp [hy, hc])
  have : c e (c e⁻¹ u) = u := hjV.injective (by simp [hc, mul_assoc])
  exact ⟨Subtype.prop _, (h _).symm.trans (congrArg (chi p σ ^ k * σ • ψ ·) this)⟩

end MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
