import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.FrobeniusDense

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Join
open NumberField Filter Topology Matrix Extension Layers.Classes

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

theorem norm_pow_smul_sub {M E : Type} [Monoid M] [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [IsUltrametricDist E] [DistribMulAction M E] {c : ℝ} (hc : c < ‖(p : ℚ_[p])‖) (n : ℕ) {u : M}
    (hu : ∀ (i : ℕ) (v : E), ‖u ^ i • v - v‖ ≤ c * ‖v‖) (v : E) :
    ‖u ^ n • v - v‖ = ‖(n : ℚ_[p])‖ * ‖u • v - v‖ := by
  induction n using induction_on_primes generalizing u with
  | zero => simp
  | one => simp
  | prime_mul q n hq ih =>
    suffices ‖u ^ q • v - v‖ = ‖(q : ℚ_[p]) • (u • v - v)‖ by
      rw [pow_mul, ih fun i => pow_mul u q i ▸ hu _, this, Nat.cast_mul, norm_mul, norm_smul]
      ring
    have hp : ‖(p : ℚ_[p])‖ ≤ ‖(q : ℚ_[p])‖ := by
      obtain rfl | h := eq_or_ne p q
      · rfl
      · exact Padic.norm_p_lt_one.le.trans
          (Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hq).2 h)).ge
    have sum : u ^ q • v - v = ∑ i ∈ Finset.range q, u ^ i • (u • v - v) := by
      simp only [smul_sub, smul_smul, ← pow_succ, Finset.sum_range_sub (u ^ · • v), pow_zero, one_smul]
    rw [sum]
    generalize u • v - v = w
    obtain rfl | hw := eq_or_ne w 0
    · simp
    have lt : ‖∑ i ∈ Finset.range q, (u ^ i • w - w)‖ < ‖(q : ℚ_[p]) • w‖ := by
      rw [norm_smul]
      exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty
        (Finset.nonempty_range_iff.2 hq.ne_zero) fun i _ => hu i w).trans_lt
        (mul_lt_mul_of_pos_right (hc.trans_le hp) (norm_pos_iff.2 hw))
    rw [← max_eq_right lt.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne]
    simp [Nat.cast_smul_eq_nsmul]

def stabiliser {G R : Type} [Group G] (O : Subgroup G) (μ : G → R) : Subgroup G where
  carrier := {e | (∀ x, e * x * e⁻¹ ∈ O ↔ x ∈ O) ∧ ∀ x ∈ O, μ (e * x * e⁻¹) = μ x}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have (x : G) : a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
    exact ⟨fun x => by rw [this, ha.1, hb.1],
      fun x hx => by rw [this, ha.2 _ ((hb.1 x).2 hx), hb.2 x hx]⟩
  inv_mem' {a} ha := by
    have (x : G) : a * (a⁻¹ * x * a⁻¹⁻¹) * a⁻¹ = x := by group
    have h (x : G) : a⁻¹ * x * a⁻¹⁻¹ ∈ O ↔ x ∈ O := by rw [← ha.1, this]
    exact ⟨h, fun x hx => by rw [← ha.2 _ ((h x).2 hx), this]⟩

variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {O S : Subgroup X.E}

theorem conj_mem_geom_iff {e : X.E} (he : e ∈ Y.R) (x : X.E) : e * x * e⁻¹ ∈ Y.geom ↔ x ∈ Y.geom :=
  and_congr ((mul_mem_cancel_right (inv_mem he)).trans (mul_mem_cancel_left he)) (by simp)

def displacement (V : Y.Layer p) (x e : X.E) : ℝ := ‖V.cls (e * x * e⁻¹) - V.cls x‖

theorem displacement_eq_zero {V : Y.Layer p} {x e : X.E} :
    displacement V x e = 0 ↔ V.cls (e * x * e⁻¹) = V.cls x := norm_sub_eq_zero_iff

theorem displacement_pow (V : Y.Layer p) : ∀ᶠ e in 𝓝 1, ∀ (x) (n : ℕ),
    displacement V x (e ^ n) = ‖(n : ℚ_[p])‖ * displacement V x e := by
  obtain ⟨c, h₀, hc⟩ := exists_between (norm_pos_iff.2 (NeZero.ne (p : ℚ_[p])))
  let ρ : Y.R →* Matrix _ _ ℚ_[p] := (Units.coeHom _).comp (V.ρ.toMonoidHom.comp Y.proj)
  have hρ : Continuous ρ := Units.continuous_val.comp (V.ρ.continuous.comp Y.continuous_proj)
  have small : ∀ᶠ r : Y.R in 𝓝 1, ∀ i j, ‖(ρ r - 1) i j‖ ≤ c :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (((hρ.sub continuous_const).matrix_elem i j).norm.tendsto 1).eventually_le_const (by simpa)
  rw [nhds_induced, eventually_comap] at small
  obtain ⟨U, hU⟩ := exists_openNormal_of_eventually small
  filter_upwards [U.mem_nhds_one, Y.R.mem_nhds_one] with e he hR x n
  obtain ⟨r, rfl⟩ : ∃ r : Y.R, r = e := ⟨⟨e, hR⟩, rfl⟩
  rw [displacement, displacement, ← SubmonoidClass.coe_pow, V.cls_conj, V.cls_conj]
  change ‖ρ (r ^ n) • V.cls x - _‖ = _ * ‖ρ r • V.cls x - _‖
  rw [map_pow]
  refine norm_pow_smul_sub hc n (fun k v => ?_) _
  have : ρ r ^ k • v - v = (ρ (r ^ k) - 1) *ᵥ v := by simp [sub_mulVec]
  rw [this, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [mulVec, dotProduct]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    norm_mul_le_of_le (hU _ (U.toSubgroup.pow_mem he k) (r ^ k) rfl i j) (norm_le_pi_norm v j)

theorem mem_of_clusterPt {H : Subgroup X.E} (hH : IsClosed (H : Set X.E)) {e a : X.E} {m : ℕ → ℕ}
    (ha : MapClusterPt a atTop (e ^ m ·)) (he : e ∈ H) : a ∈ H :=
  hH.mem_of_mapClusterPt ha (.of_forall fun _ => H.pow_mem he _)

theorem displacement_clusterPt (V : Y.Layer p) : ∀ᶠ e in 𝓝 1, ∀ (m : ℕ → ℕ) (a : X.E) (r : ℝ),
    MapClusterPt a atTop (e ^ m ·) → Tendsto (fun k => ‖(m k : ℚ_[p])‖) atTop (𝓝 r) →
    ∀ x ∈ Y.geom, displacement V x a = r * displacement V x e := by
  filter_upwards [displacement_pow V, Y.R.mem_nhds_one] with e he hR m a r ha hr x hx
  have hc : ContinuousOn (displacement V x) Y.R :=
    ((V.continuousOn_cls.comp (f := fun e => e * x * e⁻¹) (by fun_prop)
      fun e he => (conj_mem_geom_iff he x).2 hx).sub continuousOn_const).norm
  have := ha.continuousAt_comp
    (hc.continuousAt (Y.R.isOpen.mem_nhds (mem_of_clusterPt Y.R.isClosed ha hR)))
  simp only [Function.comp_def, he] at this
  exact eq_of_nhds_neBot (this.clusterPt.mono (hr.mul_const _))

theorem cls_conj_eq (V : Y.Layer ℓ) (hS : X.IsCover S) (hle : S ≤ Y.geom) {e x : X.E} (he : e ∈ Y.R)
    (h : ∀ μ : X.E → ℤ_[ℓ], IsAdditiveOn S μ → ∀ x ∈ S, μ (e * x * e⁻¹) = μ x) (hx : x ∈ Y.geom) :
    V.cls (e * x * e⁻¹) = V.cls x := by
  obtain ⟨b, hb, bound⟩ :=
    ((isCover_inf_Δ Y.R).isCompact.image_of_continuousOn V.continuousOn_cls).isBounded.exists_pos_norm_le
  obtain ⟨c, hc, hcb⟩ := NormedField.exists_norm_lt ℚ_[ℓ] (inv_pos.2 hb)
  obtain ⟨n, hn, hpow⟩ := hS.exists_pow_mem
  ext i
  have integral (y : X.E) : ‖c * V.cls y i‖ ≤ 1 := by
    by_cases hy : y ∈ Y.geom
    · exact (norm_mul_le_of_le hcb.le ((norm_le_pi_norm _ i).trans (bound _ ⟨y, hy, rfl⟩))).trans
        (inv_mul_cancel₀ hb.ne').le
    · simp [cls_of_notMem V hy]
  obtain ⟨μ, hμ⟩ : ∃ μ : X.E → ℤ_[ℓ], ∀ y, (μ y : ℚ_[ℓ]) = c * V.cls y i :=
    ⟨fun y => ⟨_, integral y⟩, fun _ => rfl⟩
  have additive : IsAdditiveOn Y.geom μ :=
    ⟨PadicInt.isOpenEmbedding_coe.isInducing.continuousOn_iff.2
      (((continuousOn_pi.1 V.continuousOn_cls i).const_mul c).congr fun y _ => hμ y),
      fun x hx y hy => PadicInt.ext (by simp [hμ, V.cls_mul hx hy, mul_add])⟩
  have := h μ (additive.mono hle) _ (hpow x hx.2)
  rw [← conj_pow, additive.map_pow hx, additive.map_pow ((conj_mem_geom_iff he x).2 hx),
    smul_right_inj hn] at this
  exact mul_left_cancel₀ (norm_pos_iff.1 hc) (by rw [← hμ, this, hμ])

variable [NumberField K]

theorem clusterPt_mem_normalCore (hX : X.IsHyperbolic) (h₀ : X.cuspGroups = ∅) (hO : X.IsCover O)
    {μ : X.E → ℤ_[p]} (hμ : IsAdditiveOn O μ) :
    ∀ᶠ e in 𝓝 1, ∀ a, MapClusterPt a atTop (e ^ p ^ ·) → a ∈ (stabiliser O μ).normalCore := by
  suffices ∀ᶠ e in 𝓝 1, ∀ a, MapClusterPt a atTop (e ^ p ^ ·) → a ∈ stabiliser O μ by
    obtain ⟨U, hU⟩ := exists_openNormal_of_eventually this
    filter_upwards [U.mem_nhds_one] with e he a ha b
    refine hU _ (U.isNormal'.conj_mem e he b) _ ?_
    simp only [conj_pow]
    exact ha.continuousAt_comp (f := (b * · * b⁻¹)) (by fun_prop)
  obtain ⟨R, rfl⟩ := hO
  obtain ⟨Y, rfl⟩ := X.exists_level R
  obtain ⟨V⟩ := hX.nonempty_layer Y p
  replace hμ := hμ.comp PadicInt.Coe.ringHom.toAddMonoidHom PadicInt.isOpenEmbedding_coe.continuous
  obtain ⟨c, hc⟩ := V.exists_dotProduct_cls (fun x => μ x) hμ.1 hμ.2 (by simp [cuspidal, h₀])
  filter_upwards [displacement_clusterPt V, Y.R.mem_nhds_one] with e he hR a ha
  have keeps := conj_mem_geom_iff (mem_of_clusterPt Y.R.isClosed ha hR)
  refine ⟨keeps, fun x hx => PadicInt.ext ?_⟩
  have limit : Tendsto (fun k => ‖((p ^ k : ℕ) : ℚ_[p])‖) atTop (𝓝 0) := by
    simp only [Nat.cast_pow, norm_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one
  rw [hc x hx, hc _ ((keeps x).2 hx),
    displacement_eq_zero.1 ((he _ a 0 ha limit x hx).trans (zero_mul _))]

theorem eventually_exists_lift {P : X.E → Prop} (h : ∀ᶠ e in 𝓝 1, P e) :
    ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ → ∃ e, P e ∧ X.proj e = σ := by
  have := X.isOpenMap_proj.image_mem_nhds h
  rw [map_one] at this
  obtain ⟨F, hF⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1 this
  have : NumberField F := .of_module_finite K F
  filter_upwards [Galois.FrobeniusDense.eventually_restrict_eq_one (K := K) F] with v hv σ hσ
  exact hF (F.toIntermediateField.restrictNormalHom_ker.le (hv σ hσ))

theorem eventually_restrict (Y : X.Level) {P : GaloisGroup K → Prop}
    (h : ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ → P σ) :
    ∀ᶠ w : Place Y.L in cofinite, ∀ σ, IsInertia w σ → P (Y.restrict σ) := by
  have under : Tendsto (fun w : Place Y.L => w.under (𝓞 K)) cofinite cofinite := by
    refine .cofinite_of_finite_preimage_singleton fun v => Set.Finite.to_subtype ?_
    refine (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 Y.L) v.ne_bot)).subset ?_
    rintro w rfl
    exact Ideal.dvd_iff_le.2 Ideal.map_comap_le
  filter_upwards [under.eventually h] with w hw σ ⟨𝔓, _, h𝔓, hσ⟩
  let j := RingOfIntegers.mapRingHom Y.τ.symm.toRingEquiv.toRingHom
  refine hw _ ⟨𝔓.comap j, inferInstance, ⟨Ideal.ext fun x => ?_⟩, fun x => ?_⟩
  · exact (𝔓.mem_of_liesOver w.asIdeal (algebraMap _ _ x)).trans
      (iff_of_eq (congrArg (· ∈ 𝔓) (RingOfIntegers.ext (Y.τ.symm.commutes x).symm)))
  · have : j (Y.restrict σ • x) = σ • j x := RingOfIntegers.ext (Y.τ.symm_apply_apply _)
    rw [Ideal.mem_comap, map_sub, this]
    exact hσ _

theorem eventually_unramifiedAt (hX : X.IsHyperbolic) (h₀ : X.cuspGroups = ∅) (V : Y.Layer ℓ)
    (hp : ℓ.Coprime p) (hS : X.IsCover S) (hle : S ≤ Y.geom) (hO : X.IsCover O) {μ : X.E → ℤ_[p]}
    (hμ : IsAdditiveOn O μ) {N : Subgroup (GaloisGroup K)} (hN : IsClosed (N : Set (GaloisGroup K)))
    (inertia : ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ → ∃ k : ℕ, k ≠ 0 ∧ σ ^ k ∈ N)
    (fixes : ∀ᶠ τ in 𝓝 1, τ ∈ N.comap X.proj ⊓ (stabiliser O μ).normalCore →
      ∀ ν : X.E → ℤ_[ℓ], IsAdditiveOn S ν → ∀ x ∈ S, ν (τ * x * τ⁻¹) = ν x) :
    ∀ᶠ w in cofinite, UnramifiedAt V.ρ w := by
  obtain ⟨U, hU⟩ := exists_openNormal_of_eventually (fixes.and (clusterPt_mem_normalCore hX h₀ hO hμ))
  have lift := eventually_exists_lift
    (((displacement_clusterPt V).and U.mem_nhds_one).and Y.R.mem_nhds_one)
  filter_upwards [eventually_restrict Y inertia, eventually_restrict Y lift] with w h₁ h₂ σ hσ
  obtain ⟨n, hn, hσN⟩ := h₁ σ hσ
  obtain ⟨e, ⟨⟨he, heU⟩, heR⟩, heσ⟩ := h₂ σ hσ
  obtain ⟨a, ha⟩ : ∃ a, MapClusterPt a atTop ((e ^ n) ^ p ^ ·) := exists_clusterPt_of_compactSpace _
  have haN : a ∈ N.comap X.proj :=
    mem_of_clusterPt (H := N.comap X.proj) (hN.preimage X.continuous) ha (by simpa [heσ] using hσN)
  have haμ := (hU _ (U.toSubgroup.pow_mem heU n)).2 a ha
  simp only [← pow_mul] at ha
  have fixed (x) (hx : x ∈ Y.geom) : V.cls (e * x * e⁻¹) = V.cls x := by
    have := cls_conj_eq V hS hle (mem_of_clusterPt Y.R.isClosed ha heR)
      ((hU a (mem_of_clusterPt U.isClosed ha heU)).1 ⟨haN, haμ⟩) hx
    rw [← displacement_eq_zero] at this ⊢
    rw [he _ a ‖(n : ℚ_[ℓ])‖ ha (by simp [Padic.norm_natCast_eq_one_iff.2 hp]) x hx] at this
    simpa [hn] using this
  obtain rfl : Y.proj ⟨e, heR⟩ = σ := Y.restrict_injective ((Y.restrict_proj _).trans heσ)
  refine Units.ext (toLin'.injective (linearMap_ext_cls V fun x hx => ?_))
  simpa using (V.cls_conj ⟨e, heR⟩ x).symm.trans (fixed x hx)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Join
