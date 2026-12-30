import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.Layers
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.VanishingCycles.WeightZero
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Action

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Prym Filter Topology Matrix Levels Layers.Classes

namespace UnitClass
variable {K : Type} [Field K] {X : Extension K} {p : ℕ} [Fact p.Prime] {Y : X.Level} (V : Y.Layer p)
  {C : Type} [Field C] [Algebra ℚ_[p] C]

theorem eventually_fixes_of_pow (hX : X.IsHyperbolic) (hY : Y.geom.Normal) : ∀ᶠ e : X.E in 𝓝 1,
    ∀ (L : (Fin V.N → ℚ_[p]) →ₗ[ℚ_[p]] C), ∀ n > 0,
      (∀ x, L (V.cls (e ^ n * x * (e ^ n)⁻¹)) = L (V.cls x)) →
      ∀ x ∈ Y.geom, L (V.cls (e * x * e⁻¹)) = L (V.cls x) := by
  obtain ⟨ρ, hρ⟩ := V.exists_extendsTo hX hY
  obtain ⟨W, hW, unit⟩ := GoodPlaces.exists_nhds_isUnit_geom_sum (ℓ := p) (N := V.N)
  obtain ⟨R, hR⟩ := Extension.exists_openNormal_of_eventually (P := fun e => (ρ e).val ∈ W)
    ((Units.continuous_val.comp (map_continuous ρ)).tendsto' 1 1 (by simp) hW)
  filter_upwards [R.toOpenSubgroup.mem_nhds_one] with e he L n hn h x hx
  have zero : L ∘ₗ ((ρ e).val ^ n - 1).mulVecLin = 0 := linearMap_ext_cls V fun y hy => by
    have := h y
    rw [hρ _ y hy, map_pow, Units.val_pow_eq_pow_val] at this
    simp [this]
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.2
    (unit (ρ e).val (fun i => by simpa using hR _ (R.pow_mem he i)) n hn.ne') (V.cls x)
  have : L (((ρ e).val ^ n - 1) *ᵥ v) = 0 := congr($zero v)
  rwa [← mul_geom_sum, ← mulVec_mulVec, hv, sub_mulVec, one_mulVec, map_sub, sub_eq_zero,
    ← hρ _ x hx] at this

theorem exists_pow_fixes [NumberField K] [CharZero C] (hX : X.IsHyperbolic) {u : Place K}
    (Γ : DualGraph X u) (hY : IsTame X u Y.geom p) {O : Subgroup X.E} {θ : X.E → C}
    (hθ : IsCharacter O θ) (hO : O ≤ X.Δ) (one : ∀ x ∈ Y.geom, θ x = 1) (ne : ∃ y ∈ O, θ y ≠ 1)
    (edge : ∀ i x, ∃ n : ℕ, x * Γ.c i ^ n * x⁻¹ ∈ O ∧ θ (x * Γ.c i ^ n * x⁻¹) ≠ 1)
    (L : (Fin V.N → ℚ_[p]) →ₗ[ℚ_[p]] C)
    (hL : ∀ d ∈ O, ∀ x, L (V.cls (d * x * d⁻¹)) = θ d * L (V.cls x)) {e : X.E}
    (he : IsInertia u (X.proj e)) (keeps : ∀ (n : ℕ) x, θ (e ^ n * x * (e ^ n)⁻¹) = θ x) :
    ∃ n > 0, ∀ x, L (V.cls (e ^ n * x * (e ^ n)⁻¹)) = L (V.cls x) := by
  have normal := hY.normal
  have := finite_homs hX hY.isOpenIn ℚ_[p] ∅
  obtain ⟨e', hc, h⟩ := Γ.inertia e he
  obtain ⟨y, rfl⟩ := isConj_iff.1 hc
  obtain ⟨n, hn, h⟩ := h _ p hY
  let w (x : X.E) := V.cls (e ^ n * x * (e ^ n)⁻¹) - V.cls x
  have mem (i) : (fun x => w (y⁻¹ * x * y) i) ∈ homs ℚ_[p] Y.geom (conjugates X.Δ Γ.D) := by
    convert h _ (WeightZero.comp_conj_mem
      (homs_antitone (Set.empty_subset _) (dualClass_mem V (Pi.single i 1))) y (by simp)) using 1
    ext x
    rw [conj_pow]
    simp only [w, Pi.sub_apply, Function.comp_apply, MulAut.conj_apply, dualClass_apply,
      single_dotProduct, one_mul]
    congr 2
    group
  have hw (d) (hd : d ∈ O) (x) : L (w (d * x * d⁻¹)) = θ d * L (w x) := by
    have := hL (e ^ n * d * (e ^ n)⁻¹) ((hθ.ne_zero_iff _).1 (keeps n d ▸ hθ.ne_zero hd))
      (e ^ n * x * (e ^ n)⁻¹)
    rw [keeps] at this
    simp only [w, map_sub, mul_sub, ← this, hL d hd]
    congr 3
    group
  refine ⟨n, hn, fun x => ?_⟩
  have zero : L (w (y⁻¹ * (y * x * y⁻¹) * y)) = 0 := WeightZero.eq_zero Γ (O := conjugate y O)
    (θ := fun x => θ (y⁻¹ * x * y)) hY
    (fun d hd => (conj_mem_iff (g := y⁻¹) inferInstance).1 (hO hd))
    (fun a ha b hb => by
      simpa [mul_assoc] using hθ.map_mul _ (mem_conjugate.1 ha) _ (mem_conjugate.1 hb))
    (fun a ha => one _ (normal.conj_mem' a ha y))
    (have ⟨a, ha⟩ := ne; ⟨y * a * y⁻¹, by simpa [mul_assoc] using ha⟩)
    (fun i a => by simpa [mul_assoc] using edge i (y⁻¹ * a)) mem L
    (fun d hd a => by simpa [mul_assoc] using hw _ (mem_conjugate.1 hd) (y⁻¹ * a * y)) _
  rwa [show y⁻¹ * (y * x * y⁻¹) * y = x by group, map_sub, sub_eq_zero] at zero

end UnitClass

open UnitClass
variable {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem partFinitelyRamified (hX : X.IsClosedSurface) {p : ℕ} [Fact p.Prime] {O : Subgroup X.E}
    {θ : X.E → ℂ_[p]} (hO : X.IsCover O) (hθ : IsCharacter O θ) (ne : ∃ y ∈ O, θ y ≠ 1)
    (edge : ∀ᶠ u in cofinite, ∃ Γ : DualGraph X u,
      ∀ i x, ∃ n : ℕ, x * Γ.c i ^ n * x⁻¹ ∈ O ∧ θ (x * Γ.c i ^ n * x⁻¹) ≠ 1) :
    X.PartFinitelyRamified θ := by
  have hyperbolic := hX.isHyperbolic
  have kernel := Extension.isCover_iff.1 (hθ.isCover_ker hO)
  obtain ⟨Y, hY, le⟩ := exists_normal_geom_le ⟨kernel.1, kernel.2⟩
  obtain ⟨V⟩ := hyperbolic.nonempty_layer Y p
  obtain ⟨R, hR⟩ := Extension.exists_openNormal_of_eventually
    ((hθ.eventually_conj_eq hO).and (eventually_fixes_of_pow (C := ℂ_[p]) V hyperbolic hY))
  obtain ⟨k, hk, power⟩ := (Extension.isCover_inf_Δ Y.R).exists_pow_mem
  refine ⟨R.toOpenSubgroup, ?_⟩
  filter_upwards [edge, eventually_isTame (isOpenIn_geom Y) hY p] with u ⟨Γ, hΓ⟩ tame e he hu l hl
  have additive : IsAdditiveOn hθ.ker l := hl.2.1
  obtain ⟨L, hL⟩ := V.exists_linearMap hyperbolic l (additive.mono le).1 (additive.mono le).2
    (by simp [Extension.cuspidal, hX.cuspGroups])
  obtain ⟨n, hn, fixes⟩ := exists_pow_fixes V hyperbolic Γ tame hθ hO.le_Δ (fun x hx => le hx) ne hΓ L
    (fun d hd x => by
      by_cases hx : x ∈ Y.geom
      · rw [← hL x hx, ← hL _ (hY.conj_mem x hx d), hl.2.2 d x (hθ.ne_zero hd)]
      · simp [cls_of_notMem V hx, cls_of_notMem V (mt (conj_mem_iff hY).1 hx)])
    hu fun n => conj_eq_self_iff.1 (hR _ (R.pow_mem he n)).1
  refine conj_eq_self_iff.2 fun x => ?_
  have keeps := conj_eq_self_iff.1 (hR e he).1 x
  by_cases hx : θ x = 1
  · have mem : x ^ k ∈ Y.geom := power x (kernel.1 hx)
    have := (hR e he).2 L n hn fixes _ mem
    rw [← hL _ mem, ← hL _ (hY.conj_mem _ mem e), ← conj_pow, additive.map_pow (x := x) hx,
      additive.map_pow (x := e * x * e⁻¹) (keeps.trans hx)] at this
    simpa [hk] using this
  · rw [hl.1 x hx, hl.1 _ (keeps ▸ hx)]

theorem hasUnitClass_of_powers (hX : X.IsClosedSurface) (graphs : HasDualGraphs X)
    (weights : ∀ᶠ u in cofinite, X.WeightsAt u) {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {S : Subgroup X.E}
    (hS : IsOpenIn S X.Δ) {μ : X.E → ℤ_[ℓ]} (hμ : μ ∈ homs ℤ_[ℓ] S ∅) (unit : ∃ z, IsUnit (μ z))
    (powers : ∀ x, ∀ f ∈ homs ℤ_[ℓ] (squares X.Δ) ∅, f x = 1 → ∃ n : ℕ, IsUnit (μ (x ^ n))) :
    X.HasUnitClass ℓ := by
  have mem {z} (h : IsUnit (μ z)) : z ∈ S := by_contra fun hz => h.ne_zero (hμ.2.2.1 z hz)
  obtain ⟨z, hz⟩ := unit
  obtain ⟨_, graphs⟩ := graphs
  refine ⟨S, μ, Extension.isCover_iff.2 ⟨hS.1, hS.2⟩, ⟨hμ.1, hμ.2.1⟩, ⟨z, mem hz, hz⟩,
    fun p _ O θ hO _ hθ h => partFinitelyRamified hX hO hθ ⟨_, (h z (mem hz) hz).choose_spec⟩ ?_⟩
  filter_upwards [graphs, weights, Levels.eventually_natCast_notMem hℓ.out.ne_zero] with u hΓ hu prime
  obtain ⟨Γ, -⟩ := hΓ hu
  refine ⟨Γ, fun i x => ?_⟩
  obtain ⟨a, f, hf, one⟩ := Γ.primitive hX.cuspGroups ℓ prime i
  obtain ⟨b, hb⟩ := powers (x * Γ.c i ^ a * x⁻¹) _ (WeightZero.comp_conj_mem hf x (by simp))
    (by simpa [mul_assoc] using one)
  obtain ⟨c, hc⟩ := h _ (mem hb) hb
  exact ⟨a * b * c, by simpa only [conj_pow, pow_mul] using hc⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
