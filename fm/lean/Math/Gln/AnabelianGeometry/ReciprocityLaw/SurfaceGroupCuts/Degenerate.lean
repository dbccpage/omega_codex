import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Average
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Limit
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Frobenius

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open Filter Matrix Module GoodPlaces Degeneration Limit

namespace Degenerate
variable {K : Type} [Field K] [NumberField K] {X : Extension K} {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_normal_level (U : OpenSubgroup X.E) :
    ∃ Y : X.Level, Y.R ≤ U ∧ Y.R.toSubgroup.Normal ∧ Y.geom.Normal := by
  obtain ⟨R, hR⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  obtain ⟨Y, hY⟩ := X.exists_level R.toOpenSubgroup
  have : Y.R.toSubgroup.Normal := hY ▸ R.isNormal'
  exact ⟨Y, hY ▸ hR, this, Subgroup.normal_inf_normal _ _⟩

theorem exists_rootPart_ne_bot (hX : X.IsHyperbolic) (h : ¬ X.Nondegenerate ℓ) :
    ∃ (Y : X.Level) (V : Y.Layer ℓ) (ρ : _), Y.geom.Normal ∧ V.ExtendsTo ρ ∧
      ∀ e, rootPart (ρ e).val ≠ ⊥ := by
  contrapose! h
  intro Y₁ V₁
  obtain ⟨Y, hY, -, hn⟩ := exists_normal_level Y₁.R
  obtain ⟨V⟩ := hX.nonempty_layer Y ℓ
  obtain ⟨ρ, hρ⟩ := V.exists_extendsTo hX hn
  obtain ⟨r, hr⟩ := Y.surjective.exists.1 ((hρ.exists_rootPart_iff ⊥).1 (h Y V ρ hn hρ))
  obtain ⟨q, hq, -, -, hqρ⟩ := V₁.exists_surjection V hY
  refine ⟨Y₁.proj ⟨r, hY r.2⟩, ?_⟩
  simp only [rootPart_eq_bot_iff, ← isUnit_iff_ne_zero (G₀ := ℚ_[ℓ]), ← isUnit_iff_isUnit_det,
    ← mulVec_surjective_iff_isUnit, ← Units.val_pow_eq_pow_val, ← map_pow] at hr ⊢
  refine fun n hn => (hq.comp (hr n hn)).forall.2 fun v => ⟨q v, ?_⟩
  simp only [Function.comp_apply, sub_mulVec, one_mulVec, map_sub, hqρ]
  rfl

theorem exists_one_lt (hX : X.IsHyperbolic) {Y Y₁ Y₂ : X.Level} [Y.R.toSubgroup.Normal]
    {V : Y.Layer ℓ} {V₁ : Y₁.Layer ℓ} {V₂ : Y₂.Layer ℓ} {ρ ρ₁ ρ₂} (hρ : V.ExtendsTo ρ)
    (hρ₁ : V₁.ExtendsTo ρ₁) (hρ₂ : V₂.ExtendsTo ρ₂) (h₁ : Y.R ≤ Y₁.R) (h₂ : Y.R ≤ Y₂.R)
    (hle : Y₂.geom ≤ Y₁.geom) {e : X.E} {t : X.E → ℤ}
    (ht : ∀ x ∈ X.Δ, rootTrace (ρ e).val (ρ x).val = t x)
    (h : (finrank ℚ_[ℓ] (rootPart (ρ₂ e).val) - 1 : ℤ) <
      Y₂.geom.relIndex Y₁.geom * (finrank ℚ_[ℓ] (rootPart (ρ₁ e).val) - 1)) :
    ∃ x ∈ Y₁.geom, x ∉ Y₂.geom ∧ 1 < t x := by
  classical
  have := Fintype.ofFinite (X.E ⧸ Y.R.toSubgroup)
  let π := QuotientGroup.mk' Y.R.toSubgroup
  choose! s hs using fun a (ha : a ∈ X.Δ.map π) => Subgroup.mem_map.1 ha
  have lift {Z : X.Level} (hZ : Y.R ≤ Z.R) (a) (ha : a ∈ Z.geom.map π) :
      s a ∈ Z.geom ∧ π (s a) = a := by
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨hΔ, h⟩ := hs _ ⟨x, hx.2, rfl⟩
    exact ⟨⟨(Z.R.toSubgroup.mul_mem_cancel_left (Z.R.toSubgroup.inv_mem hx.1)).1
      (hZ (QuotientGroup.eq.1 h.symm)), hΔ⟩, h⟩
  have sum {Z : X.Level} (hZ : Y.R ≤ Z.R) {W : Z.Layer ℓ} {τ} (hτ : W.ExtendsTo τ) :
      ∑ a with a ∈ Z.geom.map π, (t (s a) - 1) =
        Y.geom.relIndex Z.geom * (finrank ℚ_[ℓ] (rootPart (τ e).val) - 1 : ℤ) := by
    have h := Average.sum_rootTrace hX hρ (π := π) QuotientGroup.eq_one_iff hZ (A := Z.geom.map π)
      (fun _ => Subgroup.mem_map_of_mem π) (fun a => lift hZ a a.2) hτ e
    rw [Finset.sum_congr rfl fun a _ => ht _ (lift hZ a.1 a.2).1.2] at h
    have card : Y.geom.relIndex Z.geom = Fintype.card (Z.geom.map π) := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
      exact congrArg Subgroup.index (Subgroup.ext fun x => and_iff_left x.2.2)
    rw [Finset.sum_subtype (p := (· ∈ Z.geom.map π)) _ (by simp), Finset.sum_sub_distrib, card,
      mul_sub, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, sub_left_inj]
    exact_mod_cast h
  have pos : 0 < Y.geom.relIndex Y₂.geom := Nat.pos_of_ne_zero <|
    Subgroup.relIndex_inter_ne_zero
      (mt Subgroup.index_eq_zero_of_relIndex_eq_zero Y.R.toSubgroup.index_ne_zero_of_finite) _
  contrapose! h
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 pos)
  rw [← mul_assoc, ← Nat.cast_mul, Subgroup.relIndex_mul_relIndex Y.geom Y₂.geom Y₁.geom
    (inf_le_inf_right _ h₂) hle, ← sum h₁ hρ₁, ← sum h₂ hρ₂]
  simp only [Finset.sum_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with ha ha' ha'
  · rfl
  · exact sub_nonpos.2 (h _ (lift h₁ a ha).1 fun h => ha' ⟨_, h, (lift h₁ a ha).2⟩)
  · exact (ha (Subgroup.map_mono hle ha')).elim
  · rfl

end Degenerate
open Degenerate

theorem periodicOfDegenerate_of (purity_and_riemann_hypothesis : IntegralRep.Main) (drops : ToricRankDrops)
    (graphs : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
      X.IsHodgeTate → HasGraphCharacters X) : PeriodicOfDegenerate := by
  intro K _ _ X ℓ p _ hp hX hT hW hN
  obtain ⟨N, hG⟩ := graphs K X hX hT
  obtain ⟨Y₀, V₀, ρ₀, n₀, hρ₀, h₀⟩ := exists_rootPart_ne_bot hX hN
  obtain ⟨Y₁, Y₂, k, n₁, n₂, -, hle, hk, hcusp, hD⟩ := drops K X p Y₀ hX n₀
  obtain ⟨V₁⟩ := hX.nonempty_layer Y₁ ℓ
  obtain ⟨V₂⟩ := hX.nonempty_layer Y₂ ℓ
  obtain ⟨ρ₁, hρ₁⟩ := V₁.exists_extendsTo hX n₁
  obtain ⟨ρ₂, hρ₂⟩ := V₂.exists_extendsTo hX n₂
  refine periodic_nonempty (k := k) (N := N) hp.out (Y₁.R.comap X.Δ.subtype continuous_subtype_val)
    (Y₂.R.comap X.Δ.subtype continuous_subtype_val) (fun x hx h => (hcusp x ⟨hx, x.2⟩ h).1)
    (fun x hx => hk ▸ (Y₂.geom.pow_relIndex_mem (K := Y₁.geom) (g := x) ⟨hx, x.2⟩).1) fun R => ?_
  obtain ⟨Y, hY, _, n⟩ := exists_normal_level (R.toOpenSubgroup ⊓ (Y₁.R ⊓ Y₂.R))
  simp only [le_inf_iff] at hY
  obtain ⟨V⟩ := hX.nonempty_layer Y ℓ
  obtain ⟨ρ, hρ⟩ := V.exists_extendsTo hX n
  have hΔ := hρ.eventually_eq_one
  obtain ⟨u, generic, hu, hG, hD⟩ := ((frequently_isGeneric purity_and_riemann_hypothesis hΔ).and_eventually
    (hW.and ((hG ℓ Y V ρ n hρ).and (hD ℓ V₀ V₁ V₂ _ _ _ hρ₀ hρ₁ hρ₂)))).exists
  obtain ⟨e, he⟩ := X.surjective.exists.1 (Galois.exists_isFrobenius u)
  obtain ⟨a, b, D, c, -, hb, -, hc, htr⟩ := hG hu e he
  let t (x : X.E) : ℤ := 1 - (∑ v, fixedCosets Y.geom X.Δ (D v) x : ℕ) +
    (∑ i, fixedCosets Y.geom X.Δ (.zpowers (c i)) x : ℕ)
  have ht (x) (hx : x ∈ X.Δ) : rootTrace (ρ e).val (ρ x).val = t x := by
    rw [rootTrace_eq (mulVec_mem_rootPart_of_mem hΔ hx), htr x hx _ fun _ => rfl]
    simp [t]
  obtain ⟨x, hx₁, hx₂, hx⟩ := exists_one_lt hX hρ hρ₁ hρ₂ hY.2.1 hY.2.2 hle ht
    (by simpa [hk] using hD hu e he (h₀ e))
  refine ⟨fun j => if h : j < b then ⟨_, hc ⟨j, h⟩⟩ else 1, ⟨x, hx₁.2⟩, hx₁.1,
    fun h => hx₂ ⟨h, hx₁.2⟩, fun g => ?_⟩
  have hg := (generic e he).rootTrace_conj hΔ hx₁.2 g
  rw [ht x hx₁.2, ht _ (X.proj.normal_ker.conj_mem _ hx₁.2 g), Int.cast_inj] at hg
  have : ∑ i, fixedCosets Y.geom X.Δ (.zpowers (c i)) (g * x * g⁻¹) ≠ 0 := by
    simp only [t] at hg hx
    omega
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  obtain ⟨_, d, hd, rfl, h⟩ := Set.nonempty_of_ncard_ne_zero hi
  obtain ⟨r, hr, _, ⟨m, rfl⟩, h⟩ := DoubleCoset.mem_doubleCoset.1 h
  refine ⟨i.castLE hb, ⟨d⁻¹, inv_mem hd⟩, m, ?_⟩
  have hr : (r : X.E ⧸ R.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 (hY.1 hr.1)
  simpa [reduce, hr, mul_assoc] using congrArg (fun y => ((d⁻¹ * y : X.E) : X.E ⧸ R.toSubgroup)) h.symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
