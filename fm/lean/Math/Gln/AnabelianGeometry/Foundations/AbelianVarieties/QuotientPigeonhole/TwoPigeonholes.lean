import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.HeightScaling

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.PointsAlgebraicOverParameter

def InfinitelyManyLevelsSameImage : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ (l : ℕ) (W : ℕ → AddSubgroup T.M),
    l.Prime → l ≠ p → (∀ m ≥ 1, IsStableMaximalIsotropic T (l ^ (2 * m)) (W m)) →
    ∃ m₀ ≥ 1, ∀ a : ℕ, ∃ m ≥ a, ∃ (N n₀ n : ℕ) (A₀ A : T.M) (ψ₀ ψ : Fin N → T.M → Ω),
      IsBasePointFreeFamily k T n₀ A₀ ψ₀ ∧ IsBasePointFreeFamily k T n A ψ ∧ n₀ * l ^ (2 * m) = n * l ^ (2 * m₀) ∧
      (∀ X Y : T.M, (∃ c : Ω, ∀ j, ψ₀ j Y = c * ψ₀ j X) ↔ Y - X ∈ W m₀) ∧
      (∀ X Y : T.M, (∃ c : Ω, ∀ j, ψ j Y = c * ψ j X) ↔ Y - X ∈ W m) ∧
      (∀ X, ∃ Y, ∃ c : Ω, ∀ j, ψ j Y = c * ψ₀ j X) ∧
      (∀ Y, ∃ X, ∃ c : Ω, ∀ j, ψ₀ j X = c * ψ j Y)

theorem existsQuotientBijection_of_sameImage (hCor : InfinitelyManyLevelsSameImage) (hHt : HeightStatement) (hS0a : S0a) (hS0c : S0c) (hPj : PolarDivisorStatement)
    (hFx : FxP) (hS2 : S2) : ExistsQuotientBijection := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l W hl hlp hW
  obtain ⟨m₀, hm₀, hc⟩ := hCor p K k Ω hp hU h T hT hKf l W hl hlp hW
  refine ⟨m₀, hm₀, fun a => ?_⟩
  obtain ⟨m, hma, N, n₀, n, A₀, A, ψ₀, ψ, hB₀, hB, hlev, hsep₀, hsep, hfw, hbw⟩ := hc (max a 1)
  have hm : 1 ≤ m := le_trans (le_max_right _ _) hma
  refine ⟨m, le_trans (le_max_left _ _) hma, ?_⟩
  have hΛ : T.Λ ≤ W m := lattice_le_of_isStableMaximalIsotropic hS2 hp hU hT hl hlp (hW m hm)
  have hWT : W m ≤ T.TorsionPreimageSubgroup (l ^ (2 * m)) := fun A hA => (((hW m hm).1 A).1 hA).1
  have hW₀T : W m₀ ≤ T.TorsionPreimageSubgroup (l ^ (2 * m₀)) := fun A hA => (((hW m₀ hm₀).1 A).1 hA).1
  have hpν : ¬ p ∣ l ^ (2 * m) := fun hd =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd)).symm
  have hpν₀ : ¬ p ∣ l ^ (2 * m₀) := fun hd =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd)).symm
  have psym : ∀ (u v : Fin N → Ω), (∃ j, u j ≠ 0) → (∃ c : Ω, ∀ j, u j = c * v j) →
      ∃ c : Ω, ∀ j, v j = c * u j := by
    rintro u v ⟨j, hj⟩ ⟨c, hc⟩
    have hc0 : c ≠ 0 := by intro h0; apply hj; rw [hc j, h0, zero_mul]
    exact ⟨c⁻¹, fun i => by rw [hc i]; field_simp⟩
  have ptr : ∀ (u v w : Fin N → Ω), (∃ c : Ω, ∀ j, u j = c * v j) → (∃ c : Ω, ∀ j, v j = c * w j) →
      ∃ c : Ω, ∀ j, u j = c * w j := by
    rintro u v w ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun j => by rw [hc j, hd j, mul_assoc]⟩
  let pick : T.M → T.M := fun X => Classical.choose (hfw X)
  have hpick : ∀ X, ∃ c : Ω, ∀ j, ψ j (pick X) = c * ψ₀ j X := fun X => Classical.choose_spec (hfw X)
  let rep : T.M ⧸ W m₀ → T.M := fun x => Classical.choose (QuotientAddGroup.mk_surjective x)
  have hrep : ∀ x, (QuotientAddGroup.mk (rep x) : T.M ⧸ W m₀) = x := fun x =>
    Classical.choose_spec (QuotientAddGroup.mk_surjective x)
  let f : T.M ⧸ W m₀ → T.M ⧸ W m := fun x => QuotientAddGroup.mk (pick (rep x))
  have hchar : ∀ X Y : T.M, f (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y ↔
      ∃ c : Ω, ∀ j, ψ j Y = c * ψ₀ j X := by
    intro X Y
    have h1 : rep (QuotientAddGroup.mk X) - X ∈ W m₀ :=
      QuotientAddGroup.eq_iff_sub_mem.1 (hrep (QuotientAddGroup.mk X))
    have h2 := (hsep₀ X (rep (QuotientAddGroup.mk X))).2 h1
    have h3 := ptr _ _ _ (hpick (rep (QuotientAddGroup.mk X))) h2
    constructor
    · intro hf
      have h4 : pick (rep (QuotientAddGroup.mk X)) - Y ∈ W m := QuotientAddGroup.eq_iff_sub_mem.1 hf
      have h5 : Y - pick (rep (QuotientAddGroup.mk X)) ∈ W m := by
        have := (W m).neg_mem h4; rwa [neg_sub] at this
      exact ptr _ _ _ ((hsep _ Y).2 h5) h3
    · intro hY
      have h6 := ptr _ _ _ h3 (psym _ _ (hB.2.2.2 Y) hY)
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((hsep Y _).1 h6)
  have hinj : Function.Injective f := by
    intro x x' hxx
    obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨X', rfl⟩ := QuotientAddGroup.mk_surjective x'
    obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (f (QuotientAddGroup.mk X))
    have a1 := (hchar X Y).1 hY.symm
    have a2 := (hchar X' Y).1 (hxx ▸ hY.symm)
    have a3 := ptr _ _ _ (psym _ _ (hB.2.2.2 Y) a2) a1
    exact (QuotientAddGroup.eq_iff_sub_mem.2 ((hsep₀ X X').1 a3)).symm
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨Y, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨X, hX⟩ := hbw Y
    exact ⟨QuotientAddGroup.mk X, (hchar X Y).2 (psym _ _ (hB₀.2.2.2 X) hX)⟩
  have fgal : ∀ X Y : T.M, f (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) →
        f (QuotientAddGroup.mk (σ • X)) = QuotientAddGroup.mk (σ • Y) := by
    intro X Y hXY σ hσ
    obtain ⟨b, hb⟩ := (hchar X Y).1 hXY
    obtain ⟨c₁, hc₁⟩ := basePointFree_family_galois_proportional hp hU hT hB σ hσ Y
    obtain ⟨c₂, hc₂⟩ := basePointFree_family_galois_proportional hp hU hT hB₀ σ hσ X
    have hc₂0 : c₂ ≠ 0 := by
      obtain ⟨j, hj⟩ := hB₀.2.2.2 (σ • X)
      intro h0; apply hj; rw [hc₂ j, h0, zero_mul]
    refine (hchar _ _).2 ⟨c₁ * σ b * c₂⁻¹, fun j => ?_⟩
    rw [hc₁ j, hb j, map_mul, hc₂ j]
    field_simp
  have exists_whittaker_integrand_reduction : ∀ X Y : T.M, f (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) →
        f (QuotientAddGroup.mk (T.red s X)) = QuotientAddGroup.mk (T.red s Y) := by
    intro X Y hXY s hs
    obtain ⟨b, hb⟩ := (hchar X Y).1 hXY
    exact (hchar _ _).2 (proportional_reduction_of_proportional hp hU hT hB hB₀ s hs X Y b hb)
  obtain ⟨t, htf⟩ := QuotientAddGroup.mk_surjective (f 0)
  have ht0 : f (QuotientAddGroup.mk 0) = QuotientAddGroup.mk t := htf.symm
  have htg : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) →
      (QuotientAddGroup.mk (σ • t) : T.M ⧸ W m) = QuotientAddGroup.mk t := by
    intro σ hσ
    have := fgal 0 t ht0 σ hσ
    rw [smul_zero] at this
    rw [← this, ht0]
  have htr : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) →
      (QuotientAddGroup.mk (T.red s t) : T.M ⧸ W m) = QuotientAddGroup.mk t := by
    intro s hs
    have := exists_whittaker_integrand_reduction 0 t ht0 s hs
    rw [map_zero] at this
    rw [← this, ht0]
  obtain ⟨y, hy, hFy⟩ := exists_Fx_add_of_smul_sub_mem_Tn hp hU hT hpν t (fun σ hσ =>
    hWT (QuotientAddGroup.eq_iff_sub_mem.1 (htg σ hσ)))
  let e₁ : T.M ⧸ W m₀ ≃ T.M ⧸ W m := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let e : T.M ⧸ W m₀ ≃ T.M ⧸ W m := e₁.trans (Equiv.subRight (QuotientAddGroup.mk t))
  have he : ∀ X Y : T.M, e (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y ↔
      f (QuotientAddGroup.mk X) = QuotientAddGroup.mk (Y + t) := by
    intro X Y
    show f (QuotientAddGroup.mk X) - QuotientAddGroup.mk t = QuotientAddGroup.mk Y ↔ _
    rw [sub_eq_iff_eq_add, QuotientAddGroup.mk_add]
  refine ⟨e, ?_, ?_, ?_⟩
  · show f 0 - QuotientAddGroup.mk t = 0
    rw [← htf, sub_self]
  · intro X Y hXY
    have hf := (he X Y).1 hXY
    refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
    · rw [he]
      rw [fgal _ _ hf σ hσ, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, htg σ hσ]
    · rw [he]
      rw [exists_whittaker_integrand_reduction _ _ hf s hs, map_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, htr s hs]
  · intro τ hτ X Y hXY
    have hf := (he X Y).1 hXY
    obtain ⟨b₁, hb₁⟩ := (hchar X (Y + t)).1 hf
    have hyW : (Y + (t + y)) - (Y + t) ∈ W m := by
      rw [add_sub_add_left_eq_sub, add_sub_cancel_left]; exact hΛ hy
    obtain ⟨b₂, hb₂⟩ := (hsep (Y + t) (Y + (t + y))).2 hyW
    let φ : Fin N → T.M → Ω := fun j Z => ψ j (Z + (t + y))
    have hBφ : IsBasePointFreeFamily k T n (A + n • (t + y)) φ := basePointFree_translate_of_galoisFixed hp hU hT hS0c hB (t + y) hFy
    have hφ : ∀ j, φ j Y = (b₂ * b₁) * ψ₀ j X := by
      intro j; show ψ j (Y + (t + y)) = _; rw [hb₂ j, hb₁ j, mul_assoc]
    have hφsep : ∀ Z Z' : T.M, (∃ c : Ω, ∀ j, φ j Z' = c * φ j Z) → Z' - Z ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)) := by
      intro Z Z' hZ
      have := (hsep (Z + (t + y)) (Z' + (t + y))).1 hZ
      rw [add_sub_add_right_eq_sub] at this
      exact hWT this
    have hsep₀' : ∀ Z Z' : T.M, (∃ c : Ω, ∀ j, ψ₀ j Z' = c * ψ₀ j Z) →
        Z' - Z ∈ T.TorsionPreimageSubgroup (l ^ (2 * m₀)) := fun Z Z' hZ => hW₀T ((hsep₀ Z Z').1 hZ)
    obtain ⟨b₃, hb₃⟩ := psym _ _ (hBφ.2.2.2 Y) ⟨_, hφ⟩
    refine ⟨⟨fun hX => Ov_of_proportional_coordinates hFx hS0c hp hU hT hBφ hB₀ hpν hφsep τ X Y hX _ hφ,
      fun hY => Ov_of_proportional_coordinates hFx hS0c hp hU hT hB₀ hBφ hpν₀ hsep₀' τ Y X hY b₃ hb₃⟩, fun hX => ?_⟩
    have hY := Ov_of_proportional_coordinates hFx hS0c hp hU hT hBφ hB₀ hpν hφsep τ X Y hX _ hφ
    have hh := mul_height_eq_of_proportional hHt hS0a hPj hp hU hT hBφ hB₀ τ hτ X Y hX hY _ hφ
    have hlevQ : (n₀ : ℚ) * ((l ^ (2 * m) : ℕ) : ℚ) = n * ((l ^ (2 * m₀) : ℕ) : ℚ) := by
      exact_mod_cast hlev
    have hn₀ : (n₀ : ℚ) ≠ 0 := by
      have := hB₀.1; exact_mod_cast (by omega : n₀ ≠ 0)
    have h3 : (n₀ : ℚ) * (((l ^ (2 * m₀) : ℕ) : ℚ) * ht k T τ X -
        ((l ^ (2 * m) : ℕ) : ℚ) * ht k T τ Y) = 0 := by
      linear_combination (-((l ^ (2 * m₀) : ℕ) : ℚ)) * hh - ht k T τ Y * hlevQ
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hn₀
    · linear_combination h4

end PadicSections.G.ZarhinThetaJacobians
