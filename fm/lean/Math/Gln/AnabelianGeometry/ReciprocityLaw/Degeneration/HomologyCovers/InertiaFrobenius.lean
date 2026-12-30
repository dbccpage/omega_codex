import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.Layers
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Levels
open NumberField Filter Topology Galois.InductionPlaces

variable {K : Type} [Field K] [NumberField K] {X : Extension K} (Y : X.Level)

theorem finite_quotient_range : Finite (GaloisGroup K ⧸ Y.restrict.range) :=
  Subgroup.quotient_finite_of_isOpen _ Y.isOpenEmbedding_restrict.isOpen_range

theorem isInertia_restrict {u : Place K} {w : Place Y.L} (hw : w.asIdeal.LiesOver u.asIdeal)
    {σ : GaloisGroup Y.L} (h : IsInertia w σ) : IsInertia u (Y.restrict σ) := by
  obtain ⟨𝔓, h₁, h₂, h⟩ := h
  let j := RingOfIntegers.mapRingHom Y.τ.symm.toRingEquiv.toRingHom
  refine ⟨𝔓.comap j, Ideal.comap_isPrime _ _, ⟨?_⟩, fun x => ?_⟩
  · rw [hw.over, h₂.over]
    exact Ideal.ext fun x => iff_of_eq <|
      congrArg (· ∈ 𝔓) (RingOfIntegers.ext (Y.τ.symm.commutes (x : K)).symm)
  · have : j (Y.restrict σ • x) = σ • j x :=
      RingOfIntegers.ext (Y.τ.symm_apply_apply (σ (Y.τ.symm x)))
    rw [Ideal.mem_comap, map_sub, this]
    exact h _

theorem eventually_inertia_mem {S : Set (GaloisGroup Y.L)} (hS : S ∈ 𝓝 1) :
    ∀ᶠ u : Place K in cofinite, ∀ σ, IsInertia u (Y.restrict σ) → σ ∈ S := by
  obtain ⟨Z, -, -, hZ⟩ := exists_normal_level (X.continuous.tendsto' 1 (Y.restrict 1) (by simp)
    (Y.isOpenEmbedding_restrict.isOpenMap.image_mem_nhds hS))
  have := finite_quotient_range Z
  filter_upwards [eventually_isInertia (e := Z.τ.toRingEquiv) Z.restrict_apply (eventually_true _)]
    with u hu σ hσ
  obtain ⟨-, τ, -, -, hτ⟩ := hu _ hσ
  obtain ⟨r, rfl⟩ := Z.surjective τ
  rw [← Y.restrict_injective.mem_set_image, ← hτ, Z.restrict_proj]
  exact hZ r.2

theorem eventually_exists_frobenius {S : Place Y.L → Prop} (hS : ∀ᶠ w in cofinite, S w) :
    ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobenius u σ → ∃ (w : Place Y.L) (r : Y.R) (d : ℕ),
      S w ∧ w.asIdeal.LiesOver u.asIdeal ∧ IsFrobenius w (Y.proj r) ∧ d ≠ 0 ∧ X.proj r = σ ^ d := by
  have := finite_quotient_range Y
  have hf : ∀ σ x, Y.restrict σ (Y.τ.toRingEquiv x) = Y.τ.toRingEquiv (σ x) := Y.restrict_apply
  filter_upwards [eventually_exists_place hf hS, eventually_mem_range hf] with u hu hu' σ
  rintro ⟨𝔓, h₁, h₂, h⟩
  obtain ⟨w, d, hw, h₃, hd⟩ := hu 𝔓 h₁ h₂
  have fermat := (forall_sub_pow_mem_iff w (HeightOneSpectrum.one_lt_absNorm u) hd d).2 dvd_rfl
  simp only [h₃.over, Ideal.under_def, Ideal.mem_comap, map_sub, map_pow] at fermat
  obtain ⟨φ, hφ⟩ := hu' 𝔓 h₂ (σ ^ d) fun y => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (pow_smul_sub_mem h d
      (RingOfIntegers.mapRingHom Y.τ.toRingEquiv.toRingHom (algebraMap _ _ y))) (fermat y)
  obtain ⟨r, rfl⟩ := Y.surjective φ
  refine ⟨w, r, d, hw, ⟨?_⟩, ⟨_, Ideal.comap_isPrime _ _, h₃, fun x => ?_⟩, ?_,
    Y.restrict_proj r ▸ hφ⟩
  · rw [h₂.over, h₃.over]
    exact Ideal.ext fun x => iff_of_eq <|
      congrArg (· ∈ 𝔓) (RingOfIntegers.ext (Y.τ.commutes (x : K)).symm)
  · rw [Ideal.mem_comap, map_sub, Galois.InductionPlaces.map_smul hf, map_pow, hφ, ← hd]
    exact pow_smul_sub_mem h d _
  · rintro rfl
    exact (HeightOneSpectrum.one_lt_absNorm w).ne hd

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Levels
