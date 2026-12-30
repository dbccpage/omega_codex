import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.HeckeBaseChange

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain WithZero Filter Topology

namespace ArtinGaloisProofs.ValuedCompletionMap
set_option linter.unusedSectionVars false

section Valued
variable {R S : Type} [Field R] [Field S] [Valued R ℤᵐ⁰] [Valued S ℤᵐ⁰]

theorem nhds_comap (f : R →+* S) (h : ∀ x, Valued.v (f x) = Valued.v x)
    (hs : Function.Surjective (Valued.v (R := R))) : comap f (𝓝 0) = 𝓝 0 := by
  ext t
  rw [mem_comap, Valued.mem_nhds_zero]
  constructor
  · rintro ⟨u, hu, hut⟩
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hu
    obtain ⟨z, hz⟩ := hs (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)
    have z0 : Valued.v.restrict z ≠ 0 := by
      rw [ne_eq, map_eq_zero]
      rintro rfl
      rw [map_zero, eq_comm, map_eq_zero] at hz
      exact γ.ne_zero hz
    refine ⟨Units.mk0 _ z0, fun x hx => hut (hγ ?_)⟩
    simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx ⊢
    rw [Valuation.restrict_lt_iff_lt_embedding, h, ← hz]
    exact hx
  · rintro ⟨γ, hγ⟩
    obtain ⟨z, hz⟩ := hs (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)
    have z0 : Valued.v.restrict (f z) ≠ 0 := by
      rw [ne_eq, map_eq_zero, map_eq_zero]
      rintro rfl
      rw [map_zero, eq_comm, map_eq_zero] at hz
      exact γ.ne_zero hz
    refine ⟨{y | Valued.v.restrict y < Valued.v.restrict (f z)},
      Valued.mem_nhds_zero.2 ⟨Units.mk0 _ z0, fun y hy => hy⟩, fun x hx => hγ ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Valuation.restrict_lt_iff, h] at hx ⊢
    rw [Valuation.restrict_lt_iff_lt_embedding, ← hz]
    exact hx

theorem isUniformInducing_of_valued_eq (f : R →+* S) (h : ∀ x, Valued.v (f x) = Valued.v x)
    (hs : Function.Surjective (Valued.v (R := R))) : IsUniformInducing f := by
  constructor
  rw [uniformity_eq_comap_nhds_zero R, uniformity_eq_comap_nhds_zero S, ← nhds_comap f h hs, comap_comap,
    comap_comap]
  congr 1
  funext p
  simp

theorem val_ext {f : R → S} (hc : Continuous f) {s : Set R} (hd : Dense s)
    (h : ∀ x ∈ s, Valued.v (f x) = Valued.v x) (x : R) (h1 : Valued.v x ≠ 0) (h2 : Valued.v (f x) ≠ 0) :
    Valued.v (f x) = Valued.v x := by
  obtain ⟨y, hy, ys⟩ := mem_closure_iff_nhds.1 (hd x) _
    (inter_mem (Valued.locally_const h1) (hc.continuousAt.preimage_mem_nhds (Valued.locally_const h2)))
  exact (hy.2.symm.trans (h y ys)).trans hy.1

end Valued

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

theorem val_equiv (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (ι : K →+* v.adicCompletion F)
    (hi : ∀ z : 𝓞 K, Valued.v (ι z) ≤ 1) (hI : ∀ z : 𝓞 K, Valued.v (ι z) < 1 ↔ z ∈ w.asIdeal)
    (hs : ∀ a : ℤᵐ⁰, ∃ x, Valued.v (ι x) = a) (x : K) : Valued.v (ι x) = w.valuation K x := by
  have key : ∀ x : K, w.valuation K x ≤ 1 →
      Valued.v (ι x) ≤ 1 ∧ (w.valuation K x < 1 → Valued.v (ι x) < 1) := by
    intro x hx
    obtain ⟨a, ⟨b, hb⟩, e⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
    have vb : Valued.v (ι (b : K)) = 1 :=
      le_antisymm (hi b) (not_lt.1 fun l => hb ((hI b).1 l))
    have wb : w.valuation K (b : K) = 1 :=
      le_antisymm (w.valuation_le_one (K := K) b) (not_lt.1 fun l => hb ((w.valuation_lt_one_iff_mem b).1 l))
    have ev : Valued.v (ι x) = Valued.v (ι (a : K)) := by
      have := congrArg (fun t => Valued.v (ι t)) e
      simpa [vb] using this
    have ew : w.valuation K x = w.valuation K (a : K) := by
      have := congrArg (w.valuation K) e
      simpa [wb] using this
    rw [ev, ew]
    exact ⟨hi a, fun l => (hI a).2 ((w.valuation_lt_one_iff_mem a).1 l)⟩
  have unit : ∀ x : K, w.valuation K x = 1 → Valued.v (ι x) = 1 := by
    intro x hx
    refine le_antisymm (key x hx.le).1 ?_
    have h := (key x⁻¹ (by simp [hx])).1
    rw [map_inv₀, map_inv₀] at h
    rcases eq_or_ne (Valued.v (ι x)) 0 with z | z
    · rw [map_eq_zero, map_eq_zero] at z
      simp [z] at hx
    · exact (inv_le_one₀ (zero_lt_iff.2 z)).1 h
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have π0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact exp_ne_zero hπ.symm
  have w1 : w.valuation K π < 1 := by rw [hπ, ← exp_zero, exp_lt_exp]; omega
  have hlt : Valued.v (ι π) < 1 := (key π w1.le).2 w1
  have ne : Valued.v (ι π) ≠ 0 := by simpa using π0
  obtain ⟨a, ha⟩ : ∃ a : ℤ, Valued.v (ι π) = exp a := ⟨_, (exp_log ne).symm⟩
  have gen : ∀ x : K, x ≠ 0 → ∃ k : ℤ, w.valuation K x = exp (-k) ∧ Valued.v (ι x) = exp (a * k) := by
    intro x x0
    have hx : w.valuation K x ≠ 0 := by simpa using x0
    refine ⟨-log (w.valuation K x), by rw [neg_neg, exp_log hx], ?_⟩
    have hu := unit (x * π ^ (log (w.valuation K x))) (by
      rw [map_mul, map_zpow₀, hπ]
      conv_lhs => arg 1; rw [← exp_log hx]
      rw [← exp_zsmul, ← exp_add]
      simp)
    rw [map_mul, map_mul, map_zpow₀, map_zpow₀, ha, ← exp_zsmul] at hu
    rw [← eq_inv_of_mul_eq_one_left hu |>.symm, ← exp_neg]
    congr 1
    simp [mul_comm]
  obtain ⟨y, hy⟩ := hs (exp (-1))
  obtain ⟨k, -, hk⟩ := gen y (by rintro rfl; rw [map_zero, map_zero] at hy; exact exp_ne_zero hy.symm)
  rw [hy, exp_inj] at hk
  have a1 : a = -1 := by
    rw [ha, ← exp_zero, exp_lt_exp] at hlt
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hk.symm with r | r
    · omega
    · exact r
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · obtain ⟨k, h1, h2⟩ := gen x x0
    rw [h2, h1, a1]
    simp

theorem exists_iso (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (ι : K →+* v.adicCompletion F) (hd : DenseRange ι)
    (hi : ∀ z : 𝓞 K, Valued.v (ι z) ≤ 1) (hI : ∀ z : 𝓞 K, Valued.v (ι z) < 1 ↔ z ∈ w.asIdeal)
    (hs : ∀ a : ℤᵐ⁰, ∃ x, Valued.v (ι x) = a) :
    ∃ e : w.adicCompletion K ≃+* v.adicCompletion F, ∀ x, Valued.v (e x) = Valued.v x := by
  have hv := val_equiv v w ι hi hI hs
  let g : WithVal (w.valuation K) →+* v.adicCompletion F := ι.comp (WithVal.equiv _).toRingHom
  have gv : ∀ x, Valued.v (g x) = Valued.v x := fun x => (hv _).trans (WithVal.val_apply_equiv _ x)
  have sK : Function.Surjective (Valued.v (R := WithVal (w.valuation K))) := fun a =>
    let ⟨x, hx⟩ := w.valuation_surjective K a; ⟨WithVal.toVal _ x, hx⟩
  have hg : Continuous g := (isUniformInducing_of_valued_eq g gv sK).uniformContinuous.continuous
  let φ : w.adicCompletion K →+* v.adicCompletion F :=
    (UniformSpace.Completion.extensionHom g hg).comp
      (HeightOneSpectrum.adicCompletion.equiv K w).toRingHom
  have hc : Continuous φ := (UniformSpace.Completion.continuous_extension).comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion K w)
  have hφ : ∀ x : K, φ (algebraMap K _ x) = ι x := fun x =>
    UniformSpace.Completion.extensionHom_coe g hg (WithVal.toVal _ x)
  have hv' : ∀ x, Valued.v (φ x) = Valued.v x := by
    intro x
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    refine val_ext hc (HeightOneSpectrum.denseRange_algebraMap (K := K) w) ?_ x (by simpa using x0)
      (by simpa using x0)
    rintro _ ⟨y, rfl⟩
    rw [hφ, hv]
    exact (w.valuedAdicCompletion_eq_valuation' y).symm
  have hu := isUniformInducing_of_valued_eq φ hv' (w.valuedAdicCompletion_surjective K)
  have cl : IsClosed (Set.range φ) := hu.isComplete_range.isClosed
  have surj : Function.Surjective φ := fun y => by
    have : closure (Set.range ι) ⊆ Set.range φ := cl.closure_subset_iff.2 (by
      rintro _ ⟨x, rfl⟩; exact ⟨_, hφ x⟩)
    exact this (hd y)
  exact ⟨RingEquiv.ofBijective φ ⟨φ.injective, surj⟩, hv'⟩

theorem dense_of (v : RamanujanSelberg.Pl F) (ι : K →+* v.adicCompletion F) (j : F →+* K)
    (hj : ∀ x, ι (j x) = algebraMap F _ x) : DenseRange ι :=
  (HeightOneSpectrum.denseRange_algebraMap (K := F) v).mono (by
    rintro _ ⟨x, rfl⟩; exact ⟨j x, hj x⟩)

theorem val_surj_of (v : RamanujanSelberg.Pl F) (ι : K →+* v.adicCompletion F) (j : F →+* K)
    (hj : ∀ x, ι (j x) = algebraMap F _ x) (a : ℤᵐ⁰) : ∃ x, Valued.v (ι x) = a := by
  obtain ⟨y, hy⟩ := v.valuation_surjective F a
  exact ⟨j y, by rw [hj]; exact (v.valuedAdicCompletion_eq_valuation' y).trans hy⟩

end ArtinGaloisProofs.ValuedCompletionMap
