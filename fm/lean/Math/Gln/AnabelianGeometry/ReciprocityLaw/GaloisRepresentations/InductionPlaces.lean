import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Frobenius

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.InductionPlaces
open NumberField Filter Topology
open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem smulCommClass (K : Type) [Field K] :
    SMulCommClass (GaloisGroup K) (𝓞 K) (𝓞 (AlgebraicClosure K)) where
  smul_comm σ a x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * σ • x) (RingOfIntegers.ext (σ.commutes a))

theorem isInertia_conj {v : Place K} {τ : GaloisGroup K} (h : IsInertia v τ) (c : GaloisGroup K) :
    IsInertia v (c⁻¹ * τ * c) := by
  have := smulCommClass K
  obtain ⟨𝔓, _, _, h⟩ := h
  refine ⟨c⁻¹ • 𝔓, inferInstance, inferInstance, fun x => ?_⟩
  rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, mul_smul, mul_smul, smul_inv_smul]
  exact h _

theorem isFrobenius_conj {v : Place K} {σ : GaloisGroup K} (h : IsFrobenius v σ)
    (c : GaloisGroup K) : IsFrobenius v (c⁻¹ * σ * c) := by
  have := smulCommClass K
  obtain ⟨𝔓, _, _, h⟩ := h
  refine ⟨c⁻¹ • 𝔓, inferInstance, inferInstance, fun x => ?_⟩
  rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, mul_smul, mul_smul, smul_inv_smul, smul_pow']
  exact h _

theorem exists_isInertia {v : Place K} {σ σ' : GaloisGroup K} (h : IsFrobenius v σ)
    (h' : IsFrobenius v σ') : ∃ c, IsInertia v (c * σ * c⁻¹ * σ'⁻¹) := by
  obtain ⟨𝔓, _, _, h⟩ := h
  obtain ⟨𝔔, h₁, h₂, h'⟩ := h'
  obtain ⟨c, hc⟩ := exists_smul_eq_of_liesOver v 𝔓 𝔔
  refine ⟨c, 𝔔, h₁, h₂, fun x => ?_⟩
  have := sub_mem (hc ▸ Ideal.smul_mem_pointwise_smul c _ _ (h (c⁻¹ • σ'⁻¹ • x))) (h' (σ'⁻¹ • x))
  simpa only [smul_sub, smul_pow', smul_inv_smul, mul_smul, sub_sub_sub_cancel_right] using this

theorem pow_smul_sub_mem {G R : Type} [Monoid G] [CommRing R] [MulAction G R] {I : Ideal R} {σ : G}
    {q : ℕ} (h : ∀ x, σ • x - x ^ q ∈ I) (m : ℕ) (x : R) : σ ^ m • x - x ^ q ^ m ∈ I := by
  simp only [← Ideal.Quotient.eq, map_pow] at h ⊢
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_smul, h, ih, ← pow_mul, pow_succ]

theorem forall_sub_pow_mem_iff (w : Place L) {q d : ℕ} (hq : 1 < q) (h : q ^ d = w.asIdeal.absNorm)
    (m : ℕ) : (∀ x, x - x ^ q ^ m ∈ w.asIdeal) ↔ d ∣ m := by
  let _ := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 L ⧸ w.asIdeal) := (Ideal.absNorm_ne_zero_iff _).1 (by rw [← h]; positivity)
  let _ := Fintype.ofFinite (𝓞 L ⧸ w.asIdeal)
  have hc : q ^ d = Fintype.card (𝓞 L ⧸ w.asIdeal) :=
    h.trans (Nat.card_eq_fintype_card (α := 𝓞 L ⧸ w.asIdeal))
  have h1 (n : ℕ) : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  simp only [← Ideal.Quotient.eq, map_pow]
  refine ⟨fun H => ?_, ?_⟩
  · have hd : q ^ d - 1 ∣ q ^ m - 1 := by
      rw [hc, ← FiniteField.forall_pow_eq_one_iff]
      intro u
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.val
      rw [pow_sub _ (h1 m), pow_one, mul_inv_eq_one]
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, ← hx, ← H])
    rw [← Nat.gcd_eq_left_iff_dvd] at hd ⊢
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hd
    exact Nat.pow_right_injective hq (tsub_inj_left (h1 _) (h1 _) hd)
  · rintro ⟨n, rfl⟩ x
    rw [pow_mul, hc, FiniteField.pow_card_pow]

variable {e : AlgebraicClosure L ≃+* AlgebraicClosure K} {f : GaloisGroup L →* GaloisGroup K}
  (hf : ∀ σ x, f σ (e x) = e (σ x))
include hf

omit [NumberField K] [NumberField L] in
theorem mem_range_iff (g : GaloisGroup K) :
    g ∈ f.range ↔ ∀ y : L, g (e (algebraMap _ _ y)) = e (algebraMap _ _ y) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨σ, rfl⟩ y
    rw [hf, σ.commutes]
  refine ⟨.ofRingEquiv (f := e.trans (g.toRingEquiv.trans e.symm)) fun y => by simp [h], ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [hf]

theorem isOpenEmbedding (hc : Continuous f) : IsOpenEmbedding f := by
  have hi : Function.Injective f := fun σ σ' h =>
    AlgEquiv.ext fun x => e.injective (by rw [← hf, h, hf])
  refine ⟨(hc.isClosedEmbedding hi).isEmbedding, ?_⟩
  let B := Field.powerBasisOfFiniteOfSeparable ℚ L
  let j := e.toRingHom.comp (algebraMap L _)
  refine Subgroup.isOpen_mono (H₂ := f.range) (fun g hg => (mem_range_iff hf g).2 ?_)
    (stabilizer_isOpen_of_isIntegral (j B.gen))
  exact DFunLike.congr_fun
    (B.algHom_ext (f := (g.toRingEquiv.toRingHom.comp j).toRatAlgHom) (g := j.toRatAlgHom) hg)

omit [NumberField K] in
theorem exists_ringHom : ∃ i : K →+* L, ∀ x, e (algebraMap _ _ (i x)) = algebraMap _ _ x := by
  have h (x : K) : ∃ y : L, algebraMap _ _ y = e.symm (algebraMap _ _ x) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => e.injective (by simp [← hf])
  choose i hi using h
  have inj := (algebraMap L (AlgebraicClosure L)).injective
  exact ⟨⟨⟨⟨i, inj (by simp [hi])⟩, fun _ _ => inj (by simp [hi])⟩, inj (by simp [hi]),
    fun _ _ => inj (by simp [hi])⟩, fun x => by simp [hi]⟩

omit [NumberField K] [NumberField L] in
theorem map_smul (σ : GaloisGroup L) (x : 𝓞 (AlgebraicClosure L)) :
    RingOfIntegers.mapRingHom e.toRingHom (σ • x) = f σ • RingOfIntegers.mapRingHom e.toRingHom x :=
  RingOfIntegers.ext (hf σ x).symm

theorem eventually_exists_place {S : Place L → Prop} (hS : ∀ᶠ w in cofinite, S w) :
    ∀ᶠ v : Place K in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime →
      𝔓.LiesOver v.asIdeal → ∃ (w : Place L) (d : ℕ), S w ∧
        (𝔓.comap (RingOfIntegers.mapRingHom e.toRingHom)).LiesOver w.asIdeal ∧
        v.asIdeal.absNorm ^ d = w.asIdeal.absNorm := by
  obtain ⟨i, hi⟩ := exists_ringHom hf
  let _ := i.toAlgebra
  filter_upwards [((eventually_cofinite.1 hS).image
    fun w : Place L => w.under (𝓞 K)).eventually_cofinite_notMem] with v hv 𝔓 _ h𝔓
  let I := (𝔓.comap (RingOfIntegers.mapRingHom e.toRingHom)).under (𝓞 L)
  have hI : I.LiesOver v.asIdeal := ⟨h𝔓.over.trans (Ideal.ext fun x =>
    iff_of_eq (congrArg (· ∈ 𝔓) (RingOfIntegers.ext (hi x).symm)))⟩
  refine ⟨⟨I, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot I⟩, _, ?_, ⟨rfl⟩,
    Ideal.absNorm_pow_inertiaDeg v.asIdeal I⟩
  by_contra h
  exact hv ⟨_, h, IsDedekindDomain.HeightOneSpectrum.ext hI.over.symm⟩

variable [Finite (GaloisGroup K ⧸ f.range)]

theorem eventually_mem_range :
    ∀ᶠ v : Place K in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.LiesOver v.asIdeal →
      ∀ g : GaloisGroup K, (∀ y : 𝓞 L, g • RingOfIntegers.mapRingHom e.toRingHom (algebraMap _ _ y) -
        RingOfIntegers.mapRingHom e.toRingHom (algebraMap _ _ y) ∈ 𝔓) → g ∈ f.range := by
  have := smulCommClass L
  let j := (RingOfIntegers.mapRingHom e.toRingHom).comp (algebraMap (𝓞 L) _)
  have key (g : GaloisGroup K) : ∀ᶠ v : Place K in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)),
      𝔓.LiesOver v.asIdeal → (∀ y, g • j y - j y ∈ 𝔓) → g ∈ f.range := by
    by_cases h : ∀ y, g • j y = j y
    · refine .of_forall fun _ _ _ _ => (mem_range_iff hf g).2 fun y => ?_
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
      simp only [map_div₀]
      exact congrArg₂ (fun a b : 𝓞 (AlgebraicClosure K) => (a / b : AlgebraicClosure K)) (h a) (h b)
    obtain ⟨y, hy⟩ := not_forall.1 h
    have hI := Ideal.under_ne_bot (𝓞 K) (mt Ideal.span_singleton_eq_bot.1 (sub_ne_zero.2 hy))
    filter_upwards [(Ideal.finite_factors hI).eventually_cofinite_notMem] with v hv 𝔓 h𝔓 hg
    refine (hv (Ideal.dvd_iff_le.2 ?_)).elim
    rw [h𝔓.over]
    exact Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 (hg y))
  filter_upwards [eventually_all.2 fun a : GaloisGroup K ⧸ f.range => key a.out] with v hv 𝔓 h𝔓 g hg
  obtain ⟨⟨_, σ, rfl⟩, hσ⟩ := QuotientGroup.mk_out_eq_mul f.range g
  have := hv g 𝔓 h𝔓
  rw [hσ] at this
  refine (f.range.mul_mem_cancel_right ⟨σ, rfl⟩).1 (this fun y => ?_)
  rw [mul_smul, RingHom.comp_apply, ← map_smul hf, smul_algebraMap]
  exact hg y

theorem eventually_isInertia {S : Place L → Prop} (hS : ∀ᶠ w in cofinite, S w) :
    ∀ᶠ v : Place K in cofinite, ∀ τ, IsInertia v τ → ∃ w τ', S w ∧ IsInertia w τ' ∧ f τ' = τ := by
  filter_upwards [eventually_exists_place hf hS, eventually_mem_range hf] with v hv hv' τ
  rintro ⟨𝔓, h₁, h₂, h⟩
  obtain ⟨w, -, hw, h₃, -⟩ := hv 𝔓 h₁ h₂
  obtain ⟨τ', rfl⟩ := hv' 𝔓 h₂ τ fun _ => h _
  refine ⟨w, τ', hw, ⟨_, Ideal.comap_isPrime _ _, h₃, fun x => ?_⟩, rfl⟩
  rw [Ideal.mem_comap, map_sub, map_smul hf]
  exact h _

theorem eventually_isFrobenius {S : Place L → Prop} (hS : ∀ᶠ w in cofinite, S w) :
    ∀ᶠ v : Place K in cofinite, ∀ σ, IsFrobenius v σ → ∀ m : ℕ, σ ^ m ∈ f.range →
      ∃ (w : Place L) (φ : GaloisGroup L) (n : ℕ), S w ∧ IsFrobenius w φ ∧ f (φ ^ n) = σ ^ m ∧
        w.asIdeal.absNorm ^ n = v.asIdeal.absNorm ^ m := by
  filter_upwards [eventually_exists_place hf hS, eventually_mem_range hf] with v hv hv' σ
  rintro ⟨𝔓, h₁, h₂, h⟩ m ⟨τ, hτ⟩
  obtain ⟨w, d, hw, h₃, hd⟩ := hv 𝔓 h₁ h₂
  have := smulCommClass L
  have order := forall_sub_pow_mem_iff w (NumberField.HeightOneSpectrum.one_lt_absNorm v) hd
  simp only [h₃.over, Ideal.under_def, Ideal.mem_comap, map_sub, map_pow] at order
  obtain ⟨n, rfl⟩ := (order m).1 fun y => by
    have := pow_smul_sub_mem h m (RingOfIntegers.mapRingHom e.toRingHom (algebraMap _ _ y))
    rwa [← hτ, ← map_smul hf, smul_algebraMap] at this
  obtain ⟨φ, hφ⟩ := hv' 𝔓 h₂ (σ ^ d) fun y => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (pow_smul_sub_mem h d
      (RingOfIntegers.mapRingHom e.toRingHom (algebraMap _ _ y))) ((order d).2 dvd_rfl y)
  refine ⟨w, φ, n, hw, ⟨_, Ideal.comap_isPrime _ _, h₃, fun x => ?_⟩,
    by rw [map_pow, hφ, pow_mul], by rw [pow_mul, hd]⟩
  rw [Ideal.mem_comap, map_sub, map_smul hf, map_pow, hφ, ← hd]
  exact pow_smul_sub_mem h d _

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.InductionPlaces
