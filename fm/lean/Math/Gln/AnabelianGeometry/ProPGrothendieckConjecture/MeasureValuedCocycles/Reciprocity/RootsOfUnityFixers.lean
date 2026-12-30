import Mathlib

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField

def ax_U (Ω : Type) [Field Ω] [CharZero Ω] (m : ℕ) : Subgroup (Ω ≃ₐ[ℚ] Ω) where
  carrier := {g | ∀ z : Ω, z ^ m = 1 → g z = z}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb z hz => by rw [AlgEquiv.mul_apply, hb z hz, ha z hz]
  inv_mem' := fun {a} ha z hz => by
    conv_lhs => rw [← ha z hz]
    exact a.symm_apply_apply z

theorem ax_normal (Ω : Type) [Field Ω] [CharZero Ω] (m : ℕ) : (ax_U Ω m).Normal := ⟨fun a ha g z hz => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha (g⁻¹ z) (by rw [← map_pow, hz, map_one])]
  exact g.apply_symm_apply z⟩

theorem ax_sigma (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {n b : ℕ} (hn : n ≠ 0) (hb : b.Coprime n) :
    ∃ σ : Ω ≃ₐ[ℚ] Ω, ∀ z : Ω, z ^ n = 1 → σ z = z ^ b := by
  haveI : NeZero n := ⟨hn⟩
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  have h : minpoly ℚ (ζ ^ b) = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (Nat.pos_of_ne_zero hn),
      ← Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime b hb) (Nat.pos_of_ne_zero hn)]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).1 h
  refine ⟨σ, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  have : σ ζ = ζ ^ b := hσ
  rw [map_pow, this, ← pow_mul, ← pow_mul, mul_comm]

theorem ax_rat (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (H : Subgroup (Ω ≃ₐ[ℚ] Ω)) (hH : H.index ≠ 0) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ n b : ℕ, n ≠ 0 → n.Coprime M → b.Coprime n → ∃ h ∈ H, ∀ z : Ω, z ^ n = 1 → h z = z ^ b := by
  have hdv : ∀ m, (H ⊔ ax_U Ω m).index ∣ H.index := fun m => Subgroup.index_dvd_of_le le_sup_left
  obtain ⟨M, hM, hmin⟩ := (measure fun m => H.index - (H ⊔ ax_U Ω m).index).wf.has_min {m | m ≠ 0} ⟨1, one_ne_zero⟩
  refine ⟨M, hM, fun n b hn hnM hb => ?_⟩
  have hle : H ⊔ ax_U Ω (n * M) ≤ H ⊔ ax_U Ω M :=
    sup_le_sup_left (fun g hg z hz => hg z (by rw [mul_comm, pow_mul, hz, one_pow])) _
  have hge : H ⊔ ax_U Ω M ≤ H ⊔ ax_U Ω (n * M) := by
    have h1 : ¬ H.index - (H ⊔ ax_U Ω (n * M)).index < H.index - (H ⊔ ax_U Ω M).index := hmin _ (mul_ne_zero hn hM)
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hH) (hdv (n * M))
    have h0 : (H ⊔ ax_U Ω (n * M)).index ≠ 0 := ne_zero_of_dvd_ne_zero hH (hdv _)
    have h0' : (H ⊔ ax_U Ω M).index ≠ 0 := ne_zero_of_dvd_ne_zero hH (hdv _)
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Subgroup.index_dvd_of_le hle)
    have h4 := Subgroup.relIndex_mul_index hle
    rw [show (H ⊔ ax_U Ω (n * M)).index = 1 * (H ⊔ ax_U Ω M).index by omega] at h4
    exact Subgroup.relIndex_eq_one.1 (mul_right_cancel₀ h0' h4)
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hnM b 1
  have hc : c.Coprime (n * M) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hc1.gcd_eq]; exact hb
    · rw [Nat.Coprime, hc2.gcd_eq]; simp
  obtain ⟨σ, hσ⟩ := ax_sigma Ω (mul_ne_zero hn hM) hc
  have hU : σ ∈ ax_U Ω M := fun z hz => by
    rw [hσ z (by rw [mul_comm, pow_mul, hz, one_pow]), pow_eq_pow_mod c hz, hc2, ← pow_eq_pow_mod 1 hz, pow_one]
  haveI := ax_normal Ω (n * M)
  obtain ⟨h, hh, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hge (Subgroup.mem_sup_right hU))
  refine ⟨h, hh, fun z hz => ?_⟩
  have hz' : z ^ (n * M) = 1 := by rw [pow_mul, hz, one_pow]
  have := hσ z hz'
  rw [AlgEquiv.mul_apply, hu z hz'] at this
  rw [this, pow_eq_pow_mod c hz, hc1, ← pow_eq_pow_mod b hz]

theorem ax_free (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (H : Subgroup (Ω ≃ₐ[K] Ω)) (hH : H.index ≠ 0) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ n b : ℕ, n ≠ 0 → n.Coprime M → b.Coprime n → ∃ h ∈ H, ∀ z : Ω, z ^ n = 1 → h z = z ^ b := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  haveI : IsAlgClosure ℚ Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K Ω⟩
  let f : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[ℚ] Ω) := AlgEquiv.restrictScalarsHom ℚ
  have hf : f.range.index ≠ 0 := by
    haveI : Finite ((Ω ≃ₐ[ℚ] Ω) ⧸ f.range) := by
      refine Finite.of_injective (fun c => (c.out : Ω →ₐ[ℚ] Ω).comp (IsScalarTower.toAlgHom ℚ K Ω)) fun a b h => ?_
      rw [← a.out_eq', ← b.out_eq']
      refine QuotientGroup.eq.2 ⟨{ (a.out⁻¹ * b.out).toRingEquiv with commutes' := fun k => ?_ }, by ext; rfl⟩
      have : a.out (algebraMap K Ω k) = b.out (algebraMap K Ω k) := DFunLike.congr_fun h k
      change a.out.symm (b.out (algebraMap K Ω k)) = _
      rw [← this, AlgEquiv.symm_apply_apply]
    exact Subgroup.index_ne_zero_of_finite
  obtain ⟨M, hM, h⟩ := ax_rat Ω (H.map f) (by
    rw [Subgroup.index_map]
    exact mul_ne_zero (ne_zero_of_dvd_ne_zero hH (Subgroup.index_dvd_of_le le_sup_left)) hf)
  refine ⟨M, hM, fun n b hn hnM hb => ?_⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, h'⟩ := h n b hn hnM hb
  exact ⟨g, hg, h'⟩

theorem ax_root {R : Type} [CommRing R] [IsDomain R] {q : Ideal R} {m : ℕ} (hm : (m : R) ∉ q) {u v : R}
    (hu : u ^ m = 1) (hv : v ^ m = 1) (h : u - v ∈ q) : u = v := by
  by_contra e
  have h0 : m ≠ 0 := by rintro rfl; simp at hm
  have h1 := geom_sum₂_mul u v m
  rw [hu, hv, sub_self, mul_eq_zero_iff_right (sub_ne_zero.2 e)] at h1
  have h2 := congrArg (Ideal.Quotient.mk q) h1
  simp only [map_sum, map_mul, map_pow, map_zero, Ideal.Quotient.eq.2 h, geom_sum₂_self] at h2
  apply hm
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← mul_one (m : R ⧸ q), ← map_one (Ideal.Quotient.mk q), ← hv, map_pow,
    ← pow_sub_one_mul h0, ← mul_assoc, h2, zero_mul]

end ProPGrothendieck.MeasureValuedCocycles
