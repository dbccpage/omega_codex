import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.UnramifiedCriterion
set_option autoImplicit false
open scoped Classical
open Matrix NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF
variable {x y : LocalCorrespondence.LF}

def extSymm (e : Ext x y) (g : y.K →+* x.K) (hg : Continuous g) (h : ∀ a, e.f (g a) = a) : Ext y x where
  f := g
  cont := hg
  b := e.b.symm
  comm a := by rw [RingEquiv.symm_apply_eq, e.comm, h]

theorem imSymm (e : Ext x y) (g : y.K →+* x.K) (hg : Continuous g) (h : ∀ a, e.f (g a) = a) (w' : y.W) (w : x.W)
    (hi : (extSymm e g hg h).Im w w') : e.Im w' w := by
  intro z
  have := hi (e.b z)
  simp only [extSymm, RingEquiv.symm_apply_apply] at this
  rw [← this, RingEquiv.apply_symm_apply]

theorem imDeg (e : Ext x y) (hx : 2 ≤ x.q) (hq : ∃ f, y.q = x.q ^ f) {w' : y.W} {w : x.W} (hi : e.Im w' w)
    (h : deg w' = 0) : deg w = 0 := by
  obtain ⟨f, hf⟩ := hq
  have := charZeroK x
  have : CharZero x.Kb := charZero_of_injective_algebraMap (algebraMap x.K x.Kb).injective
  set m := (deg w).natAbs + 2 with hm
  have hN : 0 < x.q ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
  have : NeZero (x.q ^ m - 1) := ⟨hN.ne'⟩
  have : NeZero ((x.q ^ m - 1 : ℕ) : x.Kb) := ⟨by exact_mod_cast hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot x.Kb (x.q ^ m - 1)
  have hz : ζ ^ x.q ^ m = ζ := by
    rw [show x.q ^ m = x.q ^ m - 1 + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]
  have hz' : e.b ζ ^ y.q ^ m = e.b ζ := by
    rw [← map_pow, hf, ← pow_mul]
    congr 1
    simpa [mul_comm] using per hz 0 f
  have h1 := hi ζ
  rw [fix0 h (e.b ζ) m (by omega) hz', e.b.injective.eq_iff] at h1
  set k := (deg w % m).toNat
  have hk : (k : ℤ) = deg w % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [act w ζ m (by omega) hz k (by rw [hk, Int.emod_def]; simp)] at h1
  have hklt : k < m := by have := Int.emod_lt_of_pos (deg w) (show (0 : ℤ) < m by omega); omega
  have h2 : ζ ^ (x.q ^ k - 1) = 1 := by
    have hne : ζ ≠ 0 := hζ.ne_zero hN.ne'
    refine mul_left_cancel₀ hne ?_
    rw [mul_one, ← pow_succ', show x.q ^ k - 1 + 1 = x.q ^ k from Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), h1]
  have h3 : x.q ^ k - 1 = 0 := by
    by_contra hc
    have := Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one _ h2)
    have := Nat.pow_lt_pow_right (by omega : 1 < x.q) hklt
    omega
  have hk0 : k = 0 := by
    by_contra hc
    have := Nat.one_lt_pow hc (by omega : 1 < x.q)
    omega
  obtain ⟨j, hj⟩ : (m : ℤ) ∣ deg w := Int.dvd_of_emod_eq_zero (by omega)
  by_contra hc
  exact hc (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨j, hj⟩ (by omega))

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

theorem two_le_q (v : RamanujanSelberg.Pl F) : 2 ≤ (lf v).q := by
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot
  show 2 ≤ Ideal.absNorm v.asIdeal
  omega

variable [Algebra F K]

theorem q_under (w : RamanujanSelberg.Pl K) : ∃ f, (lf w).q = (lf (w.under (𝓞 F))).q ^ f := by
  have := w.isMaximal
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  exact ⟨_, Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (w.under (𝓞 F)).asIdeal (w.under (𝓞 F)).isPrime (w.under (𝓞 F)).ne_bot⟩

theorem overDeg {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (h : w.under (𝓞 F) = v) (e : Ext (lf v) (lf w)) {w' : (lf w).W}
    {w₀ : (lf v).W} (hi : e.Im w' w₀) (h0 : deg w' = 0) : deg w₀ = 0 :=
  imDeg e (two_le_q v) (h ▸ q_under w) hi h0

theorem bijSymm (hs : LocalCorrespondence.LocalDataNonempty) (hb : Function.Bijective (algebraMap F K)) {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K}
    (h : w.under (𝓞 F) = v) (e : Ext (lf v) (lf w)) (ho : e.Over) :
    (∀ w₀, ∃ w', e.Im w' w₀ ∧ (deg w₀ = 0 → deg w' = 0)) ∧ e.deg = 1 := by
  let σ : F ≃+* K := RingEquiv.ofBijective _ hb
  letI : Algebra K F := σ.symm.toRingHom.toAlgebra
  have hu : v.under (𝓞 K) = w := by
    subst h
    refine HeightOneSpectrum.ext ?_
    show Ideal.under (𝓞 K) (Ideal.under (𝓞 F) w.asIdeal) = w.asIdeal
    ext a
    show algebraMap (𝓞 F) (𝓞 K) (algebraMap (𝓞 K) (𝓞 F) a) ∈ w.asIdeal ↔ _
    rw [show algebraMap (𝓞 F) (𝓞 K) (algebraMap (𝓞 K) (𝓞 F) a) = a from RingOfIntegers.ext (σ.apply_symm_apply _)]
  obtain ⟨e', he'⟩ : ∃ e' : Ext (lf w) (lf v), e'.Over := by subst hu; exact hs.2.2 K F v
  have k1 : ∀ a, e.f (e'.f a) = a := congrFun (DenseRange.equalizer (HeightOneSpectrum.denseRange_algebraMap (K := K) w)
    (e.cont.comp e'.cont) continuous_id (funext fun a => by
      show e.f (e'.f (algebraMap K _ a)) = algebraMap K _ a
      rw [he' a, ho]
      exact congrArg _ (σ.apply_symm_apply a)))
  refine ⟨fun w₀ => ?_, ?_⟩
  · obtain ⟨w', hw', -⟩ := hs.2.1 _ _ (extSymm e e'.f e'.cont k1) w₀
    exact ⟨w', imSymm _ _ _ k1 _ _ hw', imDeg _ (two_le_q w) (by
      obtain ⟨f, hf⟩ := q_under (F := K) v
      exact ⟨f, by rw [← hu]; exact hf⟩) hw'⟩
  · letI := e.f.toAlgebra
    show Module.finrank (lf v).K (lf w).K = 1
    exact finrank_eq_one (1 : (lf w).K) one_ne_zero fun a => ⟨e'.f a, by
      rw [Algebra.smul_def, mul_one]; exact k1 a⟩

end ArtinGaloisProofs.e_e53
