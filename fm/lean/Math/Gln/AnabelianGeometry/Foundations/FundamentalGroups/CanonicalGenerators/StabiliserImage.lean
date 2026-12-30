import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.PrimitiveRoot

noncomputable section

namespace PadicSections
namespace G
namespace StabiliserPowerClasses

open B FrattiniFrame CyclicSubgroupClosure ConjugacyStableCyclicCoset CanonicalGeneratorsOverPlace
open Pointwise

theorem pow_mem_powerClassSet {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {c x : G} {N : ℕ} {u : ℤ} (hx : x ∈ conjugateCosetSet c N u) (n : ℕ) : x ^ n ∈ conjugateCosetSet c N (u * n) := by
  obtain ⟨f, w, hw, rfl⟩ := hx
  have hNc : zc (c ^ N) ≤ zc c := zc_le_of_isClosed_of_mem (isClosed_zc c) ((zc c).pow_mem (mem_cyclicClosure_self c) _)
  have hcomm : Commute (c ^ u) w :=
    CanonicalGeneratorsUnderMarking.mul_comm_of_mem_cyclicClosure ((zc c).zpow_mem (mem_cyclicClosure_self c) u) (hNc hw)
  refine ⟨f, w ^ n, (zc _).pow_mem hw n, ?_⟩
  rw [conj_pow, hcomm.mul_pow, ← zpow_natCast (c ^ u), ← zpow_mul]

theorem inv_mod {N i : ℕ} (hN : 0 < N) (h : i.Coprime N) :
    ∃ i' : ℕ, ∃ r : ℤ, (i : ℤ) * i' - 1 = N * r := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨(a % (N : ℤ)).toNat, -b - i * (a / (N : ℤ)), ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg a hN'.ne')]
  have := Int.emod_add_mul_ediv a (N : ℤ)
  have e : a % (N : ℤ) = a - N * (a / N) := by linarith
  rw [e]; linear_combination hab

section

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  (hT : twTowHyp k L A l S) {b : ℕ} (hY : HasY k L A l b S) {z : ℕ → k} (hz : twRoots k l z)
  (al : towerGaloisGroup₂ k L A l S ≃ₜ* F) (c f₀ : F) (V : HPlace k L) (hVS : V ∈ S) (W₀ : towerPlace k L A l S)
  (hW₀ : W₀.1.comap (algebraMap L _) = V.1)
  (hmk : (twStab W₀).map al.toMulEquiv.toMonoidHom =
      MulAut.conj f₀ • (Subgroup.zpowers c).topologicalClosure)

include hT hW₀ hmk in
theorem exists_mem_kset_of_mem_twStab {W : towerPlace k L A l S} (hW : W.1.comap (algebraMap L _) = V.1)
    {σ : towerGaloisGroup₂ k L A l S} (hσ : σ ∈ twStab W) : ∃ u : ℤ, al σ ∈ conjugateCosetSet c (l ^ b) u := by
  obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l S (CanonicalGeneratorsOverPlace.base_of hT) W₀ W (by rw [hW, hW₀])
  have h1 : g⁻¹ * σ * g ∈ twStab W₀ := by
    intro a
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    have h3 := hg (g a)
    rw [AlgEquiv.symm_apply_apply] at h3
    rw [← hg, ← h3]
    exact hσ (g a)
  have h2 := (CanonicalGeneratorsUnderMarking.stab_iff al c f₀ W₀ hmk (al (g⁻¹ * σ * g))).1 (by simpa using h1)
  obtain ⟨j, -, w, hw, e⟩ := cover (pow_pos hT.2.2.2.2.2.1.pos b) c h2
  refine ⟨j, al g * f₀, w, hw, ?_⟩
  calc al σ = al g * f₀ * (f₀⁻¹ * al (g⁻¹ * σ * g) * f₀) * (al g * f₀)⁻¹ := by
        simp only [map_mul, map_inv]; group
    _ = _ := by rw [e, zpow_natCast]

include hT hY hz hVS hW₀ hmk in
theorem side (hsep : InertiaGroupsSeparated) (hb1 : 1 < l ^ b) {v : ℤ}
    (hform : (al : towerGaloisGroup₂ k L A l S → F) '' CanonicalGeneratorsUnderMarking.canonicalGeneratorsOver l b z V = conjugateCosetSet c (l ^ b) v)
    {ζ : k} (h : IsPrimitiveRoot ζ (l ^ b)) {W : towerPlace k L A l S}
    (hW : W.1.comap (algebraMap L _) = V.1) {x : F} {u : ℤ} (hx : x ∈ conjugateCosetSet c (l ^ b) u)
    (hc : IsCanonicalGeneratorAtLevel l b ζ W (al.symm x)) :
    ∃ (i i' : ℕ) (r s : ℤ), z b ^ i = ζ ∧ (i : ℤ) * i' - 1 = (l ^ b : ℕ) * r ∧
      u * i' - v = (l ^ b : ℕ) * s := by
  have _ := CanonicalGeneratorsUnderMarking.t2F hT hY hz al c f₀ V hVS W₀ hW₀ hmk
  have hN0 : 0 < l ^ b := by omega
  haveI : NeZero (l ^ b) := ⟨by omega⟩
  obtain ⟨i, -, hi⟩ := (hz b).1.eq_pow_of_pow_eq_one h.pow_eq_one
  have hcop : i.Coprime (l ^ b) := ((hz b).1.pow_iff_coprime hN0 i).1 (hi ▸ h)
  obtain ⟨i', r, hr⟩ := inv_mod hN0 hcop
  have hζ0 : ζ ≠ 0 := h.ne_zero (by omega)
  have hz0 : z b ≠ 0 := (hz b).1.ne_zero (by omega)
  have hpow := CanonicalGeneratorMarking.canonicalGenerator_pow hζ0 hc i'
  have hzi : ζ ^ i' = z b := by
    rw [← hi, ← pow_mul, ← zpow_natCast]
    push_cast
    rw [show (i : ℤ) * i' = 1 + ((l ^ b : ℕ) : ℤ) * r by linarith, zpow_add₀ hz0, zpow_mul,
      zpow_natCast, (hz b).1.pow_eq_one]
    simp
  rw [hzi] at hpow
  have hmemV : x ^ i' ∈ (al : towerGaloisGroup₂ k L A l S → F) '' CanonicalGeneratorsUnderMarking.canonicalGeneratorsOver l b z V :=
    ⟨al.symm x ^ i', ⟨W, hW, hpow⟩, by simp⟩
  rw [hform] at hmemV
  obtain ⟨f, w, hw, e⟩ := pow_mem_powerClassSet hx i'
  have h5 := CanonicalGeneratorsUnderMarking.pin hT hY hz al c f₀ V hVS W₀ hW₀ hmk hsep hb1 hform hw (e ▸ hmemV)
  obtain ⟨s, hs⟩ := CanonicalGeneratorsUnderMarking.ord hT hY hz al c f₀ V hVS W₀ hW₀ hmk _ h5
  exact ⟨i, i', r, s, hi, hr, hs⟩

include hT hY hz hVS hW₀ hmk in
theorem root_zpow_eq_root_zpow_of_canonicalGenerator (hsep : InertiaGroupsSeparated) (hb1 : 1 < l ^ b) {ζ₁ ζ₂ : k} (h₁ : IsPrimitiveRoot ζ₁ (l ^ b))
    (h₂ : IsPrimitiveRoot ζ₂ (l ^ b)) {W₁ W₂ : towerPlace k L A l S}
    (hW₁ : W₁.1.comap (algebraMap L _) = V.1) (hW₂ : W₂.1.comap (algebraMap L _) = V.1)
    {x₁ x₂ : F} {u₁ u₂ : ℤ} (hx₁ : x₁ ∈ conjugateCosetSet c (l ^ b) u₁) (hx₂ : x₂ ∈ conjugateCosetSet c (l ^ b) u₂)
    (hc₁ : IsCanonicalGeneratorAtLevel l b ζ₁ W₁ (al.symm x₁)) (hc₂ : IsCanonicalGeneratorAtLevel l b ζ₂ W₂ (al.symm x₂)) :
    ζ₁ ^ u₂ = ζ₂ ^ u₁ := by
  obtain ⟨v, -, hform⟩ := CanonicalGeneratorsUnderMarking.form hT hY hz al c f₀ V hVS W₀ hW₀ hmk
  obtain ⟨i₁, i₁', r₁, s₁, hi₁, hr₁, hs₁⟩ :=
    side hT hY hz al c f₀ V hVS W₀ hW₀ hmk hsep hb1 hform h₁ hW₁ hx₁ hc₁
  obtain ⟨i₂, i₂', r₂, s₂, hi₂, hr₂, hs₂⟩ :=
    side hT hY hz al c f₀ V hVS W₀ hW₀ hmk hsep hb1 hform h₂ hW₂ hx₂ hc₂
  have hz0 : z b ≠ 0 := (hz b).1.ne_zero (by omega)
  rw [← hi₁, ← hi₂, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  rw [show (i₁ : ℤ) * u₂ = i₂ * u₁ + ((l ^ b : ℕ) : ℤ) *
      (-(i₁ * u₂ * r₂) + i₁ * i₂ * s₂ + i₂ * u₁ * r₁ - i₁ * i₂ * s₁) by
    linear_combination (-(i₁ : ℤ) * u₂) * hr₂ + ((i₁ : ℤ) * i₂) * hs₂ + ((i₂ : ℤ) * u₁) * hr₁ -
      ((i₁ : ℤ) * i₂) * hs₁,
    zpow_add₀ hz0, zpow_mul (z b) ((l ^ b : ℕ) : ℤ), zpow_natCast, (hz b).1.pow_eq_one, one_zpow,
    mul_one]

include hT hY hz hVS hW₀ hmk in
theorem mem_kset_of_canonicalGenerator (hsep : InertiaGroupsSeparated) (hb1 : 1 < l ^ b) {ζ : k} (h : IsPrimitiveRoot ζ (l ^ b))
    {W₁ : towerPlace k L A l S} (hW₁ : W₁.1.comap (algebraMap L _) = V.1)
    (hc₁ : IsCanonicalGeneratorAtLevel l b ζ W₁ (al.symm c)) {a : ℕ} (ha : IsPrimitiveRoot (ζ ^ a) (l ^ b))
    {W₂ : towerPlace k L A l S} (hW₂ : W₂.1.comap (algebraMap L _) = V.1) {x : F}
    (hc₂ : IsCanonicalGeneratorAtLevel l b (ζ ^ a) W₂ (al.symm x)) : x ∈ conjugateCosetSet c (l ^ b) a := by
  obtain ⟨u, hu⟩ := exists_mem_kset_of_mem_twStab (b := b) hT al c f₀ V W₀ hW₀ hmk hW₂ hc₂.1
  rw [ContinuousMulEquiv.apply_symm_apply] at hu
  have h1 : c ∈ conjugateCosetSet c (l ^ b) 1 := ⟨1, 1, (zc _).one_mem, by simp⟩
  have e := root_zpow_eq_root_zpow_of_canonicalGenerator hT hY hz al c f₀ V hVS W₀ hW₀ hmk hsep hb1 h ha hW₁ hW₂ h1 hu hc₁ hc₂
  have hζ0 : ζ ≠ 0 := h.ne_zero (by omega)
  rw [zpow_one, ← zpow_natCast] at e
  have hd : ((l ^ b : ℕ) : ℤ) ∣ u - a := by
    rw [← h.zpow_eq_one_iff_dvd, zpow_sub₀ hζ0, e, div_self (zpow_ne_zero _ hζ0)]
  rw [← conjugateCosetSet_eq_of_dvd hd]; exact hu

end

end StabiliserPowerClasses
end G
end PadicSections

end
