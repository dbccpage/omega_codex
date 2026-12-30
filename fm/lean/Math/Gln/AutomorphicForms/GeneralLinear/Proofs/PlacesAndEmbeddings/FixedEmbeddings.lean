import Gln.AutomorphicForms.GeneralLinear.PlacesAndEmbeddings.Statement

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical Pointwise
noncomputable section
namespace GeneralLinearForms.Proofs₂.FixedEmbeddings
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.PlacesAndEmbeddings

lemma core {G : Type*} [Group G] [Finite G] (σ s : G) (H : G → Prop) (a f' : ℕ) (hf' : 0 < f') (ho : orderOf σ = a * f')
    (hs : orderOf s = f') (h : ∀ τ, τ ∈ Subgroup.zpowers s ↔ H τ ∧ τ ∈ Subgroup.zpowers σ) (j : ℕ) :
    H (σ ^ j) ↔ a ∣ j := by
  have hmem : ∀ j : ℕ, H (σ ^ j) ↔ σ ^ j ∈ Subgroup.zpowers s := fun j =>
    ⟨fun hh => (h _).2 ⟨hh, Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) j⟩, fun hh => ((h _).1 hh).1⟩
  rw [hmem]
  constructor
  · rintro ⟨i, hi⟩
    have h1 : σ ^ (j * f') = 1 := by
      rw [pow_mul, ← hi]
      change (s ^ i) ^ f' = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hs, pow_orderOf_eq_one, one_zpow]
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [ho] at h2
    exact Nat.dvd_of_mul_dvd_mul_right hf' h2
  · rintro ⟨c, rfl⟩
    rw [pow_mul]
    apply Subgroup.pow_mem
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 ((h s).1 (Subgroup.mem_zpowers s)).2
    change σ ^ n = s at hn
    have h1 := orderOf_pow (n := n) σ
    rw [hn, hs, ho] at h1
    have hd : Nat.gcd (a * f') n ∣ a * f' := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (a * f') n * f' = a * f' := by
      have h5 := Nat.mul_div_cancel' hd
      rwa [← h1] at h5
    have h3 : Nat.gcd (a * f') n = a := Nat.eq_of_mul_eq_mul_right hf' h2
    have h4 := Nat.gcd_eq_gcd_ab (a * f') n
    rw [h3] at h4
    refine ⟨Nat.gcdB (a * f') n, ?_⟩
    change s ^ _ = _
    rw [← zpow_natCast σ a, h4, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← ho, pow_orderOf_eq_one, hn]
    simp

section
variable (k E L : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Field L] [NumberField L]
  [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]

lemma gal_res (τ : Gal(L/E)) (P : Pl L) : Hk.gal (AlgEquiv.restrictScalarsHom k τ) P = Hk.gal τ P := by
  apply HeightOneSpectrum.ext
  change (AlgEquiv.restrictScalarsHom k τ) • P.asIdeal = τ • P.asIdeal
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  rfl

lemma tower [IsGalois k L] (P : Pl L) (σ : Gal(L/k)) (σ' : Gal(L/E)) (h : Frb k P σ) (h' : Frb E P σ') (a : ℕ)
    (ha : P.asIdeal.inertiaDeg (𝓞 k) = a * P.asIdeal.inertiaDeg (𝓞 E)) (hp : 0 < P.asIdeal.inertiaDeg (𝓞 E)) (j : ℕ) :
    (∀ x : E, (σ ^ j) (algebraMap E L x) = algebraMap E L x) ↔ a ∣ j := by
  refine core σ (AlgEquiv.restrictScalarsHom k σ') (fun τ => ∀ x : E, τ (algebraMap E L x) = algebraMap E L x) a _ hp
    (h.2.trans ha) ?_ ?_ j
  · rw [orderOf_injective _ (AlgEquiv.restrictScalars_injective k) σ']
    exact h'.2
  · intro τ
    rw [← h.1 τ, ← MonoidHom.map_zpowers, Subgroup.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun x => t.commutes x, ?_⟩
      rw [gal_res]
      exact (h'.1 t).2 ht
    · rintro ⟨h1, h2⟩
      let t : Gal(L/E) := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) h1
      have ht : AlgEquiv.restrictScalarsHom k t = τ := by ext x; rfl
      refine ⟨t, ?_, ht⟩
      rw [← h'.1 t, ← gal_res k, ht]
      exact h2
end

theorem main : Hk.St_gal → FrobeniusUnramifiedDecompositionGroupCyclic → PlacesAlongEmbeddingTower → St_fix := by
  intro _ hfrb htwr k E L _ _ _ _ _ _ _ _ _ N T hT P hP σ hσ g j
  obtain ⟨-, h2, h3, -⟩ := (htwr k E L g).1 P
  letI : Algebra E L := g.toRingHom.toAlgebra
  haveI : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  haveI : IsGalois E L := IsGalois.tower_top_of_isGalois k E L
  obtain ⟨σ', hσ'⟩ := hfrb E L N T hT P hP
  exact tower k E L P σ σ' hσ hσ' _ h2 h3 j

end GeneralLinearForms.Proofs₂.FixedEmbeddings
