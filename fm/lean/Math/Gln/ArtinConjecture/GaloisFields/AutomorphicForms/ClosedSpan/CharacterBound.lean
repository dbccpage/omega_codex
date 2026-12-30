import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.GaloisInduction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Aut ArtinGalois.Pair

section gl1
variable {F : Type} [Field F] [NumberField F]

theorem exists_unif' (v : RamanujanSelberg.Pl F) : ∃ ϖ : (v.adicCompletion F)ˣ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer F
  have h : Valued.v (p : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hp]
  refine ⟨Units.mk0 _ fun h0 => ?_, h⟩
  rw [h0, map_zero] at h
  exact WithZero.zero_ne_coe h

theorem generalLinear_fin_one_mul_comm₂ {R : Type} [CommRing R] (a b : GL (Fin 1) R) : a * b = b * a := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Units.val_mul, mul_comm]

theorem hecke_one (v : RamanujanSelberg.Pl F) (φ : RamanujanSelberg.G F 1 → ℂ)
    (hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g) (t : GL (Fin 1) (v.adicCompletion F))
    (g : RamanujanSelberg.G F 1) : RamanujanSelberg.hecke v t φ g = φ (g * RamanujanSelberg.finitePlaceEmbedding v t) := by
  unfold RamanujanSelberg.hecke
  have horb : MulAction.orbit (RamanujanSelberg.KO v 1) (t : GL (Fin 1) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v 1) = {(t : _ ⧸ _)} := by
    ext h
    constructor
    · rintro ⟨k, rfl⟩
      change (QuotientGroup.mk ((k : GL (Fin 1) (v.adicCompletion F)) * t) : _ ⧸ RamanujanSelberg.KO v 1) = QuotientGroup.mk t
      rw [QuotientGroup.eq, mul_inv_rev, generalLinear_fin_one_mul_comm₂ t⁻¹, inv_mul_cancel_right]
      exact inv_mem k.2
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [horb, finsum_mem_singleton]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v 1) t
  rw [hk, map_mul, ← mul_assoc, hK k k.2]

theorem sat_one_bound (χ : RamanujanSelberg.Form F) (h : χ.n = 1) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ)
    (ha : RamanujanSelberg.Sat v χ.φ a) : ∃ α : ℂ, a = {α} ∧ ‖α‖ ≤ 1 := by
  obtain ⟨n, pos, φ, cusp⟩ := χ
  simp only at h
  subst h
  obtain ⟨hcard, hK, hH⟩ := ha
  obtain ⟨α, rfl⟩ := Multiset.card_eq_one.1 hcard
  refine ⟨α, rfl, ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_unif' v
  set u := RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 ϖ : GL (Fin 1) (v.adicCompletion F))
  have e1 : ∀ g, φ (g * u) = α * φ g := by
    intro g
    have := hH ϖ hϖ 1 le_rfl g
    rw [hecke_one v φ hK] at this
    rw [this]
    simp [Multiset.esymm, Multiset.powersetCard_one]
  have e2 : ∀ m g, φ (g * u ^ m) = α ^ m * φ g := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ih => intro g; rw [pow_succ, ← mul_assoc, e1, ih, pow_succ]; ring
  obtain ⟨C, hC⟩ := cusp.bdd
  obtain ⟨g0, hg0⟩ : ∃ g0, φ g0 ≠ 0 := by
    by_contra hc; push Not at hc; exact cusp.ne (funext hc)
  by_contra hα
  push Not at hα
  have hpos : 0 < ‖φ g0‖ := norm_pos_iff.2 hg0
  have ht : Tendsto (fun m : ℕ => ‖α‖ ^ m * ‖φ g0‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hα).atTop_mul_const hpos
  obtain ⟨m, hm⟩ := (ht.eventually_gt_atTop C).exists
  have := hC (g0 * u ^ m)
  rw [e2, norm_mul, norm_pow] at this
  linarith

theorem norm_character_data_le_one (χ : RamanujanSelberg.Form F) (h : χ.n = 1) (v : RamanujanSelberg.Pl F) (m : ℕ) : ‖cuspFormDatum χ v m‖ ≤ 1 := by
  unfold cuspFormDatum sat
  split_ifs with hs
  · obtain ⟨α, he, hα⟩ := sat_one_bound χ h v _ hs.choose_spec
    rw [he]
    simp only [ps, Multiset.map_singleton, Multiset.sum_singleton, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hα
  · simp [ps]

end gl1
end ArtinGaloisProofs.e_s3
