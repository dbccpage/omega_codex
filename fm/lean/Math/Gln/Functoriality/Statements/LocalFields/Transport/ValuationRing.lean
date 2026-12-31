import Gln.Functoriality.Statements.LocalFields.Transport.Defs
import Gln.Functoriality.Statements.LocalFields.Transport.PadicEmbedding
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
open Filter Topology IsDedekindDomain ValuativeRel
open scoped WithZero
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalFieldTransport
namespace FieldIsoValuationRing

theorem hom_eq {G : Type*} [Group G] (g h : G →* Multiplicative ℤ) (hg : Function.Surjective g)
    (hh : Function.Surjective h) (H : ∀ a, (g a).toAdd ≤ 0 ↔ (h a).toAdd ≤ 0) (a : G) : g a = h a := by
  obtain ⟨u, hu⟩ := hg (Multiplicative.ofAdd 1)
  have hu' : (g u).toAdd = 1 := by rw [hu]; rfl
  have key : ∀ b, (h b).toAdd = (g b).toAdd * (h u).toAdd := by
    intro b
    have g0 : (g (b * (u ^ (g b).toAdd)⁻¹)).toAdd = 0 := by
      simp [hu']
    have h1 := (H _).1 g0.le
    have h2 := (H (b * (u ^ (g b).toAdd)⁻¹)⁻¹).1 (by rw [map_inv, toAdd_inv, g0]; simp)
    rw [map_inv, toAdd_inv] at h2
    have h3 : (h (b * (u ^ (g b).toAdd)⁻¹)).toAdd = 0 := by omega
    simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, smul_eq_mul] at h3
    omega
  have hm : 0 < (h u).toAdd := by
    by_contra h4
    have := (H u).2 (not_lt.1 h4)
    omega
  obtain ⟨b, hb⟩ := hh (Multiplicative.ofAdd 1)
  have h5 : (h b).toAdd = 1 := by rw [hb]; rfl
  have h6 := key b
  rw [h5] at h6
  have h7 : (h u).toAdd = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h6.symm with h8 | h8
    · exact h8.2
    · omega
  have h9 := key a
  rw [h7, mul_one] at h9
  exact Multiplicative.toAdd.injective h9.symm

def lg {G : Type*} [Group G] (f : G →* ℤᵐ⁰) : G →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (WithZero.log (f a))
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, WithZero.log_mul ((Group.isUnit a).map f).ne_zero ((Group.isUnit b).map f).ne_zero]; rfl

theorem logValuation_nonpos_iff {G : Type*} [Group G] (f : G →* ℤᵐ⁰) (a : G) : (lg f a).toAdd ≤ 0 ↔ f a ≤ 1 := by
  have h0 : f a ≠ 0 := ((Group.isUnit a).map f).ne_zero
  change WithZero.log (f a) ≤ 0 ↔ _
  rw [← WithZero.exp_log h0, WithZero.log_exp, ← WithZero.exp_zero, WithZero.exp_le_exp]

theorem logValuation_surjective {G : Type*} [Group G] (f : G →* ℤᵐ⁰) (hf : ∀ n : ℤ, ∃ a, f a = WithZero.exp n) :
    Function.Surjective (lg f) := fun n => by
  obtain ⟨a, ha⟩ := hf n.toAdd
  exact ⟨a, by change Multiplicative.ofAdd (WithZero.log (f a)) = n; rw [ha, WithZero.log_exp]; rfl⟩

variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF} (c : k.K ≃+* x.K)

theorem lt_iff (c1 : Continuous c) (c2 : Continuous c.symm) (a : k.K) :
    valuation k.K a < 1 ↔ ‖c a‖ < 1 := by
  constructor
  · intro h
    by_cases h0 : a = 0
    · simp [h0]
    by_contra h1
    have hS : c ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : k.K) :=
      c1.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.ball_mem_nhds _ one_pos)
    obtain ⟨γ, hγ⟩ := IsValuativeTopology.mem_nhds_iff.1 hS
    obtain ⟨n, -, hn⟩ := LocalCorrespondence.PadicEmbeddingLocalField.arch k.K h0 h γ
    have h2 : a ^ n ∈ c ⁻¹' Metric.ball 0 1 :=
      hγ ⟨a ^ n, by simpa [map_pow] using hn, zero_add _⟩
    have h3 : ‖c a‖ ^ n < 1 := by simpa [map_pow, norm_pow] using h2
    exact absurd h3 (not_lt.2 (one_le_pow₀ (not_lt.1 h1)))
  · intro h
    have h1 : Tendsto (fun n : ℕ => c a ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
    have h2 : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) := by
      have := (c2.tendsto 0).comp h1
      simpa [Function.comp_def, map_pow] using this
    have hS : {z : k.K | valuation k.K z < 1} ∈ 𝓝 (0 : k.K) :=
      IsValuativeTopology.mem_nhds_iff.2 ⟨1, fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hz
        simpa using hw⟩
    obtain ⟨n, hn, hn0⟩ := ((h2.eventually hS).and (eventually_gt_atTop 0)).exists
    by_contra h3
    have h4 : valuation k.K a ^ n < 1 := by simpa [map_pow] using hn
    exact absurd h4 (not_lt.2 (one_le_pow₀ (not_lt.1 h3)))

theorem le_iff (c1 : Continuous c) (c2 : Continuous c.symm) (a : k.K) :
    valuation k.K a ≤ 1 ↔ ‖c a‖ ≤ 1 := by
  by_cases h0 : a = 0
  · simp [h0]
  have h := lt_iff c c1 c2 a⁻¹
  have h1 : valuation k.K a ≠ 0 := by simpa using h0
  have h2 : ‖c a‖ ≠ 0 := by simpa using h0
  rw [map_inv₀, map_inv₀, norm_inv, inv_lt_one₀ (norm_pos_iff.2 (by simpa using h0)),
    inv_lt_one₀ (zero_lt_iff.2 h1)] at h
  simpa only [not_lt] using not_congr h

theorem mem_iff (c1 : Continuous c) (c2 : Continuous c.symm) (a : k.K) :
    a ∈ k.O ↔ ‖c a‖ ≤ 1 := by
  rw [← le_iff c c1 c2]; exact Iff.rfl

theorem q_eq (c1 : Continuous c) (c2 : Continuous c.symm) : k.q = x.q := by
  have m1 : ∀ a : k.K, a ∈ k.O ↔ c a ∈ x.v.adicCompletionIntegers x.F := fun a => by
    rw [mem_iff c c1 c2, HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff]
  let φ : k.O ≃+* x.v.adicCompletionIntegers x.F :=
    { toFun := fun a => ⟨c a.1, (m1 _).1 a.2⟩
      invFun := fun b => ⟨c.symm b.1, (m1 _).2 (by simp)⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have := Nat.card_congr (IsLocalRing.ResidueField.mapEquiv φ).toEquiv
  rw [AutomorphyLiftingStatement.card_res] at this
  exact this

theorem ab_eq (c1 : Continuous c) (c2 : Continuous c.symm) (a : k.K) : ‖c a‖ = k.ab a := by
  by_cases h0 : a = 0
  · simp [h0, LocalLanglandsLocalField.LF.ab]
  let φ := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt k.K
  let f1 : k.Kˣ →* ℤᵐ⁰ :=
    { toFun := fun u => φ (valuation k.K u.1), map_one' := by simp, map_mul' := fun a b => by simp }
  let f2 : k.Kˣ →* ℤᵐ⁰ :=
    { toFun := fun u => Valued.v (c u.1), map_one' := by simp, map_mul' := fun a b => by simp }
  have s1 : Function.Surjective (lg f1) := logValuation_surjective f1 fun n => by
    obtain ⟨b, hb⟩ := valuation_surjective (φ.symm (WithZero.exp n))
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero] at hb
      have h1 := congrArg φ hb
      rw [map_zero, OrderMonoidIso.apply_symm_apply] at h1
      exact WithZero.exp_ne_zero h1.symm
    refine ⟨Units.mk0 b hb0, ?_⟩
    change φ (valuation k.K b) = _
    rw [hb, OrderMonoidIso.apply_symm_apply]
  have s2 : Function.Surjective (lg f2) := logValuation_surjective f2 fun n => by
    obtain ⟨y, hy⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective x.F x.v (WithZero.exp n)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact WithZero.exp_ne_zero hy.symm
    refine ⟨Units.mk0 (c.symm y) (by simpa using hy0), ?_⟩
    change Valued.v (c (c.symm y)) = _
    rw [c.apply_symm_apply, hy]
  have H : ∀ u, (lg f1 u).toAdd ≤ 0 ↔ (lg f2 u).toAdd ≤ 0 := fun u => by
    rw [logValuation_nonpos_iff, logValuation_nonpos_iff]
    change φ (valuation k.K u.1) ≤ 1 ↔ Valued.v (c u.1) ≤ 1
    rw [← Valued.toNormedField.norm_le_one_iff, ← le_iff c c1 c2, ← map_one φ]
    exact φ.strictMono.le_iff_le
  have h := hom_eq (lg f1) (lg f2) s1 s2 H (Units.mk0 a h0)
  have h' : WithZero.log (φ (valuation k.K a)) = WithZero.log (Valued.v (c a)) :=
    Multiplicative.ofAdd.injective h
  have hc : Valued.v (c a) ≠ 0 := by simpa using h0
  rw [SymplecticTransfer.norm_of_val x.v (WithZero.exp_log hc).symm, LocalLanglandsLocalField.LF.ab, if_neg h0, q_eq c c1 c2, h']
  rfl

end FieldIsoValuationRing

theorem fieldIso_preserves_valuation : ValuationPreservedByHomeomorphicIso := fun _ _ c c1 c2 =>
  ⟨FieldIsoValuationRing.ab_eq c c1 c2, FieldIsoValuationRing.mem_iff c c1 c2, FieldIsoValuationRing.q_eq c c1 c2⟩
end LocalFieldTransport
end
