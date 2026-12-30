import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

instance baseGaloisGroupTotallyDisconnected : TotallyDisconnectedSpace (baseGaloisGroup p) := inferInstance

theorem exists_open_normal_subgroup_subset_baseGaloisGroup {V : Set (baseGaloisGroup p)} (hV : IsOpen V) (h1 : (1 : baseGaloisGroup p) ∈ V) :
    ∃ N : Subgroup (baseGaloisGroup p), IsOpen (N : Set (baseGaloisGroup p)) ∧ N.Normal ∧
      (N : Set (baseGaloisGroup p)) ⊆ V := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV h1
  exact ⟨N.toSubgroup, N.toOpenSubgroup.isOpen, N.isNormal', hN⟩

theorem existsOpenNormalCocycleClose_holds : existsOpenNormalCocycleClose p := by
  intro K _ _ I H U hH hU δ hδ
  have hT := hU.2.2
  have hev : ∀ᶠ σ in 𝓝[(H : Set (baseGaloisGroup p))] 1, matrixSupNorm (U σ - infiniteIdentityMatrix) < δ :=
    hT.eventually (Iio_mem_nhds hδ)
  rw [hH.nhdsWithin_eq H.one_mem] at hev
  obtain ⟨W, hW, hWo, hW1⟩ := eventually_nhds_iff.mp hev
  obtain ⟨N, hNo, hNn, hNs⟩ := exists_open_normal_subgroup_subset_baseGaloisGroup p (hWo.inter hH) ⟨hW1, H.one_mem⟩
  exact ⟨N, hNo, fun x hx => (hNs hx).2, hNn, fun σ hσ => (hW σ (hNs hσ).1).le⟩

theorem isUnit_one_add_prime_padicInt : IsUnit (1 + (p : ℤ_[p])) := by
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rw [PadicInt.isUnit_iff]
  have h1 : ‖(1 : ℤ_[p])‖ = 1 := norm_one
  have : ‖(1 : ℤ_[p]) + p‖ = max ‖(1 : ℤ_[p])‖ ‖(p : ℤ_[p])‖ :=
    PadicInt.norm_add_eq_max_of_ne (by rw [h1]; exact hp.ne')
  rw [this, h1]; exact max_eq_left hp.le

theorem exists_cyclotomicCharValue_eq_one_add_prime : ∃ σ : baseGaloisGroup p, cyclotomicCharPadicInt₂ p σ = 1 + (p : ℤ_[p]) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let u : ℤ_[p]ˣ := (isUnit_one_add_prime_padicInt p).unit
  let t : ℕ → Set (baseGaloisGroup p) :=
    fun i => {σ | ‖cyclotomicCharPadicInt₂ p σ - (1 + (p : ℤ_[p]))‖ ≤ (p : ℝ) ^ (-(i : ℤ))}
  have htd : ∀ i, t (i + 1) ⊆ t i := by
    intro i σ hσ
    refine le_trans hσ (zpow_le_zpow_right₀ hp.le ?_)
    push_cast; omega
  have htn : ∀ i, (t i).Nonempty := by
    intro i
    obtain ⟨σ, hσ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.onto_all p i u
    refine ⟨σ, ?_⟩
    have hk : cyclotomicCharPadicInt₂ p σ - (1 + (p : ℤ_[p])) ∈ RingHom.ker (PadicInt.toZModPow (p := p) i) := by
      rw [RingHom.mem_ker, map_sub]
      have : ((u : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) := IsUnit.unit_spec _
      rw [sub_eq_zero]
      simpa [this] using hσ
    rw [PadicInt.ker_toZModPow] at hk
    have := (PadicInt.norm_le_pow_iff_mem_span_pow _ i).mpr hk
    simpa [t] using this
  have htcl : ∀ i, IsClosed (t i) := fun i =>
    isClosed_le (continuous_norm.comp (inertiaCyclotomicChar_cont.sub continuous_const)) continuous_const
  have ht0 : IsCompact (t 0) := isCompact_univ.of_isClosed_subset (htcl 0) (Set.subset_univ _)
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn ht0
    htcl
  refine ⟨σ, ?_⟩
  have hall : ∀ i : ℕ, ‖cyclotomicCharPadicInt₂ p σ - (1 + (p : ℤ_[p]))‖ ≤ ((p : ℝ)⁻¹) ^ i := fun i => by
    have := Set.mem_iInter.mp hσ i
    simpa [t, zpow_neg, zpow_natCast, inv_pow] using this
  have hlim : Tendsto (fun i : ℕ => ((p : ℝ)⁻¹) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)
  have h0 : ‖cyclotomicCharPadicInt₂ p σ - (1 + (p : ℤ_[p]))‖ ≤ 0 := ge_of_tendsto' hlim hall
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

theorem prime_pow_succ_dvd_one_add_prime_pow_sub_one (n m0 : ℕ) :
    ((p : ℤ) ^ (m0 + 1)) ∣ (1 + (p : ℤ)) ^ (p ^ m0 * n) - 1 := by
  have h1 := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := 1 + (p : ℤ)) (b := 1)
    (by simp) m0
  rw [one_pow] at h1
  refine h1.trans ?_
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow ((1 + (p : ℤ)) ^ p ^ m0) 1 n

theorem existsGammaOfLevel_holds : existsGammaOfLevel p := by
  intro H hH m0
  obtain ⟨N, hNo, hNn, hNs⟩ := exists_open_normal_subgroup_subset_baseGaloisGroup p hH H.one_mem
  have : Finite (baseGaloisGroup p ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have hn : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨σ, hσ⟩ := exists_cyclotomicCharValue_eq_one_add_prime p
  set E := p ^ m0 * N.index with hE
  have hγN : σ ^ E ∈ N := by
    rw [hE, mul_comm, pow_mul]; exact N.pow_mem (N.pow_index_mem σ) _
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hEpos : 0 < E := Nat.mul_pos (pow_pos (by omega) _) (Nat.pos_of_ne_zero hn)
  set X : ℕ := (1 + p) ^ E - 1 with hX
  have hge : 1 + p ≤ (1 + p) ^ E := Nat.le_self_pow (by omega) _
  have hX0 : X ≠ 0 := by omega
  have hXint : (X : ℤ) = (1 + (p : ℤ)) ^ E - 1 := by
    rw [hX, Nat.cast_sub (by omega)]; push_cast; ring
  have hdvd : p ^ (m0 + 1) ∣ X := by
    have := prime_pow_succ_dvd_one_add_prime_pow_sub_one p N.index m0
    rw [← hE, ← hXint] at this
    exact_mod_cast this
  set m := padicValNat p X with hm
  have hmm : m0 ≤ m := by
    have := (padicValNat_dvd_iff_le hX0).mp hdvd
    omega
  set u := X / p ^ m with hu
  have hXu : X = p ^ m * u := (Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p))).symm
  have hpu : ¬ p ∣ u := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p := p) hX0
    rw [pow_succ, ← hm]
    rw [hXu]; exact mul_dvd_mul_left _ h
  refine ⟨m, u, σ ^ E, hNs hγN, hmm, hpu, ?_⟩
  have hc : cyclotomicCharPadicInt₂ p (σ ^ E) = cyclotomicCharPadicInt₂ p σ ^ E := by
    simp [cyclotomicCharPadicInt₂, map_pow]
  rw [hc, hσ]
  have : (1 + p ^ m * u : ℕ) = (1 + p) ^ E := by omega
  rw [this]; push_cast; ring

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
