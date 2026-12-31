import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.PowerSeriesExpansion
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteAlgebraDilation
open IsLocalRing MvPowerSeries
set_option linter.unusedSectionVars false

theorem exists_series {N : Type} [CommRing N] (q : PrimeSpectrum N) {n : ℕ} (h : (n : ℕ∞) ≤ q.asIdeal.height) :
    ∃ l : LTSeries (PrimeSpectrum N), RelSeries.last l = q ∧ l.length = n :=
  Order.exists_series_of_le_height q (q.height_eq_orderHeight ▸ h)

variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsIntegrallyClosed O] {σ κ : Type} [Finite σ] [Finite κ]

theorem point_series {N : Type} [CommRing N] [IsDomain N] [Algebra (MvPowerSeries σ O) N]
    [Module.Finite (MvPowerSeries σ O) N] (inj : Function.Injective (algebraMap (MvPowerSeries σ O) N))
    (q : PrimeSpectrum N) {t : σ → O} (ht : ∀ i, t i ∈ maximalIdeal O)
    (hqt : ∀ i, algebraMap (MvPowerSeries σ O) N (X i - C (t i)) ∈ q.asIdeal) :
    ∃ l : LTSeries (PrimeSpectrum N), RelSeries.last l = q ∧ l.length = Nat.card σ := by
  have : IsDomain (MvPowerSeries σ O) := NoZeroDivisors.to_isDomain _
  have : IsNoetherianRing N := IsNoetherianRing.of_finite (MvPowerSeries σ O) N
  have : FaithfulSMul (MvPowerSeries σ O) N := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have : Module.IsTorsionFree (MvPowerSeries σ O) N := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  refine exists_series q ((ps_height ((Ideal.Quotient.mk q.asIdeal).comp (algebraMap (MvPowerSeries σ O) N)) ht
    fun i => Ideal.Quotient.eq.2 (by simpa using hqt i)).trans ?_)
  rw [← RingHom.comap_ker, Ideal.mk_ker]
  have : q.asIdeal.LiesOver (q.asIdeal.comap (algebraMap (MvPowerSeries σ O) N)) := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (q.asIdeal.comap (algebraMap (MvPowerSeries σ O) N)) q.asIdeal]
  exact le_self_add

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
theorem dilate {N : Type} [CommRing N] [IsDomain N] [Algebra (MvPowerSeries σ O) N]
    [Module.Finite (MvPowerSeries σ O) N] (inj : Function.Injective (algebraMap (MvPowerSeries σ O) N))
    {K : Type} [Field K] (ι : O →+* K) (hι : Function.Injective ι) (n₀ : N →+* K)
    (hC : ∀ o, n₀ (algebraMap (MvPowerSeries σ O) N (C o)) = ι o)
    (t : σ → O) (ht : ∀ i, t i ∈ maximalIdeal O) (hnt : ∀ i, n₀ (algebraMap (MvPowerSeries σ O) N (X i)) = ι (t i))
    (g : κ → N) (v : κ → O) (hv : ∀ k, n₀ (g k) = ι (v k))
    (hgen : Algebra.adjoin (MvPowerSeries σ O) (Set.range g) = ⊤)
    (s : κ → O) (hs : ∀ k, s k ≠ 0) {π : O} (hπ : π ∈ maximalIdeal O) (hπ0 : π ≠ 0) :
    ∃ (Q : Ideal (MvPowerSeries (σ ⊕ κ) O)) (θ : N →+* MvPowerSeries (σ ⊕ κ) O ⧸ Q)
      (b : MvPowerSeries (σ ⊕ κ) O ⧸ Q →+* K), Q.IsPrime ∧
      (∀ o, θ (algebraMap (MvPowerSeries σ O) N (C o)) = Ideal.Quotient.mk Q (C o)) ∧
      (∀ i, θ (algebraMap (MvPowerSeries σ O) N (X i)) = Ideal.Quotient.mk Q (C (t i) + C π * X (Sum.inl i))) ∧
      (∀ k, θ (g k) = Ideal.Quotient.mk Q (C (v k) + C (s k) * X (Sum.inr k))) ∧
      (∀ o, b (Ideal.Quotient.mk Q (C o)) = ι o) ∧ (∀ c, b (Ideal.Quotient.mk Q (X c)) = 0) ∧
      (∀ x, b (θ x) = n₀ x) ∧
      ((Nat.card σ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (σ ⊕ κ) O ⧸ Q) := by
  let 𝔮 := RingHom.ker n₀
  have : 𝔮.IsPrime := RingHom.ker_isPrime n₀
  have : IsNoetherianRing N := IsNoetherianRing.of_finite (MvPowerSeries σ O) N
  have : Module.Flat N (Localization.AtPrime 𝔮) := IsLocalization.flat _ 𝔮.primeCompl
  have hfl0 : Module.Flat N (AdicCompletion (maximalIdeal (Localization.AtPrime 𝔮)) (Localization.AtPrime 𝔮)) :=
    Module.Flat.trans N (Localization.AtPrime 𝔮) _
  have hfl : Module.Flat N (ArtinSoluble.CompletedLocal 𝔮) := hfl0
  let A := ArtinSoluble.CompletedLocal 𝔮
  let jO : O →+* A := (algebraMap N A).comp ((algebraMap (MvPowerSeries σ O) N).comp C)
  let _ : Algebra O A := jO.toAlgebra
  have mem : ∀ x : N, algebraMap N A x ∈ maximalIdeal A ↔ n₀ x = 0 := fun x => by
    rw [mem_maximalIdeal, mem_nonunits_iff, ArtinSoluble.CompletedLocal.isUnit_iff, not_not, RingHom.mem_ker]
  have unit : ∀ o : O, o ≠ 0 → IsUnit (jO o) := fun o ho => (ArtinSoluble.CompletedLocal.isUnit_iff 𝔮 _).2 fun h =>
    ho (hι (by rw [map_zero, ← hC]; exact RingHom.mem_ker.1 h))
  let c : σ ⊕ κ → A := Sum.elim
    (fun i => ↑(unit π hπ0).unit⁻¹ * algebraMap N A (algebraMap (MvPowerSeries σ O) N (X i - C (t i))))
    (fun k => ↑(unit (s k) (hs k)).unit⁻¹ * algebraMap N A (g k - algebraMap (MvPowerSeries σ O) N (C (v k))))
  have hc : ∀ i, c i ∈ maximalIdeal A := by
    rintro (i | k)
    · exact Ideal.mul_mem_left _ _ ((mem _).2 (by simp [hnt, hC]))
    · exact Ideal.mul_mem_left _ _ ((mem _).2 (by simp [hv, hC]))
  obtain ⟨ev, hev⟩ := ArtinSoluble.CA.exists_eval (R := O) (maximalIdeal A) c hc
  have evC : ∀ o, ev (C o) = jO o := fun o => ev.commutes o
  obtain ⟨η, hη⟩ : ∃ η : MvPowerSeries σ O →ₐ[O] MvPowerSeries (σ ⊕ κ) O, ∀ i, η (X i) = C (t i) + C π * X (Sum.inl i) := by
    have := ArtinSoluble.CA.isAdicComplete_mvPowerSeries (R := O) (σ ⊕ κ)
    exact ArtinSoluble.CA.exists_eval (R := O) (maximalIdeal (MvPowerSeries (σ ⊕ κ) O))
      (fun i => C (t i) + C π * X (Sum.inl i)) fun i => add_mem (C_mem_max (ht i)) (Ideal.mul_mem_left _ _ (X_mem_max _))
  have ηC : ∀ o, η (C o) = C o := fun o => η.commutes o
  have evX : ∀ i, ev (C (t i) + C π * X (Sum.inl i)) = algebraMap N A (algebraMap (MvPowerSeries σ O) N (X i)) := fun i => by
    simp only [map_add, map_mul, evC, hev, c, Sum.elim_inl, ← mul_assoc, IsUnit.mul_val_inv, one_mul, map_sub]
    simp [jO]
  have evg : ∀ k, ev (C (v k) + C (s k) * X (Sum.inr k)) = algebraMap N A (g k) := fun k => by
    simp only [map_add, map_mul, evC, hev, c, Sum.elim_inr, ← mul_assoc, IsUnit.mul_val_inv, one_mul, map_sub]
    simp [jO]
  have base : ev.toRingHom.comp η.toRingHom = (algebraMap N A).comp (algebraMap (MvPowerSeries σ O) N) := by
    refine ps_unique (maximalIdeal A) (expands ht) _ _ (fun o => by simp [ηC, evC, jO]) (fun i => by simpa [hη] using evX i) fun i => ?_
    change ev (η (X i - C (t i))) ∈ _
    rw [map_sub, hη, ηC, map_sub, evX, evC]
    change algebraMap N A _ - algebraMap N A _ ∈ _
    rw [← map_sub]
    exact (mem _).2 (by simp [hnt, hC])
  have range : ∀ x : N, ∃ h, ev h = algebraMap N A x := fun x => by
    have hx : x ∈ Algebra.adjoin (MvPowerSeries σ O) (Set.range g) := hgen ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨_, evg k⟩
    | algebraMap h => exact ⟨η h, RingHom.congr_fun base h⟩
    | add a b _ _ ha hb => exact ha.elim fun a' ha => hb.elim fun b' hb => ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
    | mul a b _ _ ha hb => exact ha.elim fun a' ha => hb.elim fun b' hb => ⟨a' * b', by rw [map_mul, map_mul, ha, hb]⟩
  obtain ⟨l, hl, hlen⟩ := point_series inj ⟨𝔮, inferInstance⟩ ht fun i => RingHom.mem_ker.2 (by simp [hnt, hC])
  have : (maximalIdeal A).LiesOver (RelSeries.last l).asIdeal :=
    ⟨by rw [hl]; ext x; exact RingHom.mem_ker.trans (mem x).symm⟩
  obtain ⟨L, hLlen, hLlast, hLmap⟩ := Ideal.exists_ltSeries_of_hasGoingDown l (maximalIdeal A)
  let Q := (L.head.asIdeal).comap ev
  have hQ : Q.IsPrime := inferInstance
  choose h hh using range
  have same : ∀ a b, ev a = ev b → Ideal.Quotient.mk Q a = Ideal.Quotient.mk Q b := fun a b e =>
    Ideal.Quotient.eq.2 (by simp [Q, e])
  let θ : N →+* MvPowerSeries (σ ⊕ κ) O ⧸ Q :=
    { toFun := fun x => Ideal.Quotient.mk Q (h x)
      map_one' := (same _ 1 (by rw [hh, map_one, map_one])).trans (map_one _)
      map_zero' := (same _ 0 (by rw [hh, map_zero, map_zero])).trans (map_zero _)
      map_mul' := fun a b => (same _ (h a * h b) (by rw [hh, map_mul, map_mul, hh, hh])).trans (map_mul _ _ _)
      map_add' := fun a b => (same _ (h a + h b) (by rw [hh, map_add, map_add, hh, hh])).trans (map_add _ _ _) }
  have θeq : ∀ x z, ev z = algebraMap N A x → θ x = Ideal.Quotient.mk Q z := fun x z e => same _ _ ((hh x).trans e.symm)
  have Qle : Q ≤ (maximalIdeal A).comap ev := Ideal.comap_mono (le_maximalIdeal L.head.2.ne_top)
  have con : ∀ z : MvPowerSeries (σ ⊕ κ) O, ev z - jO (constantCoeff z) ∈ maximalIdeal A := fun z => by
    obtain ⟨r, hr⟩ := expands_zero z
    have : r = constantCoeff z := by
      have := (Ideal.span_le (I := RingHom.ker constantCoeff)).2 (by rintro _ ⟨i, rfl⟩; simp) hr
      exact (sub_eq_zero.1 (by simpa using this)).symm
    subst this
    rw [← evC, ← map_sub]
    exact (Ideal.span_le (I := (maximalIdeal A).comap ev)).2 (by rintro _ ⟨i, rfl⟩; simpa [hev] using hc i) hr
  let b : MvPowerSeries (σ ⊕ κ) O ⧸ Q →+* K := Ideal.Quotient.lift Q (ι.comp constantCoeff) fun z hz => by
    have h1 : jO (constantCoeff z) ∈ maximalIdeal A := by simpa using sub_mem (Ideal.mem_comap.1 (Qle hz)) (con z)
    rw [RingHom.comp_apply, by_contra (fun h0 : constantCoeff z ≠ 0 => h1 (unit _ h0)), map_zero]
  refine ⟨Q, θ, b, hQ, fun o => θeq _ _ (evC o), fun i => θeq _ _ (evX i), fun k => θeq _ _ (evg k),
    fun o => by simp [b], fun i => by simp [b], fun x => ?_, ?_⟩
  · change ι (constantCoeff (h x)) = n₀ x
    have h1 := con (h x)
    rw [hh] at h1
    change algebraMap N A x - algebraMap N A _ ∈ _ at h1
    rw [← map_sub, mem, map_sub] at h1
    change n₀ x - n₀ (algebraMap (MvPowerSeries σ O) N (C _)) = 0 at h1
    rw [hC, sub_eq_zero] at h1
    exact h1.symm
  · have step : ∀ i j, i < j → (L i).asIdeal.comap ev < (L j).asIdeal.comap ev := fun i j hij => by
      refine lt_of_le_not_ge (Ideal.comap_mono (L.strictMono.monotone hij.le)) fun hle => ?_
      have hlij : (PrimeSpectrum.comap (algebraMap N A) (L i)) < PrimeSpectrum.comap (algebraMap N A) (L j) := by
        have hp : (RelSeries.toList L).Pairwise fun a b => PrimeSpectrum.comap (algebraMap N A) a < PrimeSpectrum.comap (algebraMap N A) b := by
          rw [← List.pairwise_map, hLmap]
          exact List.pairwise_ofFn.2 fun a b hab => l.strictMono hab
        exact List.pairwise_ofFn.1 hp hij
      refine hlij.not_ge fun x hx => ?_
      have hQi : ∀ k, Q ≤ (L k).asIdeal.comap ev := fun k => Ideal.comap_mono (L.strictMono.monotone (Fin.zero_le k))
      simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hx ⊢
      rw [← hh] at hx ⊢
      exact hle hx
    let P : Fin (L.length + 1) → PrimeSpectrum.zeroLocus (Q : Set (MvPowerSeries (σ ⊕ κ) O)) := fun i =>
      ⟨⟨(L i).asIdeal.comap ev, inferInstance⟩, Ideal.comap_mono (L.strictMono.monotone (Fin.zero_le i))⟩
    let M : PrimeSpectrum.zeroLocus (Q : Set (MvPowerSeries (σ ⊕ κ) O)) :=
      ⟨IsLocalRing.closedPoint _, le_maximalIdeal hQ.ne_top⟩
    let S : LTSeries (PrimeSpectrum.zeroLocus (Q : Set (MvPowerSeries (σ ⊕ κ) O))) := LTSeries.mk L.length P fun i j hij => step i j hij
    have top : RelSeries.last S < M := by
      refine lt_of_le_not_ge (le_maximalIdeal (Ideal.IsPrime.ne_top (RelSeries.last S).1.2)) fun hM => ?_
      have := hM (C_mem_max (σ := σ ⊕ κ) hπ)
      change ev (C π) ∈ (L (Fin.last _)).asIdeal at this
      rw [evC] at this
      exact (L (Fin.last _)).2.ne_top (Ideal.eq_top_of_isUnit_mem _ this (unit π hπ0))
    rw [ringKrullDim_quotient]
    refine le_trans (le_of_eq ?_) (Order.LTSeries.length_le_krullDim (S.snoc M top))
    simp [S]
    exact (hLlen.trans hlen).symm
end ArtinAllFieldsProofs.FiniteAlgebraDilation
