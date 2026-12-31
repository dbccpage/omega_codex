import Gln.ArtinConjecture.GaloisFields.Parts.Part10
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.Main
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

theorem two_le_residueCard₂ {k : Fld} [NumberField k] (w : RamanujanSelberg.Pl k) : (2 : ℝ) ≤ RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
  have : 2 ≤ Ideal.absNorm w.asIdeal := by omega
  exact_mod_cast this

theorem T_ge {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) : (2 : ℝ) ^ e ≤ Tw.T e := by
  unfold ArtinGalois.FieldTowers.Tower.T
  calc (2 : ℝ) ^ e ≤ ((2 : ℝ) ^ e) ^ Tw.Sd.card :=
        le_self_pow₀ (one_le_pow₀ (by norm_num)) (Finset.card_pos.2 Tw.ne).ne'
    _ = ∏ w ∈ Tw.Sd, (2 : ℝ) ^ e := (Finset.prod_const _).symm
    _ ≤ ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ e :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => pow_le_pow_left₀ (by norm_num) (two_le_residueCard₂ w) e

theorem T_large {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (T₀ : ℝ) :
    ∃ e₀ : ℕ, ∀ e ≥ e₀, T₀ ≤ Tw.T e := by
  obtain ⟨e₀, he₀⟩ := pow_unbounded_of_one_lt T₀ (by norm_num : (1 : ℝ) < 2)
  exact ⟨e₀, fun e he => he₀.le.trans ((pow_le_pow_right₀ (by norm_num) he).trans (T_ge Tw e))⟩


def iota {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} (q : ArtinGalois.InducedDatumApproximation.PS Tw.toTower) : (places k).P :=
  (Equiv.ofBijective _ (ArtinGaloisProofs.g1true.toPlaceNat_bij (k := k))).symm (q.1.1, q.2 - 1)

theorem iota_spec {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} (q : ArtinGalois.InducedDatumApproximation.PS Tw.toTower) (hq : 0 < q.2) :
    wOf (iota q) = q.1.1 ∧ ArtinGalois.AW.Places.deg (iota q) = q.2 := by
  have h := (Equiv.ofBijective _ (ArtinGaloisProofs.g1true.toPlaceNat_bij (k := k))).apply_symm_apply (q.1.1, q.2 - 1)
  change ArtinGaloisProofs.g1true.toPlaceNat (iota q) = _ at h
  simp only [ArtinGaloisProofs.g1true.toPlaceNat, Prod.mk.injEq] at h
  refine ⟨h.1, ?_⟩
  have : 0 < ArtinGalois.AW.Places.deg (iota q) := (iota q).1.2.2.pos
  omega

theorem iota_inj {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} {q q' : ArtinGalois.InducedDatumApproximation.PS Tw.toTower}
    (hq : 0 < q.2) (hq' : 0 < q'.2) (h : iota q = iota q') : q = q' := by
  have a := iota_spec q hq
  have b := iota_spec q' hq'
  rw [h] at a
  exact Prod.ext (Subtype.ext (a.1.symm.trans b.1)) (a.2.symm.trans b.2)

theorem satAt_val {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (t : Tw.Dat)
    (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) : satAt Tw t w.1 = t w := by
  rw [satAt, dif_pos w.2]


theorem sum_bridge {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (hM : MemShape) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw) (hN : Tw.N = 2 * n + 1) (i : Fam Tw) (τ : Mem Tw i)
    (s : Finset (ArtinGalois.InducedDatumApproximation.PS Tw.toTower)) (b : ArtinGalois.InducedDatumApproximation.PS Tw.toTower → ℂ) (hs : ∀ q ∈ s, 0 < q.2) :
    ∑ p ∈ s.image iota, (∑ q ∈ s.filter (fun q => iota q = p), b q) *
        (worldOfWeightMass T Tw n gc D).tracePowerAtPrime i p ((worldOfWeightMass T Tw n gc D).ev i τ).2 =
      ∑ q ∈ s, b q * ps (τ.1 q.1) q.2 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm' (t' := s) (s' := fun q => {iota q})]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_singleton]
    have hsp := iota_spec q (hs q hq)
    have hw : wOf (iota q) ∉ Tw.S := hsp.1 ▸ q.1.2
    rw [ArtinGaloisProofs.g1true.trace_eq_satake_power_sum hM hk T Tw n gc D hN i τ (iota q) hw, hsp.2]
    congr 2
    rw [hsp.1, satAt_val Tw τ.1 q.1]
  · intro p q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hq, h⟩; exact ⟨h.symm, hq⟩
    · rintro ⟨h, hq⟩; exact ⟨⟨q, hq, h.symm⟩, hq, h.symm⟩


set_option maxHeartbeats 800000 in
theorem ac_of (hAx : ArtinGaloisProofs.TraceWeightEstimate.AxT) (hW : ArtinGaloisProofs.TraceWeightEstimate.TraceAnticoncentration) : ArtinGaloisProofs.TraceWeightEstimate.PowerSumAntiConcentration := by
  intro hWU hWS hMSh hPl hA3 hA4 hSubgroupTreeOfCharts k _ _ hS T hb
  obtain ⟨A₀, hAx'⟩ := hAx hMSh hPl hA3 hA4 k hS T hb
  refine ⟨A₀, fun A' hA0 hA1 => ?_⟩
  obtain ⟨Cm, hAx''⟩ := hAx' A' hA0
  refine ⟨Cm, fun C₁ C hC₁ hCm hC1 => ?_⟩
  obtain ⟨N₁, hAx3⟩ := hAx'' C₁ C hC₁ hCm
  obtain ⟨N₂, hW'⟩ := hW hWU hWS ⟨A', C₁, C⟩
  refine ⟨max N₁ N₂, fun n hn => ⟨0, fun Tw gc D hN _ hgc hgd hA5 => ?_⟩⟩
  have hAxW := hAx3 Tw n gc D hN (by omega) hgc hA5
  intro s b M η hs hb0 hη
  have hs2 : ∀ q ∈ s, 0 < q.2 := fun q hq => (hs q hq).1
  obtain ⟨c', hc', hLl⟩ := hW' (base T) (worldOfWeightMass T Tw n gc D)
    (by show N₂ ≤ 2 * n + 1; omega) hAxW (s.image iota)
    (fun p => ∑ q ∈ s.filter (fun q => iota q = p), b q)
    (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      intro hS'
      have := (ArtinGaloisProofs.g1true.wOf_mem_iff Tw (iota q)).1 hS'
      rw [(iota_spec q (hs2 q hq)).1] at this
      exact q.1.2 this)
    (by
      intro p hp p' hp'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
      show ArtinGalois.AW.Places.nm (B := places k) (iota q) = ArtinGalois.AW.Places.nm (B := places k) (iota q')
      rw [ArtinGaloisProofs.g1true.absNorm_wOf, ArtinGaloisProofs.g1true.absNorm_wOf, (iota_spec q (hs2 q hq)).1, (iota_spec q (hs2 q hq)).2,
        (iota_spec q' (hs2 q' hq')).1, (iota_spec q' (hs2 q' hq')).2]
      have e1 := (hs q hq).2
      have e2 := (hs q' hq').2
      unfold RamanujanSelberg.q at e1 e2
      exact_mod_cast e1.trans e2.symm)
    (by
      obtain ⟨q₀, hq₀, hb₀⟩ := hb0
      refine ⟨iota q₀, Finset.mem_image_of_mem _ hq₀, ?_⟩
      have : s.filter (fun q => iota q = iota q₀) = {q₀} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, h⟩; exact iota_inj (hs2 q hq) (hs2 q₀ hq₀) h
        · rintro rfl; exact ⟨hq₀, rfl⟩
      rw [this, Finset.sum_singleton]; exact hb₀)
    η hη
  obtain ⟨K, T₀, -, hT⟩ := hLl
  obtain ⟨e₀, he₀⟩ := T_large Tw T₀
  refine ⟨c', hc', e₀, fun i hi z => ?_⟩
  have h1 := hT i (he₀ i.1 hi) z
  refine le_trans (le_of_eq ?_) h1
  let _ : Fintype (Mem Tw i) := (worldOfWeightMass T Tw n gc D).fin i
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [finsum_eq_if]
  have e := sum_bridge hMSh hb T Tw n gc D hN i τ s b hs2
  rw [← e]
  rfl

end ArtinGaloisProofs.TraceWeightEstimate
