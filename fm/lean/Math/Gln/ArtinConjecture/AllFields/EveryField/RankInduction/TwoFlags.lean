import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ExchangeSubstitution.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ExchangeFixedData.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ExchangeRegularity.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagSmoothness.Smooth
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.TwoFlags
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Regularity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.LocalConditionSmooth
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.ClosedCharts
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Representability
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Dominance
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.DivisorSmoothness
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Blowup
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Exchange
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {k b : ℕ} {𝔶 : Ideal (𝒰 O D.K (k + k + 1))}

theorem universalHeckeData_map_swap : (uT O D.K n).map (swapParameters O D n) = { uT O D.K n with toPar := (uT O D.K n).toPar.swap D } := ArtinAllFieldsProofs.FrameExchangeSubstitution.map_heckeSwap_universal D
theorem swapHecke_involutive (r) : swapParameters O D (k + k + 1) (swapParameters O D _ r) = r := ArtinAllFieldsProofs.FrameExchangeSubstitution.heckeSwap_heckeSwap D k r
theorem swapHecke_trace (μ : Mark D.K) : swapParameters O D n (μ.tr (uT O _ n)) = μ.tr (uT O _ n) := ArtinAllFieldsProofs.FrameExchangeSubstitution.heckeSwap_mark_trace D μ
theorem map_turn (e) : (uS O D.K n).map (turn O D n e) = (uS O D.K n).turn D ((p : 𝒰 O D.K n) ^ (e + 1)) := ArtinAllFieldsProofs.FrameExchangeSubstitution.map_turn D e
theorem turn_bijective (e) : Function.Bijective (turn O D n e) := ArtinAllFieldsProofs.FrameExchangeSubstitution.turn_bijective D e
theorem turn_data (e r) : turn O D n e (data O _ n r) = data O _ n (swapParameters O D n r) := ArtinAllFieldsProofs.FrameExchangeSubstitution.turn_data D e r
theorem comap_turn_sols (e) : (sols O n S).comap (turn O D n e) = sols O n S := ArtinAllFieldsProofs.FrameExchangeSubstitution.comap_turn_sols D e S

namespace IsUnobstructed₃
variable (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k)
include U h
theorem comap_turn_tied (e) : ((tied D b).locus 𝔶 S).comap (turn O D _ e) = (tied D b).locus 𝔶 S := by
  have hb := turn_bijective (O := O) (D := D) (n := k + k + 1) e
  have hs : (sols O (k + k + 1) S).map (turn O D (k + k + 1) e) = sols O (k + k + 1) S := by
    conv_lhs => rw [← comap_turn_sols (O := O) (D := D) (n := k + k + 1) (S := S) e]
    rw [Ideal.map_comap_of_surjective _ hb.2]
  have hA : ∀ 𝔠 : Cond D.K, 𝔠.tie = DistinguishedWildPrimes D →
      (𝔠.all O (k + k + 1) S).comap (turn O D (k + k + 1) e) = 𝔠.all O (k + k + 1) S := by
    intro 𝔠 hv
    have hm : (𝔠.all O (k + k + 1) S).map (turn O D (k + k + 1) e) = 𝔠.all O (k + k + 1) S := by
      rw [Cond.all, Ideal.map_sup, hs, Cond.map_ideal]
      congr 1
      exact (congrArg (fun P => 𝔠.ideal O P) (congrArg Sol.toLoc (map_turn (O := O) (D := D) e))).trans
        (ArtinAllFieldsProofs.TurnFixesTiedData.ideal_exchangeLocalData hv _ _)
    conv_lhs => rw [← hm]
    exact Ideal.comap_map_of_bijective _ hb
  have hy : 𝔶.comap (turn O D (k + k + 1) e) = 𝔶 := by
    ext r
    have hr : turn O D (k + k + 1) e r - r ∈ 𝔶 :=
      ArtinAllFieldsProofs.TurnFixesTiedData.turn_sub_mem (map_turn e) (𝔠 := tied D b) rfl
        ((ArtinAllFieldsProofs.TurnFixesTiedData.ideal_le_tied U h).trans (ArtinAllFieldsProofs.TurnFixesTiedData.tied_nice U h).le)
        (Ideal.pow_mem_of_mem _ (ArtinAllFieldsProofs.TurnFixesTiedData.p_mem_base U) _ e.succ_pos) r
    exact ⟨fun m => by simpa using sub_mem (Ideal.mem_comap.1 m) hr, fun m => Ideal.mem_comap.2 (by simpa using add_mem hr m)⟩
  rw [Cond.locus, ArtinAllFieldsProofs.TurnFixesTiedData.comap_sat _ hb, ArtinAllFieldsProofs.TurnFixesTiedData.comap_sat _ hb, hA _ rfl, hA _ rfl, hy]
theorem turn_sub (e r) : turn O D _ e r - r ∈ (tied D b).locus 𝔶 S ⊔ .span {(p : 𝒰 O D.K _) ^ (e + 1)} :=
  ArtinAllFieldsProofs.TurnFixesTiedData.turn_sub_mem (map_turn e) (𝔠 := tied D b) rfl
    ((ArtinAllFieldsProofs.TurnFixesTiedData.ideal_le_tied U h).trans le_sup_left)
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) r
theorem regAt_twoFlags (e) : RegAt ((blk D b).locus 𝔶 S ⊔ ((blk D (k + 1 + b)).locus 𝔶 S).map (turn O D _ e)) ((tied D b).locus 𝔶 S) :=
    ArtinAllFieldsProofs.LocalTurnCompatibility.regAt_twoFlags_of U h e (comap_turn_sols e) (U.comap_turn_tied h e) ArtinAllFieldsProofs.ExchangeFrameAlgebra.smoothX_holds
theorem hecke_twoFlags (e) : hecke (twoFlags 𝔶 S b e) = hecke ((split D b k).locus 𝔶 S) := by
  have hR : ArtinAllFieldsProofs.TwoFlagLocus.WRegHead O D k := ArtinAllFieldsProofs.TwoFlagLocus.W.wReg_of_localDescMorphism O k (ArtinAllFieldsProofs.TwoFlagLocus.L.wLoc_holds O D k)
  have hM : ArtinAllFieldsProofs.TwoFlagLocus.WDomMinHead O D k := ArtinAllFieldsProofs.TwoFlagLocus.D.wDomMin_of_smooth O D k
    (ArtinAllFieldsProofs.TwoFlagLocus.wDomSmooth_holds O D k (ArtinAllFieldsProofs.TwoFlagLocus.C.wRep_holds O D k) hR (fun e' => turn_bijective e')
      (fun _ e' => comap_turn_sols e') (fun _ _ U' _ h' e' => U'.comap_turn_tied h' e'))
  have hB : ArtinAllFieldsProofs.TwoFlagLocus.WBlowHead O D k := ArtinAllFieldsProofs.TwoFlagLocus.B.wBlow_of (ArtinAllFieldsProofs.TwoFlagLocus.C.wClosed_holds O D k)
    (ArtinAllFieldsProofs.TwoFlagLocus.D.wDomSplit_holds O D k hM)
    (ArtinAllFieldsProofs.TwoFlagLocus.D.wDomFlag_holds O D k hM (fun _ _ U' _ h' e' => U'.regAt_twoFlags h' e')
      (fun _ _ U' _ h' e' => U'.comap_turn_tied h' e') (fun e' => turn_bijective e'))
    (ArtinAllFieldsProofs.TwoFlagLocus.B.T.wTurn_holds (fun e' => map_turn e') (fun e' => turn_bijective e') (fun _ e' => comap_turn_sols e')
      (fun _ _ U' _ h' e' => U'.comap_turn_tied h' e') (ArtinAllFieldsProofs.TwoFlagLocus.C.wClosed_holds O D k))
  exact ArtinAllFieldsProofs.TwoFlagLocus.hecke_twoFlags_of hR hB U h e
theorem hecke_split : (hecke ((split D b k).locus 𝔶 S)).comap (swapParameters O D _) = hecke ((split D (k + 1 + b) k).locus 𝔶 S) := by
  have hR : ArtinAllFieldsProofs.TwoFlagLocus.WRegHead O D k := ArtinAllFieldsProofs.TwoFlagLocus.W.wReg_of_localDescMorphism O k (ArtinAllFieldsProofs.TwoFlagLocus.L.wLoc_holds O D k)
  have hM : ArtinAllFieldsProofs.TwoFlagLocus.WDomMinHead O D k := ArtinAllFieldsProofs.TwoFlagLocus.D.wDomMin_of_smooth O D k
    (ArtinAllFieldsProofs.TwoFlagLocus.wDomSmooth_holds O D k (ArtinAllFieldsProofs.TwoFlagLocus.C.wRep_holds O D k) hR (fun e' => turn_bijective e')
      (fun _ e' => comap_turn_sols e') (fun _ _ U' _ h' e' => U'.comap_turn_tied h' e'))
  have hB : ArtinAllFieldsProofs.TwoFlagLocus.WBlowHead O D k := ArtinAllFieldsProofs.TwoFlagLocus.B.wBlow_of (ArtinAllFieldsProofs.TwoFlagLocus.C.wClosed_holds O D k)
    (ArtinAllFieldsProofs.TwoFlagLocus.D.wDomSplit_holds O D k hM)
    (ArtinAllFieldsProofs.TwoFlagLocus.D.wDomFlag_holds O D k hM (fun _ _ U' _ h' e' => U'.regAt_twoFlags h' e')
      (fun _ _ U' _ h' e' => U'.comap_turn_tied h' e') (fun e' => turn_bijective e'))
    (ArtinAllFieldsProofs.TwoFlagLocus.B.T.wTurn_holds (fun e' => map_turn e') (fun e' => turn_bijective e') (fun _ e' => comap_turn_sols e')
      (fun _ _ U' _ h' e' => U'.comap_turn_tied h' e') (ArtinAllFieldsProofs.TwoFlagLocus.C.wClosed_holds O D k))
  have h1 := U.hecke_twoFlags h 0
  unfold twoFlags at h1
  rw [show (k + k + 1) / 2 + 1 + b = k + 1 + b by omega] at h1
  exact ArtinAllFieldsProofs.TwoFlagLocus.hecke_split_ofAlg (data O D.K (k + k + 1)) (swapParameters O D (k + k + 1)) (turn O D (k + k + 1) 0)
    (turn_bijective 0) (turn_data 0) (ArtinAllFieldsProofs.TwoFlagLocus.tied_isPrime U h) (U.comap_turn_tied h 0) h1
    (ArtinAllFieldsProofs.TwoFlagLocus.hecke_secondFlag_of hR hB U h 0)

theorem swap {a₁ b₁ a₂ b₂} (H : ∀ e, a₁ * turn O D _ e b₂ - turn O D _ e a₂ * b₁ ∈ twoFlags 𝔶 S b e) :
    a₁ * b₂ - a₂ * b₁ ∈ (tied D b).locus 𝔶 S := by
  have N := ArtinAllFieldsProofs.TurnFixesTiedData.tied_nice U h
  refine ArtinAllFieldsProofs.TurnFixesTiedData.mem_of_forall_pow (U.isCompleteNoetherianLocal_locus (U.at_of_std (ArtinAllFieldsProofs.TurnFixesTiedData.tied_std h)))
    U.smooth.prime.ne_top N.le (ArtinAllFieldsProofs.TurnFixesTiedData.p_mem_base U) fun e => ?_
  have hle : twoFlags 𝔶 S b e ≤ (tied D b).locus 𝔶 S := by
    refine sat_le N.prime (sup_le (ArtinAllFieldsProofs.TurnFixesTiedData.blk_le_tied U (ArtinAllFieldsProofs.TurnFixesTiedData.tied_std h)) ?_) le_rfl
    rw [show (k + k + 1) / 2 = k by omega, Ideal.map_le_iff_le_comap, comap_turn_tied U h e]
    exact ArtinAllFieldsProofs.TurnFixesTiedData.blk_le_tied' U h
  have h1 := Ideal.mem_sup_left (T := Ideal.span {(p : 𝒰 O D.K (k + k + 1)) ^ (e + 1)}) (hle (H e))
  have h2 := Ideal.mul_mem_left _ a₁ (turn_sub U h e b₂)
  have h3 := Ideal.mul_mem_right b₁ _ (turn_sub U h e a₂)
  convert add_mem (sub_mem h1 h2) h3 using 1
  ring
theorem swap_hecke {r₁ s₁ r₂ s₂ a₁ b₁ a₂ b₂} (n₁ : s₁ * swapParameters O D _ s₂ ∉ hecke ((split D b k).locus 𝔶 S))
    (H : r₁ * swapParameters O D _ s₂ - swapParameters O D _ r₂ * s₁ ∈ hecke ((split D b k).locus 𝔶 S))
    (e₁ : a₁ * data O _ _ s₁ - data O _ _ r₁ * b₁ ∈ (blk D b).locus 𝔶 S)
    (e₂ : a₂ * data O _ _ s₂ - data O _ _ r₂ * b₂ ∈ (blk D (k + 1 + b)).locus 𝔶 S) : a₁ * b₂ - a₂ * b₁ ∈ (tied D b).locus 𝔶 S := by
  refine swap U h fun e => ?_
  have hn : (k + k + 1) / 2 = k := by omega
  have R := regAt_twoFlags U h e
  have hT : twoFlags 𝔶 S b e = sat ((blk D b).locus 𝔶 S ⊔
      ((blk D (k + 1 + b)).locus 𝔶 S).map (turn O D _ e)) ((tied D b).locus 𝔶 S) := by
    rw [twoFlags, hn]
  have hP : (twoFlags 𝔶 S b e).IsPrime := hT ▸ R.isPrime_sat
  have hle := le_sat (J := (blk D b).locus 𝔶 S ⊔ ((blk D (k + 1 + b)).locus 𝔶 S).map (turn O D _ e))
    (ArtinAllFieldsProofs.TurnFixesTiedData.tied_nice U h).prime
  rw [← hT] at hle
  have hh := hecke_twoFlags U h e
  have n : data O D.K _ s₁ * data O D.K _ (swapParameters O D _ s₂) ∉ twoFlags 𝔶 S b e := fun m => n₁ (by
    rw [← hh, Ideal.mem_comap, map_mul]; exact m)
  rw [← hh, Ideal.mem_comap, map_sub, map_mul, map_mul] at H
  have E₁ := hle (Ideal.mem_sup_left e₁)
  have E₂ := hle (Ideal.mem_sup_right (Ideal.mem_map_of_mem (turn O D (k + k + 1) e) e₂))
  rw [map_sub, map_mul, map_mul, turn_data, turn_data] at E₂
  refine (hP.mem_or_mem ?_).resolve_left n
  have := add_mem (sub_mem (Ideal.mul_mem_left _ (data O D.K _ (swapParameters O D _ s₂) * turn O D _ e b₂) E₁)
    (Ideal.mul_mem_left _ (data O D.K _ s₁ * b₁) E₂)) (Ideal.mul_mem_left _ (b₁ * turn O D _ e b₂) H)
  convert this using 1
  ring
end IsUnobstructed₃
end ArtinAllFields.EF.RankInduction₂
