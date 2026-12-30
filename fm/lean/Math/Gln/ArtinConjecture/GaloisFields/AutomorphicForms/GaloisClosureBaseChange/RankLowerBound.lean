import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FiniteCandidateSelection
open ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
open ArtinGalois.Aut (Sph Unr)
open LocalCorrespondence (lf)

theorem eigs_ge {x : LocalCorrespondence.LF} {n k : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, LocalCorrespondence.WD x (d i)} {c : ι → ℂ}
    {U : LocalCorrespondence.WD x n} {W : LocalCorrespondence.WD x k} (hc : ∀ i, c i = 0) (h : LocalCorrespondence.WD.IsSum V c U) (hW : W.inv = ⊤) {Φ : x.W}
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (I : Finset ι) (hV : ∀ i ∈ I, (V i).inv = ⊤)
    (hm : ∀ z : ℂˣ, mult U (unramifiedQuasiCharacter x z) = mult W (unramifiedQuasiCharacter x z)) (hk : k ≤ ∑ i ∈ I, d i) : ∑ i ∈ I, d i = k := by
  obtain ⟨R, hR, hR0, -, hRm, -⟩ := eigs hW hΦ
  choose P hP hP0 _ hPm _ using fun i : I => eigs (hV i.1 i.2) hΦ
  have hle : ∑ i : I, P i ≤ R := by
    refine Multiset.le_iff_count.2 fun z => ?_
    rw [Multiset.count_sum']
    rcases eq_or_ne z 0 with rfl | hz
    · simp [Multiset.count_eq_zero.2 hR0, fun i => Multiset.count_eq_zero.2 (hP0 i)]
    · calc ∑ i : I, (P i).count z = ∑ i : I, mult (V i) (unramifiedQuasiCharacter x (Units.mk0 z hz)) :=
            Finset.sum_congr rfl fun i _ => (hPm i (Units.mk0 z hz)).symm
        _ = ∑ i ∈ I, mult (V i) (unramifiedQuasiCharacter x (Units.mk0 z hz)) :=
            Finset.sum_coe_sort I fun i => mult (V i) (unramifiedQuasiCharacter x (Units.mk0 z hz))
        _ ≤ mult U (unramifiedQuasiCharacter x (Units.mk0 z hz)) := mult_sum hc h _ I
        _ = R.count z := by rw [hm, hRm]; rfl
  refine le_antisymm ?_ hk
  have h' := Multiset.card_le_card hle
  rw [Multiset.card_sum, hR, Finset.sum_congr rfl fun i _ => hP i, Finset.sum_coe_sort I d] at h'
  exact h'

theorem exists_place_above_prime {F : Type} [Field F] [NumberField F] {l : ℕ} (hl : l.Prime) :
    ∃ w : RamanujanSelberg.Pl F, (l : 𝓞 F) ∈ w.asIdeal := by
  have hu : ¬ IsUnit (algebraMap ℤ (𝓞 F) (l : ℤ)) := fun h => by
    have h' := h.map (Algebra.norm ℤ)
    rw [Algebra.norm_algebraMap, isUnit_pow_iff (Module.finrank_pos (R := ℤ) (M := 𝓞 F)).ne',
      Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at h'
    exact hl.ne_one h'
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(l : 𝓞 F)}) fun e => hu (by
    rw [map_natCast]; exact Ideal.span_singleton_eq_top.1 e)
  have hlP : (l : 𝓞 F) ∈ P := hle (Ideal.mem_span_singleton_self _)
  exact ⟨⟨P, hP.isPrime, fun e => by rw [e, Ideal.mem_bot, Nat.cast_eq_zero] at hlP; exact hl.ne_zero hlP⟩, hlP⟩

theorem rk_res {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] {c : Dat K} {n : ℕ}
    (h : IsPowerSumDatum c n) : IsPowerSumDatum (res M c) n := by
  refine (ArtinGaloisProofs.WeakTransferDataEquality.under_ae h).mono fun w ⟨R, hR, hR0, e⟩ => ?_
  refine ⟨R.map (· ^ w.asIdeal.inertiaDeg (𝓞 K)), by rw [Multiset.card_map, hR], fun h => ?_, fun m hm => ?_⟩
  · obtain ⟨y, hy, ey⟩ := Multiset.mem_map.1 h
    exact hR0 (eq_zero_of_pow_eq_zero ey ▸ hy)
  · simp only [res]
    rw [e _ (Nat.mul_pos (Ideal.inertiaDeg_pos _ _) hm)]
    simp [ps, Multiset.map_map, pow_mul]

theorem res_res {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [IsGalois ℚ M] [Algebra K M] (b : Dat ℚ) :
    res M (res K b) = res M b := by
  funext w m
  simp only [res]
  rw [under_under, ← mul_assoc, deg_tower]

def gn {M : Type} [Field M] [NumberField M] (U : RamanujanSelberg.RealIsobaricSum M) (P : RamanujanSelberg.Form M) : ℕ :=
  if ∃ k, Near P (U.f k) then P.n else 0

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] {K : Type} [Field K] [NumberField K] [Algebra K M]
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

omit [IsGalois ℚ M] in
theorem sum_gn_eq_of_ae_eq (hsmo : ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne) (U : RamanujanSelberg.RealIsobaricSum M) {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → RamanujanSelberg.Form M)
    (g : κ → RamanujanSelberg.Form M) (hf : ∀ i, Sph (f i).φ) (hg : ∀ i, Sph (g i).φ)
    (h : EqAtAlmostAllPlaces (fun v m => ∑ i, cuspFormDatum (f i) v m) (fun v m => ∑ i, cuspFormDatum (g i) v m)) :
    ∑ i, gn U (f i) = ∑ i, gn U (g i) := by
  have e := sum_eq_of_ae_eq_of_near_invariant hsmo f g hf hg h (fun P => (gn U P : ℂ)) fun x y hx hy hxy => by
    have hn : x.n = y.n := rk_unique (rk_ae hxy (rk_form x hx)) (rk_form y hy)
    have hc : (∃ k, Near x (U.f k)) ↔ ∃ k, Near y (U.f k) :=
      ⟨fun ⟨k, hk⟩ => ⟨k, ae_trans (ae_symm hxy) hk⟩, fun ⟨k, hk⟩ => ⟨k, ae_trans hxy hk⟩⟩
    simp only [gn, hn, hc]
  exact_mod_cast e

theorem rank_ge (H : CorrespondenceInputs a ε r) (D : Frame M K) (hD : EqAtAlmostAllPlaces D.Δ 1) (U : RamanujanSelberg.RealIsobaricSum M) (hU : IsSum U)
    (hUe : EqAtAlmostAllPlaces (res M D.c) (isobaricSumDatum U)) {J : Type} (g : J → RamanujanSelberg.Form K)
    (hG : ∀ π : RamanujanSelberg.Form K, Sph π.φ → ∀ k, ¬ Pair (res M (cuspFormDatum π)) (cuspFormDatum (U.f k)) 0 → ∃ j, Near π (g j))
    (hA : ∀ π : RamanujanSelberg.Form K, Sph π.φ → ∃ (k : ℕ) (f : Fin k → RamanujanSelberg.Form M), (∀ i, Sph (f i).φ) ∧
      EqAtAlmostAllPlaces (ArtinGaloisProofs.BaseChangeFibres.formFamilySum f) (res M (cuspFormDatum π)))
    (χ : RamanujanSelberg.Form K) (h1 : χ.n = 1) (hχ : Sph χ.φ) (S : RamanujanSelberg.RealIsobaricSum K) (hS : IsSum S)
    (hE : EqAtAlmostAllPlaces (isobaricSumDatum S * cuspFormDatum χ) (res K (ind ℚ (cuspFormDatum χ * D.c)))) (SM : RamanujanSelberg.RealIsobaricSum M) (hSM : IsSum SM)
    (hEM : EqAtAlmostAllPlaces (isobaricSumDatum SM * res M (cuspFormDatum χ)) (res M (ind ℚ (cuspFormDatum χ * D.c))))
    (Z : Set (RamanujanSelberg.Pl M)) (hξu : ∀ i, ∀ u ∈ Z, Unr u (D.ξ i).φ) (hgu : ∀ γ j, ∀ u ∈ Z, Unr u (D.cj γ j).φ)
    (hram : ∀ γ : M ≃ₐ[ℚ] M, (∃ x : K, γ (algebraMap K M x) ≠ algebraMap K M x) → ∀ ξ : RamanujanSelberg.Form M, ξ.n = 1 →
      Sph ξ.φ → ConjTw γ (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∃ u ∈ Z, ¬ Unr u ξ.φ) :
    D.nb ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin S.r => ∃ j, Near (S.f i) (g j)), (S.f i).n := by
  obtain ⟨hI, hrank⟩ := core D H χ h1 hχ SM hSM hEM Z hξu hgu hram
  set P := part SM (unramifiedMemberIndices SM Z)
  have hP : IsSum P := part_isSum hSM _
  have hPU : EqAtAlmostAllPlaces (isobaricSumDatum P) (isobaricSumDatum U) := ((hI.and hD).and hUe).mono fun w ⟨⟨e, e1⟩, e2⟩ m hm => by
    have h := e m hm
    simp only [Pi.mul_apply, e1 m hm, Pi.one_apply, one_mul, e2 m hm] at h
    exact h
  have hUn : U.rank = D.nb := rk_unique (rk_ae (ae_symm hUe) (isPowerSumDatum_isobaricDatum_rank U hU)) D.rk
  have hlow : D.nb ≤ ∑ i, gn U (SM.f i) := by
    have e1 := sum_gn_eq_of_ae_eq H.base.smo U P.f U.f hP.2 hU.2 (hPU.mono fun w hw m hm => by
      simpa [isobaricDatum_apply_eq_sum_of_unitary hP.1, isobaricDatum_apply_eq_sum_of_unitary hU.1] using hw m hm)
    have e2 : ∑ i, gn U (U.f i) = D.nb := by
      rw [← hUn]
      exact Finset.sum_congr rfl fun i _ => if_pos ⟨i, Eventually.of_forall fun _ _ _ => rfl⟩
    rw [← e2, ← e1, part_sum SM _ (gn U)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  choose k T hT hTe using fun i => hA (S.f i) (hS.2 i)
  obtain ⟨g0, g01, g0s, g0d⟩ := norm_form (M := M) H.main.norm H.base.dict χ h1 hχ
  have hall : EqAtAlmostAllPlaces (fun v m => ∑ p : Σ i, Fin (k i), cuspFormDatum (T p.1 p.2) v m) (fun v m => ∑ i, cuspFormDatum (SM.f i) v m) := by
    refine ArtinGaloisProofs.BaseChangeFibres.mul_cancel_char g01 g0s ?_
    have h2 : EqAtAlmostAllPlaces (res M (isobaricSumDatum S * cuspFormDatum χ)) (res M (res K (ind ℚ (cuspFormDatum χ * D.c)))) := ArtinGaloisProofs.BaseChangeFibres.res_ae' hE
    rw [res_res] at h2
    refine ((h2.and hEM).and (g0d.and (eventually_all.2 hTe))).mono fun w ⟨⟨e1, e2⟩, e3, e4⟩ m hm => ?_
    have a1 := e1 m hm
    have a2 := e2 m hm
    rw [← a1] at a2
    simp only [Pi.mul_apply, res, isobaricDatum_apply_eq_sum_of_unitary hS.1, isobaricDatum_apply_eq_sum_of_unitary hSM.1] at a2 ⊢
    rw [e3 m hm]
    simp only [res]
    rw [a2, Fintype.sum_sigma]
    congr 1
    exact Finset.sum_congr rfl fun i _ => e4 i m hm
  have e3 := sum_gn_eq_of_ae_eq H.base.smo U (fun p : Σ i, Fin (k i) => T p.1 p.2) SM.f (fun p => hT _ _) hSM.2 hall
  rw [← e3, Fintype.sum_sigma] at hlow
  refine hlow.trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · refine (Finset.sum_le_sum fun j _ => show gn U (T i j) ≤ (T i j).n by unfold gn; split_ifs <;> omega).trans_eq ?_
    exact rk_unique (rk_ae (hTe i) (rk_sum (fun j => cuspFormDatum (T i j)) (fun j => (T i j).n) fun j => rk_form _ (hT i j)))
      (rk_res (rk_form _ (hS.2 i)))
  · refine (Finset.sum_eq_zero fun j _ => if_neg fun ⟨l, hl⟩ => hi (hG (S.f i) (hS.2 i) l fun h0 => ?_)).le
    have hc := ArtinGaloisProofs.BaseChangeFibres.pair_left (ArtinGaloisProofs.BaseChangeFibres.pair_formFamilySum H.main.orth (hT i) (hU.2 l)) (hTe i)
      (ArtinGaloisProofs.BaseChangeFibres.hasPowerSaving_formFamilySum H.main.lrs (hT i)) (ArtinGaloisProofs.BaseChangeFibres.hasPowerSaving_res (ArtinGaloisProofs.BaseChangeFibres.hasPowerSaving_formDatum H.main.lrs _ (hS.2 i)))
      (ArtinGaloisProofs.BaseChangeFibres.hasPowerSaving_formDatum H.main.lrs _ (hU.2 l))
    have h : ArtinGaloisProofs.BaseChangeFibres.cnt (T i) (U.f l) = 0 := by exact_mod_cast ArtinGaloisProofs.BaseChangeFibres.pair_unique hc h0
    exact absurd h (Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩).ne'

end ArtinGaloisProofs.FiniteCandidateSelection
