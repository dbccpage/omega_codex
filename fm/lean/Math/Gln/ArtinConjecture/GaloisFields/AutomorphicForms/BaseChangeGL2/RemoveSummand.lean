import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeGL2.InertiaInvariantsOfSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.BaseChangeRankTwo
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open ArtinGaloisProofs.WeakTransferDataEquality ArtinGaloisProofs.e_e23

theorem unitary_two (hA : Adj) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (hIP : IsSemidefiniteInnerProduct) {K : Type} [Field K] [NumberField K]
    (T : RamanujanSelberg.RealIsobaricSum K) (hT : ∀ i, Sph (T.f i).φ) (f g : RamanujanSelberg.Form ℚ) (hf : Sph f.φ) (hg : Sph g.φ)
    (hAE : EqAtAlmostAllPlaces (res K (cuspFormDatum f + cuspFormDatum g)) (isobaricSumDatum T)) : T.Unitary := by
  have hfin : HasFiniteNorm (res K (cuspFormDatum f + cuspFormDatum g)) :=
    ((hIP ℚ K).2.2.2.2 _ 0 (ArtinGaloisProofs.PointSequence.fin_add (ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hf) (ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hg))
      ArtinGaloisProofs.e_core.fin_zero).2.1
  have hx := exps_nonneg hA hO hL T hT _ hfin.1 hAE
  obtain ⟨w, hw, hs, hgf, hgg⟩ := (hAE.and ((sph_all hT).and (under_ae (K := K) (hf.and hg)))).exists
  refine unitary_of_det T hx hs ?_
  have hM0 : (0 : ℂ) ∉ (sat f.φ (w.under (𝓞 ℚ))).map (· ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) +
      (sat g.φ (w.under (𝓞 ℚ))).map (· ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) := by
    intro h0
    rcases Multiset.mem_add.1 h0 with h0 | h0
    · obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
      exact sat_zero f.cusp.ne (sat_spec hgf) ((pow_eq_zero_iff (deg_pos w).ne').1 hz0 ▸ hz)
    · obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
      exact sat_zero g.cusp.ne (sat_spec hgg) ((pow_eq_zero_iff (deg_pos w).ne').1 hz0 ▸ hz)
  rw [← eq_of_ps hM0 (shiftedSatakeSum_zero T hs) fun m hm => by
    rw [ArtinGaloisProofs.e_core.ps_add, ← res_eq, ← res_eq, ← datS_shiftedSatakeSum]; exact hw m hm]
  rw [Multiset.prod_add, norm_mul, Multiset.prod_map_pow, Multiset.map_id', Multiset.prod_map_pow, Multiset.map_id',
    norm_pow, norm_pow, prod_sat _ (sat_spec hgf), prod_sat _ (sat_spec hgg), one_pow, one_mul]

theorem sum_ite_nat {F : Type} [Field F] [NumberField F] (L : List (RamanujanSelberg.Form F)) (g : RamanujanSelberg.Form F) :
    ∃ n : ℕ, (L.map fun f => if ArtinGalois.Pair.Near f g then (1 : ℂ) else 0).sum = n := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons f L ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨(if ArtinGalois.Pair.Near f g then 1 else 0) + n, ?_⟩
    rw [List.map_cons, List.sum_cons, hn]
    split_ifs <;> simp

theorem ip_datS_datF_eq_sum_toL (hO : Orth) {F : Type} [Field F] [NumberField F] (S : RamanujanSelberg.RealIsobaricSum F) (hS : IsSum S) (g : RamanujanSelberg.Form F)
    (hg : Sph g.φ) : ArtinGalois.InducedConverseTheorem.ip (isobaricSumDatum S) (cuspFormDatum g) =
      ((ArtinGaloisProofs.e_core.toL S).map fun f => if ArtinGalois.Pair.Near f g then (1 : ℂ) else 0).sum := by
  rw [ArtinGaloisProofs.e_core.sumDatum_eq_listDatum_toList hS.1, ArtinGaloisProofs.e_core.ip_dL_left_eq_sum hO (ArtinGaloisProofs.e_core.allSpherical_toList_of_isSum hS) (ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hg)]
  congr 1
  refine List.map_congr_left fun f hf => ?_
  exact ArtinGaloisProofs.e_core.ip_datF_eq_ite_near_of_orth hO (ArtinGaloisProofs.e_core.allSpherical_toList_of_isSum hS f hf) hg

theorem exists_near (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (hIP : IsSemidefiniteInnerProduct) {K : Type} [Field K] [NumberField K]
    (T : RamanujanSelberg.RealIsobaricSum K) (hT : IsSum T) (f g : RamanujanSelberg.Form ℚ) (hf : Sph f.φ) (hg : Sph g.φ)
    (ξ : RamanujanSelberg.Form K) (hξ : Sph ξ.φ) (hξae : EqAtAlmostAllPlaces (cuspFormDatum ξ) (res K (cuspFormDatum g)))
    (X : RamanujanSelberg.RealIsobaricSum ℚ) (hX : IsSum X) (hXae : EqAtAlmostAllPlaces (isobaricSumDatum X) (ind ℚ (cuspFormDatum ξ)))
    (hAE : EqAtAlmostAllPlaces (res K (cuspFormDatum f + cuspFormDatum g)) (isobaricSumDatum T)) : ∃ i, ArtinGalois.Pair.Near (T.f i) ξ := by
  by_contra hno
  push Not at hno
  have hb := ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hξ
  have hbB := ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hξ
  have hff := ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hf
  have hgf := ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hg
  have hrf : HasFiniteNorm (res K (cuspFormDatum f)) := ((hIP ℚ K).2.2.2.2 _ _ hff hb).2.1
  have hrg : HasFiniteNorm (res K (cuspFormDatum g)) := ((hIP ℚ K).2.2.2.2 _ _ hgf hb).2.1
  have hA : HasFiniteNorm (res K (cuspFormDatum f + cuspFormDatum g)) := ArtinGaloisProofs.PointSequence.fin_add hrf hrg
  have hAB : ArtinGaloisProofs.e_core.HasExponentBound (res K (cuspFormDatum f + cuspFormDatum g)) :=
    ArtinGaloisProofs.e_core.HasExponentBound.res ((ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hf).add (ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hg))
  have hTB : ArtinGaloisProofs.e_core.HasExponentBound (isobaricSumDatum T) := by
    rw [ArtinGaloisProofs.e_core.sumDatum_eq_listDatum_toList hT.1]; exact ArtinGaloisProofs.e_core.bdP_dL hL (ArtinGaloisProofs.e_core.allSpherical_toList_of_isSum hT)
  have h1 : ArtinGalois.InducedConverseTheorem.ip (isobaricSumDatum T) (cuspFormDatum ξ) = 0 := by
    rw [ip_datS_datF_eq_sum_toL hO T hT ξ hξ]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf'
    rw [if_neg (hno i)]
  have h2 := (ArtinGaloisProofs.e_core.ae_ip' hAB hTB hbB hAE hA hb).2
  have h3 : ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum f + cuspFormDatum g)) (cuspFormDatum ξ) =
      ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum f)) (cuspFormDatum ξ) + ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum g)) (cuspFormDatum ξ) :=
    ((hIP K K).1 _ _ _ 0 hrf hrg hb).2.2.1
  have h4 : ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum g)) (cuspFormDatum ξ) = 1 := by
    rw [(ArtinGaloisProofs.e_core.ae_ip' hbB (ArtinGaloisProofs.e_core.HasExponentBound.res (ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hg)) hbB hξae hb hb).2,
      ArtinGaloisProofs.e_core.ip_datF_eq_ite_near_of_orth hO hξ hξ, if_pos (show ArtinGalois.Pair.Near ξ ξ from Filter.Eventually.of_forall fun _ _ _ => rfl)]
  have h5 : ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum f)) (cuspFormDatum ξ) = star (ArtinGalois.InducedConverseTheorem.ip (cuspFormDatum ξ) (res K (cuspFormDatum f))) :=
    ((hIP K K).1 _ _ _ 0 hb hrf hb).2.2.2.2.1
  have h6 : ArtinGalois.InducedConverseTheorem.ip (ind ℚ (cuspFormDatum ξ)) (cuspFormDatum f) = ArtinGalois.InducedConverseTheorem.ip (cuspFormDatum ξ) (res K (cuspFormDatum f)) :=
    ((hIP ℚ K).2.2.2.2 (cuspFormDatum f) (cuspFormDatum ξ) hff hb).2.2.1
  have hib : HasFiniteNorm (ind ℚ (cuspFormDatum ξ)) := ((hIP ℚ K).2.2.2.2 _ _ hff hb).1
  have hXB : ArtinGaloisProofs.e_core.HasExponentBound (isobaricSumDatum X) := by
    rw [ArtinGaloisProofs.e_core.sumDatum_eq_listDatum_toList hX.1]; exact ArtinGaloisProofs.e_core.bdP_dL hL (ArtinGaloisProofs.e_core.allSpherical_toList_of_isSum hX)
  have h7 := (ArtinGaloisProofs.e_core.ae_ip' (ArtinGaloisProofs.e_core.HasExponentBound.ind hbB) hXB (ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hf)
    (ArtinGaloisProofs.e_core.ae_symm hXae) hib hff).2
  rw [ip_datS_datF_eq_sum_toL hO X hX f hf] at h7
  obtain ⟨n, hn⟩ := sum_ite_nat (ArtinGaloisProofs.e_core.toL X) f
  rw [hn] at h7
  rw [h2, h3, h4, h5, ← h6, ← h7] at h1
  have : ((n + 1 : ℕ) : ℂ) = 0 := by
    rw [← h1]; push_cast; simp
  exact Nat.succ_ne_zero n (by exact_mod_cast this)

theorem remove {K : Type} [Field K] [NumberField K] (T : RamanujanSelberg.RealIsobaricSum K) (hT : IsSum T) (i : Fin T.r) :
    ∃ T' : RamanujanSelberg.RealIsobaricSum K, IsSum T' ∧ ∀ v m, isobaricSumDatum T v m = isobaricSumDatum T' v m + cuspFormDatum (T.f i) v m := by
  obtain ⟨r, f, x⟩ := T
  cases r with
  | zero => exact i.elim0
  | succ k =>
    refine ⟨⟨k, fun j => f (i.succAbove j), fun _ => 0⟩, ⟨fun _ => rfl, fun j => hT.2 _⟩, fun v m => ?_⟩
    have hx : ∀ j, x j = 0 := hT.1
    simp only [isobaricSumDatum]
    rw [Fin.sum_univ_succAbove _ i, add_comm]
    simp [hx]

end ArtinGaloisProofs.BaseChangeRankTwo
