import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.nearT
open ArtinGalois.Pair

theorem ae_symm {F : Type} [Field F] [NumberField F] {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a :=
  h.mono fun _ hv m hm => (hv m hm).symm

theorem ind_ae {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {b b' : Dat K}
    (h : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (ind F b) (ind F b') := by
  unfold EqAtAlmostAllPlaces at *
  rw [Filter.eventually_cofinite] at h ⊢
  refine (h.image fun w => w.under (𝓞 F)).subset ?_
  intro v hv
  by_contra hnot
  apply hv
  intro m hm
  unfold ind
  apply finsum_mem_congr rfl
  intro w hw
  split_ifs with hd
  · have hw' : ∀ m, 0 < m → b w m = b' w m := by
      by_contra hc
      exact hnot ⟨w, hc, hw⟩
    have hf : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hd
      exact hm.ne' (Nat.eq_zero_of_zero_dvd hd)
    rw [hw' _ (Nat.div_pos (Nat.le_of_dvd hm hd) hf)]
  · rfl

theorem isobaricDatum_eq_sum_of_unitary₂ {F : Type} [Field F] [NumberField F] {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    isobaricSumDatum S v m = ∑ i, cuspFormDatum (S.f i) v m := by
  unfold isobaricSumDatum
  simp [hU _]

end ArtinGaloisProofs.nearT
