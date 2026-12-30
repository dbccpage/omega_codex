import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank.HomomorphismLift

noncomputable section
namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem toZModPow_eq_iff_pow_dvd_sub (k : ℕ) (a b : ℤ_[p]) :
    PadicInt.toZModPow k a = PadicInt.toZModPow k b ↔ (p : ℤ_[p]) ^ k ∣ a - b := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem pow_dvd_of_pow_add_dvd_pow_mul (j k : ℕ) {a : ℤ_[p]} (h : (p : ℤ_[p]) ^ (j + k) ∣ (p : ℤ_[p]) ^ j * a) :
    (p : ℤ_[p]) ^ k ∣ a := by
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))).1 h

theorem coboundary_modPow_of_pow_mul_coboundary (hE : ExtensionStatement) (S : gaussFieldSetting p CC) (ε : ℕ → CC) (hε : isCompatibleRootsOfUnity p ε) (j k : ℕ)
    (c : isometricAutFixing S.FF → isometricAutFixing S.FF → ℤ_[p]) (n : isometricAutFixing S.FF → ZMod (p ^ (j + k)))
    (hF : factorsThroughFiniteQuotient S.FF n)
    (hn : ∀ σ τ, n τ - n (σ * τ) + n σ = PadicInt.toZModPow (j + k) ((p : ℤ_[p]) ^ j * c σ τ)) :
    ∃ n' : isometricAutFixing S.FF → ZMod (p ^ k), factorsThroughFiniteQuotient S.FF n' ∧
      ∀ σ τ, n' τ - n' (σ * τ) + n' σ = PadicInt.toZModPow k (c σ τ) := by
  classical
  have hnz : NeZero (p ^ (j + k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨T, hT, hfac⟩ := hF
  let N : isometricAutFixing S.FF → ℤ_[p] := fun σ => ((n σ).val : ℤ_[p])
  have hN : ∀ σ, PadicInt.toZModPow (j + k) (N σ) = n σ := fun σ => by
    simp only [N, map_natCast, ZMod.natCast_zmod_val]
  have hd : ∀ σ τ, (p : ℤ_[p]) ^ (j + k) ∣ N τ - N (σ * τ) + N σ - (p : ℤ_[p]) ^ j * c σ τ := by
    intro σ τ
    rw [← toZModPow_eq_iff_pow_dvd_sub, map_add, map_sub, hN, hN, hN, hn]
  obtain ⟨κ, hκ, hκN⟩ := exists_padicInt_lift_of_hom_zmod_pow hE S ε hε j (fun σ => PadicInt.toZModPow j (N σ)) (fun σ τ => by
      rw [← map_add, toZModPow_eq_iff_pow_dvd_sub]
      have h1 := ((pow_dvd_pow (p : ℤ_[p]) (Nat.le_add_right j k)).trans (hd σ τ)).add
        (dvd_mul_right ((p : ℤ_[p]) ^ j) (c σ τ))
      have h2 := h1.neg_right
      convert h2 using 1
      ring)
    ⟨T, hT, fun σ τ h => by simp only [N, hfac σ τ h]⟩
  choose u hu using fun σ => (toZModPow_eq_iff_pow_dvd_sub j (N σ) (κ σ)).1 (hκN σ).symm
  obtain ⟨T', hT', hfac'⟩ := hκ.2 (j + k)
  refine ⟨fun σ => PadicInt.toZModPow k (u σ), ⟨T ∪ T', fun s hs => ?_, fun σ τ h => ?_⟩, fun σ τ => ?_⟩
  · rcases Finset.mem_union.1 hs with h | h
    · exact hT s h
    · exact hT' s h
  · have e1 : N σ = N τ := by
      simp only [N, hfac σ τ fun s hs => h s (Finset.mem_union_left _ hs)]
    have e2 := (toZModPow_eq_iff_pow_dvd_sub _ _ _).1 (hfac' σ τ fun s hs => h s (Finset.mem_union_right _ hs))
    refine (toZModPow_eq_iff_pow_dvd_sub _ _ _).2 (pow_dvd_of_pow_add_dvd_pow_mul j k ?_)
    convert e2.neg_right using 1
    linear_combination hu τ - hu σ + e1
  · rw [← map_sub, ← map_add]
    refine (toZModPow_eq_iff_pow_dvd_sub _ _ _).2 (pow_dvd_of_pow_add_dvd_pow_mul j k ?_)
    convert hd σ τ using 1
    linear_combination hu (σ * τ) - hu τ - hu σ + hκ.1 σ τ

omit [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] in
theorem cupCochainModPow_elementary (S : gaussFieldSetting p CC) {h : ℕ} (k : ℕ) (t : ℤ_[p]) {i0 l0 : Fin h} (hl : l0 < i0)
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (σ τ : isometricAutFixing S.FF) :
    cupCochainModPow S k (fun i l => if i = i0 ∧ l = l0 then t else 0) P σ τ =
      PadicInt.toZModPow k (t * (P i0 σ * P l0 τ)) := by
  unfold cupCochainModPow
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single l0]
  · simp [hl, mul_assoc]
  · intro b _ hb
    simp [hb]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

end AbsoluteGrothendieck.TransportRankOne.Res
end
