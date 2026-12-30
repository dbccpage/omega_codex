import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilPairing.DegreeZeroInclusion

noncomputable section
open Classical

namespace PadicSections.G.WeilPairingPart01
open PadicSections.B PadicSections.G.ProLSectionsOverRationals PadicSections.G.ArtinSchreierPicard PadicSections.G.WeilPairingTateCoordinates Matrix

variable {l : ℕ} [hl : Fact l.Prime] {K F : Type} [Field K] [Field F] [Algebra K F]
variable (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) [IsAlgClosed K] (hF : IsFunField K F) (T : PicardTorsionBasis l K F)

theorem ps_surj : Function.Surjective (ps hDeg hF T) := by
  have : NeZero l := ⟨hl.out.ne_zero⟩
  intro t
  have ht : ∀ n, (l ^ n) • io (t.1 n) = 0 := fun n => by
    have h1 : (l ^ n) • t.1 n = 0 := (t.2 n).1
    rw [← map_nsmul, h1, map_zero]
  choose v hv using fun n => T.rng (io (t.1 n)) n (ht n)
  have hA : ∀ n i, ‖(l : ℚ_[l]) ^ n * v n i‖ ≤ 1 := by
    intro n i
    have h0 : T.b ((l ^ n) • v n) = 0 := by rw [map_nsmul, hv, ht]
    have h := (T.ker _).1 h0 i
    rwa [coe_smul, Nat.cast_pow] at h
  let A : ℕ → Fin T.w → ℤ_[l] := fun n i => ⟨_, hA n i⟩
  have hAc : ∀ n i, (A n i : ℚ_[l]) = (l : ℚ_[l]) ^ n * v n i := fun n i => rfl
  have hstep : ∀ n i, ‖(l : ℚ_[l]) * v (n + 1) i - v n i‖ ≤ 1 := by
    intro n i
    have h0 : T.b (l • v (n + 1) - v n) = 0 := by
      rw [map_sub, map_nsmul, hv, hv, ← map_nsmul, ← map_sub, (t.2 n).2, sub_self, map_zero]
    have h := (T.ker _).1 h0 i
    rwa [Pi.sub_apply, coe_smul] at h
  have hz : ∀ n i, PadicInt.toZModPow n (A (n + 1) i) = PadicInt.toZModPow n (A n i) := by
    intro n i
    rw [← sub_eq_zero, ← map_sub]
    apply (PadicSections.V.exists_eq_pow_mul_iff_toZModPow_eq_zero _ n).1
    refine dvd_of (A (n + 1) i - A n i) n ?_
    rw [PadicInt.coe_sub, hAc, hAc]
    have e : ((l : ℚ_[l]) ^ (n + 1) * v (n + 1) i - (l : ℚ_[l]) ^ n * v n i) / (l : ℚ_[l]) ^ n =
        (l : ℚ_[l]) * v (n + 1) i - v n i := by
      have := lne (l := l); field_simp; ring
    rw [e]; exact hstep n i
  have hlim : ∀ i, ∃ z : ℤ_[l], ∀ n, PadicInt.toZModPow n z = PadicInt.toZModPow n (A n i) := by
    intro i
    have hdiv : ∀ n, (l : ℤ) ^ n ∣ ((PadicInt.toZModPow (n + 1) (A (n + 1) i)).val : ℤ) -
        ((PadicInt.toZModPow n (A n i)).val : ℤ) := by
      intro n
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (((PadicInt.toZModPow n (A n i)).val : ℤ))
        (((PadicInt.toZModPow (n + 1) (A (n + 1) i)).val : ℤ)) (l ^ n)).1 (by
          rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_val,
            PadicInt.cast_toZModPow _ _ (Nat.le_succ n), hz])
      exact_mod_cast h
    obtain ⟨z, hz'⟩ := PadicSections.V.exists_padicInt_toZModPow_eq_of_dvd_sub (p := l) (fun n => ((PadicInt.toZModPow n (A n i)).val : ℤ)) hdiv
    exact ⟨z, fun n => by rw [hz' n, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  choose z hz2 using hlim
  refine ⟨z, Subtype.ext (funext fun n => io_injective₅ ?_)⟩
  rw [ps_apply, ← hv, ← sub_eq_zero, ← map_sub]
  apply (T.ker _).2
  intro i
  obtain ⟨y, hy⟩ := (PadicSections.V.exists_eq_pow_mul_iff_toZModPow_eq_zero (z i - A n i) n).2 (by rw [map_sub, hz2, sub_self])
  have h := of_dvd _ y n hy
  rw [PadicInt.coe_sub, hAc, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero _ lne)] at h
  simpa [q] using h


def phi : TateMod K F l ≃+ (Fin T.w → ℤ_[l]) :=
  (AddEquiv.ofBijective (ps hDeg hF T) ⟨ps_inj hDeg hF T, ps_surj hDeg hF T⟩).symm

theorem phi_ps (u : Fin T.w → ℤ_[l]) : phi hDeg hF T (ps hDeg hF T u) = u :=
  (AddEquiv.ofBijective (ps hDeg hF T) ⟨ps_inj hDeg hF T, ps_surj hDeg hF T⟩).symm_apply_apply u

theorem phi_basis : IsTateBasis l (phi hDeg hF T) := by
  intro x n
  obtain ⟨u, rfl⟩ := ps_surj hDeg hF T x
  rw [phi_ps]
  exact ps_zero_iff hDeg hF T u n

theorem phi_acts (s : ConstantPreservingAut₃ K F) (M : Matrix (Fin T.w) (Fin T.w) ℤ_[l])
    (hM : ∀ v, Pic.push s (T.b v) = T.b (M.map (fun x => (x : ℚ_[l])) *ᵥ v)) :
    ActsBy l (phi hDeg hF T) s M := by
  intro x
  obtain ⟨u, rfl⟩ := ps_surj hDeg hF T x
  have key : TateMod.push l s (ps hDeg hF T u) = ps hDeg hF T (M *ᵥ u) := by
    apply Subtype.ext; funext n; apply io_injective₅
    change io (PicardZero.push placeDegreeAutInvariant_holds s ((ps hDeg hF T u).1 n)) = io ((ps hDeg hF T (M *ᵥ u)).1 n)
    rw [io_pic0_push, ps_apply, ps_apply, hM]
    congr 1
    funext i
    simp [q, Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  rw [key, phi_ps, phi_ps]

end PadicSections.G.WeilPairingPart01
