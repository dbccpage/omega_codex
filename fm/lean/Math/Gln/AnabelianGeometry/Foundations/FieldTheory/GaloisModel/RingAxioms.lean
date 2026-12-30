import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (ist : Idx X.J X.t) (b : ℕ)
  (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ) (κ : ℕ) [IsLocalRing (Wkk X om (κ + 1))]
  [Algebra (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt]
  (hq : qq X = Nat.card (IsLocalRing.ResidueField (Wkk X om (κ + 1))))
  (hL : ((IntermediateField.adjoin (IsLocalRing.ResidueField (Wkk X om (κ + 1)))
      {rd κ (Gt.D (κ + 1)).y} : IntermediateField _ Kt) : Set Kt) =
      (IntermediateField.adjoin X.k {yt} : IntermediateField X.k Kt))
  (D0 : Polynomial (Wkk X om (κ + 1)))
  (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)

theorem coverLevelData_pk_pow_eq_zero : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).pk ^ (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).κ = 0 := by
  show (Ideal.Quotient.mk _ (p : WittRingOfSource X om)) ^ (κ + 1) = 0
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem coverLevelData_torsion_eq_pow_smul (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) :
    ∀ (i : ℕ) (a : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).A), (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).pk ^ i • a = 0 → ∃ c : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).A, a = (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).pk ^ ((CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).κ - i) • c := by
  intro i a h
  obtain ⟨c, hc⟩ := (hG κ).2.2.2.2.2.1 i a (by
    rw [Algebra.smul_def, map_pow] at h; exact h)
  refine ⟨show (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).A from c, ?_⟩
  rw [Algebra.smul_def, map_pow]
  exact hc

theorem coverLevelData_si_sub_pow_mem_pA (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) :
    (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.si (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.y = (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.y ^ (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).q ∧ (∀ a, (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.si a - a ^ (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).q ∈ (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).pA) := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, -⟩ := hG κ
  rw [show (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).q = qq X from hq.symm]
  exact ⟨h1, h2⟩

theorem coverLevelData_ker_red (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) : RingHom.ker (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).red = (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).pA := by
  ext a
  exact (hG κ).2.2.2.1 a

theorem coverLevelData_reduction_action (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) :
    ∀ de : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).LevelGaloisGroup, (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).act de (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.y = (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.y ∧
      (∀ a, (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).act de ((CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.si a) = (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.si ((CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).act de a)) ∧
      ∀ a, (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).red ((CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).act de a) = de ((CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).red a) := by
  intro de
  obtain ⟨h1, h2, h3, -⟩ := (hG κ).2.2.2.2.2.2.2.2.2.1 (GaloisEquivOfCarrierEq _ _ hL de)
  exact ⟨h1, h2, h3⟩

theorem coverLevelData_distinguished_eq_coordinate_pow (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) : ((CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).h (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).ist : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).A) = (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.y ^ ((CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).p ^ (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).b) := by
  show ((hu (κ + 1) ((IndexEquivFin X).symm (IndexEquivFin X ist)) : Gt.A (κ + 1))) = _
  rw [Equiv.symm_apply_apply]
  exact (hG κ).2.2.2.2.2.2.2.2.2.2.2

end Hzk
end G
end PadicSections
