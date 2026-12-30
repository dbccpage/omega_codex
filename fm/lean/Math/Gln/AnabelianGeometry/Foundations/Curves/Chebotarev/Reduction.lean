import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

theorem weak_chebotarev_of_counts (h3 : ClassCountsForceFixedPoints) (hT : TwistedFrobeniusCounts) (hA : ExpDominatesLinearMulSqrt) : WeakChebotarevFunctionField := by
  intro ka E E₁ _ _ _ _ _ _ hF hfd hG σ
  obtain ⟨o, a, X, τ, g, h, C, ho, ha, hfin, hcls, hbad⟩ := hT ka E E₁ hF hfd hG σ
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
  have hQ : 2 ≤ Nat.card ka ^ a := le_trans hq (Nat.le_self_pow (by omega) _)
  obtain ⟨s₀, hs₀⟩ := h3 X τ (Nat.card ka ^ a) g h hQ hfin hcls
  show (ChebSet (ka := ka) σ).Infinite
  intro hfinS
  obtain ⟨M, hM⟩ : ∃ M, ∀ v ∈ ChebSet (ka := ka) σ, Nat.card (IsLocalRing.ResidueField v) ≤ M := by
    obtain ⟨M, hM⟩ := (hfinS.image fun v : ValuationSubring E => Nat.card (IsLocalRing.ResidueField v)).bddAbove
    exact ⟨M, fun v hv => hM ⟨v, hv, rfl⟩⟩
  obtain ⟨N, hN⟩ := hA (Nat.card ka) C hq
  have hs1 : 1 ≤ 1 + o * (s₀ + M + N + 1) := by omega
  have hso : (1 + o * (s₀ + M + N + 1)) % o = 1 % o := by
    rw [Nat.add_mul_mod_self_left]
  have ht : s₀ + M + N + 1 ≤ 1 + o * (s₀ + M + N + 1) := by nlinarith
  have hn : 1 + o * (s₀ + M + N + 1) ≤ a * (1 + o * (s₀ + M + N + 1)) :=
    Nat.le_mul_of_pos_left _ ha
  have norms_le_uniformBound := hN (a * (1 + o * (s₀ + M + N + 1))) (by omega)
  have hfix := hs₀ (1 + o * (s₀ + M + N + 1)) (by omega)
  rw [← pow_mul] at hfix
  have hb := hbad _ hs1 hso
  have hex : ∃ x, (τ ^ (1 + o * (s₀ + M + N + 1))) x = x ∧ ∃ v ∈ ChebSet (ka := ka) σ,
      Nat.card (IsLocalRing.ResidueField v) = Nat.card ka ^ (a * (1 + o * (s₀ + M + N + 1))) := by
    by_contra hne
    have heq : {x : X | (τ ^ (1 + o * (s₀ + M + N + 1))) x = x ∧ ¬ ∃ v ∈ ChebSet (ka := ka) σ,
        Nat.card (IsLocalRing.ResidueField v) = Nat.card ka ^ (a * (1 + o * (s₀ + M + N + 1)))} =
        {x : X | (τ ^ (1 + o * (s₀ + M + N + 1))) x = x} := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun hv => hne ⟨x, hx, hv⟩⟩⟩
    rw [heq] at hb
    nlinarith
  obtain ⟨x, -, v, hv, hc⟩ := hex
  have h1 := hM v hv
  rw [hc] at h1
  have h2 : a * (1 + o * (s₀ + M + N + 1)) < Nat.card ka ^ (a * (1 + o * (s₀ + M + N + 1))) :=
    Nat.lt_pow_self (by omega)
  omega

theorem twistedFrobeniusCounts_of_parts (h1 : ConstantTwistExists) (h2 : ConstantTwistClassCounts) (h4 : ConstantTwistFixedPlaces) : TwistedFrobeniusCounts := by
  intro ka E E₁ _ _ _ _ _ _ hF hfd hG σ
  obtain ⟨T⟩ := h1 ka E E₁ hF hfd hG σ
  obtain ⟨g, h, hc⟩ := h2 ka E E₁ hF hfd hG σ T
  obtain ⟨hfin, C, hC⟩ := h4 ka E E₁ hF hfd hG σ T
  exact ⟨T.o, T.a, B.HPlace T.k T.L, K.PlacePermOfAut T.ps, g, h, C, T.o_pos, T.a_pos, hfin, hc, hC⟩

theorem classCountsForceFixedPoints_of_parts (ha : FixedPointPowerSumFormula) (hb : PowerSumCountGrowth) : ClassCountsForceFixedPoints := by
  intro X τ Q g h hQ hfin hc
  obtain ⟨s, hs, hN⟩ := ha X τ Q g h hQ hfin hc
  exact hb Q s (fun m => {x : X | (τ ^ m) x = x}.ncard) hQ hs hN

end FunctionFieldChebotarev
end G
end PadicSections
