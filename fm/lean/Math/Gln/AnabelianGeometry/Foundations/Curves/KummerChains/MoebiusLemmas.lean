import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Induction

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusCoordinateInTower

open ChainInvariant MoebiusChainField GenusZeroSpecialisation HR ChainInductionGaloisAction B

variable {k : Type} [Field k]

theorem root_const [IsAlgClosed k] {l : ℕ} (hl : 0 < l) (w : AlgebraicClosure (RatFunc k)) (hw : w ^ l = 1) :
    ∃ c : k, w = algebraMap k _ c := by
  have hi : IsIntegral k w := by
    refine ⟨Polynomial.X ^ l - 1, Polynomial.monic_X_pow_sub_C 1 hl.ne', ?_⟩
    simp [hw]
  have : Algebra.IsAlgebraic k (IntermediateField.adjoin k ({w} : Set (AlgebraicClosure (RatFunc k)))) := by
    have : FiniteDimensional k (IntermediateField.adjoin k ({w} : Set (AlgebraicClosure (RatFunc k)))) :=
      IntermediateField.adjoin.finiteDimensional hi
    infer_instance
  have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin k ({w} : Set (AlgebraicClosure (RatFunc k))))
  have hw' : w ∈ (⊥ : IntermediateField k (AlgebraicClosure (RatFunc k))) := by
    rw [← h]; exact IntermediateField.mem_adjoin_simple_self k w
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hw'
  exact ⟨c, hc.symm⟩

end MoebiusCoordinateInTower
end G
end PadicSections

namespace PadicSections
namespace G
namespace MoebiusCoordinateInTower

open ChainInvariant MoebiusChainField GenusZeroSpecialisation HR ChainInductionGaloisAction B

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

def moebiusInTower : Option k → Option k → MarkedLineTower l a → MarkedLineTower l a
  | some x, some b, Y => (Y - cK x) / (Y - cK b)
  | some x, none, Y => Y - cK x
  | none, some b, Y => 1 / (Y - cK b)
  | none, none, Y => Y

theorem coe_mobM_eq_mob (al be : Option k) (Y : MarkedLineTower l a) :
    ((moebiusInTower al be Y : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = moebiusCoordinate al be (Y : AlgebraicClosure (RatFunc k)) := by
  cases al <;> cases be <;> simp [moebiusInTower, moebiusCoordinate, coe_cK₂]

theorem cK_eq_algebraMap (c : k) : (cK c : MarkedLineTower l a) = algebraMap k (MarkedLineTower l a) c := by
  apply Subtype.ext
  rw [coe_cK₂]
  rfl

theorem valuation_moebiusInTower_eq_one (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (Y : MarkedLineTower l a)
    (S : Set (Option k)) (hS : none ∈ S) (al be : Option k) (hal : al ∈ S) (hbe : be ∈ S) (hne : al ≠ be)
    (hnot : ¬ ∃ c ∈ S, TowerPlaceHasValue W Y c) : W.1.valuation (moebiusInTower al be Y) = 1 := by
  have hinf : W.1.valuation Y ≤ 1 := not_lt.1 (fun h => hnot ⟨none, hS, h⟩)
  have hY : Y ∈ W.1 := (W.1.valuation_le_one_iff Y).1 hinf
  have hc : ∀ c : k, some c ∈ S → W.1.valuation (Y - cK c) = 1 := by
    intro c hcS
    have h1 : ¬ W.1.valuation (Y - algebraMap k (MarkedLineTower l a) c) < 1 := fun h => hnot ⟨some c, hcS, h⟩
    rw [← cK_eq_algebraMap] at h1
    have hm : Y - cK c ∈ W.1 := W.1.sub_mem hY (W.2.2 c)
    exact le_antisymm ((W.1.valuation_le_one_iff _).2 hm) (not_lt.1 h1)
  cases al with
  | some x =>
    cases be with
    | some b => simp only [moebiusInTower]; rw [map_div₀, hc x hal, hc b hbe, div_one]
    | none => simp only [moebiusInTower]; exact hc x hal
  | none =>
    cases be with
    | some b => simp only [moebiusInTower]; rw [map_div₀, hc b hbe, map_one, div_one]
    | none => exact absurd rfl hne

theorem val_below {F M : Type} [Field F] [Field M] [Algebra F M] (V : ValuationSubring F)
    (W : ValuationSubring M) (hW : W.comap (algebraMap F M) = V) (x : F)
    (hx : W.valuation (algebraMap F M x) = 1) : V.valuation x = 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : x ∈ V := by
    rw [← hW]; exact (W.valuation_le_one_iff _).1 hx.le
  have h2 : x⁻¹ ∈ V := by
    rw [← hW]
    show algebraMap F M x⁻¹ ∈ W
    rw [← W.valuation_le_one_iff, map_inv₀, map_inv₀, hx, inv_one]
  have h3 := (V.valuation_le_one_iff _).2 h1
  have h4 := (V.valuation_le_one_iff _).2 h2
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hx0)] at h4
  exact le_antisymm h3 h4

theorem div_zero {F : Type} [Field F] [Algebra k F] [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F)
    (f : F) (D : HDiv k F) (hD : IsDivOf k F f D) (hv : V.1.valuation f = 1) : D V = 0 := by
  obtain ⟨t, ht⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).1 V
  have h := hD V t ht
  rw [hv] at h
  have hpos : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  exact zpow_right_injective₀ hpos (ne_of_lt ht.1) (by simpa using h.symm)

end MoebiusCoordinateInTower
end G
end PadicSections
