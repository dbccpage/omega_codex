import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Action
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.TrivialCharacter

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_natCast_prime_pow_eq_one₂ {K : Type} [Field K] (y : ValuationSubring K) {p l : ℕ}
    (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (hK : (p : K) = 0) (b : ℕ) :
    y.valuation ((l ^ b : ℕ) : K) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).2 hK
  have hu : ((l ^ b : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h))
  have e : ZMod.castHom (dvd_refl p) K ((l ^ b : ℕ) : ZMod p) *
      ZMod.castHom (dvd_refl p) K ((l ^ b : ℕ) : ZMod p)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have e1 : ZMod.castHom (dvd_refl p) K ((l ^ b : ℕ) : ZMod p) = ((l ^ b : ℕ) : K) :=
    map_natCast _ _
  have e2 : ZMod.castHom (dvd_refl p) K ((l ^ b : ℕ) : ZMod p)⁻¹ =
      ((((l ^ b : ℕ) : ZMod p)⁻¹.val : ℕ) : K) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val ((l ^ b : ℕ) : ZMod p)⁻¹]
    exact map_natCast _ _
  rw [e1, e2] at e
  have h1 : y.valuation ((l ^ b : ℕ) : K) ≤ 1 :=
    (y.valuation_le_one_iff _).2 (natCast_mem y _)
  have h2 : y.valuation ((((l ^ b : ℕ) : ZMod p)⁻¹.val : ℕ) : K) ≤ 1 :=
    (y.valuation_le_one_iff _).2 (natCast_mem y _)
  have h3 : y.valuation ((l ^ b : ℕ) : K) * y.valuation ((((l ^ b : ℕ) : ZMod p)⁻¹.val : ℕ) : K) = 1 := by
    rw [← map_mul, e, map_one]
  apply le_antisymm h1
  calc (1 : _) = _ := h3.symm
    _ ≤ y.valuation ((l ^ b : ℕ) : K) * 1 := by gcongr
    _ = _ := mul_one _

theorem residuePlaceStabilizer_comm : ResiduePlaceStabilizerCommutative := by
  intro hTr hP p l n gg hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin0 S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy1 hy2 σ τ hσ hτ
  let K := residuePlaceStabilizer hSt y
  let ρ : K →* RingAut W := (stableRingAction hSt).comp K.subtype
  let red : W →+* AlgebraicClosure (IsLocalRing.ResidueField W) :=
    (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
      (IsLocalRing.residue W)
  have hker : ∀ g r, red r = 0 → red (ρ g r) = 0 := fun g r h =>
    residue_stableRingAction_eq_zero hSt g.1 r h
  have hinv : ∀ r, red r ≠ 0 → ∃ r', red r' * red r = 1 := fun r h =>
    residue_algebraicClosure_mul_eq_one r h
  have hkeep : ∀ g r, red r ∈ y ↔ red (ρ g r) ∈ y := fun g r => g.2 r
  have hpA : ((p : ℕ) : AlgebraicClosure (IsLocalRing.ResidueField W)) = 0 := by
    have h1 : ((p : ℕ) : W) = 0 := by
      apply Subtype.ext
      show ((p : ℕ) : twT k₁ L A l (Set.range S)) = 0
      rw [← map_natCast (algebraMap L (twT k₁ L A l (Set.range S))), ← map_natCast (algebraMap k₁ L),
        CharP.cast_eq_zero, map_zero, map_zero]
    rw [← map_natCast red p, h1, map_zero]
  have hfin : ∀ r : W, ∃ M : ℕ, 0 < M ∧ y.valuation (M : AlgebraicClosure (IsLocalRing.ResidueField W)) = 1 ∧
      ∀ g : K, ρ (g ^ M) r = r := by
    intro r
    obtain ⟨b, hb⟩ := exists_l_pow_fixes_finset_tower k₁ L A l (Set.range S) {(r : twT k₁ L A l (Set.range S))}
    refine ⟨l ^ b, pow_pos hl.pos b, valuation_natCast_prime_pow_eq_one₂ y hp hl hpl hpA b, fun g => ?_⟩
    apply Subtype.ext
    show ((g ^ (l ^ b) : K) : towerGaloisGroup₂ k₁ L A l (Set.range S)) r = r
    rw [Subgroup.coe_pow]
    exact hb g.1 r.1 (Finset.mem_singleton_self _)
  have hfaith : ∀ g : K, (∀ r, red (ρ g r) = red r) → g = 1 := by
    intro g hg
    apply Subtype.ext
    exact residueAction_faithful hTr hP p l n gg hp hl hpl k₁ L A hfin0 S hC hG O hO hIn
      W hW hSt g.1 hg
  have hRes := residuePlace_residueField_eq_of_isFunField (residueCurve_isFunField_of_stable grdOne2StabF_holds) hTr hP p l n gg
    hp hl hpl k₁ L A hfin0 S hC hG O hO hIn W hW hSt y hy1 hy2
  have htriv : ∀ g w, red w ∈ y → y.valuation (red (ρ g w) - red w) < 1 := by
    intro g w hw
    obtain ⟨c, hc⟩ := hRes (red w) hw
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
    let e : W := ⟨algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L c'), (hW c').2 c'.2⟩
    have hre : red e = algebraMap (IsLocalRing.ResidueField (towerRingComapBase W))
        (AlgebraicClosure (IsLocalRing.ResidueField W))
        (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
          (IsLocalRing.residue O c')) := rfl
    have hge : ρ g e = e := Subtype.ext (g.1.commutes _)
    have h1 : y.valuation (red (ρ g w) - red e) < 1 := by
      rw [← hge, ← map_sub, ← map_sub, ResidueActionValuation.valEq ρ red y hker hinv hkeep hfin,
        map_sub, hre]
      exact hc
    have h2 : y.valuation (red w - red e) < 1 := by rw [hre]; exact hc
    have := Valuation.map_sub_lt y.valuation h1 h2
    rwa [sub_sub_sub_cancel_right] at this
  have := TrivialResidueCharacterOrbits.comm ρ red y hker hinv hkeep hfin htriv hfaith ⟨σ, hσ⟩ ⟨τ, hτ⟩
  exact congrArg Subtype.val this

end G
end PadicSections
