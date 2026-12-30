import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnPicard.ResidueAutomorphism
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.ResidueCharacteristic
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem isConstantFieldExtension_self_part {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (i : Fin M.n) : IsConstantFieldExtension₄ l κ (M.Fb i) κ (M.Fb i) := by
  have hl : l.Prime := Fact.out
  have hlk : ((l : ℕ) : κ) = 0 := by
    have h := residue_eq_zero_of_norm_lt_one₄ b (l : b.O) (by
      have : b.j ((l : b.O) : Ω) = (l : ℂ_[l]) := by push_cast; exact map_natCast b.j l
      rw [this, ← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap']; exact Padic.norm_p_lt_one)
    rwa [map_natCast] at h
  have hch : CharP κ l := (CharP.charP_iff_prime_eq_zero hl).2 hlk
  have hκ : IsAlgClosed κ := b.ok.1.2.1
  have hff : IsFunField κ (M.Fb i) := (M.rd i).1
  refine ⟨hl, hch, hκ, residueField_isAlgebraicOverFiniteField b, hκ, hff, hff, ⟨?_, ?_⟩, fun c => rfl⟩
  · rw [eq_top_iff]
    intro x _
    exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  · intro s hs
    exact hs

theorem exists_points_of_isSupersingularParameter {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (hB1 : B1) (hB3 : B3) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (a : κ) (ε : ℤˣ) (hS : IsSupersingularParameter l ε a) (i : Fin M.n) :
    ∃ (n N : ℕ) (u u' : Fin n → PtL a (M.Fb i)), 0 < N ∧ ∀ (s : ConstantPreservingAut₃ κ (M.Fb i)) (f : ℕ), 0 < f →
      IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ (2 * f)) s → (∀ j, HasCoordsIn₂ {z | s.σ z = z} (u j) ∧ HasCoordsIn₂ {z | s.σ z = z} (u' j)) →
      ∃ c : Polynomial ℤ, c.eval (((ε : ℤ) * l) ^ f) ≠ 0 ∧ ∀ x ∈ P0 κ (M.Fb i), (∀ j, pu a (u' j) x = 0) →
        Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ _) c (N • x) = 0 := by
  have hX := isConstantFieldExtension_self_part b M i
  obtain ⟨n, u, u', N, hD, -⟩ := hB1 l κ (M.Fb i) κ (M.Fb i) hX a ε hS ∅ 0 (by simp)
  refine ⟨n, N, u, u', hD.1, fun s f hf hFo hRt => ?_⟩
  obtain ⟨c, hc0, hc⟩ := hB3 l κ (M.Fb i) κ (M.Fb i) hX a ε f n N u u' s hS hf hD hFo hRt
  refine ⟨c, hc0, fun x hx hpu => ?_⟩
  have := hc x hx
  have e : (∑ j, pl _ (u j) (pu _ (u' j) x) : Pic κ (M.Fb i)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [show pu _ (u' j) x = 0 from hpu j, map_zero]
  rw [e, sub_zero] at this
  exact this

theorem exists_pow_fixes_finset {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : Ω →+* ℂ_[l])
    (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hA : Ac j k τ) (σ0 : Au l) (hσ0 : IsIsometryFixingField k σ0) (S : Finset F) :
    ∃ N > 0, ∀ a ∈ S, (τ (σ0 ^ N)).σ a = a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨N1, hN1, h1⟩ := ih
    have hσ1 : IsIsometryFixingField k (σ0 ^ N1) := gk_pow₃ k σ0 hσ0 N1
    obtain ⟨ka, hka⟩ := hA.smooth₅ a
    have hQl : ∀ q : ℚ_[l], (σ0 ^ N1) (algebraMap ℚ_[l] ℂ_[l] q) = algebraMap ℚ_[l] ℂ_[l] q :=
      fun q => hσ1.2 _ (k.1.algebraMap_mem q)
    obtain ⟨N2, hN2, hG⟩ := exists_pow_mem_fixingGroup ka (σ0 ^ N1) hσ1.1 hQl
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, fun x hx => ?_⟩
    rw [pow_mul]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hka _ hG
    · rw [action_map_pow hA hσ1 N2]; exact ringEquiv_pow_apply_eq_self _ x (h1 x hx) N2

theorem exists_finset_lift_coordinates {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (a : κ) (i : Fin M.n) (u : PtL a (M.Fb i)) :
    ∃ T : Finset F, ∀ x y, HasAffineCoordinates₂ u x y → (∃ c ∈ T, M.red i c = x) ∧ (∃ c ∈ T, M.red i c = y) := by
  have hl : ∀ z : M.Fb i, ∃ c, M.red i c = z := fun z => by
    obtain ⟨⟨c, hc⟩, rfl⟩ := (M.rd i).2.2.1 z
    exact ⟨c, by unfold GaussModel.red; rw [dif_pos hc]⟩
  cases u with
  | zero => exact ⟨∅, fun x y ⟨h, he⟩ => by cases he⟩
  | some x y h =>
    obtain ⟨cx, hcx⟩ := hl x
    obtain ⟨cy, hcy⟩ := hl y
    refine ⟨{cx, cy}, fun x' y' ⟨h', he⟩ => ?_⟩
    injection he with e1 e2
    subst e1; subst e2
    exact ⟨⟨cx, by simp, hcx⟩, ⟨cy, by simp, hcy⟩⟩
end PadicSections.G.LocalCurveModels
