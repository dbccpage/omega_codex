import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveMonoid.CountingCriterion
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.MonoidAction
set_option autoImplicit false
open scoped Classical
open CategoryTheory ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.BracketOperatorPositive
variable {B : Base} (D : Datum B)

theorem bracketOperator_eq_positiveOperator {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ} {w : RamanujanSelberg.Pl D.K}
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsPositiveOperatorAt D c W0 n 𝔞 cc w ψ) :
    ∃ k ≤ D.N, IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w k (positiveMonoidAction D c W0 n 𝔞) ψ := by
  have hN : D.N = 2 * B.b + 1 := B.hp
  rcases h with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp
  · exact ⟨i, by omega, hp⟩
  · exact ⟨B.b + 1 + i, by omega, hp⟩
  · exact ⟨B.b + 1, by omega, hp⟩

theorem exists_adele_isLocAt_diagonal (hLoc : LocEx) (w : RamanujanSelberg.Pl D.K) (k : ℕ) (x : w.adicCompletion D.K) (hx : x ≠ 0) :
    ∃ t : FiniteAdelicGL₁₁ D, IsLocAt D w (dgK D w k x) t := by
  have hdet : IsUnit (dgK D w k x).det := by
    rw [isUnit_iff_ne_zero, dgK, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro j _
    split_ifs <;> simp [hx]
  exact hLoc B D w (Matrix.GeneralLinearGroup.mk'' (dgK D w k x) hdet)

theorem one_loc (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) : IsLocAt D w (dgK D w 0 x) 1 := by
  refine ⟨?_, fun w' _ => map_one _⟩
  rw [map_one]
  ext a b
  simp [dgK, Matrix.diagonal, Matrix.one_apply]

theorem main (hReps : RepsEx) (hNW6 : LevelSubgroupOpenCompactAllBases) (hEU : EUnif) (hLoc : LocEx) (hMul : MonoidActionMultiplicative) (hSym : PosSym)
    (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (w : RamanujanSelberg.Pl D.K)
    (hop : OpHyp D c W0 n 𝔞 cc) (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (hb : IsPositiveOperatorAt D c W0 n 𝔞 cc w ψ)
    (hb' : IsPositiveOperatorAt D c W0 n 𝔞 cc w ψ') : ψ ≫ ψ' = ψ' ≫ ψ := by
  have hcc : 1 ≤ cc := hop.2.1
  obtain ⟨v, hv, hov⟩ := id hw
  have hn : ∃ j, v = D.q j n := by
    unfold Datum.AuxiliaryPlaceSet₂ at hv
    split_ifs at hv with h0
    · exact absurd hv (Set.notMem_empty v)
    · obtain ⟨j, rfl⟩ := hv; exact ⟨j, rfl⟩
  obtain ⟨j, rfl⟩ := hn
  obtain ⟨⟨e, he⟩, _⟩ := hEU B D j n w hov
  have hx : e (D.unif j n) ≠ 0 := by
    rw [map_ne_zero]
    intro h0
    have := D.hunif j n
    rw [h0, map_zero] at this
    exact WithZero.zero_ne_coe this
  obtain ⟨k, hk, hp⟩ := bracketOperator_eq_positiveOperator D hb
  obtain ⟨k', hk', hp'⟩ := bracketOperator_eq_positiveOperator D hb'
  obtain ⟨t, ht⟩ := exists_adele_isLocAt_diagonal D hLoc w k _ hx
  obtain ⟨t', ht'⟩ := exists_adele_isLocAt_diagonal D hLoc w k' _ hx
  obtain ⟨-, hUo, hUc⟩ := hNW6 B D n cc hcc
  obtain ⟨Rs, hR, -⟩ := hReps B D (LevelSubgroup D n cc) hUo hUc t
  obtain ⟨Rs', hR', -⟩ := hReps B D (LevelSubgroup D n cc) hUo hUc t'
  have hdc := hp n j hov e he t ht
  have hdc' := hp' n j hov e he t' ht'
  obtain ⟨hmU, hmM⟩ := hMul B D c W0 n 𝔞 cc w hop hw
  have h1 := one_loc D w (e (D.unif j n))
  refine comm_count D hdc hdc' hR hR' ?_ ?_ ?_ ?_
  · intro y hy x hx m
    rw [hmM j n hov e he k' k hk' hk t' t ht' ht y x (hR'.1 y hy) (hR.1 x hx)]; rfl
  · intro x hx y hy m
    rw [hmM j n hov e he k k' hk hk' t t' ht ht' x y (hR.1 x hx) (hR'.1 y hy)]; rfl
  · intro x hx y hy u m
    obtain ⟨a, ha, b, hb0, hyab⟩ := hR'.1 y hy
    have hyu : ∃ a' ∈ LevelSubgroup D n cc, ∃ b' ∈ LevelSubgroup D n cc, y * u = a' * t' * b' :=
      ⟨a, ha, b * u, (LevelSubgroup D n cc).mul_mem hb0 u.2, by rw [hyab]; group⟩
    have hu1 : ∃ a' ∈ LevelSubgroup D n cc, ∃ b' ∈ LevelSubgroup D n cc, (u : FiniteAdelicGL₁₁ D) = a' * 1 * b' :=
      ⟨1, (LevelSubgroup D n cc).one_mem, u, u.2, by simp⟩
    have hinv : coefficientModuleRep D c W0 n 𝔞 cc u (coefficientModuleRep D c W0 n 𝔞 cc u⁻¹ m) = m := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [mul_assoc, hmM j n hov e he k k' hk hk' t t' ht ht' x (y * u) (hR.1 x hx) hyu,
      hmM j n hov e he k' 0 hk' (Nat.zero_le _) t' 1 ht' h1 y u (hR'.1 y hy) hu1,
      hmM j n hov e he k k' hk hk' t t' ht ht' x y (hR.1 x hx) (hR'.1 y hy), hmU u]
    simp only [LinearMap.comp_apply]
    rw [hinv]
  · exact hSym B D n cc w hcc hw j n hov e he k k' hk hk' t t' ht ht' Rs Rs' hR hR'

end ArtinGaloisProofs.BracketOperatorPositive
