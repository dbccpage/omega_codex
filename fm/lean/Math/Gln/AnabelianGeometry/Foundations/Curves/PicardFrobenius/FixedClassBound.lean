import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.FixedClassStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.PicardDivisible
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G

open HE

theorem fixB_of_parts (hB : KummerPicardCorrespondence) (hM : FrobeniusModelForPicardAction) (hC : FrobeniusPowerPicardFixedCount) :
    TwistedFixedPicardTorsionBound := by
  intro p hp ka K _ _ _ _ _ hF L hL hK hT r hr hrp σ hσ b hb hbc
  letI := SubfieldInclusionAlgebra hL
  obtain ⟨hkb, hLf, -⟩ := hB p hp ka K hF L hL hK hT
  have : IsAlgClosed (ClosureConstantField (K := K) p) := hkb
  have : CharP (Cl K) p := charP_closure_of_charP_base (K := K) p ka
  have hKb : CharP (ClosureConstantField (K := K) p) p :=
    ((ClosureConstantField (K := K) p).subtype.charP_iff_charP p).2 inferInstance
  have hfin : ∀ N : ℕ, 1 ≤ N → (N : ClosureConstantField (K := K) p) ≠ 0 →
      Finite (B.Pic0Tors (ClosureConstantField (K := K) p) L N) := fun N hN hN0 =>
    PadicSections.K.ClTorC_fin _ _ (Or.inr (closureConstantField_isAlgebraicOverFiniteField hp)) hLf N hN hN0
  obtain ⟨q, M, s, hM1, hq, hsc, hso, hrel⟩ := hM p hp ka K hF L hL hK hT r hr hrp σ hσ b hbc
  have hbM : ∀ n : ℕ, 1 ≤ n → (b ^ M) ^ n ≠ 1 := fun n hn => by
    rw [← pow_mul]
    exact hb _ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
  obtain ⟨C, hCc⟩ := hC p (ClosureConstantField (K := K) p) L hp hKb hkb hLf hfin q s hq hsc hso r hr hrp
    ((B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ)^[M]) (b ^ M) hbM (fun c => by
      obtain ⟨n, h1, h2⟩ := hrel c
      exact ⟨n, h1, by rw [map_pow]; exact h2⟩)
  refine ⟨C, fun c => ?_⟩
  have hrc0 : ((r ^ c : ℕ) : ClosureConstantField (K := K) p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ClosureConstantField (K := K) p) p]
    intro hd
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr.out).mp (hp.dvd_of_dvd_pow hd)).symm
  have hT' : Finite (B.Pic0Tors (ClosureConstantField (K := K) p) L (r ^ c)) :=
    hfin _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hr.out.ne_zero)) hrc0
  have hsub : {D : B.PicardZero (ClosureConstantField (K := K) p) L |
      (r ^ c) • D = 0 ∧ B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ D = D} ⊆
      ((B.Pic0Tors (ClosureConstantField (K := K) p) L (r ^ c) : AddSubgroup _) : Set _) :=
    fun D hD => hD.1
  refine ⟨Set.Finite.subset (Set.toFinite _) hsub, ?_⟩
  have : Finite {D : B.PicardZero (ClosureConstantField (K := K) p) L // (r ^ c) • D = 0 ∧
      (B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ)^[M] D = D} :=
    Finite.of_injective (fun D => (⟨D.1, D.2.1⟩ : B.Pic0Tors (ClosureConstantField (K := K) p) L (r ^ c)))
      (fun x y h => Subtype.ext (by have := Subtype.ext_iff.1 h; exact this))
  calc Nat.card {D : B.PicardZero (ClosureConstantField (K := K) p) L // (r ^ c) • D = 0 ∧
        B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ D = D}
      ≤ Nat.card {D : B.PicardZero (ClosureConstantField (K := K) p) L // (r ^ c) • D = 0 ∧
        (B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ)^[M] D = D} :=
        Nat.card_le_card_of_injective
          (fun D => ⟨D.1, D.2.1, Function.IsFixedPt.iterate D.2.2 M⟩)
          (fun x y h => Subtype.ext (by have := Subtype.ext_iff.1 h; exact this))
    _ ≤ C := hCc c

end G
end PadicSections

end
