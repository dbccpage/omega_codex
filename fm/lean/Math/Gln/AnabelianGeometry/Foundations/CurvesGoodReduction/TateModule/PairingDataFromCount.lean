import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.PairingData

namespace PadicSections
namespace V

open B

def GenusInvariantConstExt : Prop := ∀ (k F K F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field K]
  [IsAlgClosed K] [Field F'] [Algebra k F] [Algebra k K] [Algebra K F'] [Algebra F F']
  [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'],
  IsFunField k F → IsFunField K F' → IsConstantFieldExtension k F K F' → ∀ g : ℕ, IsGenus k F g → IsGenus K F' g

theorem picZero_primePow_torsion_equiv_zmod (hC : PicTorsionCardCharZeroOrAlgOverFinite) (hS : TorsionStructureOfCard.{0}) (K F' : Type) [Field K] [IsAlgClosed K]
    [Field F'] [Algebra K F'] (hsc : IsCharZeroOrAlgOverFinite K) (hF' : IsFunField K F') (g : ℕ)
    (hg : IsGenus K F' g) (p : ℕ) [hp : Fact p.Prime] (hpK : (p : K) ≠ 0) (n : ℕ) :
    Nonempty (Pic0Tors K F' (p ^ n) ≃+ (Fin (2 * g) → ZMod (p ^ n))) := by
  have e : ∀ M, NTorsionAddSubgroup (PicardZero K F') M = Pic0Tors K F' M := fun M =>
    AddSubgroup.ext fun x => Iff.rfl
  obtain ⟨E⟩ := hS (PicardZero K F') (p ^ n) (2 * g) (Nat.one_le_pow _ _ hp.out.pos) (fun M hM => by
    rw [e]
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp.out).1 hM
    exact hC K F' hsc hF' g hg (p ^ j) (Nat.one_le_pow _ _ hp.out.pos)
      (by push_cast; exact pow_ne_zero _ hpK))
  exact ⟨(AddEquiv.addSubgroupCongr (e (p ^ n))).symm.trans E⟩

theorem curvePairingDataOfTorsionCard_of_genusInvariant (hG : GenusInvariantConstExt) : CurvePairingDataOfTorsionCard := by
  intro hC hS hD hPr hLv hPf k F K F' _ _ _ _ _ _ _ _ _ _ _ _ _ hsc hsm hF hF' hext g hg p _ hpk
    Γ _ act δ hmul hone hδ _hcomm
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpK : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K) p]
    exact (map_ne_zero _).2 hpk
  have hpKn : ∀ n : ℕ, ((p ^ n : ℕ) : K) ≠ 0 := fun n => by
    push_cast
    exact pow_ne_zero _ hpK
  have h1n : ∀ n : ℕ, 1 ≤ p ^ n := fun n => Nat.one_le_pow _ _ (by omega)
  refine curvePairingData_of_pairing_perfect K F' g p hpK (hD K F' hsc hF' p hp1 hpK)
    (fun n _ => picZero_primePow_torsion_equiv_zmod hC hS K F' hsc hF' g (hG k F K F' hF hF' hext g hg) p hpK n)
    (fun n => hPr K F' hF' (p ^ n) (h1n n) (hpKn n)) ?_
    (fun e he x hx hx0 => hPf K F' hsc hF' p hp1 hpK e he x hx hx0) Γ act δ hmul hone hδ
  intro n e e₁ h1 h2 x y hx hy
  refine hLv K F' hF' (p ^ n) p (h1n n) hp1 (by rw [← pow_succ]; exact hpKn (n + 1)) e e₁ h1
    (by rw [← pow_succ]; exact h2) x y hx (by rw [← pow_succ]; exact hy)

end V
end PadicSections
