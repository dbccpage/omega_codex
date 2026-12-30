import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.RootStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.GroupMain
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.InertiaFixes

noncomputable section

namespace PadicSections
namespace G
namespace TameCoverOfLine

open IntermediateField HE KummerReductionSourceData BranchRootInertia

theorem rootsMemTameExtension_holds : RootsMemTameExtension := by
  intro p hp F _ _ _ c hc0 hc1 N hN hpN w0 y hy
  have hy0 := y_ne c N hN w0 y hy
  let Gb := (kz (F := F) p).fixingSubgroup
  let N' : Subgroup (GK (RatFunc F)) := Gb ⊓ MulAction.stabilizer (GK (RatFunc F)) y
  have hmemN : ∀ g, g ∈ N' ↔ g ∈ Gb ∧ g y = y := fun g => by
    simp only [N', Subgroup.mem_inf, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
  let χ : Gb →* (Cl (RatFunc F))ˣ :=
    { toFun := fun g => Units.mk0 ((g : GK (RatFunc F)) y / y)
        (div_ne_zero ((map_ne_zero _).mpr hy0) hy0)
      map_one' := by
        apply Units.ext
        simp [div_self hy0]
      map_mul' := fun g h => by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_mul, Subgroup.coe_mul]
        exact ratio_mul p hp c N hN hpN w0 y hy _ _ g.2 }
  have hχ : ∀ g : Gb, ((χ g : (Cl (RatFunc F))ˣ) : Cl (RatFunc F)) = (g : GK (RatFunc F)) y / y :=
    fun g => rfl
  have hker : ∀ g : Gb, χ g = 1 ↔ g ∈ N'.subgroupOf Gb := by
    intro g
    rw [Subgroup.mem_subgroupOf, hmemN, Units.ext_iff, hχ, Units.val_one, div_eq_one_iff_eq hy0]
    exact ⟨fun h => ⟨g.2, h⟩, fun h => h.2⟩
  have hkerEq : N'.subgroupOf Gb = χ.ker := by
    ext g; rw [MonoidHom.mem_ker, hker]
  have : (N'.subgroupOf Gb).Normal := by rw [hkerEq]; infer_instance
  let χb := QuotientGroup.lift (N'.subgroupOf Gb) χ (le_of_eq hkerEq)
  have hinj : Function.Injective χb := by
    intro a b hab
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk] at hab
    rw [QuotientGroup.eq]
    apply (hker _).mp
    rw [map_mul, map_inv, hab, inv_mul_cancel]
  have hpow : ∀ q : Gb ⧸ N'.subgroupOf Gb, q ^ N = 1 := by
    intro q
    apply hinj
    rw [map_pow, map_one]
    induction q using QuotientGroup.induction_on with | H g => ?_
    rw [QuotientGroup.lift_mk]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hχ, Units.val_one]
    exact ratio_pow c N hN w0 y hy _
  have : NeZero N := ⟨by omega⟩
  have hfin : Finite (Gb ⧸ N'.subgroupOf Gb) := by
    let f : Gb ⧸ N'.subgroupOf Gb → rootsOfUnity N (Cl (RatFunc F)) := fun q =>
      ⟨χb q, by rw [mem_rootsOfUnity, ← map_pow, hpow, map_one]⟩
    exact Finite.of_injective f (fun a b h => hinj (congrArg Subtype.val h))
  have hsol : Group.IsSolvable (Gb ⧸ N'.subgroupOf Gb) :=
    Group.isSolvable_of_comm fun a b => hinj (by rw [map_mul, map_mul, mul_comm])
  have hcop : Nat.Coprime (Nat.card (Gb ⧸ N'.subgroupOf Gb)) p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' p hd
    exact hpN (hq ▸ orderOf_dvd_of_pow_eq_one (hpow q))
  have hin : ∀ w : ValuationSubring (Cl (RatFunc F)), w ≠ ⊤ → OffFour c w →
      ∀ g ∈ Gb, InertAt g w → g ∈ N' := fun w _ hoff g hg hI =>
    (hmemN g).mpr ⟨hg, inert_fix p hp c N hN hpN w0 y hy w hoff g hI⟩
  have hU : ∃ U : Set (GK (RatFunc F)), IsOpen U ∧ 1 ∈ U ∧ ∀ g ∈ U, g ∈ Gb → g ∈ N' :=
    ⟨MulAction.stabilizer (GK (RatFunc F)) y, stabilizer_isOpen_of_isIntegral y,
      Subgroup.one_mem _, fun g hg hgb => Subgroup.mem_inf.mpr ⟨hgb, hg⟩⟩
  have : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP (kz (F := F) p) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc F) (kz (F := F) p)).injective p
  obtain ⟨r, hr, hre⟩ := exists_fF_eq_algebraMap_ne_zero c w0
  let f' : kz (F := F) p := ⟨fF c w0, hre ▸ IntermediateField.algebraMap_mem _ r⟩
  have hf' : f' ≠ 0 := fun h => by
    have h2 : (f' : Cl (RatFunc F)) = 0 := by rw [h]; rfl
    change fF c w0 = 0 at h2
    rw [hre] at h2
    exact hr ((map_eq_zero _).mp h2)
  have hNz : (N : kz (F := F) p) ≠ 0 := fun h => hpN ((CharP.cast_eq_zero_iff _ p N).mp h)
  have hsep : (Polynomial.X ^ N - Polynomial.C f').Separable :=
    Polynomial.separable_X_pow_sub_C f' hNz hf'
  have hae : Polynomial.aeval y (Polynomial.X ^ N - Polynomial.C f') = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hy, sub_eq_zero]
    rfl
  have hysep : IsSeparable (kz (F := F) p) y := hsep.of_dvd (minpoly.dvd _ _ hae)
  exact (openNormalSubgroupTameQuotient_holds p hp F c hc0 hc1 N' inf_le_left hU hfin hsol hcop hin).2 y hysep
    fun g hg => ((hmemN g).mp hg).2

end TameCoverOfLine
end G
end PadicSections
