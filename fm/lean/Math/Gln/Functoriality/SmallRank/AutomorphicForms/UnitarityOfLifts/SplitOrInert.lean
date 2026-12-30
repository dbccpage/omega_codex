import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.IsobaricSums
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem place_cases (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (v : AutomorphicTensorProduct.Pl k)
    (hur : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc v)) :
    (η.loc v = 1 ∧ (η.loc v (SymplecticTransfer.unif v) : ℂ) = 1 ∧ (ov C.le v).card = d ∧ ∀ w ∈ ov C.le v, fd C.le w = 1) ∨
    (∃ w, ov C.le v = {w} ∧ fd C.le w = d ∧ IsPrimitiveRoot (η.loc v (SymplecticTransfer.unif v) : ℂ) d) := by
  obtain ⟨-, P2, P3, P4, P5, P6, -⟩ := hPl k k' d s σ η C hd v
  have hS : {w | und C.le w = v} = ((ov C.le v : Finset (AutomorphicTensorProduct.Pl k')) : Set (AutomorphicTensorProduct.Pl k')) := by
    ext w; simp [mem_placesOver₇]
  by_cases hs : SplitIn C.le v
  · left
    have e1 := P2.1 hs
    refine ⟨e1, by rw [e1]; rfl, ?_, fun w hw => ((P6 w (mem_placesOver₇.1 hw)).2.2.2 hs).1⟩
    have := hs
    rw [SplitIn, hS, Set.ncard_coe_finset, relfinrank_cyc C hd] at this
    exact this
  · right
    obtain ⟨w, hw⟩ := P3.1 hs
    have hc : WeilDeligneTheory.cond (ptV k v) (η.loc v) = 0 := (ClassFieldsTheory.D.cond_zero (Hecke.loc_cont η v)).2 fun u hu => hur u (by
      have h0 : WeilDeligneTheory.F.od u = 0 := hu
      have := LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := ptV k v) u
      rw [h0] at this; simpa using this)
    have hU := P4.2 hc
    have hf : fd C.le w = d := by
      have := hU
      rw [UnrIn, hS, hw, Finset.coe_singleton, finsum_mem_singleton, relfinrank_cyc C hd] at this
      exact this
    refine ⟨w, hw, hf, ?_⟩
    have hp : (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ d = 1 := by
      have := congrArg (fun c : (AdelicSymplecticBasics.Fv k v)ˣ →* ℂˣ => ((c (SymplecticTransfer.unif v) : ℂˣ) : ℂ)) P5
      simpa using this
    have h1 : (η.loc v (SymplecticTransfer.unif v) : ℂ) ≠ 1 := fun e => hs (P2.2 (LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.ext hur (fun u _ => rfl)
      (Units.ext (by rw [e]; rfl))))
    have ho : orderOf (η.loc v (SymplecticTransfer.unif v) : ℂ) = d :=
      ((Nat.dvd_prime hd).1 (orderOf_dvd_of_pow_eq_one hp)).resolve_left (by rwa [orderOf_eq_one_iff])
    exact ho ▸ IsPrimitiveRoot.orderOf _
end BaseChangeAndInduction.UnitarityOfLifts
