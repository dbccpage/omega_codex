import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.OneField
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.lga
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.SupportCharacterSeparation (PairIndex fa fb pairIndex_mem sum_pairIndex_tensor_satake pr inducedTensorSatakeClass_pair gamma_pr_eq_gamma_localComponent MuS ShiftedGammaProduct sat_abs isobaricGamma_eq_prod_pairIndex core)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem ex_r (π : CF k) : ∃ r, (π.f.twAbs r).Unitary := by
  have : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩
  obtain ⟨x, h⟩ := π.f.exists_unitary
  exact ⟨x, h⟩
theorem tens_map_mul (s t : Multiset ℂ) (c d : ℂ) :
    tens (s.map (· * c)) (t.map (· * d)) = (tens s t).map (· * (c * d)) := by
  simp only [tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => ?_
  ring
variable (r : CF k → ℂ) (hr : ∀ π : CF k, (π.f.twAbs (r π)).Unitary)
def nf (A B : Isob k) (i : PairIndex A B) : UnitaryCuspFormPair k :=
  pr (cf ((fa i).f.twAbs (r (fa i))) (fa i).2) (cf ((fb i).f.twAbs (r (fb i))) (fb i).2) (hr _) (hr _)
def nz (A B : Isob k) (i : PairIndex A B) : ℂ := -(r (fa i) + r (fb i))
variable (gl : Glob)
include gl
theorem nf_mu (A B : Isob k) : ∀ᶠ v in cofinite, MuS (nf r hr A B) (nz r A B) v = tens (satI A v) (satI B v) := by
  filter_upwards [eventually_all.2 fun i : PairIndex A B =>
    ((SupportCharacterSeparation.sph_ae gl (fa i).f (fa i).2).and (SupportCharacterSeparation.sph_ae gl ((fa i).f.twAbs (r (fa i))) (fa i).2)).and
    ((SupportCharacterSeparation.sph_ae gl (fb i).f (fb i).2).and (SupportCharacterSeparation.sph_ae gl ((fb i).f.twAbs (r (fb i))) (fb i).2))] with v s
  rw [MuS, ← sum_pairIndex_tensor_satake]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nf, inducedTensorSatakeClass_pair, sat_abs gl _ (fb i).2 _ (s i).2.1 (s i).2.2, sat_abs gl _ (fa i).2 _ (s i).1.1 (s i).1.2, tens_map_mul, Multiset.map_map]
  refine (Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_id' _)
  rw [Function.comp, mul_assoc, ← SupportCharacterSeparation.qPow_neg_add, ← SupportCharacterSeparation.qPow_neg_add, nz, show r (fb i) + r (fa i) + -(r (fa i) + r (fb i)) = 0 by ring]
  simp
theorem gamI_eqM_gs_normalised (A B : Isob k) {v : AutomorphicTensorProduct.Pl k} {χ : Chr (ptV k v)} (c : Continuous χ) :
    MeromorphicEq (isobaricTwistedLocalGamma A B v χ) (ShiftedGammaProduct (nf r hr A B) (nz r A B) v χ) := by
  refine (isobaricGamma_eq_prod_pairIndex gl A B c).trans (MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun i _ => ?_)
  obtain ⟨a1, a2, g⟩ := SupportCharacterSeparation.pos gl (fa i) v
  obtain ⟨b1, b2, -⟩ := SupportCharacterSeparation.pos gl (fb i) v
  have a3 : 0 < dm (tw χ (localComponentClass (fa i).f v)) := by rwa [rank_class_twist c]
  have b3 : 0 < dm (tw (nu _ (r (fb i))) (localComponentClass (fb i).f v)) := by rwa [rank_class_twist (nu_cont _)]
  have b4 := b2.tw (nu_cont (x := ptV k v) (r (fb i)))
  have a4 := a2.tw c
  rw [nf, gamma_pr_eq_gamma_localComponent, show localComponentClass (cf ((fb i).f.twAbs (r (fb i))) (fb i).2).f v = _ from (gl _ _ (fb i).f v (fb i).2).2.2.2.2.2.2.1 _,
    show localComponentClass (cf ((fa i).f.twAbs (r (fa i))) (fa i).2).f v = _ from (gl _ _ (fa i).f v (fa i).2).2.2.2.2.2.2.1 _, tw_comm,
    ← gam_tw_move g (nu_cont _) b3 a3 b4 a4, gam_nu g _ b3 a3 b4 a4, gam_nu g _ b1 a3 b2 a4, nz]
  congr 1; ring
end LocalLanglandsCorrespondence.lga
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
theorem finitePlaceGammaComparison_of_inputs (I : AutomorphicTensorProduct.In) : FinitePlaceGammaComparison := by
  intro k _ A B A' B' E v
  choose r hr using lga.ex_r (k := k)
  have gl := I.glob
  obtain ⟨c, c0, -, c2, -⟩ := SupportCharacterSeparation.core I.part gl (p := lga.nf r hr A B) (z := lga.nz r A B) (q := lga.nf r hr A' B')
    (z' := lga.nz r A' B') (by
      filter_upwards [E, lga.nf_mu r hr gl A B, lga.nf_mu r hr gl A' B'] with v e a b
      rw [a, b, e]) I.fe
  exact ⟨c v, c0 v, fun χ cχ => ((lga.gamI_eqM_gs_normalised r hr gl A B cχ).trans (c2 v χ cχ)).trans
    (MeromorphicEq.rfl.mul (lga.gamI_eqM_gs_normalised r hr gl A' B' cχ).symm)⟩
end LocalLanglandsCorrespondence
