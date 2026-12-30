import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.CentralCharacter
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open InducedCentralCharacter₂ (datumCentralCharacter₃ unitary_datumCentralCharacter cc_good exists_indexing_complex_places datumCentralCharacter_complex_component prodc_cplx inf_eq)
open TotallyRealFunctoriality.InductionCentralCharacter (pl sg embeddingSign_eq_one_or_neg_one complexGamma_sign_mul prod_complexGamma_eq_of_exponents_eq rel_c finish G_cont ex_alpha re_eq_zero_of_halfIntegral_exponents half_re abs_re_complexParameter_lt_half gP_eq_prod_gC)
theorem archOc (hx : TotallyRealFunctoriality.MbX) (hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete) (hi : WeakBaseChangeInfinitesimalCharacter) : ArchInductionComplex := by
  intro k k' _ _ d s σ η C hd hk b n hn ub hrk
  letI := (incl C.le).toAlgebra
  haveI := hk
  haveI : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  haveI : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have hm : RankinSelbergTheory.ArchimedeanComponentProperty := RankinSelbergTheory.H.MS_holds
  obtain ⟨AB, iB, pB⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 b.f
  let lB : CP k' → Fin b.rk → ℤ := fun w i => (AB w i).1
  let zB : CP k' → Fin b.rk → ℂ := fun w i => (AB w i).2
  have msB := abs_re_complexParameter_lt_half hm b.2 b.f ub AB pB
  obtain ⟨α, a0, a1, aB⟩ := ex_alpha (fun p : CP k' × Fin b.rk => (AB p.1 p.2).2.re) fun p => msB p.1 p.2
  have aB' : ∀ w i, |(zB w i).re| ≤ α := fun w i => aB (w, i)
  have ccg := fun v hv => cc_good BaseChangeAndInduction.Main.glob AutomorphicTensorProduct.places C hd b v hv
  obtain ⟨τ, hin, hτ, bij⟩ := exists_indexing_complex_places (K := k) (L := k') (AutomorphicTensorProduct.finrank_cyc C hd)
  let e : Fin (n + 1) ≃ Fin d × Fin b.rk := (finCongr hrk).trans finProdFinEquiv.symm
  let W : CP k → Fin d → CP k' := fun u t => pl (τ u t)
  let l : CP k → Fin (n + 1) → ℤ := fun u a => sg (τ u (e a).1) (W u (e a).1) * lB (W u (e a).1) (e a).2
  let z : CP k → Fin (n + 1) → ℂ := fun u a => zB (W u (e a).1) (e a).2
  obtain ⟨𝒲, c, c0, fam, H⟩ := hC k n l z α (datumCentralCharacter₃ C.le η d b) hn (unitary_datumCentralCharacter C hd b ub) (fun u a => aB' _ _) a1
    (fun u y => datumCentralCharacter_complex_component C hd b AB pB u (τ u) (hin u) (hτ u) e y)
  refine ⟨datumCentralCharacter₃ C.le η d b, 𝒲, α, 1 / c, unitary_datumCentralCharacter C hd b ub, fam, a0, a1, one_div_ne_zero c0, ccg, fun ρ T cc x y hGB hT hxy => ?_⟩
  have uρ := hGB.1
  have uT := hGB.2.1
  have hW := hGB.2.2.1
  obtain ⟨Aρ, iρ, pρ⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 ρ
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
  let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
  let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
  let lρ : CP k → Fin n → ℤ := fun w i => (Aρ w i).1
  let zρ : CP k → Fin n → ℂ := fun w i => (Aρ w i).2
  have rel : ∀ u t, TotallyRealFunctoriality.InductionCentralCharacter.pE (lT (W u t)) (zT (W u t)) = TotallyRealFunctoriality.InductionCentralCharacter.pE (fun i => sg (τ u t) (W u t) * lρ u i) (zρ u) ∧
      TotallyRealFunctoriality.InductionCentralCharacter.parametersMinusHalfWeight (lT (W u t)) (zT (W u t)) = TotallyRealFunctoriality.InductionCentralCharacter.parametersMinusHalfWeight (fun i => sg (τ u t) (W u t) * lρ u i) (zρ u) := fun u t => by
    have m : τ u t ∈ BaseChangeAndInduction.QuadraticCharacterInduction.ovE k' u.1.embedding := by
      rw [hτ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact rel_c (inf_eq hi C hd inferInstance uρ uT hW) u (τ u t) (BaseChangeAndInduction.QuadraticCharacterInduction.mem_embeddingsAbove.1 m) _ _ (pT _) (pρ u)
  have tmp : ∀ w i, (zT w i).re = 0 := fun w i => by
    obtain ⟨⟨u, t⟩, rfl⟩ := bij.2 w
    refine re_eq_zero_of_halfIntegral_exponents (lT := lT _) (zT := zT _) (abs_re_complexParameter_lt_half hm hn T uT AT pT _) (rel u t).1 (fun x hx => ?_) i
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    have r0 : (Aρ u j).2.re = 0 := hT.2 u _ ((LocalHarmonicAnalysis.parC_jC_iff_eq ρ u _).2 rfl) (Aρ u j) (by
      rw [pρ]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j))
    exact ⟨_, half_re r0 _⟩
  have exy : MeromorphicEq (x / y) fun s => ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s :=
    (hx k' n b.rk T b.f _ _ _ _ _ _ _ _ x y hn b.2 uT ub iT iB hxy).trans (MeromorphicEq.of_eq fun s => gP_eq_prod_gC _ _ _ _ _ _ _ _ s)
  obtain ⟨g₀, fe, eg⟩ := H ρ 0 0 lρ zρ uρ hT iρ
  refine finish (κ := c) fe (fun s h1 h2 => G_cont lT zT lB zB tmp aB' s h1 h2) (eg.trans ?_) hxy.1 hxy.2.1 hxy.2.2.2.1 exy
    (by rw [prodc_cplx hx hi C hd hGB, one_pow, one_div, inv_mul_cancel₀ c0])
  refine MeromorphicEq.mul MeromorphicEq.rfl ?_
  have s1 : ∀ s, ∏ u, ∏ a, ∏ j, gC (l u a + lρ u j) (z u a + zρ u j) s =
      ∏ u, ∏ t : Fin d, ∏ i, ∏ j, gC (sg (τ u t) (W u t) * lB (W u t) i + lρ u j) (zB (W u t) i + zρ u j) s := fun s => by
    refine Finset.prod_congr rfl fun u _ => ?_
    refine (Equiv.prod_comp e fun p : Fin d × Fin b.rk =>
      ∏ j, gC (sg (τ u p.1) (W u p.1) * lB (W u p.1) p.2 + lρ u j) (zB (W u p.1) p.2 + zρ u j) s).trans ?_
    exact Fintype.prod_prod_type _
  have s2 : ∀ s, ∏ u, ∏ t : Fin d, ∏ i, ∏ j, gC (lT (W u t) i + lB (W u t) j) (zT (W u t) i + zB (W u t) j) s =
      ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s := fun s => by
    rw [← bij.prod_comp fun w => ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s, Fintype.prod_prod_type]
  refine (MeromorphicEq.of_eq s1).trans (MeromorphicEq.trans ?_ (MeromorphicEq.of_eq s2))
  refine MeromorphicEq.prod _ fun u _ => MeromorphicEq.prod _ fun t _ => ?_
  have r := prod_complexGamma_eq_of_exponents_eq (lB (W u t)) (zB (W u t)) (rel u t).1.symm (rel u t).2.symm
  refine (MeromorphicEq.of_eq fun s => ?_).trans (r.trans (MeromorphicEq.of_eq fun s => ?_))
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    have so := embeddingSign_eq_one_or_neg_one (τ u t) (W u t)
    rw [← complexGamma_sign_mul so (sg (τ u t) (W u t) * lB (W u t) i + lρ u j)]
    congr 1
    rcases so with q | q <;> simp [q] <;> ring
  · rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [add_comm (lB _ _), add_comm (zB _ _)]
end UnitaryConverseTheorem.SolubleBaseChangeInduction
