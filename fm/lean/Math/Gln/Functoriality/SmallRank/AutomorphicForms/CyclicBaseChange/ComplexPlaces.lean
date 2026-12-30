import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TateFactorIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.CentralCharacter
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ArchimedeanTotallyComplex
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.ComplexGammaFactorAlgebra
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open ArchimedeanWhittakerTheory (TateGammaProduct)
open ArchimedeanWhittakerTheory.R (bp)
open TotallyRealFunctoriality.InductionCentralCharacter (pE parametersMinusHalfWeight)
open BaseChangeAndInduction.Ar (negateWeights₃)
open Finset (univ)
theorem invArchLFactorOfParameters_eq_prod_complex {K : Type} [Field K] [NumberField K] [IsEmpty (RP K)] (φ ψ : RP K → Multiset (SymmetricPowerDeduction.RI × ℝ))
    (φ' ψ' : CP K → Multiset (ℤ × ℂ)) (s : ℂ) : invArchLFactorOfParameters φ ψ φ' ψ' s = ∏ w, iLC (φ' w) (ψ' w) s := by
  simp [invArchLFactorOfParameters]
theorem invLComplex_add_left (φ χ ψ : Multiset (ℤ × ℂ)) (s : ℂ) : iLC (φ + χ) ψ s = iLC φ ψ s * iLC χ ψ s := by
  simp [iLC, Multiset.add_bind]
theorem invLComplex_zero_eq_one (ψ : Multiset (ℤ × ℂ)) (s : ℂ) : iLC 0 ψ s = 1 := by simp [iLC]
theorem invLComplex_sum_left {I : Type} (t : Finset I) (f : I → Multiset (ℤ × ℂ)) (ψ : Multiset (ℤ × ℂ)) (s : ℂ) :
    iLC (∑ i ∈ t, f i) ψ s = ∏ i ∈ t, iLC (f i) ψ s := by
  induction t using Finset.induction_on with
  | empty => simp [invLComplex_zero_eq_one]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, invLComplex_add_left, ih]
theorem invLComplex_bind_eq_prod {I : Type} (A : Multiset I) (f : I → Multiset (ℤ × ℂ)) (N : Multiset (ℤ × ℂ)) (s : ℂ) :
    iLC (A.bind f) N s = (A.map fun a => iLC (f a) N s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [invLComplex_zero_eq_one]
  | cons a A ih => rw [Multiset.cons_bind, invLComplex_add_left, ih, Multiset.map_cons, Multiset.prod_cons]
theorem invLComplex_univ_map {I : Type} [Fintype I] (f : I → ℤ × ℂ) (ψ : Multiset (ℤ × ℂ)) (s : ℂ) :
    iLC (univ.val.map f) ψ s = ∏ i, iLC {f i} ψ s := by
  rw [← Multiset.bind_singleton, invLComplex_bind_eq_prod]; rfl
theorem invLComplex_comm_apply (hP : SmallParametersDetermined) (φ ψ : Multiset (ℤ × ℂ)) (s : ℂ) : iLC φ ψ s = iLC ψ φ s :=
  congrFun (hP.2.1 φ ψ).2.2.1 s
theorem invLComplex_bind_bind {I J : Type} (hP : SmallParametersDetermined) (A : Multiset I) (f : I → Multiset (ℤ × ℂ)) (B : Multiset J) (g : J → Multiset (ℤ × ℂ)) (s : ℂ) :
    iLC (A.bind f) (B.bind g) s = (A.map fun a => (B.map fun b => iLC (f a) (g b) s).prod).prod := by
  rw [invLComplex_bind_eq_prod]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rw [invLComplex_comm_apply hP, invLComplex_bind_eq_prod]
  exact congrArg _ (Multiset.map_congr rfl fun b _ => invLComplex_comm_apply hP _ _ s)
theorem invLComplex_ngm_ngm (hP : SmallParametersDetermined) (φ ψ : Multiset (ℤ × ℂ)) (s : ℂ) : iLC (negateWeights₃ φ) (negateWeights₃ ψ) s = iLC φ ψ s :=
  congrFun (hP.2.1 φ ψ).2.2.2.1 s
def weightSignMul (S : ℤ) (φ : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := φ.map fun x => (S * x.1, x.2)
theorem invLComplex_sign_left_eq_sign_right (hP : SmallParametersDetermined) {S : ℤ} (hS : S = 1 ∨ S = -1) (φ ψ : Multiset (ℤ × ℂ)) (s : ℂ) :
    iLC (weightSignMul S φ) ψ s = iLC φ (weightSignMul S ψ) s := by
  rcases hS with rfl | rfl
  · simp [weightSignMul]
  · have e : ∀ M : Multiset (ℤ × ℂ), weightSignMul (-1) M = negateWeights₃ M := fun M => by simp [weightSignMul, negateWeights₃]
    rw [e, e, ← invLComplex_ngm_ngm hP (negateWeights₃ φ) ψ, BaseChangeAndInduction.Ar.negMultiset_negMultiset]
theorem pz_finset_sum {I : Type} (t : Finset I) (f : I → Multiset (ℤ × ℂ)) : pz (∑ i ∈ t, f i) = ∑ i ∈ t, pz (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [pz]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.pExponents_add, ih]
theorem qz_finset_sum {I : Type} (t : Finset I) (f : I → Multiset (ℤ × ℂ)) : antiholomorphicExponents (∑ i ∈ t, f i) = ∑ i ∈ t, antiholomorphicExponents (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [antiholomorphicExponents]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.qExponents_add, ih]
theorem inverse_lfactor_eq_at_place_pair (hP : SmallParametersDetermined) {n m : ℕ} {S : ℤ} (hS : S = 1 ∨ S = -1) (AB : Fin m → ℤ × ℂ) (Aρ AT : Fin n → ℤ × ℂ)
    (r1 : pE (fun i => (AT i).1) (fun i => (AT i).2) = pE (fun i => S * (Aρ i).1) fun i => (Aρ i).2)
    (r2 : parametersMinusHalfWeight (fun i => (AT i).1) (fun i => (AT i).2) = parametersMinusHalfWeight (fun i => S * (Aρ i).1) fun i => (Aρ i).2)
    (sT : ∀ i, |(AT i).2.re| < 1 / 2) (sρ : ∀ i, |(Aρ i).2.re| < 1 / 2) (s : ℂ) :
    iLC (univ.val.map fun i => (S * (AB i).1, (AB i).2)) (univ.val.map Aρ) s = iLC (univ.val.map AB) (univ.val.map AT) s := by
  have e1 : (univ.val.map fun i => (S * (AB i).1, (AB i).2)) = weightSignMul S (univ.val.map AB) := by
    simp [weightSignMul, Function.comp_def]
  have e2 : weightSignMul S (univ.val.map Aρ) = univ.val.map fun i => (S * (Aρ i).1, (Aρ i).2) := by
    simp [weightSignMul, Function.comp_def]
  have e3 : weightSignMul S (univ.val.map Aρ) = univ.val.map AT := by
    refine hP.1 _ _ (fun x hx => ?_) ?_ ?_
    · rcases Multiset.mem_add.1 hx with h | h
      · rw [e2] at h
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
        exact sρ i
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
        exact sT i
    · rw [e2, TotallyRealFunctoriality.InductionCentralCharacter.pz_map_eq_pE, TotallyRealFunctoriality.InductionCentralCharacter.pz_map_eq_pE]; exact r1.symm
    · rw [e2, TotallyRealFunctoriality.InductionCentralCharacter.qz_map_eq_qE, TotallyRealFunctoriality.InductionCentralCharacter.qz_map_eq_qE]; exact r2.symm
  rw [e1, invLComplex_sign_left_eq_sign_right hP hS, e3]
theorem xy_of {x y a a' G : ℂ → ℂ} (dy : Differentiable ℂ y) (y0 : y ≠ 0) (da : Differentiable ℂ a') (a0 : a' ≠ 0)
    (e : MeromorphicEq (x / y) G) (e' : MeromorphicEq (fun s => a s / a' s) G) : MeromorphicEq (fun s => x s * a' s) fun s => a s * y s := by
  filter_upwards [TotallyRealFunctoriality.InductionCentralCharacter.nz_ev dy y0, TotallyRealFunctoriality.InductionCentralCharacter.nz_ev da a0, e, e'] with s h1 h2 h3 h4
  rw [Pi.div_apply] at h3
  have := h3.trans h4.symm
  rwa [div_eq_div_iff h1 h2] at this
theorem archimedean_exists_whittakerFamily_totallyComplex (hB : ArchimedeanBoundAllTwists) (k : Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (l : CP k → Fin (n + 1) → ℤ)
    (z : CP k → Fin (n + 1) → ℂ) (ω : Hecke k) (hn : 0 < n) (uω : ArchimedeanWhittakerTheory.UHe ω) (hz : ∀ w i, |(z w i).re| < 1 / 2)
    (hω : ∀ w x, (ω.co w x : ℂ) = chC (∑ i, l w i) (∑ i, z w i) x) :
    ∃ 𝒲, TotallyRealFunctoriality.WhittakerFamily (n := n) ω 𝒲 ∧ ∀ (ρ : Cusp k (Fin n)) e' u' l' z', ρ.Unitary → RankinSelbergTheory.Ind ρ e' u' l' z' →
      ∃ a a', ArchEntireContinuation 𝒲 ρ a a' ∧ IAb a a' ∧
        MeromorphicEq (fun s => a s / a' s) (fun s => ∏ w, ∏ i, ∏ j, gC (l w i + l' w j) (z w i + z' w j) s) ∧
        ∀ s, analyticOrderAt a s = analyticOrderAt (fun s => ∏ w, iLC (prC (l w) (z w)) (ρ.parC w) s) s := by
  have hE : IsEmpty (RP k) := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.re_empty k
  obtain ⟨𝒲, hW, H⟩ := hB k n 0 l 0 (0, z) ω hn uω (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun i => ⟨fun w => isEmptyElim w, fun w => hz w i⟩)
    (UnitaryWhittaker.ArchimedeanExponentAgreement.cen_of ω _ _ _ (fun w => isEmptyElim w) fun w x => hω w x)
  refine ⟨𝒲, hW, fun ρ e' u' l' z' uρ hI => ?_⟩
  obtain ⟨e₂, u₂, l₂, z₂, a, a', hI₂, hg, hF, hab, ho⟩ := H ρ uρ
  refine ⟨a, a', hF, hab, hg.trans ?_, fun s => (ho s).trans ?_⟩
  · have e : MeromorphicEq (TateGammaProduct 0 l (bp 0 (0, z)) e₂ l₂ (u₂, z₂)) fun s => ∏ w, ∏ i, ∏ j, gC (l w i + l₂ w j) (z w i + z₂ w j) s :=
      MeromorphicEq.of_eq fun s => by simp [TateGammaProduct, bp]
    refine e.trans ?_
    have P := MeromorphicEq.prod univ fun w (_ : w ∈ univ) => MeromorphicEq.prod univ fun i (_ : i ∈ univ) =>
      UnitaryWhittaker.ArchimedeanExponentAgreement.prod_complexTateFactor_of_exponents_eq (l w i) (z w i) (UnitaryWhittaker.ArchimedeanExponentAgreement.inducing_exponent_multisets_eq hI₂ hI w).1 (UnitaryWhittaker.ArchimedeanExponentAgreement.inducing_exponent_multisets_eq hI₂ hI w).2
    refine P.trans (MeromorphicEq.of_eq fun s => ?_)
    simp
  · exact congrArg (fun f => analyticOrderAt f s) (funext fun s => invArchLFactorOfParameters_eq_prod_complex _ _ _ _ s)
end CyclicBaseChange.C.ComplexGammaFactorAlgebra
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.ComplexGammaFactorAlgebra
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.Ar (wb φb compatibleEmbeddingParameter oP negateWeights₃)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange (rd rd_pE_embedding_eq orientedParameter_singleton exps isobaricEmbeddingParameter_embedding abs_re_isobaricEmbeddingParameter_lt_half)
open Finset (univ)
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k] [IsTotallyComplex k']
theorem exponents_eq_sum_oC (hP : SmallParametersDetermined) (h : k ≤ k') {τ : CF k'} {X : Isob k} (uτ : τ.f.Unitary) (uX : AutomorphicTensorProduct.Unit X)
    (hi : ∀ φ, isobaricInfinitesimalCharacter X φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {τ} φ') (u : CP k) :
    BaseChangeAndInduction.pE X u.1.embedding = ∑ w ∈ Finset.univ.filter (fun w => wb h w = u), compatibleEmbeddingParameter h τ.f w := by
  have os : ∀ w, oP h {τ} w = compatibleEmbeddingParameter h τ.f w := orientedParameter_singleton h τ
  obtain ⟨e1, e2⟩ := exps h hi u
  simp only [os] at e1 e2
  refine hP.1 _ _ (fun x hx => ?_) (e1.trans (pz_finset_sum _ _).symm) (e2.trans (qz_finset_sum _ _).symm)
  rcases Multiset.mem_add.1 hx with m | m
  · exact abs_re_isobaricEmbeddingParameter_lt_half uX _ x m
  · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 m
    have ms : ∀ y ∈ τ.f.parC w, |y.2.re| < 1 / 2 := fun y hy =>
      (RankinSelbergTheory.H.MS_holds k' τ.rk τ.f τ.2 uτ).2 _ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq τ.f _ _).2 rfl) y hy
    rw [compatibleEmbeddingParameter] at m
    split_ifs at m
    · exact ms x m
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 m
      exact ms y hy
theorem read_w (hP : SmallParametersDetermined) (h : k ≤ k') (τ : CF k') (N : CP k → Multiset (ℤ × ℂ)) (w : CP k') (s : ℂ) :
    iLC (compatibleEmbeddingParameter h τ.f w) (N (wb h w)) s = iLC (τ.f.parC w) (rd h N w) s := by
  rw [compatibleEmbeddingParameter, rd]
  split_ifs with p
  · rfl
  · rw [← invLComplex_ngm_ngm hP _ (negateWeights₃ (N (wb h w))), BaseChangeAndInduction.Ar.negMultiset_negMultiset]
theorem prod_invLComplex_eq_invArchRankinSelbergL (hP : SmallParametersDetermined) (h : k ≤ k') {τ : CF k'} {X A : Isob k} {n : ℕ} (uτ : τ.f.Unitary) (uX : AutomorphicTensorProduct.Unit X)
    (hi : ∀ φ, isobaricInfinitesimalCharacter X φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {τ} φ')
    (E : CP k' → Fin n → ℤ × ℂ) (hE : ∀ w, BaseChangeAndInduction.pE A (φb h w) = Finset.univ.val.map (E w)) (s : ℂ) :
    ∏ w, iLC (prC (fun i => (E w i).1) fun i => (E w i).2) (τ.f.parC w) s =
      (X.map fun σ => (A.map fun π => invArchRankinSelbergL σ.f π.f s).prod).prod := by
  have hk := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.re_empty k
  have q : ∀ σ π : CF k, invArchRankinSelbergL σ.f π.f s = ∏ u, iLC (σ.f.parC u) (π.f.parC u) s := fun _ _ => invArchLFactorOfParameters_eq_prod_complex _ _ _ _ s
  have e1 : (X.map fun σ => (A.map fun π => invArchRankinSelbergL σ.f π.f s).prod).prod =
      ∏ u : CP k, iLC (BaseChangeAndInduction.pE X u.1.embedding) (BaseChangeAndInduction.pE A u.1.embedding) s := by
    simp only [q, Multiset.prod_map_prod, isobaricEmbeddingParameter_embedding, invLComplex_bind_bind hP]
  rw [e1]
  have e2 : ∀ u : CP k, iLC (BaseChangeAndInduction.pE X u.1.embedding) (BaseChangeAndInduction.pE A u.1.embedding) s =
      ∏ w ∈ Finset.univ.filter (fun w => wb h w = u), iLC (compatibleEmbeddingParameter h τ.f w) (BaseChangeAndInduction.pE A (wb h w).1.embedding) s := fun u => by
    rw [exponents_eq_sum_oC hP h uτ uX hi u, invLComplex_sum_left]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [(Finset.mem_filter.1 hw).2]
  rw [Finset.prod_congr rfl fun u _ => e2 u, Finset.prod_fiberwise univ (wb h)]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [read_w hP h τ (fun u => BaseChangeAndInduction.pE A u.1.embedding), rd_pE_embedding_eq, hE, invLComplex_comm_apply hP]
  rfl
end CyclicBaseChange.C.ComplexGammaFactorAlgebra
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (WeakBaseChangeInfinitesimalCharacter)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.InducedCentralCharacter₂ (datumCentralCharacter₃ unitary_datumCentralCharacter cc_good exists_indexing_complex_places datumCentralCharacter_complex_component prodc_cplx inf_eq)
open TotallyRealFunctoriality.InductionCentralCharacter (pl sg embeddingSign_eq_one_or_neg_one complexGamma_sign_mul prod_complexGamma_eq_of_exponents_eq rel_c abs_re_complexParameter_lt_half gP_eq_prod_gC)
theorem archOcX (hx : TotallyRealFunctoriality.MbX) (hB : ArchimedeanBoundAllTwists) (hP : SmallParametersDetermined) (hi : WeakBaseChangeInfinitesimalCharacter) : ArchInductionComplexBase := by
  intro k k' _ _ d s σ η C hd hk b n hn ub hrk
  letI := (incl C.le).toAlgebra
  haveI := hk
  haveI : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  haveI : IsEmpty (RP k') := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.re_empty k'
  have hm : RankinSelbergTheory.ArchimedeanComponentProperty := RankinSelbergTheory.H.MS_holds
  obtain ⟨AB, iB, pB⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 b.f
  let lB : CP k' → Fin b.rk → ℤ := fun w i => (AB w i).1
  let zB : CP k' → Fin b.rk → ℂ := fun w i => (AB w i).2
  have msB := abs_re_complexParameter_lt_half hm b.2 b.f ub AB pB
  have ccg := fun v hv => cc_good BaseChangeAndInduction.Main.glob AutomorphicTensorProduct.places C hd b v hv
  obtain ⟨τ, hin, hτ, bij⟩ := exists_indexing_complex_places (K := k) (L := k') (AutomorphicTensorProduct.finrank_cyc C hd)
  let e : Fin (n + 1) ≃ Fin d × Fin b.rk := (finCongr hrk).trans finProdFinEquiv.symm
  let W : CP k → Fin d → CP k' := fun u t => pl (τ u t)
  let l : CP k → Fin (n + 1) → ℤ := fun u a => sg (τ u (e a).1) (W u (e a).1) * lB (W u (e a).1) (e a).2
  let z : CP k → Fin (n + 1) → ℂ := fun u a => zB (W u (e a).1) (e a).2
  obtain ⟨𝒲, fam, H⟩ := ComplexGammaFactorAlgebra.archimedean_exists_whittakerFamily_totallyComplex hB k n l z (datumCentralCharacter₃ C.le η d b) hn (unitary_datumCentralCharacter C hd b ub) (fun u a => msB _ _)
    (fun u y => datumCentralCharacter_complex_component C hd b AB pB u (τ u) (hin u) (hτ u) e y)
  refine ⟨datumCentralCharacter₃ C.le η d b, 𝒲, 1, unitary_datumCentralCharacter C hd b ub, fam, one_ne_zero, ccg, fun ρ T cc x y hGB hxy => ?_⟩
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
  have msT := abs_re_complexParameter_lt_half hm hn T uT AT pT
  have msρ := abs_re_complexParameter_lt_half hm hn ρ uρ Aρ pρ
  have exy : MeromorphicEq (x / y) fun s => ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s :=
    (hx k' n b.rk T b.f _ _ _ _ _ _ _ _ x y hn b.2 uT ub iT iB hxy).trans (MeromorphicEq.of_eq fun s => gP_eq_prod_gC _ _ _ _ _ _ _ _ s)
  obtain ⟨a, a', fe, ab, eg, ord⟩ := H ρ 0 0 lρ zρ uρ iρ
  have eA : MeromorphicEq (fun s => a s / a' s) fun s => ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s := by
    refine eg.trans ?_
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
  have eL : ∀ s, ∏ u, iLC (prC (l u) (z u)) (ρ.parC u) s = invArchRankinSelbergL T b.f s := fun s => by
    have s1 : ∀ u, iLC (prC (l u) (z u)) (ρ.parC u) s = ∏ t : Fin d, iLC (b.f.parC (W u t)) (T.parC (W u t)) s := fun u => by
      have q : ∀ t, iLC (b.f.parC (W u t)) (T.parC (W u t)) s =
          ∏ i, iLC {(sg (τ u t) (W u t) * lB (W u t) i, zB (W u t) i)} (ρ.parC u) s := fun t => by
        rw [pB, pT]
        refine (ComplexGammaFactorAlgebra.inverse_lfactor_eq_at_place_pair hP (embeddingSign_eq_one_or_neg_one _ _) (AB (W u t)) (Aρ u) (AT (W u t)) (rel u t).1 (rel u t).2 (msT _) (msρ u) s).symm.trans ?_
        rw [ComplexGammaFactorAlgebra.invLComplex_univ_map, pρ]
      rw [Finset.prod_congr rfl fun t _ => q t, prC, ComplexGammaFactorAlgebra.invLComplex_univ_map]
      refine (Equiv.prod_comp e fun p : Fin d × Fin b.rk =>
        iLC {(sg (τ u p.1) (W u p.1) * lB (W u p.1) p.2, zB (W u p.1) p.2)} (ρ.parC u) s).trans ?_
      exact Fintype.prod_prod_type _
    have s2 : invArchRankinSelbergL T b.f s = ∏ w, iLC (T.parC w) (b.f.parC w) s := ComplexGammaFactorAlgebra.invArchLFactorOfParameters_eq_prod_complex _ _ _ _ s
    rw [s2, Finset.prod_congr rfl fun u _ => s1 u, ← Fintype.prod_prod_type',
      bij.prod_comp fun w => iLC (b.f.parC w) (T.parC w) s]
    exact Finset.prod_congr rfl fun w _ => ComplexGammaFactorAlgebra.invLComplex_comm_apply hP _ _ s
  have pc := prodc_cplx hx hi C hd hGB
  have a0 : a' ≠ 0 := fun h => ab.2.2.2 0 (by simp) (congrFun h 0)
  refine ⟨a, a', fe, ab, fun s _ _ => ?_, ?_⟩
  · rw [ord s]
    exact le_of_eq (congrArg (fun f => analyticOrderAt f s) (funext eL))
  · have r := ComplexGammaFactorAlgebra.xy_of hxy.2.1 hxy.2.2.2.1 ab.2.1 a0 exy eA
    refine (MeromorphicEq.of_eq fun s => ?_).trans (r.trans (MeromorphicEq.of_eq fun s => ?_))
    · rw [pc, one_pow, one_mul]
    · rw [one_mul]
theorem archBcX (hx : TotallyRealFunctoriality.MbX) (hB : ArchimedeanBoundAllTwists) (hP : SmallParametersDetermined) (hi : WeakBaseChangeInfinitesimalCharacter) : ArchBaseChangeComplexBase := by
  intro k k' _ _ d s σ η C hd tc A n hn uA hr
  have tc' : IsTotallyComplex k' := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.isTotallyComplex_extension₂ C.le tc
  haveI := tc
  haveI := tc'
  haveI : IsEmpty (RP k') := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.re_empty k'
  obtain ⟨E, α, hE, a0, a1, aB⟩ := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.datum C.le uA hr
  obtain ⟨𝒲, fam, H⟩ := ComplexGammaFactorAlgebra.archimedean_exists_whittakerFamily_totallyComplex hB k' n (fun w i => (E w i).1) (fun w i => (E w i).2) (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (BaseChangeAndInduction.LocalBaseChange₃.omI A)) hn
    (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.UH_nmH C.le (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.unitary_isobaricCentralCharacter uA)) (fun w i => (aB w i).trans_lt a1) (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.heckeCharCompNorm_centralCharacter_complex_component C.le A E hE)
  refine ⟨LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (BaseChangeAndInduction.LocalBaseChange₃.omI A), 𝒲, 1, UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.UH_nmH C.le (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.unitary_isobaricCentralCharacter uA), fam, one_ne_zero,
    fun w hg => UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.cc_good C.le A w hg, fun τ X cc G hGI hG => ?_⟩
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 τ
  obtain ⟨a, a', fe, ab, eg, ord⟩ := H τ 0 0 _ _ hGI.1 iT
  have uB : AutomorphicTensorProduct.Unit {cf τ hn} := fun x m => by rw [Multiset.mem_singleton.1 m]; exact hGI.1
  have hii := (hi k k' d s σ η C hd (.inl tc) X {cf τ hn} hGI.2.1 uB).2 tc hGI.2.2.1
  refine ⟨a, a', fe, ab, fun s _ _ => ?_, ?_⟩
  · rw [ord s]
    exact le_of_eq (congrArg (fun f => analyticOrderAt f s) (funext fun s =>
      ComplexGammaFactorAlgebra.prod_invLComplex_eq_invArchRankinSelbergL hP C.le hGI.1 hGI.2.1 hii E hE s))
  · let Γ : ℂ → ℂ := fun s => ∏ w, ∏ i, ∏ j, gC ((AT w i).1 + (E w j).1) ((AT w i).2 + (E w j).2) s
    have sw : ∀ s, ∏ w, ∏ i, ∏ j, gC ((E w i).1 + (AT w j).1) ((E w i).2 + (AT w j).2) s = Γ s := fun s =>
      Finset.prod_congr rfl fun w _ => by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [add_comm (E w i).1, add_comm (E w i).2]
    have P := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.prodc hx C.le hGI hii
    have e1 := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.pairs hx hGI.2.1 uA hG
    have e2 := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.reg C.le hii fun u => BaseChangeAndInduction.pE A u.1.embedding
    have e3 : MeromorphicEq (fun s => ∏ w : CP k', UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.PairExponentFunction (τ.parC w) (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.rd C.le (fun u => BaseChangeAndInduction.pE A u.1.embedding) w) s) Γ :=
      MeromorphicEq.prod _ fun w _ => by
        rw [UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.rd_pE_embedding_eq, pT, hE]
        exact (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.Ps_map (AT w) (E w)).symm
    have e4 : MeromorphicEq Γ fun s => a s / a' s := (eg.trans (MeromorphicEq.of_eq sw)).symm
    refine e1.trans (e2.trans (e3.trans (e4.trans (MeromorphicEq.of_eq fun s => ?_))))
    rw [P, one_pow, one_mul, one_mul]
end CyclicBaseChange.C
end
end
