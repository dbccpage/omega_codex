import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ArchimedeanConstants
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (MbX)
open TotallyRealFunctoriality.InductionCentralCharacter (F sm)
open BaseChangeAndInduction.Ar (negateWeights₃ pPart_negWeight qPart_negWeight wb φb Pos oP compatibleEmbeddingParameter ψe wOf conj_comp isobaricEmbeddingParam_conjugate sum_ext isobaricInfChar_eq_pPart)
open ComplexEmbedding (conjugate)
def PairExponentFunction (M N : Multiset (ℤ × ℂ)) : ℂ → ℂ := F (sm (pz M) (pz N)) (sm (antiholomorphicExponents M) (antiholomorphicExponents N))
theorem F_add (P P' Q Q' : Multiset ℂ) (s : ℂ) : F (P + P') (Q + Q') s = F P Q s * F P' Q' s := by
  simp only [F, Multiset.map_add, Multiset.prod_add]; ring
theorem F_zero (s : ℂ) : F 0 0 s = 1 := by simp [F]
theorem sm_add_left (M M' N : Multiset ℂ) : sm (M + M') N = sm M N + sm M' N := by simp [sm]
theorem sm_add_right (M N N' : Multiset ℂ) : sm M (N + N') = sm M N + sm M N' := by
  simp [sm, Multiset.bind_add]
theorem sm_zero_left (N : Multiset ℂ) : sm 0 N = 0 := by simp [sm]
theorem sm_zero_right (M : Multiset ℂ) : sm M 0 = 0 := by simp [sm]
theorem pExponents_add (M M' : Multiset (ℤ × ℂ)) : pz (M + M') = pz M + pz M' := by simp [pz]
theorem qExponents_add (M M' : Multiset (ℤ × ℂ)) : antiholomorphicExponents (M + M') = antiholomorphicExponents M + antiholomorphicExponents M' := by simp [antiholomorphicExponents]
theorem Ps_add_l (M M' N : Multiset (ℤ × ℂ)) (s : ℂ) : PairExponentFunction (M + M') N s = PairExponentFunction M N s * PairExponentFunction M' N s := by
  rw [PairExponentFunction, pExponents_add, qExponents_add, sm_add_left, sm_add_left, F_add]; rfl
theorem Ps_add_r (M N N' : Multiset (ℤ × ℂ)) (s : ℂ) : PairExponentFunction M (N + N') s = PairExponentFunction M N s * PairExponentFunction M N' s := by
  rw [PairExponentFunction, pExponents_add, qExponents_add, sm_add_right, sm_add_right, F_add]; rfl
theorem Ps_zero_l (N : Multiset (ℤ × ℂ)) (s : ℂ) : PairExponentFunction 0 N s = 1 := by
  simp [PairExponentFunction, pz, antiholomorphicExponents, sm_zero_left, F_zero]
theorem Ps_zero_r (M : Multiset (ℤ × ℂ)) (s : ℂ) : PairExponentFunction M 0 s = 1 := by
  simp [PairExponentFunction, pz, antiholomorphicExponents, sm_zero_right, F_zero]
theorem Ps_bind_r {J : Type} (M : Multiset (ℤ × ℂ)) (B : Multiset J) (g : J → Multiset (ℤ × ℂ)) (s : ℂ) :
    PairExponentFunction M (B.bind g) s = (B.map fun a => PairExponentFunction M (g a) s).prod := by
  induction B using Multiset.induction_on with
  | empty => simp [Ps_zero_r]
  | cons a B ih => simp [Ps_add_r, ih]
theorem Ps_bind {I J : Type} (A : Multiset I) (f : I → Multiset (ℤ × ℂ)) (B : Multiset J) (g : J → Multiset (ℤ × ℂ)) (s : ℂ) :
    PairExponentFunction (A.bind f) (B.bind g) s = (A.map fun a => (B.map fun b => PairExponentFunction (f a) (g b) s).prod).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [Ps_zero_l]
  | cons a A ih => rw [Multiset.cons_bind, Ps_add_l, ih, Ps_bind_r, Multiset.map_cons, Multiset.prod_cons]
theorem F_sum {I : Type} (t : Finset I) (P Q : I → Multiset ℂ) (P' Q' : Multiset ℂ) (s : ℂ) :
    F (sm (∑ i ∈ t, P i) P') (sm (∑ i ∈ t, Q i) Q') s = ∏ i ∈ t, F (sm (P i) P') (sm (Q i) Q') s := by
  induction t using Finset.induction_on with
  | empty => simp [sm_zero_left, F_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, sm_add_left, sm_add_left, F_add, ih]
theorem ex_enum {α : Type} (M : Multiset α) : ∃ f : Fin (Multiset.card M) → α, M = Finset.univ.val.map f := by
  refine ⟨fun i => M.toList.get (i.cast (by simp)), ?_⟩
  conv_lhs => rw [← Multiset.coe_toList M]
  have e : M.toList = List.ofFn fun i : Fin (Multiset.card M) => M.toList.get (i.cast (by simp)) := by
    refine List.ext_get (by simp) fun i h1 h2 => ?_
    simp
  conv_lhs => rw [e]
  rw [Fin.univ_val_map]
theorem Ps_map {I J : Type} [Fintype I] [Fintype J] (A : I → ℤ × ℂ) (B : J → ℤ × ℂ) :
    MeromorphicEq (fun s => ∏ i, ∏ j, gC ((A i).1 + (B j).1) ((A i).2 + (B j).2) s) (PairExponentFunction (Finset.univ.val.map A) (Finset.univ.val.map B)) := by
  rw [PairExponentFunction, TotallyRealFunctoriality.InductionCentralCharacter.pz_map_eq_pE, TotallyRealFunctoriality.InductionCentralCharacter.pz_map_eq_pE, TotallyRealFunctoriality.InductionCentralCharacter.qz_map_eq_qE, TotallyRealFunctoriality.InductionCentralCharacter.qz_map_eq_qE]
  exact TotallyRealFunctoriality.InductionCentralCharacter.prod_prod_complexGammaFactor _ _ _ _
theorem Ps_swap (M N : Multiset (ℤ × ℂ)) : MeromorphicEq (PairExponentFunction M N) (F (sm (antiholomorphicExponents M) (antiholomorphicExponents N)) (sm (pz M) (pz N))) := by
  obtain ⟨A, hA⟩ := ex_enum M
  obtain ⟨B, hB⟩ := ex_enum N
  rw [hA, hB]
  have := (Ps_map A B).symm.trans (TotallyRealFunctoriality.InductionCentralCharacter.prod_prod_complexGammaFactor_swap _ _ _ _)
  rwa [← TotallyRealFunctoriality.InductionCentralCharacter.qz_map_eq_qE, ← TotallyRealFunctoriality.InductionCentralCharacter.qz_map_eq_qE, ← TotallyRealFunctoriality.InductionCentralCharacter.pz_map_eq_pE, ← TotallyRealFunctoriality.InductionCentralCharacter.pz_map_eq_pE] at this
end UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (MbX)
open TotallyRealFunctoriality.InductionCentralCharacter (F sm)
open BaseChangeAndInduction.Ar (negateWeights₃ pPart_negWeight qPart_negWeight wb φb Pos oP compatibleEmbeddingParameter ψe wOf conj_comp isobaricEmbeddingParam_conjugate sum_ext isobaricInfChar_eq_pPart)
open ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k] [IsTotallyComplex k']
theorem re_empty (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] : IsEmpty (RP K) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem embeddingParameter_embedding {n : ℕ} (π : Cusp k (Fin n)) (u : CP k) : π.parameterAtEmbedding u.1.embedding = π.parC u := by
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ π _ u (InfinitePlace.mk_embedding u.1), if_pos rfl]
theorem gam_pair (hx : MbX) (σ a : CF k) (uσ : σ.f.Unitary) (ua : a.f.Unitary) {x y : ℂ → ℂ} (h : RankinSelbergTheory.Gam σ.f a.f x y) :
    MeromorphicEq (x / y) fun s => ∏ u : CP k, PairExponentFunction (σ.f.parC u) (a.f.parC u) s := by
  haveI := re_empty k
  obtain ⟨Aσ, iσ, pσ⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 σ.f
  obtain ⟨Aa, ia, pa⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 a.f
  refine (hx k σ.rk a.rk σ.f a.f _ _ _ _ _ _ _ _ x y σ.2 a.2 uσ ua iσ ia h).trans ((MeromorphicEq.of_eq fun s => TotallyRealFunctoriality.InductionCentralCharacter.gP_eq_prod_gC _ _ _ _ _ _ _ _ s).trans ?_)
  refine MeromorphicEq.prod _ fun u _ => ?_
  rw [pσ u, pa u]
  exact Ps_map (Aσ u) (Aa u)
theorem exps (h : k ≤ k') {τ : CF k'} {X : Isob k}
    (hi : ∀ φ, isobaricInfinitesimalCharacter X φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {τ} φ') (u : CP k) :
    pz (BaseChangeAndInduction.pE X u.1.embedding) = ∑ w ∈ Finset.univ.filter (fun w => wb h w = u), pz (oP h {τ} w) ∧
    antiholomorphicExponents (BaseChangeAndInduction.pE X u.1.embedding) = ∑ w ∈ Finset.univ.filter (fun w => wb h w = u), antiholomorphicExponents (oP h {τ} w) := by
  constructor
  · rw [← isobaricInfChar_eq_pPart, hi, ← sum_ext h (fun M => pz M) {τ} u]
    exact Finset.sum_congr rfl fun φ _ => isobaricInfChar_eq_pPart _ _
  · rw [← pPart_negWeight, ← isobaricEmbeddingParam_conjugate, ← isobaricInfChar_eq_pPart, hi, ← sum_ext h (fun M => antiholomorphicExponents M) {τ} u]
    refine Finset.sum_nbij' conjugate conjugate (fun a ha => ?_) (fun a ha => ?_)
      (fun a _ => ComplexEmbedding.involutive_conjugate k' a) (fun a _ => ComplexEmbedding.involutive_conjugate k' a)
      (fun a _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [conj_comp, ha]; exact ComplexEmbedding.involutive_conjugate k _
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [conj_comp, ha]
    · rw [isobaricInfChar_eq_pPart, ← pPart_negWeight, ← isobaricEmbeddingParam_conjugate, ComplexEmbedding.involutive_conjugate k' a]
def rd (h : k ≤ k') (N : CP k → Multiset (ℤ × ℂ)) (w : CP k') : Multiset (ℤ × ℂ) := if Pos h w then N (wb h w) else negateWeights₃ (N (wb h w))
theorem orientedParameter_singleton (h : k ≤ k') (τ : CF k') (w : CP k') : oP h {τ} w = compatibleEmbeddingParameter h τ.f w := by simp [oP]
theorem reg_w (h : k ≤ k') (τ : CF k') (N : CP k → Multiset (ℤ × ℂ)) (w : CP k') :
    MeromorphicEq (F (sm (pz (oP h {τ} w)) (pz (N (wb h w)))) (sm (antiholomorphicExponents (oP h {τ} w)) (antiholomorphicExponents (N (wb h w))))) (PairExponentFunction (τ.f.parC w) (rd h N w)) := by
  rw [orientedParameter_singleton, compatibleEmbeddingParameter, rd]
  split_ifs with p
  · exact MeromorphicEq.rfl
  · rw [pPart_negWeight, qPart_negWeight]
    have := Ps_swap (τ.f.parC w) (negateWeights₃ (N (wb h w)))
    rw [pPart_negWeight, qPart_negWeight] at this
    exact this.symm.trans MeromorphicEq.rfl |>.symm.symm
theorem reg (h : k ≤ k') {τ : CF k'} {X : Isob k}
    (hi : ∀ φ, isobaricInfinitesimalCharacter X φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {τ} φ')
    (N : CP k → Multiset (ℤ × ℂ)) :
    MeromorphicEq (fun s => ∏ u : CP k, PairExponentFunction (BaseChangeAndInduction.pE X u.1.embedding) (N u) s) fun s => ∏ w : CP k', PairExponentFunction (τ.f.parC w) (rd h N w) s := by
  have e : ∀ s, ∏ u : CP k, PairExponentFunction (BaseChangeAndInduction.pE X u.1.embedding) (N u) s =
      ∏ w : CP k', F (sm (pz (oP h {τ} w)) (pz (N (wb h w)))) (sm (antiholomorphicExponents (oP h {τ} w)) (antiholomorphicExponents (N (wb h w)))) s := fun s => by
    rw [← Finset.prod_fiberwise Finset.univ (wb h)]
    refine Finset.prod_congr rfl fun u _ => ?_
    obtain ⟨e1, e2⟩ := exps h hi u
    rw [PairExponentFunction, e1, e2, F_sum]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [(Finset.mem_filter.1 hw).2]
  exact (MeromorphicEq.of_eq e).trans (MeromorphicEq.prod _ fun w _ => reg_w h τ N w)
theorem rd_pE_embedding_eq (h : k ≤ k') (A : Isob k) (w : CP k') : rd h (fun u => BaseChangeAndInduction.pE A u.1.embedding) w = BaseChangeAndInduction.pE A (φb h w) := by
  rw [rd]
  split_ifs with p
  · exact congrArg _ (Eq.symm p)
  · rcases InfinitePlace.embedding_mk_eq (φb h w) with e | e
    · exact absurd e.symm p
    · have e' : (wb h w).1.embedding = conjugate (φb h w) := e
      rw [e', ← isobaricEmbeddingParam_conjugate, ComplexEmbedding.involutive_conjugate k _]
end UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
end
end
