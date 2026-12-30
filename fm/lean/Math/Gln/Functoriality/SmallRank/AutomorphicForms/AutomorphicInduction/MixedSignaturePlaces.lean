import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ArchimedeanConstants
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.InducingExponents
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction TotallyRealFunctoriality.InductionCentralCharacter
open BaseChangeAndInduction.QuadraticCharacterInduction (ovE mem_embeddingsAbove card_embeddingsAbove conj_mem_embeddingsAbove embeddingsAbove_real)
section ix
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
theorem exists_indexing_places_mixed_signature [IsTotallyComplex L] (h2 : Module.finrank K L = 2) :
    ∃ (a : RP K → (L →+* ℂ)) (σ : CP K → Fin 2 → (L →+* ℂ)), (∀ u, ovE L u.1.embedding = {a u, conjugation₂ (a u)}) ∧
      (∀ u, σ u 0 ≠ σ u 1) ∧ (∀ u, ovE L u.1.embedding = {σ u 0, σ u 1}) ∧
      Function.Bijective (Sum.elim (fun u => pl (a u)) fun p : CP K × Fin 2 => pl (σ p.1 p.2)) := by
  choose a ha using fun u : RP K => embeddingsAbove_real (L := L) h2 (embeddingConj_real u)
  have ex : ∀ u : CP K, ∃ σ : Fin 2 → (L →+* ℂ), σ 0 ≠ σ 1 ∧ ovE L u.1.embedding = {σ 0, σ 1} := fun u => by
    obtain ⟨x, y, xy, e⟩ := Finset.card_eq_two.1 (card_embeddingsAbove (L := L) h2 u.1.embedding)
    exact ⟨![x, y], xy, e⟩
  choose σ hne hσ using ex
  have ma : ∀ u, (a u).comp (algebraMap K L) = u.1.embedding := fun u => mem_embeddingsAbove.1 (by rw [ha]; exact Finset.mem_insert_self _ _)
  have ms : ∀ u t, (σ u t).comp (algebraMap K L) = u.1.embedding := fun u t => mem_embeddingsAbove.1 (by
    rw [hσ]; fin_cases t <;> simp)
  have inj : ∀ u, Function.Injective (σ u) := fun u t t' e => by
    fin_cases t <;> fin_cases t' <;> first | rfl | exact absurd e (hne u) | exact absurd e.symm (hne u)
  refine ⟨a, σ, ha, hne, hσ, ?_, fun w => ?_⟩
  · rintro (u | ⟨u, t⟩) (u' | ⟨u', t'⟩) e
    · rcases eq_or_eq_conj_of_place_eq (show pl (a u) = pl (a u') from e) with q | q
      · exact congrArg Sum.inl (Subtype.ext (emb_inj (.inl (by rw [← ma u, ← ma u', q]))))
      · refine congrArg Sum.inl (Subtype.ext (emb_inj (.inl ?_)))
        rw [← embeddingConj_real u, ← ma u, ← ma u', q]; rfl
    · exfalso
      rcases eq_or_eq_conj_of_place_eq (show pl (a u) = pl (σ u' t') from e) with q | q
      · exact rc_ne u u' (emb_inj (.inl (by rw [← ma u, ← ms u' t', q])))
      · refine rc_ne u u' (emb_inj (.inl ?_))
        have : u'.1.embedding = conjugation₂ u.1.embedding := by rw [← ms u' t', ← ma u, q]; rfl
        rw [this, embeddingConj_real]
    · exfalso
      rcases eq_or_eq_conj_of_place_eq (show pl (σ u t) = pl (a u') from e) with q | q
      · exact rc_ne u' u (emb_inj (.inl (by rw [← ma u', ← ms u t, q])))
      · refine rc_ne u' u (emb_inj (.inl ?_))
        have : u'.1.embedding = conjugation₂ u.1.embedding := by rw [← ms u t, ← ma u', q]; rfl
        rw [← embeddingConj_real u', this, embeddingConj_embeddingConj]
    · rcases eq_or_eq_conj_of_place_eq (show pl (σ u t) = pl (σ u' t') from e) with q | q
      · have eu : u = u' := Subtype.ext (emb_inj (.inl (by rw [← ms u t, ← ms u' t', q])))
        subst eu
        rw [inj u q.symm]
      · have c : u'.1.embedding = conjugation₂ u.1.embedding := by rw [← ms u t, ← ms u' t', q]; rfl
        have eu : u' = u := Subtype.ext (emb_inj (.inr (.inl c)))
        subst eu
        exact absurd c.symm (embeddingConj_complex_ne u')
  · set φ := w.1.embedding
    rcases emb_tri (φ.comp (algebraMap K L)) with ⟨u, e⟩ | ⟨u, e⟩ | ⟨u, e⟩
    · have m : φ ∈ ovE L u.1.embedding := mem_embeddingsAbove.2 e
      rw [ha, Finset.mem_insert, Finset.mem_singleton] at m
      refine ⟨.inl u, ?_⟩
      rcases m with m | m
      · show pl (a u) = w
        rw [← m]; exact place_embedding w
      · show pl (a u) = w
        rw [← pl_cnj_eq_pl, ← m]; exact place_embedding w
    · have m : φ ∈ ovE L u.1.embedding := mem_embeddingsAbove.2 e
      rw [hσ, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with m | m
      · exact ⟨.inr (u, 0), by show pl (σ u 0) = w; rw [← m]; exact place_embedding w⟩
      · exact ⟨.inr (u, 1), by show pl (σ u 1) = w; rw [← m]; exact place_embedding w⟩
    · have m : conjugation₂ φ ∈ ovE L u.1.embedding := mem_embeddingsAbove.2 (by rw [conj_comp_algebraMap, e, embeddingConj_embeddingConj])
      rw [hσ, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with m | m
      · exact ⟨.inr (u, 0), by show pl (σ u 0) = w; rw [← m, pl_cnj_eq_pl]; exact place_embedding w⟩
      · exact ⟨.inr (u, 1), by show pl (σ u 1) = w; rw [← m, pl_cnj_eq_pl]; exact place_embedding w⟩
end ix
section rel
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k'] {n : ℕ}
theorem tP {T : Cusp k' (Fin n)} (τ : k' →+* ℂ) (AT : Fin n → ℤ × ℂ) (hT : T.parC (pl τ) = Finset.univ.val.map AT) :
    T.parameterAtEmbedding τ = if τ = (pl τ).1.embedding then Finset.univ.val.map AT else BaseChangeAndInduction.Ar.negateWeights₃ (Finset.univ.val.map AT) := by
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ T τ (pl τ) rfl, hT]
theorem rel_r {h : k ≤ k'} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} (hi : ∀ φ : k' →+* ℂ, T.inf φ = ρ.inf (φ.comp (incl h)))
    (v : RP k) (τ : k' →+* ℂ) (hτ : τ.comp (incl h) = v.1.embedding) (AT : Fin n → ℤ × ℂ)
    (hT : T.parC (pl τ) = Finset.univ.val.map AT) :
    pE (fun i => (AT i).1) (fun i => (AT i).2) = ρ.inf v.1.embedding ∧
    parametersMinusHalfWeight (fun i => (AT i).1) (fun i => (AT i).2) = ρ.inf v.1.embedding := by
  have f1 := hi τ
  have f2 := hi (conjugation₂ τ)
  rw [hτ] at f1
  rw [show (conjugation₂ τ).comp (incl h) = conjugation₂ v.1.embedding by rw [← hτ]; rfl, embeddingConj_real] at f2
  have t1 := tP τ AT hT
  have t2 : T.parameterAtEmbedding (conjugation₂ τ) = BaseChangeAndInduction.Ar.negateWeights₃ (T.parameterAtEmbedding τ) := BaseChangeAndInduction.Ar.embeddingParam_conjugate₂ T _
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param T] at f1 f2
  rw [t2] at f2
  by_cases c : τ = (pl τ).1.embedding
  · rw [if_pos c] at t1
    rw [t1] at f1 f2
    rw [pz_map_eq_pE] at f1
    rw [pz_ngm_map_eq_qE] at f2
    exact ⟨f1, f2⟩
  · rw [if_neg c] at t1
    rw [t1] at f1 f2
    rw [BaseChangeAndInduction.Ar.negMultiset_negMultiset, pz_map_eq_pE] at f2
    rw [pz_ngm_map_eq_qE] at f1
    exact ⟨f2, f1⟩
theorem rel_c' {h : k ≤ k'} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} (hi : ∀ φ : k' →+* ℂ, T.inf φ = ρ.inf (φ.comp (incl h)))
    (u : CP k) (τ : k' →+* ℂ) (hτ : τ.comp (incl h) = u.1.embedding) (AT Aρ : Fin n → ℤ × ℂ)
    (hT : T.parC (pl τ) = Finset.univ.val.map AT) (hρ : ρ.parC u = Finset.univ.val.map Aρ) :
    pE (fun i => (AT i).1) (fun i => (AT i).2) = pE (fun i => TotallyRealFunctoriality.InductionCentralCharacter.sg τ (pl τ) * (Aρ i).1) (fun i => (Aρ i).2) ∧
    parametersMinusHalfWeight (fun i => (AT i).1) (fun i => (AT i).2) = parametersMinusHalfWeight (fun i => TotallyRealFunctoriality.InductionCentralCharacter.sg τ (pl τ) * (Aρ i).1) (fun i => (Aρ i).2) := by
  have f1 := hi τ
  have f2 := hi (conjugation₂ τ)
  rw [hτ] at f1
  rw [show (conjugation₂ τ).comp (incl h) = conjugation₂ u.1.embedding by rw [← hτ]; rfl] at f2
  have r1 : ρ.parameterAtEmbedding u.1.embedding = Finset.univ.val.map Aρ := by
    rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ ρ _ u (InfinitePlace.mk_embedding u.1), if_pos rfl, hρ]
  have r2 : ρ.parameterAtEmbedding (conjugation₂ u.1.embedding) = BaseChangeAndInduction.Ar.negateWeights₃ (Finset.univ.val.map Aρ) := by
    rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ ρ _ u ((mk_embeddingConj _).trans (InfinitePlace.mk_embedding u.1)), if_neg (embeddingConj_complex_ne u), hρ]
  have t1 := tP τ AT hT
  have t2 : T.parameterAtEmbedding (conjugation₂ τ) = BaseChangeAndInduction.Ar.negateWeights₃ (T.parameterAtEmbedding τ) := BaseChangeAndInduction.Ar.embeddingParam_conjugate₂ T _
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, r1] at f1
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, r2, t2] at f2
  rw [TotallyRealFunctoriality.InductionCentralCharacter.sg]
  by_cases c : τ = (pl τ).1.embedding
  · rw [if_pos c] at t1 ⊢
    rw [t1] at f1 f2
    rw [pz_map_eq_pE, pz_map_eq_pE] at f1
    rw [pz_ngm_map_eq_qE, pz_ngm_map_eq_qE] at f2
    simpa using And.intro f1 f2
  · rw [if_neg c] at t1 ⊢
    rw [t1] at f1 f2
    rw [BaseChangeAndInduction.Ar.negMultiset_negMultiset, pz_map_eq_pE, pz_ngm_map_eq_qE] at f2
    rw [pz_ngm_map_eq_qE, pz_map_eq_pE] at f1
    have e1 : (fun i => (-1 : ℤ) * (Aρ i).1) = fun i => -(Aρ i).1 := by simp
    rw [e1, pE_neg_eq_qE, qE_neg_eq_pE]
    exact ⟨f2, f1⟩
end rel
section ind
variable {k : Fld} [NumberField k]
theorem ind_gen (χ : Hecke k) (b : Bool) (h : ∀ w (y : ℝˣ), (χ.re w y : ℂ) = chR b.toNat 0 y) (hc : ∀ w z, χ.co w z = 1) :
    RankinSelbergTheory.Ind χ.cusp (fun _ _ => b.toNat) 0 0 0 := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨β, a, ε, -, -, he, hM⟩ := (((I k 1 χ.cusp).1 w).1 _).2 rfl
    have p := Hecke.parR_cusp I χ w b 0 0 fun y => by simpa using h w y
    rw [p] at he
    have ha : ∀ i, a i = (.inl (b, 0), 0) := fun i => by
      have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      rw [← he] at this
      exact Multiset.mem_singleton.1 this
    have hs : realInducingCharacter β a ε = fun _ => chR b.toNat 0 := by
      funext i; simp [realInducingCharacter, ha]
    have hst : realStandardModule β a ε = Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chR b.toNat 0) := by
      unfold realStandardModule
      rw [hs]
      congr 1
      ext f
      exact ⟨(·.1), fun hf => ⟨hf, fun x y _ _ l => absurd l (by simp [Subsingleton.elim x y])⟩⟩
    exact ⟨_, le_rfl, Loc.isGK_span_prin, hst ▸ hM⟩
  · obtain ⟨A, -, hA, hM⟩ := (((I k 1 χ.cusp).2 w).1 _).2 rfl
    have e1 : χ.cusp.parC w = {(0, 0)} := Hecke.complexParam_cusp_eq I _ w 0 0 fun z => by simp [hc, chC]
    have e2 : A 0 = (0, 0) := by
      have : (Finset.univ.val.map A : Multiset (ℤ × ℂ)) = {A 0} := by simp [Finset.univ_unique]
      rw [e1, this] at hA
      exact (Multiset.singleton_inj.1 hA).symm
    have eA : (fun i => chC (A i).1 (A i).2) = fun _ : Fin 1 => chC 0 0 := funext fun i => by
      rw [Subsingleton.elim i 0, e2]
    exact ⟨_, le_rfl, Loc.isGK_span_prin, eA ▸ hM⟩
end ind
end UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction TotallyRealFunctoriality.InductionCentralCharacter
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter sum_inducingCharacterData_eq_sum_blocks GG)
open AutomorphicRepresentationsGL.BadulescuRenardClassification (span_principalSeriesKFinite)
theorem cnt {ι : Type} [Fintype ι] (y : ℂ) (f : ι → ℂ) :
    Multiset.count y (Finset.univ.val.map f) = ∑ i, if y = f i then 1 else 0 := by
  rw [Multiset.count_map, ← Finset.card_filter]; rfl
theorem pExponents_restrict_real_to_complex {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (ε : Fin β.r → ℕ) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    pz (restrictRealParameterToComplex (Finset.univ.val.map a)) = Finset.univ.val.map fun i => (InducingCharacterData β a ε i).2 := by
  ext y
  rw [cnt, sum_inducingCharacterData_eq_sum_blocks ε a0 (fun _ p => if y = p.2 then 1 else 0), restrictRealParameterToComplex, pz, Multiset.map_bind, Multiset.bind_map, Multiset.count_bind]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases a b with ⟨c | c, x⟩
  · simp [GG, Multiset.count_singleton]
  · simp only [GG, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.count_cons,
      Multiset.count_singleton]
    simp only [Int.cast_neg, Int.cast_natCast, neg_div, ← sub_eq_add_neg]
    split_ifs <;> simp_all
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem embeddingParameter_eq_restrict_realParameter₂ (π : Cusp K (Fin n)) (φ : K →+* ℂ) (v : RP K) (h : InfinitePlace.mk φ = v.1) : π.parameterAtEmbedding φ = restrictRealParameterToComplex (π.parR v) := by
  rw [Cusp.parameterAtEmbedding, dif_pos (h ▸ v.2)]; exact congrArg (fun v => restrictRealParameterToComplex (π.parR v)) (Subtype.ext h)
theorem re_data (ρ : Cusp K (Fin n)) (v : RP K) {e u l z} (iρ : RankinSelbergTheory.Ind ρ e u l z) :
    ρ.inf v.1.embedding = Finset.univ.val.map (u v) ∧ (TotallyRealFunctoriality.TpA ρ → ∀ i, ∃ m : ℤ, 2 * (u v i).re = m) := by
  obtain ⟨β, a, ε, a0, a1, he, m⟩ := (LocalHarmonicAnalysis.parR_iff ρ v _).2 rfl
  obtain ⟨P, lP, g, mP⟩ := iρ.1 v
  obtain ⟨M, t, -, kk⟩ := LocalHarmonicAnalysis.Lr.exists_irrGK_maps_iff_real_place ρ v
  have gS : IsGK (realStandardModule β a ε) := Loc.realStandardModule_eq_span β a ε ▸ Loc.isLieKModule_span_standard
  have lS : realStandardModule β a ε ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (InducingCharacterData β a ε i).1 (InducingCharacterData β a ε i).2) :=
    Submodule.span_le.2 fun _ h => Submodule.subset_span ((funext (realInducingCharacter_eq_realCharacter β a ε) :) ▸ h.1)
  rw [span_principalSeriesKFinite] at lP lS
  have e1 := UnitaryWhittaker.ArchimedeanExponentAgreement.map_u t lP lS g gS ((kk P g).1 mP) ((kk _ gS).1 m)
  refine ⟨?_, fun hT i => ?_⟩
  · rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, embeddingParameter_eq_restrict_realParameter₂ ρ _ v (InfinitePlace.mk_embedding v.1), he, pExponents_restrict_real_to_complex ε a0, ← e1]
  · have mem : u v i ∈ Finset.univ.val.map fun i => (InducingCharacterData β a ε i).2 := by
      rw [← e1]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    obtain ⟨i', -, hi⟩ := Multiset.mem_map.1 mem
    rw [← hi]
    have h0 : (a (β.blk i')).2 = 0 := hT.1 v _ ((LocalHarmonicAnalysis.parR_iff ρ v _).2 rfl) _ (by
      rw [he]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ (β.blk i')))
    simp only [InducingCharacterData]
    rcases hh : a (β.blk i') with ⟨c | c, x⟩
    · rw [hh] at h0
      obtain rfl : x = 0 := h0
      exact ⟨0, by simp⟩
    · rw [hh] at h0
      obtain rfl : x = 0 := h0
      dsimp only
      split_ifs
      · exact ⟨((c.1 : ℕ) : ℤ), by simp; ring⟩
      · exact ⟨-((c.1 : ℕ) : ℤ), by simp; ring⟩
theorem exists_complexParameter_enumeration (ρ : Cusp K (Fin n)) (w : CP K) {e u l z} (iρ : RankinSelbergTheory.Ind ρ e u l z) : ∃ A : Fin n → ℤ × ℂ,
    ρ.parC w = Finset.univ.val.map A ∧ pE (fun i => (A i).1) (fun i => (A i).2) = pE (l w) (z w) ∧
    parametersMinusHalfWeight (fun i => (A i).1) (fun i => (A i).2) = parametersMinusHalfWeight (l w) (z w) := by
  obtain ⟨A, a1, he, m⟩ := (LocalHarmonicAnalysis.parC_jC_iff_eq ρ w _).2 rfl
  obtain ⟨P, lP, g, mP⟩ := iρ.2 w
  obtain ⟨M, t, -, kk⟩ := LocalHarmonicAnalysis.Lr.coreC ρ w
  have gS : IsGK (Submodule.span ℂ (principalSeriesKFinite fun i => chC (A i).1 (A i).2)) := Loc.isGK_span_prin
  have mS := (kk _ gS).1 m
  rw [span_principalSeriesKFinite] at lP gS mS
  obtain ⟨p, q⟩ := UnitaryWhittaker.ArchimedeanExponentAgreement.multiset_map_exponents_eq t lP le_rfl g gS ((kk P g).1 mP) mS
  exact ⟨A, he, p.symm, q.symm⟩
end
end UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction
end
end
