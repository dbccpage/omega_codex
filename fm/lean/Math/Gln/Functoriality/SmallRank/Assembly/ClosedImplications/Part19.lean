import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (normOfPlaceUnder)
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace AbelianSurfaceModularity
namespace InducedUnipotentInertiaLemmas
open ModularSumsAndInduction
variable {l n n' : ℕ} [Fact l.Prime]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.InducedUnipotentInertiaLemmas.modular_of_isInduced (p : ℕ) (ι : Ql l ≃+* ℂ) (w : ℕ) (k : Fld) [NumberField k] (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (k' : Fld)
    [NumberField k'] (hk : TR k) (le : k ≤ k') (hc : TR k' ∨ IsCMSubfield₂ k') (hr : IsContinuousFinitelyRamified k r) (hr' : IsContinuousFinitelyRamified k' r') (hi : IsInd k k' r' r)
    (hm : IsExactlyModularAt p w ι k' r') : IsExactlyModularAt p w ι k r := by
  have hi' := hi
  obtain ⟨d, σ, hσ, hu, ht⟩ := hi
  obtain ⟨S', u', rk', ⟨t', it⟩, B', H'⟩ := hm
  letI alg : Algebra k k' := (AutomorphicRepresentationsGL.incl le).toAlgebra
  haveI : IsTotallyReal k := hk.2
  have hC : RamanujanSelberg.C1 k k' := ((((ModusPonensForm.ConditionalMainTheorem.main hGA1) k).2.2.2.2 k').2 (hc.imp (·.2) isCMField_of_isCMSubfield)).1
  choose T hrank hunit hsat hinf using fun j => hC (S'.f j)
  have hdim : n = d * n' := by
    have e1 := ht 1 (one_mem _)
    simp only [mul_one, inv_mul_cancel, one_mem, if_true, hr.hom.one, hr'.hom.one, Units.val_one, Matrix.trace_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1
    exact_mod_cast e1
  rcases Nat.eq_zero_or_pos n' with h0 | hpos
  · exact isExactlyModularAt_of_rank_zero r (by rw [hdim, h0, mul_zero])
  have hd : Module.finrank k k' = d := (BaseChangeAndInduction.Q.finrank_eq le).trans (card_idx hσ hu)
  obtain ⟨B₂, hB₂⟩ := SolubleTowers.FrobeniusMatching.unram k' inferInstance
  choose bi hb1 hb2 using fun τ' => (it τ').1
  have hb3 : ∀ τ', t' τ' = ∑ i, bi τ' i := fun τ' => by
    rw [hb2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [u' i]
    simp
  let tt : (k →+* ℂ) → Multiset ℂ := fun τ => ∑ τ' with τ'.comp (algebraMap k k') = τ, t' τ'
  refine ⟨cat T, cat_unitary _ hunit, ?_, ⟨tt, fun τ => ⟨?_, ?_, ?_⟩⟩, B' ∪ B₂, fun P hP ho φ hφ => ?_⟩
  · rw [cat_rank, Finset.sum_congr rfl fun j _ => hrank j, ← Finset.sum_mul, hd]
    show S'.rank * d = n
    rw [rk', hdim, mul_comm]
  · have := cat_inf T τ _ fun j => hinf j τ (fun τ' => bi τ' j) fun τ' _ => hb1 τ' j
    rw [Finset.sum_comm] at this
    simp only [tt, hb3]
    convert this
  · simp only [tt]
    have em : ∀ s : Finset (k' →+* ℂ), Multiset.map (fun x : ℂ => -x) (∑ a ∈ s, t' a) = ∑ a ∈ s, (t' a).map (fun x : ℂ => -x) :=
      fun s => map_sum (Multiset.mapAddMonoidHom (fun x : ℂ => -x)) _ _
    rw [em]
    refine Finset.sum_nbij' ComplexEmbedding.conjugate ComplexEmbedding.conjugate ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have := conj_over (F := k) (K := k') a _ (Finset.mem_filter.1 ha).2
      simpa using this
    · intro a ha
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, conj_over a _ (Finset.mem_filter.1 ha).2⟩
    · intro a _; simp
    · intro a _; simp
    · intro a ha
      have := (it (ComplexEmbedding.conjugate a)).2.1
      rw [show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate a) = a from star_star a] at this
      rw [this]
  · intro z hz
    obtain ⟨a, -, ha⟩ := Multiset.mem_sum.1 hz
    exact (it a).2.2 z ha
  haveI := hP
  obtain ⟨v, hvd⟩ : ∃ v, v = TotallyRealModularity.pl k P hP := ⟨_, rfl⟩
  rw [← hvd]
  have hv : P.under (𝓞 k) = v.asIdeal := hvd ▸ under_eq_place_asIdeal k P hP
  have hO : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal →
      (Off B' Q ∨ (LiesOverPrimeNe l p Q ∧ Uni k' Q r')) ∧ Ine Q ⊓ Gal k ≤ Gal k' := fun Q hQ e => by
    haveI := hQ
    have s := trans_primes k P Q (hv.trans e.symm)
    have sn := TameTaylorWilesSystems.UnitaryFormTowers.same_nat s
    rcases ho with ho | ⟨⟨o1, o2, o3⟩, un⟩
    · have o : Off (B' ∪ B₂) Q := fun p hp hpp hq => ho p hp hpp ((sn p).2 hq)
      exact ⟨.inl (off_l o), inf_le_left.trans (hB₂ Q hQ (off_r o))⟩
    · obtain ⟨g, hg, rfl⟩ := s
      obtain ⟨i1, i2⟩ := inducedUnipotentInertia_holds l n n' k k' r r' P hpos le inferInstance hr.hom hr'.hom hi' hP un g hg
      exact ⟨.inr ⟨⟨o1, o2, (sn p).1 o3⟩, i2⟩, i1⟩
  have hUn : AutomorphicTensorProduct.UnrIn le v := (BaseChangeAndInduction.Q.ramification_inertia_unramified_place le v).2 fun q hq => by
    obtain ⟨Q, hQ, e1, e2⟩ := BaseChangeAndInduction.Q.exists_max le hq
    haveI := hQ
    haveI : IsScalarTower k k' Qb := .of_algebraMap_eq fun _ => rfl
    rw [← e1]
    refine (CharactersWithLocalConditions.dict k k' Q).1.2 ?_
    rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact (hO Q hQ e2).2
  have hram : ∀ x : AutomorphicTensorProduct.Pl k', x.under (𝓞 k) = v → x.asIdeal.ramificationIdx (𝓞 k) = 1 := fun x e =>
    (BaseChangeAndInduction.Q.ramification_inertia_unramified_place le v).1 hUn x.asIdeal ⟨x.isPrime, ⟨by rw [← e]; rfl⟩⟩
  have hund : ∀ x : AutomorphicTensorProduct.Pl k', AutomorphicTensorProduct.und le x = x.under (𝓞 k) := fun x => (AutomorphicTensorProduct.placeBelow_eq_iff₃ le x _).2 rfl
  have exF : ∀ x : AutomorphicTensorProduct.Pl k', ∃ (Q : Ideal Zb) (ψ : G), Q.IsMaximal ∧ Q.under (𝓞 k') = x.asIdeal ∧ IsFrob k' Q ψ := fun x => by
    obtain ⟨ψ, hψ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := k') _ (WeilDeligneTheory.ptV k' x).max
    exact ⟨_, ψ, (WeilDeligneTheory.ptV k' x).max, (WeilDeligneTheory.ptV k' x).ov, hψ⟩
  choose Pw φw hPm hPo hPf using exF
  have exB : ∀ x : AutomorphicTensorProduct.Pl k', ∃ b : Fin S'.r → Multiset ℂ, x ∈ BaseChangeAndInduction.ov le v → (∀ i, RamanujanSelberg.Sat x (S'.f i).φ (b i)) ∧
      (∑ i, b i).map (fun z : ℂ => ((√(normOfPlaceUnder k' (Pw x)) : ℝ) : ℂ) ^ w * z) =
        ((r' (φw x)).val.charpoly.map ι.toRingHom).roots := fun x => by
    by_cases hx : x ∈ BaseChangeAndInduction.ov le v
    · have ux := AutomorphicTensorProduct.mem_placesOver₅.1 hx
      obtain ⟨a, ⟨b, hb, hab⟩, e⟩ := H' (Pw x) (hPm x) (hO _ (hPm x) (under_of le (hPo x) ux)).1 (φw x) (hPf x)
      have ep : TotallyRealModularity.pl k' (Pw x) (hPm x) = x := IsDedekindDomain.HeightOneSpectrum.ext ((under_eq_place_asIdeal _ _ _).symm.trans (hPo x))
      rw [ep] at hb hab
      refine ⟨b, fun _ => ⟨hb, ?_⟩⟩
      have : a = ∑ i, b i := by
        rw [hab]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [u' i]
        simp
      rw [← this]
      exact e
    · exact ⟨0, fun h => absurd h hx⟩
  choose bb hbb using exB
  have hs : {x : AutomorphicTensorProduct.Pl k' | x.under (𝓞 k) = v} = ((BaseChangeAndInduction.ov le v : Finset _) : Set _) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, AutomorphicTensorProduct.mem_placesOver₅, hund]
  have hSat : ∀ i, (T i).HasIsobaricSatakeParameters v (∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x))) := fun i => by
    have := hsat i v (fun x => bb x i) fun x e => ⟨hram x e, (hbb x (AutomorphicTensorProduct.mem_placesOver₅.2 ((hund x).trans e))).1 i⟩
    rw [hs, finsum_mem_coe_finset] at this
    have e : ∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x)) =
        ∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (x.asIdeal.inertiaDeg (𝓞 k))) :=
      Finset.sum_congr rfl fun x _ => by rw [BaseChangeAndInduction.Q.fd_eq le x]
    rw [e]
    exact this
  have hU : ∀ (Q : Ideal Zb) (ψ : G), Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal → ∀ x ∈ BaseChangeAndInduction.ov le v, Q.under (𝓞 k') = x.asIdeal →
      IsFrob k' Q ψ → ((r' ψ).val.charpoly.map ι.toRingHom).roots = ((r' (φw x)).val.charpoly.map ι.toRingHom).roots := by
    intro Q ψ hQ e x hx e' hF
    have ux := AutomorphicTensorProduct.mem_placesOver₅.1 hx
    obtain ⟨a, sa, ea⟩ := H' Q hQ (hO Q hQ e).1 ψ hF
    obtain ⟨a', sa', ea'⟩ := H' (Pw x) (hPm x) (hO _ (hPm x) (under_of le (hPo x) ux)).1 (φw x) (hPf x)
    have ep : TotallyRealModularity.pl k' Q hQ = x := IsDedekindDomain.HeightOneSpectrum.ext ((under_eq_place_asIdeal _ _ _).symm.trans e')
    have ep' : TotallyRealModularity.pl k' (Pw x) (hPm x) = x := IsDedekindDomain.HeightOneSpectrum.ext ((under_eq_place_asIdeal _ _ _).symm.trans (hPo x))
    rw [ep] at sa
    rw [ep'] at sa'
    rw [← ea, ← ea', isobaric_satake_unique _ sa sa', qP_eq_absNorm x e', qP_eq_absNorm x (hPo x)]
  refine ⟨_, cat_sat T v _ hSat, ?_⟩
  refine SolubleTowers.CocycleEigenvalues.multiset_eq _ _ fun j => ?_
  have e1 := tr_form le ι hr'.hom hσ hu ht hφ hv hUn Pw φw (fun x _ => ⟨hPm x, hPo x, hPf x⟩) hU j
  have e2 : (∑ i, ∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x))) =
      ∑ x ∈ BaseChangeAndInduction.ov le v, (∑ i, bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (bind_sum _ _ _).symm
  rw [tr_pow_roots, ← Units.val_pow_eq_pow_val, ← hr.hom.pow hφ.1, e1, Multiset.map_map, e2, ps_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have ux := AutomorphicTensorProduct.mem_placesOver₅.1 hx
  have eq : normOfPlaceUnder k' (Pw x) = normOfPlaceUnder k P ^ AutomorphicTensorProduct.fd le x := by
    rw [q_up le (hPo x) ux, qP_eq_absNorm v (under_of le (hPo x) ux), ← qP_eq_absNorm v hv]
  have h2 := ps_bind (BaseChangeAndInduction.fd_pos le x) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w) (∑ i, bb x i) j
  rw [sq_pow, ← eq, (hbb x hx).2] at h2
  exact h2
end InducedUnipotentInertiaLemmas
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.modularSumInductionExact_holds : T.ModularSumInductionExact := fun p l n n' _ ι w k _ r r' =>
  ⟨InducedUnipotentInertiaLemmas.isExactlyModularAt_of_rank_zero r, fun n'' r'' h' h'' hc => InducedUnipotentInertiaLemmas.isExactlyModularAt_of_charpoly_eq_mul r r' r'' h' h'' hc,
    fun k' _ hk le hc hr hr' hi hm => (FurtherClosedImplications.ModularInductionTensor.InducedUnipotentInertiaLemmas.modular_of_isInduced hGA1) p ι w k r r' k' hk le hc hr hr' hi hm⟩
end AbelianSurfaceModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder IsOpenKernelHom)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity.TensorInfinitesimalCharacters
open IsobaricTensorProduct
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.TensorInfinitesimalCharacters.tens' (h : TR k ∨ IsCMSubfield₂ k) (f f' : RamanujanSelberg.Form k) (hf : f'.IsTemperedAtAlmostAllPlaces) : ∃ S : RamanujanSelberg.RealIsobaricSum k, S.rank = f.n * f'.n ∧ S.Unitary ∧
    (∀ w a a', RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a' → S.HasIsobaricSatakeParameters w (a.bind fun z => a'.map (z * ·))) ∧
    ∀ τ l l', RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.HasInfinitesimalCharacter τ f'.φ l' → S.HasIsobaricInfinitesimalCharacter τ (multisetOfSums l l') := by
  obtain ⟨F, _, _, _, _, t⟩ := tw h
  obtain ⟨S, h1, -, h3⟩ := ((ClosedImplications.SO.towers hGA1) F k t).1 f f'
  obtain ⟨u, v, i⟩ := h3 (Or.inr hf)
  exact ⟨S, h1, u, v, i⟩
end AbelianSurfaceModularity.TensorInfinitesimalCharacters
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder IsOpenKernelHom du md)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open IsobaricTensorProduct TensorInfinitesimalCharacters LatticeRepresentationDictionary
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.second_closed_statement : T.MTc := by
  intro p l n n' n'' _ ι w w' k _ r r' r'' hk h h' h'' hW hT hU ⟨S', u', k', ⟨t', ht'⟩, B', m'⟩ ⟨S'', u'', k'', ⟨t'', ht''⟩, B'', m''⟩
  choose T hr hu hs hi using fun q : Fin S'.r × Fin S''.r =>
    (FurtherClosedImplications.ModularInductionTensor.TensorInfinitesimalCharacters.tens' hGA1) hk (S'.f q.1) (S''.f q.2) (temp hW u'' (fun P hP o => m'' P hP (Or.inl o)) q.2)
  have hn : n = n' * n'' := by
    have := congrArg ι (hT 1 (one_mem _))
    rw [hom_one h, hom_one h', hom_one h''] at this
    simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin, map_natCast, map_mul] at this
    exact_mod_cast this
  refine ⟨uni T, fun _ => rfl, ?_, ⟨fun τ => multisetOfSums (t' τ) (t'' τ), fun τ => ⟨?_, ?_, fun z hz => ?_⟩⟩, B' ∪ B'', fun P hP o φ hφ => ?_⟩
  · rw [uni_rank, hn, ← k', ← k'']
    simp only [hr]
    rw [Fintype.sum_prod_type]
    simp only [RamanujanSelberg.RealIsobaricSum.rank]
    rw [Finset.sum_mul_sum]
  · obtain ⟨b', hb', e'⟩ := (inf_iff u' _ _).1 (ht' τ).1
    obtain ⟨b'', hb'', e''⟩ := (inf_iff u'' _ _).1 (ht'' τ).1
    beta_reduce
    rw [e', e'', tenA_sum_sum_eq_sum_prod]
    exact uni_inf hu _ _ fun q => hi q _ _ _ (hb' q.1) (hb'' q.2)
  · beta_reduce
    rw [(ht' τ).2.1, (ht'' τ).2.1, tenA_map_neg_map_neg]
  · obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨a, ha, rfl⟩ := (ht' τ).2.2 x hx
    obtain ⟨a', ha', rfl⟩ := (ht'' τ).2.2 y hy
    exact ⟨a + a', by omega, by push_cast; ring⟩
  · have o' : (Off B' P ∨ LiesOverPrimeNe l p P ∧ Uni k P r') ∧ (Off B'' P ∨ LiesOverPrimeNe l p P ∧ Uni k P r'') := by
      rcases o with o | ⟨v, u⟩
      · exact ⟨Or.inl fun p m => o p (Finset.mem_union_left _ m), Or.inl fun p m => o p (Finset.mem_union_right _ m)⟩
      · exact ⟨Or.inr ⟨v, (hU P hP v u).1⟩, Or.inr ⟨v, (hU P hP v u).2⟩⟩
    obtain ⟨a', s', e'⟩ := m' P hP o'.1 φ hφ
    obtain ⟨a'', s'', e''⟩ := m'' P hP o'.2 φ hφ
    obtain ⟨b', hb', rfl⟩ := (sat_iff u' _ _).1 s'
    obtain ⟨b'', hb'', rfl⟩ := (sat_iff u'' _ _).1 s''
    refine ⟨productMultiset (∑ i, b' i) (∑ j, b'' j), ?_, ?_⟩
    · rw [productMultiset_sum_sum]
      exact uni_sat hu _ _ fun p => hs p _ _ _ (hb' p.1) (hb'' p.2)
    · have c := productMultiset_map_mul (∑ i, b' i) (∑ j, b'' j) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w')
      rw [e', e'', ← pow_add, roots_charpoly_map_complex, roots_charpoly_map_complex] at c
      rw [← c, roots_charpoly_map_complex]
      refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
      rw [sum_pow_ten_eq_mul, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, tr_cm ι h hφ.1, tr_cm ι h' hφ.1, tr_cm ι h'' hφ.1,
        hT _ (pow_mem hφ.1 m), map_mul]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.mac : T.MAc := by
  intro p l n _ ι k _ r hk hn hz hI hs
  obtain ⟨F, _, _, _, _, t⟩ := tw hk
  obtain ⟨-, -, hA⟩ := (ClosedImplications.SO.towers hGA1) F k t
  obtain ⟨⟨f, fn, fs, fi⟩, -⟩ := hA n (rh ι hz.1) (continuous_complexRep_of_openKernel ι hz) (isIrreducible_rep_rh ι hz.1 hn hI) (isSolvable_range_rh ι hz.1 hs)
  have hz' := hz
  obtain ⟨h, N, fN, hN⟩ := hz
  obtain ⟨B, hB⟩ := SolubleTowers.FrobeniusMatching.unram N fN
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, fn], ⟨fun _ => Multiset.replicate n 0, fun τ =>
    ⟨(inf_iff (fun _ => rfl) _ _).2 ⟨fun _ => Multiset.replicate n 0, fun _ => fi τ,
      (Fin.sum_univ_one (M := Multiset ℂ) fun _ => Multiset.replicate n 0).symm⟩, by simp, fun z hz => ⟨0, le_rfl, ?_⟩⟩⟩,
    B, fun P hP o φ hφ => ?_⟩
  · rw [Multiset.eq_of_mem_replicate hz]; simp
  have eσ : (gE k ((gE k).symm ⟨φ, hφ.1⟩) : G) = φ := by rw [MulEquiv.apply_symm_apply]
  have ov : (TotallyRealModularity.pl k P hP).asIdeal = P.under (𝓞 k) := (PolarisedDeformation.pt k P hP).ov
  have hp : (pP k P).IsPrime := Ideal.comap_isPrime _ _ (H := hP.isPrime)
  have hsat := fs (TotallyRealModularity.pl k P hP) (pP k P) ((gE k).symm ⟨φ, hφ.1⟩) hp ((under_primeTransport k P).trans ov.symm)
    (fun s hs => ?_) (fun x => ?_)
  · refine ⟨(rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots, (sat_iff (fun _ => rfl) _ _).2
      ⟨fun _ => (rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots, fun _ => hsat,
      (Fin.sum_univ_one (M := Multiset ℂ) fun _ => (rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots).symm⟩, ?_⟩
    rw [roots_charpoly_map_complex, rh_val_eq_cm_gE, eσ]
    simp
  · have hi : (gE k s : G) ∈ Ine P := AddSubgroup.mem_inertia.2 fun x => by
      have := hs (th k x)
      rw [← th_smul, ← map_sub, map_mem_primeTransport_iff] at this
      exact this
    have h1 : r (gE k s : G) = 1 := by
      rcases o with o | ⟨-, u⟩
      · exact hN _ ⟨(gE k s).2, hB P hP o hi⟩
      · exact one_of_uni hz' (gE k s).2 (u _ ⟨hi, (gE k s).2⟩)
    show Matrix.GeneralLinearGroup.map ι.toRingHom (r (gE k s : G)) = 1
    rw [h1, map_one]
  · obtain ⟨y, rfl⟩ := (th k).surjective x
    have e : Ideal.absNorm (TotallyRealModularity.pl k P hP).asIdeal = normOfPlaceUnder k P := by
      rw [ov, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
    rw [e, ← th_smul, ← map_pow, ← map_sub, map_mem_primeTransport_iff, eσ]
    exact hφ.2 y
end AbelianSurfaceModularity
end
end
