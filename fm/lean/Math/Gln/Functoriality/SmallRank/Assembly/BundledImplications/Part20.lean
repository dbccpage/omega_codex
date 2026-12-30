import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
theorem _root_.BundledImplications.L.ModularityInductionImplications.InducedUnipotentInertiaLemmas.modular_of_isInduced₂ (p : ℕ) (ι : Ql l ≃+* ℂ) (w : ℕ) (k : Fld) [NumberField k] (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (k' : Fld)
    [NumberField k'] (hk : TR k) (le : k ≤ k') (hc : TR k' ∨ IsCMSubfield₂ k') (hr : IsContinuousFinitelyRamified k r) (hr' : IsContinuousFinitelyRamified k' r') (hi : IsInd k k' r' r)
    (hm : IsExactlyModularAt p w ι k' r') : IsExactlyModularAt p w ι k r := by
  have hi' := hi
  obtain ⟨d, σ, hσ, hu, ht⟩ := hi
  obtain ⟨S', u', rk', ⟨t', it⟩, B', H'⟩ := hm
  letI alg : Algebra k k' := (AutomorphicRepresentationsGL.incl le).toAlgebra
  haveI : IsTotallyReal k := hk.2
  have hC : RamanujanSelberg.C1 k k' := ((((BundledImplications.K.BundledLowRankResults.main hGA1) k).2.2.2.2 k').2 (hc.imp (·.2) isCMField_of_isCMSubfield)).1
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
theorem _root_.BundledImplications.L.ModularityInductionImplications.modularSumInductionExact_holds : T.ModularSumInductionExact := fun p l n n' _ ι w k _ r r' =>
  ⟨InducedUnipotentInertiaLemmas.isExactlyModularAt_of_rank_zero r, fun n'' r'' h' h'' hc => InducedUnipotentInertiaLemmas.isExactlyModularAt_of_charpoly_eq_mul r r' r'' h' h'' hc,
    fun k' _ hk le hc hr hr' hi hm => (BundledImplications.L.ModularityInductionImplications.InducedUnipotentInertiaLemmas.modular_of_isInduced₂ hGA1) p ι w k r r' k' hk le hc hr hr' hi hm⟩
end AbelianSurfaceModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder IsOpenKernelHom)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity.TensorInfinitesimalCharacters
open IsobaricTensorProduct
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.BundledImplications.L.ModularityInductionImplications.TensorInfinitesimalCharacters.tens' (h : TR k ∨ IsCMSubfield₂ k) (f f' : RamanujanSelberg.Form k) (hf : f'.IsTemperedAtAlmostAllPlaces) : ∃ S : RamanujanSelberg.RealIsobaricSum k, S.rank = f.n * f'.n ∧ S.Unitary ∧
    (∀ w a a', RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a' → S.HasIsobaricSatakeParameters w (a.bind fun z => a'.map (z * ·))) ∧
    ∀ τ l l', RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.HasInfinitesimalCharacter τ f'.φ l' → S.HasIsobaricInfinitesimalCharacter τ (multisetOfSums l l') := by
  obtain ⟨F, _, _, _, _, t⟩ := tw h
  obtain ⟨S, h1, -, h3⟩ := ((BundledImplications.L.SO.towers hGA1) F k t).1 f f'
  obtain ⟨u, v, i⟩ := h3 (Or.inr hf)
  exact ⟨S, h1, u, v, i⟩
end AbelianSurfaceModularity.TensorInfinitesimalCharacters
end
end
