import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open AutomorphicRepresentationsGL (incl CP RP)
open PolarisedDeformation (pt CM)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.Se
variable {K M : Fld} (cm : CM K M)
include cm
lemma mul_iff {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) : a * b ∈ Gal M ↔ (a ∈ Gal M ↔ b ∈ Gal M) := by
  by_cases h : a ∈ Gal M
  · simp [h, mul_mem_cancel_left h]
  · by_cases h' : b ∈ Gal M
    · simp [h, h', mul_mem_cancel_right h']
    · simp [h, h', cm.two a ha b hb h h']
lemma conj_mem_gal_iff {s x : G} (hs : s ∈ Gal K) (hx : x ∈ Gal K) : s⁻¹ * x * s ∈ Gal M ↔ x ∈ Gal M := by
  rw [mul_iff cm (mul_mem (inv_mem hs) hx) hs, mul_iff cm (inv_mem hs) hx, inv_mem_iff]; tauto
lemma complexConj_mem_gal₂ {φ : Qb →+* ℂ} {c : G} (h : ∀ z, φ (c z) = starRingEnd ℂ (φ z)) : c ∈ Gal K :=
  haveI := cm.tr.2
  mem_Gal.2 fun x hx => φ.injective ((h x).trans
    (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp K.val.toRingHom)) ⟨x, hx⟩))
lemma stab {s : G} (hs : s ∈ Gal K) {a : Qb} (ha : a ∈ M) : s a ∈ M := mem_of_fixed fun g hg => by
  have := mem_Gal.1 ((conj_mem_gal_iff cm hs (Gal_anti cm.le hg)).2 hg) a ha
  simpa using congrArg s this
lemma isCMField_quadraticExtension [NumberField M] : IsCMField M := by
  obtain ⟨φ, -⟩ := CharactersWithLocalConditions.exists_ext M (Classical.choice inferInstance)
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have cc : ∀ x, c (c x) = x := fun x => φ.injective (by simp [hc])
  have st := fun a : M => stab cm (complexConj_mem_gal₂ cm hc) a.2
  let σ : M ≃ₐ[ℚ] M :=
    { toFun := fun a => ⟨c a, st a⟩
      invFun := fun a => ⟨c a, st a⟩
      left_inv := fun a => Subtype.ext (cc a)
      right_inv := fun a => Subtype.ext (cc a)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      commutes' := fun q => Subtype.ext (by simp) }
  refine AutomorphicTensorProduct.isCMField_of_isConj _ (σ := σ) (fun h => cm.cx c ⟨φ, hc⟩ (mem_Gal.2 fun x hx =>
    congrArg (fun f : M ≃ₐ[ℚ] M => ((f ⟨x, hx⟩ : M) : Qb)) h)) fun ψ => ?_
  obtain ⟨ψ', hψ'⟩ := CharactersWithLocalConditions.exists_ext M ψ
  obtain ⟨c', hc'⟩ := CharactersWithLocalConditions.exists_conj ψ'
  have e := cm.two c (complexConj_mem_gal₂ cm hc) c' (complexConj_mem_gal₂ cm hc') (cm.cx c ⟨φ, hc⟩) (cm.cx c' ⟨ψ', hc'⟩)
  refine RingHom.ext fun x => ?_
  have e1 : c' (x : Qb) = c x := by
    have := congrArg c (CharactersWithLocalConditions.mem_Gal.1 e x x.2)
    rwa [AlgEquiv.mul_apply, cc] at this
  show starRingEnd ℂ (ψ x) = ψ (σ x)
  rw [← hψ', ← hψ', ← hc', e1]
  rfl
variable [NumberField K] [NumberField M]
lemma over_inf [IsTotallyComplex M] (v : InfinitePlace K) :
    ∃ w : CP M, Finset.univ.filter (fun w : CP M => w.1.comap (incl cm.le) = v) = {w} := by
  have := cm.tr.2
  obtain ⟨j, hj⟩ := AutomorphicRepresentationsGL.exists_ext K v.embedding
  obtain ⟨c, hc⟩ := exists_conj j
  refine ⟨⟨.mk (j.comp (algebraMap M Qb)), IsTotallyComplex.isComplex _⟩, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg InfinitePlace.mk hj).trans v.mk_embedding⟩, fun w hw => Subtype.ext ?_⟩⟩
  obtain ⟨j', hj'⟩ := AutomorphicRepresentationsGL.exists_ext M w.1.embedding
  obtain ⟨g, hg⟩ := WeilDeligneTheory.emb_rel j j'
  have e : InfinitePlace.mk (w.1.embedding.comp (incl cm.le)) = .mk v.embedding := by
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding]
    exact (Finset.mem_filter.1 hw).2
  rw [InfinitePlace.mk_eq_iff, ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal _), or_self,
    ← hj, ← hj'] at e
  have g1 : g ∈ Gal K := mem_Gal.2 fun x hx => j.injective ((hg x).trans (RingHom.congr_fun e ⟨x, hx⟩))
  rw [← w.1.mk_embedding, ← hj']
  by_cases x : g ∈ Gal M
  · exact congrArg _ (RingHom.ext fun y => (hg y).symm.trans (congrArg j (mem_Gal.1 x y y.2)))
  · have x := cm.two _ (inv_mem (complexConj_mem_gal₂ cm hc)) g g1 (by simpa using cm.cx c ⟨j, hc⟩) x
    rw [← InfinitePlace.mk_conjugate_eq (j.comp _)]
    refine congrArg _ (RingHom.ext fun y => (hg y).symm.trans (Eq.trans (congrArg j ?_) (hc y)))
    conv_rhs => rw [← mem_Gal.1 x y y.2]
    simp
variable {P : Ideal Zb} {φ : G}
lemma frob_spl (hP : P.IsMaximal) (h : IsFrob K P φ) (m : φ ∈ Gal M) : qq M P = qq K P ^ 1 ∧ IsFrob M P φ := by
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ cm.le P
  have w : φ ∈ WeilDeligneTheory.WW M P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) cm.le ▸ Subgroup.mem_inf.2 ⟨WeilDeligneTheory.mem_weilGroup_of_isFrob h, m⟩
  have d := WeilDeligneTheory.deg_sub cm.le hf w
  rw [WeilDeligneTheory.deg_frob h] at d
  obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) d.symm
  exact ⟨hf, (WeilDeligneTheory.deg_eq_one w).1 (by simpa using d.symm)⟩
lemma frob_in (hP : P.IsMaximal) (h : IsFrob K P φ) (m : φ ∉ Gal M) : qq M P = qq K P ^ 2 ∧ IsFrob M P (φ * φ) := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ cm.le P
  have w0 := WeilDeligneTheory.mem_weilGroup_of_isFrob h
  have w : φ * φ ∈ WeilDeligneTheory.WW M P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) cm.le ▸ Subgroup.mem_inf.2 ⟨mul_mem w0 w0, cm.two _ h.1 _ h.1 m m⟩
  have d := WeilDeligneTheory.deg_sub cm.le hf w
  rw [WeilDeligneTheory.deg_mul w0 w0, WeilDeligneTheory.deg_frob h] at d
  have f1 : f ≠ 1 := by
    rintro rfl
    obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob M P
    have d' := WeilDeligneTheory.deg_sub cm.le hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hψ)
    rw [WeilDeligneTheory.deg_frob hψ] at d'
    have := cm.unr P hP (WeilDeligneTheory.frob_dec h (WeilDeligneTheory.weilGroup_le_of_le cm.le (WeilDeligneTheory.mem_weilGroup_of_isFrob hψ)))
    rw [d', mul_mem_cancel_right hψ.1] at this
    exact m (by simpa using this)
  obtain rfl : f = 2 := ((Nat.dvd_prime Nat.prime_two).1 (Int.natCast_dvd_natCast.1 ⟨_, d⟩)).resolve_left f1
  exact ⟨hf, (WeilDeligneTheory.deg_eq_one w).1 (by push_cast at d; omega)⟩
omit cm in
lemma place_eq_iff_same {Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal) : (pl M P hP) = (pl M Q hQ) ↔ Same M P Q :=
  ⟨fun e => trans_primes M P Q (congrArg (·.asIdeal) e), fun e => IsDedekindDomain.HeightOneSpectrum.ext e.under⟩
section
variable [Algebra K M] (inc : RamanujanSelberg.Inc K M)
include inc
lemma place_under_eq_place (hP : P.IsMaximal) : (pl M P hP).under (𝓞 K) = (pl K P hP) := by
  have : IsScalarTower K M Qb := IsScalarTower.of_algebraMap_eq fun a => (inc a).symm
  exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 K) (B := 𝓞 M) P)
lemma ram_one (w : AutomorphicTensorProduct.Pl M) : w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have : IsScalarTower K M Qb := IsScalarTower.of_algebraMap_eq fun a => (inc a).symm
  have := (WeilDeligneTheory.ptV M w).max
  rw [← show (WeilDeligneTheory.ptV M w).P.under (𝓞 M) = w.asIdeal from (WeilDeligneTheory.ptV M w).ov, WeilDeligneTheory.ram_eq, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
  exact Subgroup.relIndex_eq_one.2 (cm.unr _ this)
lemma inertiaDeg_eq_of_residueCard_eq_pow (hP : P.IsMaximal) {f : ℕ} (hf : qq M P = qq K P ^ f) : (pl M P hP).asIdeal.inertiaDeg (𝓞 K) = f := by
  have : (pl M P hP).asIdeal.LiesOver (pl K P hP).asIdeal := ⟨by rw [← place_under_eq_place cm inc hP]; rfl⟩
  have := (pl M P hP).isPrime
  have e := Ideal.absNorm_pow_inertiaDeg (pl K P hP).asIdeal (pl M P hP).asIdeal
  exact Nat.pow_right_injective (WeilDeligneTheory.one_lt_residueCard₁₃ K P) (e.trans hf)
variable {σ : Fin 2 → G} (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M)
include h1 h2
lemma over_fin (hP : P.IsMaximal) : {w : AutomorphicTensorProduct.Pl M | w.under (𝓞 K) = (pl K P hP)} =
    {(pl M _ (LocalLiftingRing.smul_max (σ 0)⁻¹ hP)), (pl M _ (LocalLiftingRing.smul_max (σ 1)⁻¹ hP))} := by
  have a : ∀ j, (pl M _ (LocalLiftingRing.smul_max (σ j)⁻¹ hP)).under (𝓞 K) = (pl K P hP) := fun j =>
    (place_under_eq_place cm inc _).trans ((place_eq_iff_same _ _).2 ⟨_, inv_mem (h1 j), rfl⟩).symm
  ext w
  refine ⟨fun hw => ?_, by rintro (rfl | rfl) <;> exact a _⟩
  have e : (pl M _ (WeilDeligneTheory.ptV M w).max) = w := IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV M w).ov
  obtain ⟨g, hg, e'⟩ := (place_eq_iff_same hP (WeilDeligneTheory.ptV M w).max).1 (by rw [← place_under_eq_place cm inc (WeilDeligneTheory.ptV M w).max, e]; exact hw.symm)
  obtain ⟨j, hj, -⟩ := h2 _ (inv_mem hg)
  have : w = (pl M _ (LocalLiftingRing.smul_max (σ j)⁻¹ hP)) := e.symm.trans ((place_eq_iff_same _ _).2 ⟨_, hj, by rw [e', smul_smul]; simp⟩)
  fin_cases j
  · exact .inl this
  · exact .inr this
end
variable {σ : Fin 2 → G} (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M)
include h1 h2
lemma ent_iff {x : G} (hx : x ∈ Gal K) (i j) : (σ i)⁻¹ * x * σ j ∈ Gal M ↔ (x ∈ Gal M ↔ i = j) := by
  have c : (σ i)⁻¹ * σ j ∈ Gal M ↔ i = j := ⟨fun h => (h2 _ (h1 j)).unique h (by simp), by rintro rfl; simp⟩
  rw [← c, mul_iff cm (mul_mem (inv_mem (h1 i)) hx) (h1 j), mul_iff cm (inv_mem (h1 i)) hx,
    mul_iff cm (inv_mem (h1 i)) (h1 j)]
  tauto
lemma same_iff (hP : P.IsMaximal) (h : IsFrob K P φ) : Same M ((σ 0)⁻¹ • P) ((σ 1)⁻¹ • P) ↔ φ ∉ Gal M := by
  refine ⟨fun ⟨g, hg, e⟩ m => ?_, fun m => ⟨_, (ent_iff cm h1 h2 h.1 1 0).2 (by simp [m]), ?_⟩⟩
  · have k : σ 1 * g * (σ 0)⁻¹ ∈ Gal K := mul_mem (mul_mem (h1 1) (Gal_anti cm.le hg)) (inv_mem (h1 0))
    have := (ent_iff cm h1 h2 k 1 0).1 (by simpa [mul_assoc] using hg)
    refine absurd (this.1 (ClassFieldsTheory.R.loc_le_Gal cm.le h m (cm.unr P hP) ⟨?_, k⟩)) (by decide)
    show _ • P = P
    rw [mul_smul, mul_smul, ← e, smul_inv_smul]
  · rw [smul_smul, mul_inv_cancel_right, mul_smul, show φ • P = P from (WeilDeligneTheory.frob_loc h).1]
end TotallyRealModularity.Se
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl CP RP Cusp UC Hecke)
open PolarisedDeformation (pt CM Sph UnramifiedWithFrobeniusCharpoly c1)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.Se
lemma bind_one {α β : Type} {S : Multiset α} {f : α → Multiset β} {b : β} (h : S.bind f = {b}) (ne : ∀ a ∈ S, f a ≠ 0) :
    ∃ a, S = {a} := by
  induction S using Multiset.induction_on with
  | empty => simp at h
  | cons a S =>
    refine ⟨a, ?_⟩
    induction S using Multiset.induction_on with
    | empty => rfl
    | cons c S =>
      have := congrArg Multiset.card h
      have h1 := Multiset.card_pos.2 (ne a (by simp))
      have h2 := Multiset.card_pos.2 (ne c (by simp))
      simp only [Multiset.cons_bind, Multiset.card_add, Multiset.card_singleton] at this
      omega
variable {K M : Fld} [NumberField K] [NumberField M]
lemma par_dim {n : ℕ} (π : Cusp K (Fin n)) (w) : SymmetricPowerDeduction.Loc.parameterDim (l := WeilDeligneTheory.locR) (π.parR w) = n :=
  AutomorphicRepresentationsGL.parR_dim (((LocalHarmonicAnalysis.locAll.2.1 K n π).1 w).1 _ |>.2 rfl)
lemma sat_card {n : ℕ} (π : Cusp K (Fin n)) (v) (s : (π.loc v).Sph) : (RamanujanSelberg.satR π v).card = n := by
  obtain ⟨-, -, a, b⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, h⟩ := a.1 s
  simp [b α h]
theorem form (U : RamanujanSelberg.UnramifiedParameterSatakeMatch) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (cm : CM K M) [Algebra K M] (inc : RamanujanSelberg.Inc K M) (χ : Cusp M (Fin 1))
    (u : χ.Unitary) (hw : ∀ w, χ.parC w = {(1, 0)} ∨ χ.parC w = {(-1, 0)}) (sp : ∀ w, (χ.loc w).Sph) :
    ∃ π : Cusp K (Fin 2), QuaternionJacquetLanglands.IsWeightTwo π ∧ ∀ v, (π.loc v).Sph ∧ RamanujanSelberg.satR π v =
      ∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl M | w.under (𝓞 K) = v}, (RamanujanSelberg.satR χ w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 K))) := by
  have := cm.tr.2
  have hM := isCMField_quadraticExtension cm
  let c : UC M := ⟨⟨1, χ⟩, one_pos, u⟩
  obtain ⟨S, hS, hR⟩ := C.firstClauseCM K M cm.le hM c
  have re : ∀ v, (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re v = {(.inr (1, 0), 0)} := fun v => by
    obtain ⟨w, e⟩ := over_inf cm v.1
    have : IsEmpty (RP M) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
    rw [hR.2 v, e, Finset.sum_singleton, Finset.sum_of_isEmpty, zero_add]
    show AutomorphicRepresentationsGL.weilInductionComplexReal (χ.parC w) = _
    rcases hw w with h | h <;> simp [h, AutomorphicRepresentationsGL.weilInductionComplexReal, SymmetricPowerDeduction.RI.D]
  obtain ⟨v₀⟩ : Nonempty (RP K) := ⟨⟨Classical.choice inferInstance, IsTotallyReal.isReal _⟩⟩
  obtain ⟨⟨⟨⟨n, π⟩, hn, uπ⟩, x⟩, rfl⟩ := bind_one (re v₀) fun p _ e => by
    have := par_dim p.1.1.2 v₀
    rw [show p.1.1.2.parR v₀ = 0 from Multiset.map_eq_zero.1 e] at this
    exact p.1.2.1.ne this
  obtain rfl : x = 0 := hS _ (Multiset.mem_singleton_self _)
  have re' : ∀ v, π.parR v = {(.inr (1, 0), 0)} := fun v => by simpa [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters] using re v
  obtain rfl : 2 = n := by have := par_dim π v₀; rwa [re'] at this
  refine ⟨π, ⟨uπ, re'⟩, fun v => ?_⟩
  obtain ⟨u1, u2⟩ := RamanujanSelberg.unramifiedParameterInduction_holds K M cm.le inc (TotallyRealAndCMFunctoriality.cuspidalLocalParameters c).fin v fun w _ => ⟨ram_one cm inc w, (U M c w).1.1 (sp w)⟩
  have e := hR.1 v
  have t := (RamanujanSelberg.parS U K _).1 v (e ▸ u1)
  rw [e, u2] at t
  refine ⟨t.1 _ (Multiset.mem_singleton_self _), ?_⟩
  have t2 := t.2
  simp only [Multiset.singleton_bind, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id'] at t2
  refine t2.symm.trans (finsum_mem_congr rfl fun w _ => ?_)
  rw [(U M c w).2 (sp w)]
lemma nthRoots_one_eq_singleton (b : ℂ) : nthRoots 1 b = {b} := by rw [nthRoots, pow_one, roots_X_sub_C]
lemma exists_nthRoots_two_eq_pair (b : ℂ) : ∃ r, r * r = b ∧ nthRoots 2 b = {r, -r} := by
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b two_pos
  refine ⟨r, (sq r).symm, ?_⟩
  rw [nthRoots, show (X ^ 2 - C (r ^ 2) : ℂ[X]) = (X - C r) * (X - C (-r)) by simp; ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {θ : G → (Ol l)ˣ} {σ : Fin 2 → G} {T : Rep 2 (Ol l)} {P : Ideal Zb} {φ : G}
lemma chi_val {χ : Cusp M (Fin 1)} (hP : P.IsMaximal) (s : Sph χ P) (f : UnramifiedWithFrobeniusCharpoly ι M P (c1 θ) (hp2 χ P hP))
    (h : IsFrob M P φ) : ∃ b, RamanujanSelberg.satR χ (pl M P hP) = {b} ∧ ι ((θ φ⁻¹ : Ol l) : Ql l) = (√(qq M P) : ℝ) * b := by
  obtain ⟨b, e⟩ := Multiset.card_eq_one.1 (sat_card χ _ s.2)
  refine ⟨b, e, ?_⟩
  have := congrArg (coeff · 0) (f.2 φ h)
  rw [hp2, show AutomorphicTensorProduct.sat (χ.loc (pt M P hP).v) = {b} from e] at this
  simpa [Matrix.charpoly, Matrix.det_unique, PolarisedDeformation.hf.c1_gen] using this
lemma ind_val (D : DihedralInducedData K M θ σ T) {g : G} (hg : g ∈ Gal K) (i j) : (gen T g).val i j =
    if (g ∈ Gal M ↔ i = j) then ((θ ((σ i)⁻¹ * g * σ j) : Ol l) : Ql l) else 0 := by
  refine (congrArg Subtype.val (D.ind g hg i j)).trans ?_
  rw [ent_iff D.cm D.cos.1 D.cos.2 hg]
  split_ifs <;> rfl
omit [Fact l.Prime] in
lemma l_smul (hl : (l : Zb) ∉ P) (g : G) : (l : Zb) ∉ g • P := fun m => hl (by
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 m
  rwa [← MulSemiringAction.toRingHom_apply, map_natCast] at this)
lemma unram (D : DihedralInducedData K M θ σ T) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) : Unram K P T := fun g hg => by
  have m := D.cm.unr P hP hg
  refine Units.ext (Matrix.ext fun i j => (D.ind g hg.2 i j).trans ?_)
  rw [ent_iff D.cm D.cos.1 D.cos.2 hg.2]
  by_cases e : i = j
  · subst e
    rw [D.unr _ (LocalLiftingRing.smul_max (σ i)⁻¹ hP) (l_smul hl _) _ ⟨fun a => ?_, (conj_mem_gal_iff D.cm (D.cos.1 i) hg.2).2 m⟩]
    · simp [m]
    · have := Ideal.smul_mem_pointwise_smul_iff (a := (σ i)⁻¹) |>.2 (hg.1 (σ i • a))
      simpa [mul_smul, smul_sub] using this
  · simp [m, e]
end TotallyRealModularity.Se
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl CP RP Cusp UC Hecke)
open PolarisedDeformation (pt CM Sph UnramifiedWithFrobeniusCharpoly c1)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.Se
variable {K M : Fld} [NumberField K] [NumberField M]
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {θ : G → (Ol l)ˣ} {σ : Fin 2 → G} {T : Rep 2 (Ol l)} {P : Ideal Zb} {φ : G}
lemma charpoly_two_eq_of_trace_det (ι : Ql l ≃+* ℂ) (A : Matrix (Fin 2) (Fin 2) (Ql l)) {q : ℕ} {a b : ℂ}
    (t : ι (A 0 0) + ι (A 1 1) = (√q : ℝ) * a + (√q : ℝ) * b)
    (d : ι (A 0 0) * ι (A 1 1) - ι (A 0 1) * ι (A 1 0) = ((√q : ℝ) * a) * ((√q : ℝ) * b)) :
    A.charpoly.map ι.toRingHom = hs q {a, b} := by
  have t' : ι.toRingHom A.trace = _ := (by simp [Matrix.trace_fin_two] : _ = _).trans t
  have d' : ι.toRingHom A.det = _ := (by simp [Matrix.det_fin_two] : _ = _).trans d
  rw [Matrix.charpoly_fin_two, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
    map_C, map_C, t', d', hs, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
    Multiset.prod_singleton, C_add, C_mul (a := (√q : ℝ) * a)]
  ring
theorem frob (D : DihedralInducedData K M θ σ T) [Algebra K M] (inc : RamanujanSelberg.Inc K M) {χ : Cusp M (Fin 1)}
    (hχ : ∀ P hP, Sph χ P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι M P (c1 θ) (hp2 χ P hP))) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (h : IsFrob K P φ) : (gen T φ⁻¹).val.charpoly.map ι.toRingHom = hs (qq K P)
      (∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl M | w.under (𝓞 K) = pl K P hP}, (RamanujanSelberg.satR χ w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 K)))) := by
  have cm := D.cm
  obtain ⟨h1, h2⟩ := D.cos
  have mx := fun j => LocalLiftingRing.smul_max (σ j)⁻¹ hP
  have fr := fun j => ClassFieldsTheory.A.frob_conj h (h1 j)
  have q : ∀ j, qq K ((σ j)⁻¹ • P) = qq K P := fun j => by
    rw [qq, qq, ← Same.under ⟨_, inv_mem (h1 j), rfl⟩]
  have cv := fun j {ψ} (hψ : IsFrob M ((σ j)⁻¹ • P) ψ) =>
    chi_val (mx j) (hχ _ (mx j)).1 ((hχ _ (mx j)).2 (l_smul hl _)) hψ
  have v := ind_val D (inv_mem h.1)
  rw [over_fin cm inc h1 h2 hP]
  by_cases m : φ ∈ Gal M
  · have s := fun j => frob_spl cm (mx j) (fr j) ((conj_mem_gal_iff cm (h1 j) h.1).2 m)
    choose b e1 e2 using fun j => cv j (s j).2
    have e3 : ∀ j, ι ((gen T φ⁻¹).val j j) = (√(qq K P) : ℝ) * b j := fun j => by
      have := e2 j
      rw [(s j).1, q, pow_one] at this
      simpa [v, m, mul_assoc] using this
    rw [finsum_mem_pair fun e => (same_iff cm h1 h2 hP h).1 ((place_eq_iff_same _ _).1 e) m, inertiaDeg_eq_of_residueCard_eq_pow cm inc _ (s 0).1,
      inertiaDeg_eq_of_residueCard_eq_pow cm inc _ (s 1).1, e1, e1, Multiset.singleton_bind, Multiset.singleton_bind, nthRoots_one_eq_singleton, nthRoots_one_eq_singleton]
    exact charpoly_two_eq_of_trace_det ι _ (by rw [e3, e3]) (by rw [e3, e3, v 0 1]; simp [m])
  · have s := frob_in cm (mx 0) (fr 0) (mt (conj_mem_gal_iff cm (h1 0) h.1).1 m)
    obtain ⟨b, e1, e2⟩ := cv 0 s.2
    obtain ⟨r, rfl, er⟩ := exists_nthRoots_two_eq_pair b
    rw [← (place_eq_iff_same (mx 0) (mx 1)).2 ((same_iff cm h1 h2 hP h).2 m), Set.pair_eq_singleton, finsum_mem_singleton,
      inertiaDeg_eq_of_residueCard_eq_pow cm inc _ s.1, e1, Multiset.singleton_bind, er]
    refine charpoly_two_eq_of_trace_det ι _ (by simp [v, m]) ?_
    have a := fun i j (n : i ≠ j) => (ent_iff cm h1 h2 (inv_mem h.1) i j).2 (by simp [m, n])
    rw [show ((σ 0)⁻¹ * φ * σ 0 * ((σ 0)⁻¹ * φ * σ 0))⁻¹ = ((σ 0)⁻¹ * φ⁻¹ * σ 1) * ((σ 1)⁻¹ * φ⁻¹ * σ 0) by group,
      PolarisedDeformation.hf.c1_hom D.rep _ (a 0 1 (by decide)) _ (a 1 0 (by decide)), s.1, q, Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _)] at e2
    have sq : ((√(qq K P) : ℝ) : ℂ) * (√(qq K P) : ℝ) = qq K P := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
    simp only [v, inv_mem_iff, m, false_iff, not_true, if_false, map_zero, zero_ne_one, one_ne_zero, if_true]
    simp only [Units.val_mul, MulMemClass.coe_mul, map_mul, Complex.ofReal_natCast] at e2
    linear_combination -e2 + r * r * sq
lemma prod_one (D : DihedralInducedData K M θ σ T) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (h : IsFrob K P φ) {s : Multiset ℂ}
    (c : s.card = 2) (e : (gen T φ⁻¹).val.charpoly.map ι.toRingHom = hs (qq K P) s) : s.prod = 1 := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 c
  have d := D.det _ (inv_mem h.1)
  have e1 := LocalLiftingRing.B.eps_mul (l := l) φ φ⁻¹
  rw [mul_inv_cancel, LocalLiftingRing.B.eps_one, LocalLiftingRing.B.eps_frob hP hl h] at e1
  have d' : (gen T φ⁻¹).val.det = qq K P := by linear_combination (qq K P : Ql l) * d + (gen T φ⁻¹).val.det * e1
  have := congrArg (coeff · 0) e
  have sq : ((√(qq K P) : ℝ) : ℂ) * (√(qq K P) : ℝ) = qq K P := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have q0 : (qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
  simp [Matrix.charpoly_fin_two, d', hs] at this
  refine mul_left_cancel₀ q0 ?_
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination -this - a * b * sq
lemma ae_off (K : Fld) [NumberField K] (l : ℕ) [Fact l.Prime] : ∀ᶠ v : AutomorphicTensorProduct.Pl K in cofinite, (l : Zb) ∉ (WeilDeligneTheory.ptV K v).P := by
  have n : Ideal.span {(l : 𝓞 K)} ≠ 0 := by simpa using (Fact.out : l.Prime).ne_zero
  refine (Ideal.finite_factors n).subset fun v hv => Ideal.dvd_span_singleton.2 ?_
  rw [← show (WeilDeligneTheory.ptV K v).P.under (𝓞 K) = v.asIdeal from (WeilDeligneTheory.ptV K v).ov, Ideal.under, Ideal.mem_comap, map_natCast]
  simpa using hv
theorem seed_of (U : RamanujanSelberg.UnramifiedParameterSatakeMatch) : SeedOf := fun C cc ch l _ K M _ ι θ σ T D => by
  have : NumberField M := { to_finiteDimensional := D.cm.fd }
  let _ := (incl D.cm.le).toAlgebra
  have inc : RamanujanSelberg.Inc K M := fun _ => rfl
  obtain ⟨χ, u, hw, hχ⟩ := ch l K M ι θ σ T D
  have e : ∀ (k : Fld) [NumberField k] (w : AutomorphicTensorProduct.Pl k), pl k _ (WeilDeligneTheory.ptV k w).max = w := fun k _ w =>
    IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV k w).ov
  obtain ⟨π, w2, hπ⟩ := form U C D.cm inc χ u hw fun w => e M w ▸ (hχ _ (WeilDeligneTheory.ptV M w).max).1.2
  have f : ∀ P hP φ, (l : Zb) ∉ P → IsFrob K P φ → (gen T φ⁻¹).val.charpoly.map ι.toRingHom =
      hs (qq K P) (RamanujanSelberg.satR π (pl K P hP)) := fun P hP φ hl h => (hπ _).2 ▸ frob D inc hχ hP hl h
  refine ⟨π, ⟨w2, cc K 2 π two_pos w2.1 ((ae_off K l).mono fun v hl => ?_)⟩,
    fun P hP => ⟨⟨hP, (hπ _).1⟩, fun hl => ⟨unram D hP hl, fun φ h => f P hP φ hl h⟩⟩⟩
  have hP := (WeilDeligneTheory.ptV K v).max
  obtain ⟨φ, h⟩ := WeilDeligneTheory.ex_frob K (WeilDeligneTheory.ptV K v).P
  exact prod_one D hP hl h (sat_card π v (hπ v).1) (e K v ▸ f _ hP φ hl h)
end TotallyRealModularity.Se
end
end
