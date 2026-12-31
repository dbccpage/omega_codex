import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
section
open NumberField CharactersWithLocalConditions IsDedekindDomain
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank
open AutomorphicRepresentationsGL AutomorphicTensorProduct
theorem bind_eq_attach_bind {α β : Type} (A : Multiset α) (F : α → Multiset β) : A.bind F = A.attach.bind fun x => F x.1 := by
  conv_lhs => rw [← Multiset.attach_map_val A]
  simp [Multiset.bind]
theorem rank_of_sat {K : Type} [Field K] [NumberField K] {S : RamanujanSelberg.RealIsobaricSum K} {v a} (h : S.HasIsobaricSatakeParameters v a) : S.rank = Multiset.card a := by
  obtain ⟨b, hb, rfl⟩ := h
  show _ = Multiset.cardHom _
  rw [map_sum Multiset.cardHom]
  exact Finset.sum_congr rfl fun i _ => by simpa using (hb i).1.symm
theorem trans {K : Type} [Field K] [NumberField K] {k : Fld} [NumberField k] (σ : K ≃+* k) (A : Isob k) (hU : AutomorphicTensorProduct.Unit A) :
    ∃ pl : HeightOneSpectrum (𝓞 k) ≃ HeightOneSpectrum (𝓞 K),
      (∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* k) x ∈ v.asIdeal) ∧
      ∃ S : RamanujanSelberg.RealIsobaricSum K, S.Unitary ∧ (∀ u, SphI A u → S.HasIsobaricSatakeParameters (pl u) (satI A u)) ∧
        ∀ τ : k →+* ℂ, S.HasIsobaricInfinitesimalCharacter (τ.comp (σ : K →+* k)) (BaseChangeAndInduction.isobaricInfinitesimalCharacter A τ) := by
  obtain ⟨pl, hpl, hT⟩ := RamanujanSelberg.tr K k σ
  choose T _ h2 h3 using hT
  let u : {π // π ∈ A} → UC k := fun π => ⟨π.1.1, π.1.2, hU π.1 π.2⟩
  let R : RamanujanSelberg.IsobaricMultiset K := A.attach.map fun π => (T (u π), (0 : ℝ))
  obtain ⟨S, s1, s2, s3⟩ := RamanujanSelberg.upS RamanujanSelberg.up K R
  refine ⟨pl, hpl, S, s1 fun p hp => ?_, fun v hv => s2 _ _ ⟨fun p hp => ?_, ?_⟩, fun τ => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hp; rfl
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hp
    exact ((h3 (u x) v).1).2 (hv x.1 x.2)
  · rw [satI, bind_eq_attach_bind, Multiset.bind_map]
    refine Multiset.bind_congr fun x _ => ?_
    simp only [neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    exact (((h3 (u x) v).2.1) (hv x.1 x.2)).symm
  · have := s3 (τ.comp (σ : K →+* k))
    convert this using 1
    rw [BaseChangeAndInduction.isobaricInfinitesimalCharacter, bind_eq_attach_bind, RamanujanSelberg.isobaricInfChar, Multiset.bind_map]
    refine Multiset.bind_congr fun x _ => ?_
    simp only [Complex.ofReal_zero, add_zero, Multiset.map_id']
    exact (h2 (u x) τ).symm
end EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank
end
end
section
open NumberField CharactersWithLocalConditions IsDedekindDomain
open scoped Classical
noncomputable section
namespace EllipticTateModule
theorem mainCM_of (hA : EllipticTateModule.UnitaryHeckeCharacterCM.T.CMAssemblyOverSubfield) (hB : EllipticTateModule.UnitaryHeckeCharacterCM.T.CMTransportToSubfield) (hE : EllipticTateModule.UnitaryHeckeCharacterCM.T.PartialLFunctionEntire) (hBr : EllipticTateModule.T.MinimalModelComparison) (hG : EllipticTateModule.T.GoodReductionBasics) :
    EllipticTateModule.CMEllipticCurveModularHasseWeil := by
  intro K _ _ W _ hCM
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  obtain ⟨k, _, σ, f, hO, hR, hn⟩ := hB K W hΔ hCM
  obtain ⟨A, hU, hr, hi, hg⟩ := hA k _ f hO hR hn
  obtain ⟨pl, hpl, S, hSU, hSS, hSI⟩ := UnitaryHeckeCharacterCM.CMInductionSatakeRank.trans σ A hU
  have key := fun (v : HeightOneSpectrum (𝓞 K)) (hv : TotallyRealModularity.Good W v) => UnitaryHeckeCharacterCM.CMInductionSatakeRank.place_data hBr hG W hΔ σ hg
    (u := pl.symm v) (v := v) (fun x => by simpa using hpl (pl.symm v) x) hv
  have : Infinite (HeightOneSpectrum (𝓞 K)) := CyclicBaseChange.TemperedSystemBasics.infinite_finitePlaces₂
  obtain ⟨v0, h0⟩ := ((TotallyRealModularity.gm K W).2).exists
  refine ⟨⟨S, ?_, hSU, fun τ => ?_, fun v hv => ?_⟩, TotallyRealModularity.hw2 TotallyRealModularity.gm K W (fun v hv => (key v hv).2.2.1) ?_⟩
  · obtain ⟨s, ⟨α, β, e, -⟩, -⟩ := key v0 h0
    have := UnitaryHeckeCharacterCM.CMInductionSatakeRank.rank_of_sat (hSS _ s)
    rw [e] at this
    simpa using this
  · have := hSI (τ.comp (σ.symm : k →+* K))
    rw [hi, RingHom.comp_assoc] at this
    simpa using this
  · obtain ⟨s, ⟨α, β, e, ab, tr⟩, -⟩ := key v hv
    refine ⟨α, β, ?_, ab, tr⟩
    have := hSS _ s
    rwa [e, pl.apply_symm_apply] at this
  · intro Sf hSf
    have mem : ∀ u, u ∈ Sf.image pl.symm ↔ pl u ∈ Sf := fun u => by
      simp only [Finset.mem_image]
      exact ⟨by rintro ⟨a, h, rfl⟩; simpa using h, fun h => ⟨_, h, by simp⟩⟩
    have gd : ∀ u, u ∉ Sf.image pl.symm → TotallyRealModularity.Good W (pl u) := fun u hu => hSf _ fun h => hu ((mem u).2 h)
    obtain ⟨L, hL, hP⟩ := hE k A (Sf.image pl.symm) hU (UnitaryHeckeCharacterCM.CMInductionSatakeRank.no_abs hi) (fun u hu => by
      simpa using (key (pl u) (gd u hu)).1)
    refine ⟨L, hL, fun s hs => ?_⟩
    refine ((pl.subtypeEquiv fun u => not_congr (mem u)).hasProd_iff).1 ?_
    convert hP s hs using 2 with u
    obtain ⟨-, ⟨α, β, e, ab, tr⟩, -, hq⟩ := key (pl u.1) (gd u.1 u.2)
    rw [pl.symm_apply_apply] at e hq
    have q0 : 0 < TotallyRealModularity.q (pl u.1) := Nat.pos_of_ne_zero fun h => (pl u.1).ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    show (1 - TotallyRealModularity.a W (pl u.1) * (TotallyRealModularity.q (pl u.1) : ℂ) ^ (-s) + (TotallyRealModularity.q (pl u.1) : ℂ) ^ (1 - 2 * s))⁻¹ = _
    rw [e, hq, UnitaryHeckeCharacterCM.CMInductionSatakeRank.euler q0 ab tr s]
end EllipticTateModule
end
end
section
open NumberField Filter CharactersWithLocalConditions InfinitePlace
open ComplexEmbedding (conjugate)
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
open AutomorphicRepresentationsGL AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η₀ : Hecke k}
abbrev bel (h : k ≤ k') (τ : k' →+* ℂ) : k →+* ℂ := τ.comp (incl h)
def GammaShiftMultiset (l : (k →+* ℂ) → ℤ) (c : (k →+* ℂ) → ℂ) (ψ : k →+* ℂ) : Multiset ℂ :=
  {c ψ + ((1 + l ψ).natAbs : ℂ) / 2, c ψ + ((l ψ - 1).natAbs : ℂ) / 2}
theorem quadratic_embedding_fiber_eq_pair (C : CycExt k k' 2 s σ η₀) (ψ : k →+* ℂ) : ∃ τ₁ τ₂, τ₁ ≠ τ₂ ∧ bel C.le τ₁ = ψ ∧ bel C.le τ₂ = ψ ∧
    (Finset.univ.filter fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = ψ) = {τ₁, τ₂} := by
  obtain ⟨τ₁, τ₂, hn, hf⟩ := Finset.card_eq_two.1 (SolubleTowers.In.card_fib C Nat.prime_two ψ)
  have h1 : τ₁ ∈ ({τ₁, τ₂} : Finset (k' →+* ℂ)) := by simp
  have h2 : τ₂ ∈ ({τ₁, τ₂} : Finset (k' →+* ℂ)) := by simp
  rw [← hf] at h1 h2
  exact ⟨τ₁, τ₂, hn, (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2, hf⟩
theorem sum_G (C : CycExt k k' 2 s σ η₀) (e : (k' →+* ℂ) → ℤ) (he : ∀ τ, e τ = 1 ∨ e τ = -1)
    (he2 : ∀ τ τ', τ ≠ τ' → bel C.le τ = bel C.le τ' → e τ' = -e τ) (l : (k →+* ℂ) → ℤ) (c : (k →+* ℂ) → ℂ) :
    ∑ τ, ({yv (e τ + l (bel C.le τ), c (bel C.le τ))} : Multiset ℂ) = ∑ ψ, GammaShiftMultiset l c ψ := by
  rw [← Finset.sum_fiberwise Finset.univ (bel C.le) _]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  obtain ⟨τ₁, τ₂, hn, m1, m2, hf⟩ := quadratic_embedding_fiber_eq_pair C ψ
  have e2 := he2 τ₁ τ₂ hn (m1.trans m2.symm)
  rw [hf, Finset.sum_pair hn, m1, m2, e2]
  rcases he τ₁ with e1 | e1 <;> rw [e1]
  · show _ = (_ ::ₘ {_})
    rw [Multiset.singleton_add]
    simp only [yv, show (-1 : ℤ) + l ψ = l ψ - 1 by ring]
  · rw [GammaShiftMultiset, Multiset.pair_comm, neg_neg, Multiset.insert_eq_cons, Multiset.singleton_add]
    simp only [yv, show (-1 : ℤ) + l ψ = l ψ - 1 by ring]
omit [NumberField k] [NumberField k'] in
theorem same_of_comp {h : k ≤ k'} {τ τ' : k' →+* ℂ} (e : bel h τ = bel h τ') (x : k') (hx : (x : Qb) ∈ k) : τ x = τ' x :=
  RingHom.congr_fun e ⟨x, hx⟩
theorem other (C : CycExt k k' 2 s σ η₀) (τ : k' →+* ℂ) : ∃ τ', τ ≠ τ' ∧ bel C.le τ = bel C.le τ' := by
  obtain ⟨τ₁, τ₂, hn, m1, m2, hf⟩ := quadratic_embedding_fiber_eq_pair C (bel C.le τ)
  have m : τ ∈ (Finset.univ.filter fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = bel C.le τ) := by simp
  rw [hf] at m
  rcases Finset.mem_insert.1 m with rfl | m
  · exact ⟨τ₂, hn, m2.symm⟩
  · obtain rfl := Finset.mem_singleton.1 m
    exact ⟨τ₁, hn.symm, m1.symm⟩
theorem wt_one (hS : T.HeckeWeightConjSumConstant) [IsTotallyComplex k'] (C : CycExt k k' 2 s σ η₀) {η : Hecke k'} {a : (k' →+* ℂ) → ℤ} (hA : LocalCoefficients.Alg η a)
    (hy : ∀ τ τ' : k' →+* ℂ, (∀ x : k', (x : Qb) ∈ k → τ x = τ' x) → τ ≠ τ' → a τ' = 1 - a τ) (τ : k' →+* ℂ) :
    a τ + a (conjugation₂ τ) = 1 := by
  obtain ⟨c, hc⟩ := hS k' η a hA
  obtain ⟨τ', hn, e⟩ := other C τ
  have e1 := hy τ τ' (same_of_comp e) hn
  have e' : bel C.le (conjugation₂ τ) = bel C.le (conjugation₂ τ') := congrArg (fun f => (starRingEnd ℂ).comp f) e
  have e2 := hy (conjugation₂ τ) (conjugation₂ τ') (same_of_comp e') fun h => hn (by rw [← embeddingConj_embeddingConj τ, h, embeddingConj_embeddingConj])
  have c1 := hc τ
  have c2 := hc τ'
  omega
theorem abs_re_parE_lt_half (I : AutomorphicRepresentationsGL.T.LocInf) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) {K : Fld} [NumberField K] (π : CF K) (u : π.f.Unitary) (ψ : K →+* ℂ) :
    ∀ y ∈ π.f.parameterAtEmbedding ψ, |y.2.re| < 1 / 2 := fun y hy => by
  unfold Cusp.parameterAtEmbedding at hy
  split_ifs at hy with h1 h2
  · obtain ⟨a, ha, hy⟩ := Multiset.mem_bind.1 hy
    have b := (MS K _ π.f π.2 u).1 ⟨_, h1⟩ _ ((((I K _ π.f).1 ⟨_, h1⟩).1 _).2 rfl) a ha
    obtain ⟨c, x⟩ := a
    rcases c with c | c
    · simp at hy; subst hy; simpa using b
    · simp at hy; rcases hy with rfl | rfl <;> simpa using b
  · exact abs_re_complexParam_lt_half_of_unitary I MS π u _ y hy
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact abs_re_complexParam_lt_half_of_unitary I MS π u _ z hz
end EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
end
end
section
open NumberField Filter CharactersWithLocalConditions InfinitePlace
open ComplexEmbedding (conjugate)
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
open AutomorphicRepresentationsGL AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η₀ : Hecke k}
theorem abs_re_Xpc_lt_half {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (χ : Cusp K (Fin 1))
    (hχ : ∀ w, ∀ c ∈ χ.parC w, c.2.re = 0) (hπ : ∀ w, ∀ y ∈ π.parC w, |y.2.re| < 1 / 2) :
    ∀ x ∈ Xpc π χ, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, hx⟩ := Multiset.mem_bind.1 hw
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  simpa [hχ w c hc] using hπ w y hy
theorem parE_heckeCharCompNorm (I : AutomorphicRepresentationsGL.T.LocInf) (h : k ≤ k') (ν : Hecke k) (τ : k' →+* ℂ) :
    (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ν).cusp.parameterAtEmbedding τ = ν.cusp.parameterAtEmbedding (bel h τ) := by
  let _ := (incl h).toAlgebra
  exact Hecke.hecke_norm_embeddingParam I ν τ
theorem lhs (I : AutomorphicRepresentationsGL.T.LocInf) [IsTotallyComplex k'] (C : CycExt k k' 2 s σ η₀) (b : CF k') (e : (k' →+* ℂ) → ℤ)
    (hb : ∀ τ, b.f.parameterAtEmbedding τ = {(e τ, 0)}) (he : ∀ τ, e τ = 1 ∨ e τ = -1)
    (he2 : ∀ τ τ', τ ≠ τ' → bel C.le τ = bel C.le τ' → e τ' = -e τ) (μ μ' : Hecke k)
    (l : (k →+* ℂ) → ℤ) (c : (k →+* ℂ) → ℂ) (hμ : ∀ ψ, μ.cusp.parameterAtEmbedding ψ = {(l ψ, c ψ)})
    (hμ' : ∀ ψ, μ'.cusp.parameterAtEmbedding ψ = μ.cusp.parameterAtEmbedding ψ) :
    (Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ).cusp + Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ').cusp).map yv = ∑ ψ, GammaShiftMultiset l c ψ := by
  have hx : Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ').cusp = Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ).cusp := by
    unfold Xpc
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← embeddingParam_embedding₂ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ').cusp, ← embeddingParam_embedding₂ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ).cusp, parE_heckeCharCompNorm I, parE_heckeCharCompNorm I, hμ']
  rw [hx, map_yv_Xpc_add_Xpc_eq_map_yv_Yt, ArchimedeanTwistCharacters, map_sum', ← sum_G C e he he2 l c]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hb, parE_heckeCharCompNorm I, hμ]
  simp
theorem rhs (A : Isob k) (μ : Hecke k) (l : (k →+* ℂ) → ℤ) (c : (k →+* ℂ) → ℂ) (hμ : ∀ ψ, μ.cusp.parameterAtEmbedding ψ = {(l ψ, c ψ)}) :
    (A.bind fun b => ArchimedeanTwistCharacters b.f μ.cusp).map yv = ∑ ψ, (pE A ψ).map fun x => x.2 + c ψ + ((x.1 + l ψ).natAbs : ℂ) / 2 := by
  unfold ArchimedeanTwistCharacters
  rw [bind_sum, map_sum']
  refine Finset.sum_congr rfl fun ψ _ => ?_
  simp only [hμ, Multiset.map_singleton, Multiset.bind_singleton, pE, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  rfl
theorem core_id (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (hR : T.SignTwistGammaProduct) [IsTotallyComplex k']
    (C : CycExt k k' 2 s σ η₀) {η : Hecke k'} {A : Isob k} {a : (k' →+* ℂ) → ℤ} (hA : LocalCoefficients.Alg η a) (hp : ∀ τ, a τ + a (conjugation₂ τ) = 1)
    (h01 : ∀ τ, a τ = 0 ∨ a τ = 1)
    (hy : ∀ τ τ' : k' →+* ℂ, (∀ x : k', (x : Qb) ∈ k → τ x = τ' x) → τ ≠ τ' → a τ' = 1 - a τ) (uA : AutomorphicTensorProduct.Unit A)
    (hW : IsWeakAutomorphicInduction C.le {cf (hf η).cusp one_pos} A) (μ μ' : Hecke k) (u : UH μ) (u' : UH μ')
    (l : (k →+* ℂ) → ℤ) (c : (k →+* ℂ) → ℂ) (hc : ∀ ψ, (c ψ).re = 0) (hμ : ∀ ψ, μ.cusp.parameterAtEmbedding ψ = {(l ψ, c ψ)})
    (hμ' : ∀ ψ, μ'.cusp.parameterAtEmbedding ψ = μ.cusp.parameterAtEmbedding ψ) (hs : ∀ w, (μ.re w (-1) : ℂ) = -(μ'.re w (-1) : ℂ)) :
    ∑ ψ, (pE A ψ).map (fun x => x.2 + c ψ + ((x.1 + l ψ).natAbs : ℂ) / 2) = ∑ ψ, GammaShiftMultiset l c ψ := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  have uH : (hf η).cusp.Unitary := Hecke.unitary_of _ (TotallyRealModularity.Ch.hf_norm hA hp)
  have uA' : AutomorphicTensorProduct.Unit {cf (hf η).cusp one_pos} := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact uH
  obtain ⟨C₀, hC₀, E⟩ := gamma_identity_sign_twists LG gl FE G hR C.le uA' uA hW μ μ' u u' hμ' hs
  have nmc : ∀ (ν : Hecke k), (∀ ψ, ν.cusp.parameterAtEmbedding ψ = {(l ψ, c ψ)}) → ∀ w, ∀ x ∈ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le ν).cusp.parC w, x.2.re = 0 := fun ν hν w x hx => by
    rw [← embeddingParam_embedding₂, parE_heckeCharCompNorm I, hν, Multiset.mem_singleton] at hx
    rw [hx]; exact hc _
  have msb : ∀ b : CF k', b.f.Unitary → ∀ w, ∀ y ∈ b.f.parC w, |y.2.re| < 1 / 2 := fun b ub w => abs_re_complexParam_lt_half_of_unitary I MS b ub w
  have cr := core (fun x hx => by
      rw [Multiset.singleton_bind] at hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact abs_re_Xpc_lt_half _ _ (nmc μ hμ) (msb _ uH) x hx
      · exact abs_re_Xpc_lt_half _ _ (nmc μ' fun ψ => (hμ' ψ).trans (hμ ψ)) (msb _ uH) x hx)
    (fun x hx => by
      obtain ⟨b, hb, hx⟩ := Multiset.mem_bind.1 hx
      obtain ⟨ψ, -, hx⟩ := Multiset.mem_sum.1 hx
      obtain ⟨y, hy', hx⟩ := Multiset.mem_bind.1 hx
      rw [hμ, Multiset.map_singleton, Multiset.mem_singleton] at hx
      subst hx
      simpa [hc ψ] using abs_re_parE_lt_half I MS b (uA b hb) ψ y hy') hC₀ E
  rw [Multiset.singleton_bind, rhs A μ l c hμ] at cr
  rw [← cr]
  have pH : ∀ τ, (cf (hf η).cusp one_pos).f.parameterAtEmbedding τ = {(a (conjugation₂ τ) - a τ, 0)} := fun τ =>
    Hecke.embeddingParam_cusp_eq I (hf η) τ _ 0 (TotallyRealModularity.Ch.hf_apply_iE hA hp τ)
  refine lhs I C (cf (hf η).cusp one_pos) (fun τ => a (conjugation₂ τ) - a τ) pH (fun τ => ?_) (fun τ τ' hn e => ?_) μ μ' l c hμ hμ'
  · have := hp τ
    rcases h01 τ with e | e <;> simp only [e] <;> omega
  · have e1 := hy τ τ' (same_of_comp e) hn
    have e' : bel C.le (conjugation₂ τ) = bel C.le (conjugation₂ τ') := congrArg (fun f => (starRingEnd ℂ).comp f) e
    have e2 := hy (conjugation₂ τ) (conjugation₂ τ') (same_of_comp e') fun h => hn (by rw [← embeddingConj_embeddingConj τ, h, embeddingConj_embeddingConj])
    omega
end EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
end
end
section
open NumberField Filter CharactersWithLocalConditions InfinitePlace
open ComplexEmbedding (conjugate)
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
open AutomorphicRepresentationsGL AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar
theorem abs_add_sub_lt_iff_of_separated {V : Type} {t : V → ℝ} {v₀ : V} {R : ℝ} (ht : ∀ v, v ≠ v₀ → 2 * R + 2 ≤ |t v - t v₀|) {d : ℝ} (hd : |d| < R) (v : V) :
    |d + t v - t v₀| < R ↔ v = v₀ := by
  constructor
  · intro h
    by_contra hv
    have h1 := ht v hv
    have a := abs_lt.1 h
    have b := abs_lt.1 hd
    have : |t v - t v₀| < 2 * R := abs_lt.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    linarith
  · rintro rfl; simpa using hd
theorem pair_eq {a b c d : ℂ} (h1 : a = c) (h2 : b = d) : ({a, b} : Multiset ℂ) = {c, d} := by rw [h1, h2]
theorem cl1 (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (hM : T.OppositeSignHeckeCharsExist) (hR : T.SignTwistGammaProduct) (hS : T.HeckeWeightConjSumConstant) :
    BaseChangeAndInduction.QuadraticExtensionWithCharacter (fun k k' _ _ _ _ _ C => ∀ (η : Hecke k') (a : (k' →+* ℂ) → ℤ) (A : Isob k),
    LocalCoefficients.Alg η a → (∀ τ, a τ = 0 ∨ a τ = 1) → (∀ τ τ' : k' →+* ℂ, (∀ x : k', (x : Qb) ∈ k → τ x = τ' x) → τ ≠ τ' → a τ' = 1 - a τ) →
    AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.IsWeakAutomorphicInduction C.le {AutomorphicTensorProduct.cf (hf η).cusp one_pos} A → ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) := by
  intro k k' _ _ s σ η₀ C tc η a A hA h01 hy uA hW φ
  haveI := tc
  have I := LocalHarmonicAnalysis.locAll.2.1
  have hp := wt_one hS C hA hy
  obtain ⟨R, R0, hRb⟩ := bd (∑ ψ, pE A ψ)
  have hb : ∀ ψ, ∀ x ∈ pE A ψ, |x.2.im| < R ∧ (x.1.natAbs : ℝ) < R := fun ψ x hx =>
    hRb x (Multiset.mem_sum.2 ⟨ψ, Finset.mem_univ _, hx⟩)
  obtain ⟨μ, μ', l, t, u, u', hpar, hs, hl0, hlφ, ht⟩ := hM k φ (2 * R + 2)
  let c : (k →+* ℂ) → ℂ := fun ψ => (t (InfinitePlace.mk ψ) : ℂ) * Complex.I
  let g : (k →+* ℂ) → Multiset ℂ := fun ψ => (pE A ψ).map fun x => x.2 + c ψ + ((x.1 + l ψ).natAbs : ℂ) / 2
  have E : ∑ ψ, g ψ = ∑ ψ, GammaShiftMultiset l c ψ := core_id LG gl FE G MS hR C hA hp h01 hy uA hW μ μ' u u' l c (fun ψ => by simp [c])
    (fun ψ => (hpar ψ).1) (fun ψ => (hpar ψ).2) hs
  have hF : ∀ ψ, ∀ y ∈ g ψ, (|y.im - t (InfinitePlace.mk φ)| < R ↔ InfinitePlace.mk ψ = InfinitePlace.mk φ) := fun ψ y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    rw [← abs_add_sub_lt_iff_of_separated ht (hb ψ x hx).1 (InfinitePlace.mk ψ)]
    simp [c]
  have hG : ∀ ψ, ∀ y ∈ GammaShiftMultiset l c ψ, (|y.im - t (InfinitePlace.mk φ)| < R ↔ InfinitePlace.mk ψ = InfinitePlace.mk φ) := fun ψ y hy => by
    rw [← abs_add_sub_lt_iff_of_separated ht (d := 0) (by simpa using R0) (InfinitePlace.mk ψ)]
    simp only [GammaShiftMultiset, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [c]
  have S := sep_sum _ _ hF hG E
  rw [fib_mk] at S
  rw [isobaricInfChar_eq_pPart]
  by_cases hr : (InfinitePlace.mk φ).IsReal
  · have hcj : conjugate φ = φ := ComplexEmbedding.isReal_iff.1 (isReal_mk_iff.1 hr)
    rw [hcj, Finset.insert_eq_of_mem (Finset.mem_singleton_self φ), Finset.sum_singleton, Finset.sum_singleton] at S
    have l0 := hl0 φ hr
    have pe : pE A φ = restrictRealParameterToComplex (A.bind fun π => π.f.parR ⟨_, hr⟩) := by
      simp only [pE, Cusp.parameterAtEmbedding, dif_pos hr, restrictRealParameterToComplex, Multiset.bind_assoc]
    have g1 : ((pE A φ).map yv).map (· + c φ) = g φ := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp, yv, l0, add_zero]
      ring
    have g2 : GammaShiftMultiset l c φ = ({1 / 2, 1 / 2} : Multiset ℂ).map (· + c φ) := by
      rw [GammaShiftMultiset, l0]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons]
      exact pair_eq (by norm_num; ring) (by norm_num; ring)
    rw [pe]
    refine real_fin (fun a ha => ?_) (map_add_inj (c φ) ?_)
    · obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 ha
      exact (MS k _ π.f π.2 (uA π hπ)).1 ⟨_, hr⟩ _ ((((I k _ π.f).1 ⟨_, hr⟩).1 _).2 rfl) a ha
    · rw [← pe, g1, ← g2]; exact S
  · have hne : φ ≠ conjugate φ := fun e => hr (isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e.symm))
    rw [Finset.sum_pair hne, Finset.sum_pair hne] at S
    have hmk : InfinitePlace.mk (conjugate φ) = InfinitePlace.mk φ := mk_conjugate_eq φ
    have cc : c (conjugate φ) = c φ := by simp only [c, hmk]
    have lc : l (conjugate φ) = -l φ := by
      have := parE_conjugate μ.cusp φ hr
      rw [(hpar _).1, (hpar φ).1] at this
      simp only [negateWeights₃, Multiset.map_singleton] at this
      exact congrArg Prod.fst (Multiset.singleton_inj.1 this)
    have gc : g (conjugate φ) = g φ := by
      have : pE A (conjugate φ) = negateWeights₃ (pE A φ) := by
        simp only [pE, parE_conjugate _ φ hr, negateWeights₃, Multiset.map_bind]
      simp only [g, this, negateWeights₃, Multiset.map_map, Function.comp_def, cc, lc]
      refine Multiset.map_congr rfl fun x _ => ?_
      rw [show -x.1 + -l φ = -(x.1 + l φ) by ring, Int.natAbs_neg]
    have Gc : GammaShiftMultiset l c (conjugate φ) = GammaShiftMultiset l c φ := by
      rw [GammaShiftMultiset, GammaShiftMultiset, cc, lc, Multiset.pair_comm, show -l φ - 1 = -(1 + l φ) by ring, show 1 + -l φ = -(l φ - 1) by ring,
        Int.natAbs_neg, Int.natAbs_neg]
    rw [gc, Gc] at S
    have S' := nsmul2_cancel S
    have ll : 2 * R + 2 ≤ l φ := hlφ hr
    have lb : ∀ x ∈ pE A φ, 0 ≤ x.1 + l φ := fun x hx => by
      have h1 := (hb φ x hx).2
      have h2 : -((x.1.natAbs : ℕ) : ℝ) ≤ x.1 := by
        have : -((x.1.natAbs : ℕ) : ℤ) ≤ x.1 := by omega
        exact_mod_cast this
      have h3 : (0 : ℝ) ≤ (x.1 : ℝ) + (l φ : ℝ) := by linarith
      exact_mod_cast h3
    have lp : (1 : ℝ) ≤ l φ := by linarith
    have lp' : (1 : ℤ) ≤ l φ := by exact_mod_cast lp
    refine map_add_inj (c φ + (l φ : ℂ) / 2) ?_
    have g1 : (pz (pE A φ)).map (· + (c φ + (l φ : ℂ) / 2)) = g φ := by
      rw [pz, Multiset.map_map]
      refine Multiset.map_congr rfl fun x hx => ?_
      simp only [Function.comp]
      rw [RankinSelbergTheory.HeckeCharacterWeights₂.natAbs_c (lb x hx)]
      push_cast
      ring
    rw [g1, S', GammaShiftMultiset, RankinSelbergTheory.HeckeCharacterWeights₂.natAbs_c (by omega : 0 ≤ 1 + l φ), RankinSelbergTheory.HeckeCharacterWeights₂.natAbs_c (by omega : 0 ≤ l φ - 1)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons]
    exact pair_eq (by push_cast; ring) (by push_cast; ring)
end EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
namespace EllipticTateModule.UnitaryHeckeCharacterCM
open AutomorphicRepresentationsGL AutomorphicTensorProduct BaseChangeAndInduction
theorem inducedSumInfinitesimalChar_of (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (hM : T.OppositeSignHeckeCharsExist) (hR : T.SignTwistGammaProduct) (hS : T.HeckeWeightConjSumConstant) : T.InducedSumInfinitesimalChar :=
  ⟨CMInducedInfinitesimalChar.cl1 LG gl FE G MS hM hR hS, CMInductionArchimedean.cl2 LocalHarmonicAnalysis.locAll.2.1⟩
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
