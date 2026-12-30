import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.InvariantForm
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
section
open NumberField IsDedekindDomain Matrix Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
theorem finV : FinV := by
  intro K _ _ n φ π B v hS ⟨ψ, hψ, hne⟩ hop
  obtain ⟨ρ, hg, ha, hsp⟩ := (LocalHarmonicAnalysis.flathAll K n π).fin v
  obtain ⟨j, hjf, hji, y₀, hy₀⟩ : ∃ j : ρ.Y →ₗ[ℂ] (GK K n → ℂ), (∀ y, j y ∈ π.fin) ∧
      (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ ∃ y₀, B φ (j y₀) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hne (Submodule.span_induction (p := fun x _ => B φ x = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) (hsp hψ))
    rintro x ⟨j, h1, h2, y, rfl⟩
    exact hc j h1 h2 y
  have hj1 : ∀ y, j y ∈ π.1 := fun y => (hjf y).1
  have hφ : φ ∈ TranslateSpanSup φ π :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨1, by funext g; simp [rt]⟩)
  have hjV : ∀ y, j y ∈ TranslateSpanSup φ π := fun y => Submodule.mem_sup_right (hj1 y)
  have hj0 : j ≠ 0 := fun h => hy₀ (by simp [h])
  have hker : LinearMap.ker j = ⊥ := by
    refine (hg.2.2 (LinearMap.ker j) fun h x hx => ?_).resolve_right fun h => hj0 ?_
    · rw [LinearMap.mem_ker] at hx ⊢
      rw [hji, hx]; funext g; rfl
    · exact LinearMap.ker_eq_top.1 h
  let P : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ := ((B.comp j).flip.comp j).flip
  have hP : ∀ a b, P a b = B (j a) (j b) := fun _ _ => rfl
  let l : ρ.Y →ₗ⋆[ℂ] ℂ := (B φ).comp j
  have hlv : ∀ b, l b = B φ (j b) := fun _ => rfl
  have inv : ∀ g a b, P (ρ.π g a) (ρ.π g b) = P a b := fun g a b => by
    rw [hP, hP, hji, hji]; exact hS.inv _ _ (hjV a) _ (hj1 b)
  have pos : ∀ a, a ≠ 0 → P a a ≠ 0 := fun a ha0 h => by
    have h1 : j a ≠ 0 := fun h' => ha0 (LinearMap.ker_eq_bot.1 hker (by simpa using h'))
    have := hS.pos _ (hj1 a) h1
    rw [← hP, h] at this
    simp at this
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := v) (ι := Fin n) (hop.mem_nhds (by funext g; simp [rt]))
  have hl : ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m, ∀ x, l (ρ.π k x) = l x := fun k hk x => by
    have h1 : rt (finitePlaceEmbeddingGL v k) φ = φ := hm k hk
    have h2 := hS.inv (finitePlaceEmbeddingGL v k) φ hφ _ (hj1 x)
    rw [h1] at h2
    rw [hlv, hlv, hji, h2]
  obtain ⟨y, -, hy⟩ := GT.InvariantFormRiesz.rep_form ha (SymplecticTransfer.principalCongruenceSubgroupGL_open m) (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) P inv pos l hl
  have hρ : ∀ g x, ρ.π g (ρ.π g⁻¹ x) = x := fun g x => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hterm : ∀ g x, P (ρ.π g y) x = B (rt (finitePlaceEmbeddingGL v g) φ) (j x) := fun g x => by
    have h1 : P (ρ.π g y) x = P y (ρ.π g⁻¹ x) := by
      conv_lhs => rw [← hρ g x]
      exact inv _ _ _
    rw [h1, hy, hlv, ← hS.inv (finitePlaceEmbeddingGL v g) φ hφ _ (hj1 _), ← hji, hρ]
  obtain ⟨e, he⟩ := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.1 ρ ⟨hg, j, hj0, hj1, hji⟩
  refine ⟨e y, fun h => hy₀ ?_, fun ι _ c g hs => ?_⟩
  · have h0 : y = 0 := e.injective (by simpa using h)
    rw [← hlv, ← hy, h0]; simp
  · have hz0 : ∑ i, c i • ρ.π (g i) y = 0 := by
      by_contra hne0
      have hz : ∀ x, P (∑ i, c i • ρ.π (g i) y) x = 0 := fun x => by
        rw [map_sum, LinearMap.sum_apply]
        simp only [map_smul, LinearMap.smul_apply, hterm]
        have := congrArg (fun f => B f (j x)) hs
        simpa [map_sum, LinearMap.sum_apply] using this
      exact pos _ hne0 (hz _)
    have := congrArg e hz0
    simpa [map_sum, he] using this
theorem satakeLocalComponentProperties_holds : SatakeLocalComponentProperties := by
  intro K _ _ n π v
  have hl := (LocalHarmonicAnalysis.locAll.1 K n π v).1
  refine ⟨hl.1, hl, ⟨fun s => RankinSelbergTheory.hecke_ex hl.1 s, fun ⟨α, h⟩ => ?_⟩, fun α h => ?_⟩
  · exact h.1
  · obtain ⟨α', h', e⟩ : ∃ α, HeckeM (π.loc v) α ∧ satR π v = ms α :=
      Classical.epsilon_spec (p := fun t => ∃ α, HeckeM (π.loc v) α ∧ t = ms α) ⟨_, α, h, rfl⟩
    rw [e]; exact RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM h' h
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Filter
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace ParameterCardinality
variable {K : Type} [Field K] [NumberField K]

theorem inf_card {n : ℕ} {φ : G K n → ℂ} {τ : K →+* ℂ} {l : Multiset ℂ} (H : HasInfinitesimalCharacter τ φ l) : l.card = n := by
  by_cases h : (InfinitePlace.mk τ).IsReal
  · exact (H.1 (ringEquivRealOfIsReal h)).1
  · have c := not_isReal_iff_isComplex.1 h
    have cE : Continuous (ringEquivComplexOfIsComplex c) := (isometry_extensionEmbedding _).continuous
    have eE : ∀ x : K, ringEquivComplexOfIsComplex c (algebraMap K _ x) = (InfinitePlace.mk τ).embedding x :=
      fun x => AdelicModelIsomorphism.co_alg ⟨_, c⟩ x
    by_cases t : τ = (InfinitePlace.mk τ).embedding
    · exact (H.2 _ cE fun x => (eE x).trans (DFunLike.congr_fun t x).symm).1
    · have t' : ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ :=
        (mk_eq_iff.1 (mk_embedding (InfinitePlace.mk τ))).resolve_left fun q => t q.symm
      refine (H.2 ((ringEquivComplexOfIsComplex c).trans starRingAut)
        (Complex.continuous_conj.comp cE) fun x => ?_).1
      have q := DFunLike.congr_fun t' x
      rw [ComplexEmbedding.conjugate_coe_eq, ← eE x] at q
      exact q

theorem card_isobaricInfChar (h : ∀ p : UC K, ∀ τ, (inf p τ).card = p.1.1) (S : IsobaricMultiset K) (τ : K →+* ℂ) :
    (isobaricInfChar S τ).card = rkS S := by
  simp only [isobaricInfChar, rkS, Multiset.card_bind, Function.comp_def, Multiset.card_map, h]

theorem card_eq_rank_of_hasIsobaricSatake (S : IsobaricMultiset K) (v : Pl K) (a : Multiset ℂ) (h : ∀ p : UC K, sph p v → (sat p v).card = p.1.1)
    (hs : HasIsobaricSatake S v a) : a.card = rkS S := by
  obtain ⟨h1, rfl⟩ := hs
  simp only [rkS, Multiset.card_bind, Function.comp_def, Multiset.card_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => h _ (h1 p hp))

theorem sum_toList {α : Type} (S : Multiset α) (g : α → ℕ) :
    ∑ i : Fin S.toList.length, g S.toList[i.1] = (S.map g).sum := by
  rw [Fin.sum_univ_fun_getElem]
  conv_rhs => rw [← Multiset.coe_toList S]
  simp

theorem card_over (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K]
    (τ : F →+* ℂ) : (Finset.univ.filter fun τ' : K →+* ℂ => τ'.comp (algebraMap F K) = τ).card =
      Module.finrank F K := by
  letI : Algebra F ℂ := τ.toAlgebra
  haveI : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  rw [← AlgHom.card F K ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun t => { t.1 with commutes' := fun r => DFunLike.congr_fun t.2 r }
      invFun := fun a => ⟨a.toRingHom, RingHom.ext fun r => a.commutes r⟩
      left_inv := fun t => Subtype.ext (RingHom.ext fun _ => rfl)
      right_inv := fun a => AlgHom.ext fun _ => rfl }
end ParameterCardinality

theorem rkL : RkL := by
  intro hU K _ _
  have h1 : ∀ π : UC K, (∀ τ, (inf π τ).card = π.1.1) ∧ (∀ v, sph π v → (sat π v).card = π.1.1) := by
    intro π
    obtain ⟨f, hn, hs, hi⟩ := hU K π
    exact ⟨fun τ => (ParameterCardinality.inf_card (hi τ)).trans hn, fun v h => (hs v h).1.trans hn⟩
  refine ⟨fun π => ⟨(h1 π).1, (h1 π).2, ?_⟩, fun S =>
    ⟨ParameterCardinality.card_isobaricInfChar (fun p => (h1 p).1) S, fun v a => ParameterCardinality.card_eq_rank_of_hasIsobaricSatake S v a fun p => (h1 p).2 v⟩⟩
  filter_upwards [(LocalHarmonicAnalysis.flathAll K π.1.1 π.1.2).unr] with v hv
  exact hv _ (satakeLocalComponentProperties_holds K π.1.1 π.1.2 v).2.1

theorem upS' : IsobaricSumRealization := by
  intro hU K _ _ S
  choose F hFn hFs hFi using hU K
  refine ⟨⟨S.toList.length, fun i => F S.toList[i.1].1, fun i => S.toList[i.1].2⟩, ?_, ?_, ?_, ?_⟩
  · simp only [hFn]
    exact ParameterCardinality.sum_toList S fun p => p.1.1.1
  · intro hS i
    exact hS _ (Multiset.mem_toList.1 (List.getElem_mem _))
  · rintro v a ⟨h1, h2⟩
    refine ⟨fun i => sat S.toList[i.1].1 v,
      fun i => hFs _ v (h1 _ (Multiset.mem_toList.1 (List.getElem_mem _))), ?_⟩
    rw [h2]
    exact FunctionRepresentationPassage.bind_sum S _
  · intro τ
    exact ⟨fun i => inf S.toList[i.1].1 τ, fun i => hFi _ τ, FunctionRepresentationPassage.bind_sum S _⟩

theorem rks : Rks := by
  intro hU hR F _ _
  have hτ : ∀ (K : Type) [Field K] [NumberField K], Nonempty (K →+* ℂ) := fun K _ _ =>
    ⟨(Classical.choice (inferInstance : Nonempty (InfinitePlace K))).embedding⟩
  obtain ⟨τ⟩ := hτ F
  refine ⟨fun π π' S h => ?_, fun π k S h2 h => ?_, fun K _ _ _ => ⟨fun π S h => ?_, fun π S h => ?_⟩⟩
  · have : Infinite (Pl F) := inferInstance
    obtain ⟨v, h1, h1'⟩ := ((hR hU F).1 π |>.2.2.and ((hR hU F).1 π' |>.2.2)).exists
    rw [← (hR hU F).2 S |>.2 v _ (h v h1 h1')]
    simp only [Multiset.card_bind, Function.comp_def, Multiset.card_map,
      ((hR hU F).1 π' |>.2.1 v h1')]
    rw [Multiset.map_const', Multiset.sum_replicate, ((hR hU F).1 π |>.2.1 v h1), smul_eq_mul]
  · obtain ⟨s, t, hst⟩ := Multiset.card_eq_two.1 (((hR hU F).1 π).1 τ |>.trans h2)
    rw [← ((hR hU F).2 S).1 τ, h τ s t hst]
    simp
  · rw [← ((hR hU F).2 S).1 τ, h τ, Multiset.card_sum]
    simp only [((hR hU K).1 π).1, Finset.sum_const, smul_eq_mul, ParameterCardinality.card_over]
    ring
  · obtain ⟨τ'⟩ := hτ K
    rw [← ((hR hU K).2 S).1 τ', h τ', ((hR hU F).1 π).1]
end RamanujanSelberg
end
end
