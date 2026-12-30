import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.Statements.AutomorphicRepresentations.SubquotientSatake
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm cjC IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
open SymmetricPowerDeduction.Loc (sup tenP)
namespace Iso

theorem e_unique {K : Type} [Field K] [NumberField K] {n : ℕ} {e e' : RamanujanSelberg.G K n ≃ₜ* GK K n} (h : IsAdelicModelComparison e) (h' : IsAdelicModelComparison e') :
    e = e' := by
  refine DFunLike.ext _ _ fun g => ?_
  obtain ⟨a1, a2, a3⟩ := h g
  obtain ⟨b1, b2, b3⟩ := h' g
  exact Prod.ext (Prod.ext (funext fun w => (a1 w).trans (b1 w).symm) (funext fun w => (a2 w).trans (b2 w).symm))
    (a3.trans b3.symm)

theorem add_sum {A B : Type} [AddCommMonoid A] [AddCommMonoid B] (f : A → B) (h0 : f 0 = 0)
    (ha : ∀ a b, f (a + b) = f a + f b) {r : ℕ} (s : Fin r → A) : f (∑ i, s i) = ∑ i, f (s i) :=
  map_sum (⟨⟨f, h0⟩, ha⟩ : A →+ B) s Finset.univ

theorem resRC_sum {r : ℕ} (s : Fin r → Multiset (SymmetricPowerDeduction.RI × ℝ)) : restrictRealParameterToComplex (∑ i, s i) = ∑ i, restrictRealParameterToComplex (s i) :=
  add_sum restrictRealParameterToComplex (by simp [restrictRealParameterToComplex]) (fun a b => by simp [restrictRealParameterToComplex, Multiset.add_bind]) s

theorem cjC_sum {r : ℕ} (s : Fin r → Multiset (ℤ × ℂ)) : cjC (∑ i, s i) = ∑ i, cjC (s i) :=
  add_sum cjC (by simp [cjC]) (fun a b => by simp [cjC]) s

section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {r : ℕ}

theorem atEm_sum (φ : Fin r → TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm (sumParameterFamily φ) t = ∑ i, atEm (φ i) t := by
  unfold atEm
  split_ifs with h1 h2
  · exact resRC_sum _
  · rfl
  · exact cjC_sum _

theorem atK_sum (re : Fin r → RP K → ArchimedeanWeilGroup.RealParameter₃) (co : Fin r → CP K → ArchimedeanWeilGroup.ComplexParameter₄) (τ : K →+* ℂ) :
    atK (fun w => ∑ i, re i w) (fun w => ∑ i, co i w) τ = ∑ i, atK (re i) (co i) τ := by
  unfold atK
  split_ifs with h1 h2
  · exact resRC_sum _
  · rfl
  · exact cjC_sum _

theorem match_sum {s : k ≃+* K} {φ : Fin r → TotallyRealAndCMFunctoriality.Fam k} {re : Fin r → RP K → ArchimedeanWeilGroup.RealParameter₃} {co : Fin r → CP K → ArchimedeanWeilGroup.ComplexParameter₄}
    (H : ∀ i, MatchI s (φ i) (re i) (co i)) :
    MatchI s (sumParameterFamily φ) (fun w => ∑ i, re i w) (fun w => ∑ i, co i w) :=
  ⟨fun w w' h => by
    show ∑ i, (φ i).re w' = ∑ i, re i w
    exact Finset.sum_congr rfl fun i _ => (H i).1 w w' h, fun τ => by
    rw [atEm_sum, atK_sum]
    exact Finset.sum_congr rfl fun i _ => (H i).2 τ⟩

theorem real_iff (s : k ≃+* K) (τ : K →+* ℂ) :
    ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp s.toRingHom)).IsReal := by
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext x
    have := RingHom.congr_fun h (s x)
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := s.surjective y
    have := RingHom.congr_fun h x
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
end

structure Ctx (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {r : ℕ} {m : Fin r → ℕ} (σ : ∀ i, Rep F (m i))
    (ψ : Fam F (∑ i, m i)) {k : Fld} [NumberField k] (s : k ≃+* F) (e : ∀ n, RamanujanSelberg.G F n ≃ₜ* GK F n)
    (π' : ∀ i, Cusp k (Fin (m i))) (π : ∀ i, Cusp F (Fin (m i))) : Prop where
  isE : ∀ n, IsAdelicModelComparison (e n)
  lk : ∀ i, IsRepresentationOfModelCuspForm rec s (σ i) (π' i)
  of : ∀ i, IsFiniteVectorModuleOf (e _) (σ i) (π i)
  cj : ∀ i, IsConj s (π' i) (π i)
  par : FamPar s ψ (sumParameterFamily fun i => famC (π' i))

section
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem exists_ctx₂ (hMo : Models) (hC : CuspidalModelLifting) (hS : FormalSumModelLifting) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) {F : Type} [Field F] [NumberField F]
    {r : ℕ} {m : Fin r → ℕ} {σ : ∀ i, Rep F (m i)} {ψ : Fam F (∑ i, m i)} (hψ : ψ.Sum rec σ) :
    ∃ (k : Fld) (_ : NumberField k) (s : k ≃+* F) (e : ∀ n, RamanujanSelberg.G F n ≃ₜ* GK F n) (π' : ∀ i, Cusp k (Fin (m i)))
      (π : ∀ i, Cusp F (Fin (m i))), Ctx rec σ ψ s e π' π := by
  obtain ⟨k, hk, ⟨s⟩⟩ := hMo.1 F
  have hc := hC a ε rec hL k F s
  have hcu : ∀ i, (σ i).Cuspidal := fun i => by
    obtain ⟨φ, hφ, -⟩ := hψ
    exact (hφ i).1
  have h1 : ∀ i, ∃ π', IsRepresentationOfModelCuspForm rec s (σ i) π' := fun i => (hc (m i)).1 (σ i) (hcu i)
  choose π' hl using h1
  choose e he using RamanujanSelberg.exists_adelicModelComparison F
  have h2 : ∀ i, ∃ π, IsFiniteVectorModuleOf (e _) (σ i) π ∧ IsConj s (π' i) π := fun i => by
    obtain ⟨e', π, he', ho, hj⟩ := (hl i).of
    rw [← e_unique (he _) he'] at ho
    exact ⟨π, ho, hj⟩
  choose π hπ using h2
  exact ⟨k, hk, s, e, π', π, he, hl, fun i => (hπ i).1, fun i => (hπ i).2,
    ((hS a ε rec hL k F s).2.2 _ ψ r m σ π' hl hψ).2⟩

variable {F : Type} [Field F] [NumberField F] {r : ℕ} {m : Fin r → ℕ} {σ : ∀ i, Rep F (m i)} {ψ : Fam F (∑ i, m i)}
  {k : Fld} [NumberField k] {s : k ≃+* F} {e : ∀ n, RamanujanSelberg.G F n ≃ₜ* GK F n} {π' : ∀ i, Cusp k (Fin (m i))}
  {π : ∀ i, Cusp F (Fin (m i))} {V₀ V₁ W V : Submodule ℂ (Fa F (∑ i, m i))}

theorem rec_fin (hK : AutomorphicHypotheses) (hP : TransportAlongModuleIsomorphism) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (C : Ctx rec σ ψ s e π' π) (hI : IsIrreducibleAdelicSubquotient V₀ V₁)
    (hIso : IsAdelicSubquotientIso V₀ V₁ W V) (P : Rep F (∑ i, m i)) (hW : P.W = pl (e _) W) (hV : P.V = pl (e _) V)
    (hF : FinitePlaceQuotientCondition π V₀ V₁) : P.RecFin rec ψ := by
  intro v
  obtain ⟨hg1, -, hg3⟩ := hK.gm
  obtain ⟨⟨c, hc⟩, hr⟩ := hg1 a ε rec hL k F s v
  obtain ⟨ρ, hg, hl, he⟩ := hF k s π' v c C.cj hc
  obtain ⟨t, rfl⟩ := (hg3 (lf v) (∑ i, m i)).1 ρ hg
  have hl' := (hP F _ V₀ V₁ W V hI hIso).1 v _ _ hl
  have HP := ((hK.e2 hK.e0 F _ (e _) (C.isE _)).2 W V).2.2 P hW hV
  refine ⟨t, (HP.1 v _ _).2 hl', ?_⟩
  have h1 : FinPar s v (rec _ _ t) (rec' (ptOf s v) _ (AutomorphicRepresentationsGL.Ld.pull c t.rp)) := hr c _ t hc
  rw [he] at h1
  have h2 : FinPar s v (ψ.fin v) (∑ i, (π' i).par (ptOf s v)) := C.par.1 v
  exact ((((hK.df.ex k F s v _).2 _).2 _ h1).2.2 _).1 h2

theorem matchI_famS_of_ctx (hK : AutomorphicHypotheses) (C : Ctx rec σ ψ s e π' π) :
    MatchI s (sumParameterFamily fun i => famC (π' i)) (fun w => ∑ i, (π i).parR w) (fun w => ∑ i, (π i).parC w) :=
  match_sum fun i => (hK.di.tr k F s _ (π' i) (π i) (C.cj i)).1

theorem rec_at (hK : AutomorphicHypotheses) (hP : TransportAlongModuleIsomorphism) (C : Ctx rec σ ψ s e π' π) (hI : IsIrreducibleAdelicSubquotient V₀ V₁)
    (hIso : IsAdelicSubquotientIso V₀ V₁ W V) (P : Rep F (∑ i, m i)) (hW : P.W = pl (e _) W) (hV : P.V = pl (e _) V)
    (τ : F →+* ℂ) (hq : InfinitePlaceQuotientCondition π V₀ V₁ (.mk τ)) : P.RecAt τ (ψ.inf τ) :=
  hK.di.std hK.e0 hK.e2 k F s _ (e _) P W V _ _ _ τ (ψ.inf τ) (C.isE _) hW hV (matchI_famS_of_ctx hK C) (C.par.2 τ)
    ((hP F _ V₀ V₁ W V hI hIso).2 _ _ _ hq)

theorem pure_at (hK : AutomorphicHypotheses) (C : Ctx rec σ ψ s e π' π) (τ : F →+* ℂ) {x : ℝ} (hx : HasExponentRealPart (ψ.inf τ) x) :
    ∀ p ∈ atK (fun w => ∑ i, (π i).parR w) (fun w => ∑ i, (π i).parC w) τ, p.2.re = x := by
  have h := (((hK.di.ex k F τ (τ.comp s.toRingHom) _ (sumParameterFamily fun i => famC (π' i)) (real_iff s τ)).2 _ (C.par.2 τ)).2.1 x).1 hx
  rwa [(matchI_famS_of_ctx hK C).2 τ] at h

theorem isobaric_of_subquotient_family (hK : AutomorphicHypotheses) (hMo : Models) (hC : CuspidalModelLifting) (hS : FormalSumModelLifting) (hA : A2I) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (M : Match)
    (Q : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ), (∀ i, Cusp K (Fin (m i))) →
      Submodule ℂ (Fa K (∑ i, m i)) → Submodule ℂ (Fa K (∑ i, m i)) → Prop) (hQ : ExQ Q)
    (hM : ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)) (ψ : Fam F (∑ i, m i))
      (k : Fld) [NumberField k] (s : k ≃+* F) (e : ∀ n, RamanujanSelberg.G F n ≃ₜ* GK F n) (π' : ∀ i, Cusp k (Fin (m i)))
      (π : ∀ i, Cusp F (Fin (m i))), Ctx rec σ ψ s e π' π → ∀ (V₀ V₁ W V : Submodule ℂ (Fa F (∑ i, m i)))
      (P : Rep F (∑ i, m i)), IsIrreducibleAdelicSubquotient V₀ V₁ → IsAdelicSubquotientIso V₀ V₁ W V → P.W = pl (e _) W → P.V = pl (e _) V →
      Q F r m π V₀ V₁ → M rec P ψ) : Isobaric rec M := by
  intro F _ _ r m σ x ψ hψ hx
  obtain ⟨k, hk, s, e, π', π, C⟩ := exists_ctx₂ hMo hC hS hL hψ.1
  have hm : ∀ i, 0 < m i := fun i => (C.lk i).cusp.1
  have hOf := fun i => hK.of F (m i) (e _) (C.isE _) (hm i) (σ i) (π i) (C.of i)
  have hex : ∀ i, HasDeterminantExponent (π i) (x i) := fun i => ((hOf i).2.2.2.1 (x i)).1 (hψ.2 i)
  have hind := hK.e3 hK.e0 hK.e1 F r m e C.isE σ π fun i => (hOf i).2.1
  obtain ⟨U₀, U₁, hI, hInd, hq⟩ := hQ hK.sch F r m π x (fun i => ⟨hm i, hex i⟩) hx
  obtain ⟨W, V, hR, hIso⟩ := (hA F r m π hm).1 U₀ U₁ hI fun f hf => (hInd f).1 hf
  have H2 := hK.e2 hK.e0 F (∑ i, m i) (e _) (C.isE _)
  have H1 := fun φ => (hK.e1 hK.e0 F (∑ i, m i) (e _) (C.isE _) φ).2.1
  obtain ⟨P, hW, hV⟩ := Up.rep_of H1 (H2.2 W V).2.1 hR
  have HP := (H2.2 W V).2.2 P hW hV
  refine ⟨P, ⟨_, _, (H2.2 U₀ U₁).2.1.2 hI, fun f => ⟨fun hf => ?_, fun hf => ?_⟩, (HP.2.2.2.1 U₀ U₁).2 hIso⟩,
    hM F r m σ ψ k s e π' π C U₀ U₁ W V P hI hIso hW hV hq⟩
  · obtain ⟨φ, hφ, rfl⟩ := Up.mem_pullbackSubmodule_iff.1 hf
    exact (hind φ).2 ((hInd φ).1 hφ)
  · have hf' : f = (f ∘ (e _).symm) ∘ e _ := by
      funext g
      simp
    rw [hf'] at hf ⊢
    exact Up.mem_pullbackSubmodule_iff.2 ⟨_, (hInd _).2 ((hind _).1 hf), rfl⟩

theorem rigid_of (hK : AutomorphicHypotheses) (hMo : Models) (hC : CuspidalModelLifting) (hS : FormalSumModelLifting) (hP : TransportAlongModuleIsomorphism) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (M : Match)
    (Q : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ), (∀ i, Cusp K (Fin (m i))) →
      Submodule ℂ (Fa K (∑ i, m i)) → Submodule ℂ (Fa K (∑ i, m i)) → Prop)
    (hQ : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))) (x : ℝ) V₀ V₁,
      (∀ i, 0 < m i ∧ HasDeterminantExponent (π i) x) → IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI π f) → Q K r m π V₀ V₁)
    (hM : ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)) (ψ : Fam F (∑ i, m i))
      (k : Fld) [NumberField k] (s : k ≃+* F) (e : ∀ n, RamanujanSelberg.G F n ≃ₜ* GK F n) (π' : ∀ i, Cusp k (Fin (m i)))
      (π : ∀ i, Cusp F (Fin (m i))), Ctx rec σ ψ s e π' π → ∀ (V₀ V₁ W V : Submodule ℂ (Fa F (∑ i, m i)))
      (P : Rep F (∑ i, m i)), IsIrreducibleAdelicSubquotient V₀ V₁ → IsAdelicSubquotientIso V₀ V₁ W V → P.W = pl (e _) W → P.V = pl (e _) V →
      Q F r m π V₀ V₁ → M rec P ψ) : Rigid rec M := by
  intro F _ _ r m σ x ψ P hψ hc
  obtain ⟨k, hk, s, e, π', π, C⟩ := exists_ctx₂ hMo hC hS hL hψ.1
  have hm : ∀ i, 0 < m i := fun i => (C.lk i).cusp.1
  have hOf := fun i => hK.of F (m i) (e _) (C.isE _) (hm i) (σ i) (π i) (C.of i)
  have hex : ∀ i, HasDeterminantExponent (π i) x := fun i => ((hOf i).2.2.2.1 x).1 (hψ.2 i)
  have hind := hK.e3 hK.e0 hK.e1 F r m e C.isE σ π fun i => (hOf i).2.1
  have H2 := hK.e2 hK.e0 F (∑ i, m i) (e _) (C.isE _)
  obtain ⟨X₀, X₁, hJ, hf, hiso⟩ := hc
  obtain ⟨U₀, rfl⟩ := H2.1 X₀
  obtain ⟨U₁, rfl⟩ := H2.1 X₁
  obtain ⟨W, hW⟩ := H2.1 P.W
  obtain ⟨V, hV⟩ := H2.1 P.V
  have HP := (H2.2 W V).2.2 P hW hV
  have hI := (H2.2 U₀ U₁).2.1.1 hJ
  have hIso := (HP.2.2.2.1 U₀ U₁).1 hiso
  exact hM F r m σ ψ k s e π' π C U₀ U₁ W V P hI hIso hW hV (hQ F r m π x U₀ U₁ (fun i => ⟨hm i, hex i⟩) hI
    fun f h => (hind f).1 (hf _ (Up.mem_pullbackSubmodule_iff.2 ⟨f, h, rfl⟩)))
end
end Iso

theorem tIso : IsobaricOfLanglandsQuotient := by
  intro hK hMo hC hS hP hA a ε rec hL
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · exact Iso.isobaric_of_subquotient_family hK hMo hC hS hA hL _ (fun _ _ _ _ _ π V₀ V₁ => FinitePlaceQuotientCondition π V₀ V₁) h
      fun F _ _ r m σ ψ k _ s e π' π C V₀ V₁ W V P hI hIso hW hV hq => Iso.rec_fin hK hP hL C hI hIso P hW hV hq
  · exact Iso.isobaric_of_subquotient_family hK hMo hC hS hA hL _ (fun _ _ _ _ _ π V₀ V₁ => FinitePlaceQuotientCondition π V₀ V₁ ∧ InfinityQuotientOfConstantRealPart π V₀ V₁) h
      fun F _ _ r m σ ψ k _ s e π' π C V₀ V₁ W V P hI hIso hW hV hq =>
        ⟨Iso.rec_fin hK hP hL C hI hIso P hW hV hq.1, fun τ x hx =>
          Iso.rec_at hK hP C hI hIso P hW hV τ (hq.2 τ x (Iso.pure_at hK C τ hx))⟩
  · exact Iso.isobaric_of_subquotient_family hK hMo hC hS hA hL _ (fun _ _ _ _ _ π V₀ V₁ => FinitePlaceQuotientCondition π V₀ V₁ ∧ ∀ w, InfinitePlaceQuotientCondition π V₀ V₁ w) h
      fun F _ _ r m σ ψ k _ s e π' π C V₀ V₁ W V P hI hIso hW hV hq =>
        ⟨Iso.rec_fin hK hP hL C hI hIso P hW hV hq.1, fun τ =>
          Iso.rec_at hK hP C hI hIso P hW hV τ (hq.2 _)⟩
  · exact Iso.rigid_of hK hMo hC hS hP hL _ (fun _ _ _ _ _ π V₀ V₁ => FinitePlaceQuotientCondition π V₀ V₁)
      (fun K _ _ r m π x V₀ V₁ hm hI hf => h hK.sch K r m π x V₀ V₁ hm hI hf)
      fun F _ _ r m σ ψ k _ s e π' π C V₀ V₁ W V P hI hIso hW hV hq => Iso.rec_fin hK hP hL C hI hIso P hW hV hq
  · exact Iso.rigid_of hK hMo hC hS hP hL _ (fun _ _ _ _ _ π V₀ V₁ => FinitePlaceQuotientCondition π V₀ V₁ ∧ ∀ w, InfinitePlaceQuotientCondition π V₀ V₁ w)
      (fun K _ _ r m π x V₀ V₁ hm hI hf => ⟨h hK.sch K r m π x V₀ V₁ hm hI hf, h' K r m π x V₀ V₁ hm hI hf⟩)
      fun F _ _ r m σ ψ k _ s e π' π C V₀ V₁ W V P hI hIso hW hV hq =>
        ⟨Iso.rec_fin hK hP hL C hI hIso P hW hV hq.1, fun τ =>
          Iso.rec_at hK hP C hI hIso P hW hV τ (hq.2 _)⟩

end AutomorphicRepComparison
end
