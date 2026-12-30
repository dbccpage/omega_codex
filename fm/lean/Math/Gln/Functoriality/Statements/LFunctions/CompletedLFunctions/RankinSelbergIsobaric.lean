import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.RankinSelbergIsobaric
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsRepresentationOfModelCuspForm AutomorphicHypotheses)
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]

theorem exp_mono {φ : TotallyRealAndCMFunctoriality.Fam k} {b b' : ℝ} (h : HasBoundedInfiniteExponents φ b) (hb : b ≤ b') : HasBoundedInfiniteExponents φ b' :=
  fun t p hp => (h t p hp).trans_le hb

theorem sum_one (φ : TotallyRealAndCMFunctoriality.Fam k) : sumParameterFamily (fun _ : Fin 1 => φ) = φ := by
  cases φ
  simp [sumParameterFamily]

theorem expI_tenF_one_of_half (gx : InfiniteLFactorGammaRealProduct) {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (h : HasBoundedInfiniteExponents φ (1 / 2)) (h' : HasBoundedInfiniteExponents ψ (1 / 2)) : HasBoundedInfiniteExponents (tenF φ ψ) 1 := by
  have e := (((gx k φ (1 / 2)).1 h).2.2.2 ψ).1 (1 / 2) h'
  rwa [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num] at e

theorem isTemperedAtEmbedding_of_pure (dic : DIc) (σ : k ≃+* K) {n : ℕ} {φ : Fam K n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k} (h : FamPar σ φ φ₀) (t : k →+* ℂ)
    (hp : AutomorphicRepresentation.HasExponentRealPart (φ.inf (t.comp σ.symm.toRingHom)) 0) : IsTemperedAtEmbedding φ₀ t := by
  have e := ((dic k K σ n φ φ₀ h).2.2.1 (t.comp σ.symm.toRingHom)).1 hp
  have c : (t.comp σ.symm.toRingHom).comp σ.toRingHom = t := by
    ext x
    simp
  rwa [c] at e

theorem uni_of {n : ℕ} {π : Rep K n} (h : π.HasCentralExponent₃ 0) : π.Unitary := fun z => by
  obtain ⟨c, hc, e⟩ := h z
  exact ⟨c, by simpa using hc, e⟩

theorem pair (kit : AutomorphicHypotheses) (nr : ArchimedeanLanglandsParameter.NormRep) (gx : InfiniteLFactorGammaRealProduct) (pc : RankinSelbergPairFunctionalEquation) (dic : DIc) (ddc : DDc) (wk : WKc) (cd : CDc)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) : Pair K ε rec := by
  intro n n' π π' φ φ' χ hc hc' hu hu' hr hr' ht
  obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ n).1 π hc
  obtain ⟨π₂, L'⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ n').1 π' hc'
  have U := L.uni.1 hu
  have U' := L'.uni.1 hu'
  have hφ := (L.rc φ).1 hr
  have hφ' := (L'.rc φ').1 hr'
  have hχ := (ddc k K σ n φ _ hφ).2.2.2 n' φ' _ χ hφ' ht
  have hn := hc.1
  have hn' := hc'.1
  have E := (gx k (famC π₁) 0).2.2.2.2 n π₁ hn U
  have E' := (gx k (famC π₂) 0).2.2.2.2 n' π₂ hn' U'
  have good : ∀ T, HasFunctionalEquationWithPoles (tenF (famC π₁) (famC π₂)) T → Good ε χ T := fun T h =>
    (wk a ε rec hL k K σ _ χ _ T (Nat.mul_pos hn hn') hχ h (expI_tenF_one_of_half gx E.1 E'.1)).1
  have P := pc k n n' π₁ π₂ hn hn' U U'
  have D := fun t => (cd a ε rec hL k K σ n n' π π' π₁ π₂ L L' U U' t).1
  refine ⟨fun h => good _ (P.1 fun t d => h t ((D t).2 d)), fun t h => good _ (P.2 t ((D t).1 h)), fun h => ?_⟩
  have tmp : ∀ t, IsTemperedAtEmbedding (famC π₁) t ∨ IsTemperedAtEmbedding (famC π₂) t := by
    intro t
    rcases h with h | h | h | h | h
    · exact (h _).imp (isTemperedAtEmbedding_of_pure dic σ hφ t) (isTemperedAtEmbedding_of_pure dic σ hφ' t)
    · exact Or.inl (isTemperedAtEmbedding_of_pure dic σ hφ t ((nr K n π _ _ hc (hr.2 _)).2.2.2 hu h))
    · exact Or.inr (isTemperedAtEmbedding_of_pure dic σ hφ' t ((nr K n' π' _ _ hc' (hr'.2 _)).2.2.2 hu' h))
    · exact Or.inl (E.2 h t)
    · exact Or.inr (E'.2 h t)
  exact (dic k K σ _ χ _ hχ).1.2 ((((gx k (famC π₁) (1 / 2)).1 E.1).2.2.2 _).2 E'.1 tmp)

theorem setup (kit : AutomorphicHypotheses) (gx : InfiniteLFactorGammaRealProduct) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) {n r : ℕ} {m : Fin r → ℕ} {ρ : ∀ i, Rep K (m i)}
    {ψ : Fam K n} (hr : 0 < r) (hI : ψ.IsIsobaricSum rec ρ 0) : ∃ π : ∀ i, Cusp k (Fin (m i)), (∀ i, IsRepresentationOfModelCuspForm rec σ (ρ i) (π i)) ∧
      (∀ i, 0 < m i ∧ (π i).Unitary) ∧ 0 < n ∧ FamPar σ ψ (sumParameterFamily fun i => famC (π i)) ∧
      HasBoundedInfiniteExponents (sumParameterFamily fun i => famC (π i)) (1 / 2) := by
  obtain ⟨φs, hφ, -, -⟩ := id hI.1
  choose π L using fun i => (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ (m i)).1 (ρ i) (hφ i).1
  obtain ⟨hn, hψ⟩ := (AutomorphicRepComparison.formalSumModelLifting_holds kit a ε rec hL k K σ).2.2 n ψ r m ρ π L hI.1
  have U : ∀ i, 0 < m i ∧ (π i).Unitary := fun i => ⟨(hφ i).1.1, (L i).uni.1 (uni_of (hI.2 i))⟩
  refine ⟨π, L, U, ?_, hψ, ?_⟩
  · rw [hn]
    exact Finset.sum_pos (fun i _ => (U i).1) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  · have i0 : Fin r := ⟨0, hr⟩
    exact (gx k (famC (π i0)) (1 / 2)).2.1 (Fin r) (fun i => famC (π i))
      fun i => ((gx k (famC (π i)) 0).2.2.2.2 _ (π i) (U i).1 (U i).2).1

theorem sums (kit : AutomorphicHypotheses) (gx : InfiniteLFactorGammaRealProduct) (du : DuD) (sc : IsobaricSumPairProperties) (dic : DIc) (ddc : DDc) (wk : WKc) (cd : CDc)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) : IsobaricSumLFunctions K ε rec := by
  intro n r m ρ ψ hr hI
  obtain ⟨π, L, U, hn, hψ, E⟩ := setup kit gx hL σ hr hI
  have UR : ∀ i, (ρ i).Unitary := fun i => (L i).uni.2 (U i).2
  refine ⟨?_, ?_⟩
  · obtain ⟨o, ou, oten, osat⟩ := (du kit.sch k).2.2.2
    obtain ⟨Ro, Lo⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ 1).2 one_pos o
    obtain ⟨T, hP, hT⟩ := sc k r m π 1 (fun _ => 1) (fun _ => o) U fun _ => ⟨one_pos, ou⟩
    have hQ : HasFunctionalEquationWithPoles (tenF (sumParameterFamily fun i => famC (π i)) (sumParameterFamily fun _ : Fin 1 => famC o)) T := hP
    rw [sum_one, oten] at hQ
    have G := (wk a ε rec hL k K σ n ψ _ T hn hψ hQ (exp_mono E (by norm_num))).1
    refine ⟨T, G.2 ((dic k K σ n ψ _ hψ).1.2 E), fun t => ?_⟩
    have hs : Ro.HasSatakeFamily fun _ => {1} := Eventually.of_forall fun v => (Lo.sat v _).2 (osat _)
    have D := fun i => (cd a ε rec hL k K σ _ 1 (ρ i) Ro (π i) o (L i) Lo (U i).2 ou t).2 hs
    rw [hT t]
    have e : {p : Fin r × Fin 1 | RankinSelbergTheory.Du (π p.1) o t} = (fun i => (i, (0 : Fin 1))) '' {i | CompletedLFunctionResults.IsAbs (ρ i) t} := by
      ext ⟨i, j⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [D]
    have e' : {p : Fin r × Fin 1 | RankinSelbergTheory.Du (π p.1) ((fun _ => o : ∀ i : Fin 1, Cusp k (Fin ((fun _ => 1) i))) p.2) t}.ncard =
      {p : Fin r × Fin 1 | RankinSelbergTheory.Du (π p.1) o t}.ncard := rfl
    rw [e', e, Set.ncard_image_of_injective _ fun x y h => (Prod.ext_iff.1 h).1]
  · intro n' r' m' ρ' ψ' χ hr' hI' ht
    obtain ⟨π', L', U', hn', hψ', E'⟩ := setup kit gx hL σ hr' hI'
    have hχ := (ddc k K σ n ψ _ hψ).2.2.2 n' ψ' _ χ hψ' ht
    obtain ⟨T, hP, hT⟩ := sc k r m π r' m' π' U U'
    refine ⟨T, (wk a ε rec hL k K σ _ χ _ T (Nat.mul_pos hn hn') hχ hP (expI_tenF_one_of_half gx E E')).1, fun t => ?_⟩
    rw [hT t]
    congr 1
    ext p
    exact ((cd a ε rec hL k K σ _ _ (ρ p.1) (ρ' p.2) (π p.1) (π' p.2) (L _) (L' _) (U _).2 (U' _).2 t).1).symm
end CompletedLFunctionTheory.RankinSelbergIsobaric
namespace CompletedLFunctionTheory
theorem h1a : H1a := fun kit nr gx du pc sc dic ddc wk cd a ε rec hL F _ _ => by
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  exact ⟨RankinSelbergIsobaric.pair kit nr gx pc dic ddc wk cd hL σ, RankinSelbergIsobaric.sums kit gx du sc dic ddc wk cd hL σ⟩
end CompletedLFunctionTheory
end
