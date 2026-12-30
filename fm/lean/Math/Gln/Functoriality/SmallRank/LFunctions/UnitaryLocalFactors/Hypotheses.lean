import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.MonomialShift
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
structure Hyps : Prop where
  ok : UnramifiedAdditiveDatumAll
  iw : IwasawaPropertiesAll
  fl : FlatFamiliesAll
  localComponents_statement_holds : CasselmanShalikaFamiliesAll
  sec : SectionPropertiesAll
  rat : IntertwiningRationalityAll
  ms : SphericalIntertwiningFactorAll
  a22 : LocalZetaIntegralRationalAll
  c22 : ZetaSphericalSectionAll
  b23 : UnramifiedZetaIntegralAll
  g24 : ExistsGammaFactorAll
  unr : UnramifiedFamilyComputation
  comp : LocalComponentsDetermined
  nv : NonvanishingStatement
  sph : TSphOne
  tw : TTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem place (H : Hyps) (n1 : 1 ≤ n) (hU : Unr E) (ψ : UnramifiedTraceCharacter E) (v : V E) (𝔉 : FamilyOverPlaces n v) :
    IsUnramifiedAdditiveDatum (ψ.at v) ∧ IwasawaProperties n v ∧ (∃ Λ, IsJacquetFunctionalOverPlaces 𝔉 (ψ.at v) Λ) ∧ (∀ Λ, IsJacquetFunctionalOverPlaces 𝔉 (ψ.at v) Λ → FlatFamilyAndSectionProperties (ψ.at v) 𝔉 Λ) ∧
      StRat (ψ.at v) 𝔉 ∧ CasselmanShalikaFamilies (ψ.at v) 𝔉 ∧ UnramifiedZetaComputation n (ψ.at v) := by
  have ok := H.ok E ψ hU v
  have fl := H.fl E n v (ψ.at v) n1 ok 𝔉 ⊥
  exact ⟨ok, H.iw E n v (ψ.at v) n1 ok, fl.1, fun Λ hJ du => ⟨fl.2 Λ hJ du,
    H.sec E n v (ψ.at v) n1 ok 𝔉 ⊥ Λ (fun du => fl.2 Λ hJ du) du⟩, H.rat E n v (ψ.at v) n1 ok 𝔉 ⊥,
    H.localComponents_statement_holds E n v (ψ.at v) n1 ok 𝔉 ⊥, H.b23 E n v (ψ.at v) n1 ok⟩
variable {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem basicL (hL : Lift m σ0 ℒ) {σ 𝒲 z} (h : InT m σ0 σ 𝒲 z) (v : V E) (𝔉 : FamilyOverPlaces n v) :
    (∀ z, eps 𝔉 (ℒ.at σ v) z ≠ 0) ∧ NonzeroOnDiagonalLines (gN 𝔉 (ℒ.at σ v)) ∧ NonzeroOnDiagonalLines (gD 𝔉 (ℒ.at σ v)) :=
  basicF _ fun j => ⟨(hL.basic σ 𝒲 z h _ _ _ _).1, ((hL.basic σ 𝒲 z h _ _ _ _).2 _ (Or.inl rfl)).1,
    ((hL.basic σ 𝒲 z h _ _ _ _).2 _ (Or.inr rfl)).1⟩
theorem rootsL (hL : Lift m σ0 ℒ) {σ 𝒲 z} (h : InT m σ0 σ 𝒲 z) (v : V E) (𝔉 : FamilyOverPlaces n v) :
    ∀ j : FamilyBlockIndex 𝔉, ∀ x, (lf 𝔉 (ℒ.at σ v) j).P.eval x = 0 → qv j.1.1 ^ (-1 / 2 : ℝ) ≤ ‖x‖ :=
  fun j x hx => ((hL.basic σ 𝒲 z h _ _ _ _).2 _ (Or.inl rfl)).2.2 x hx
theorem laurent_gammaNumerator {v : V E} (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) : Laurent (residueCardAbove v) (gN 𝔉 ℓ) := (laurent_epsilon_shift 𝔉 ℓ).mul (liL 𝔉 ℓ)
def ExistsReferenceLocalPack (φ : Datum σ0.S n b0) (Cand : Set (RealSubfieldPlacesOutside σ0.S))
    (X : ∀ v : RealSubfieldPlacesOutside σ0.S, FunctionalsOverPlaces (φ.F v) → (ZZ (φ.F v) → ℂ) → (ZZ (φ.F v) → ℂ) → (ℂ → ℂ) →
      (ℂ → LocalEvenUnitary n v.1 → FnL n v.1) → (ℂ → LocalEvenUnitary n v.1 → FnL n v.1) → Prop) : Prop :=
  ∃ pk : LocalPack m σ0 φ, pk.v2 ∈ Cand ∧ (∃ χ : ∀ v, ZZ (φ.F v), ∀ v ∉ pk.T, Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v) ∧
      IsSat (φ.F v) (χ v) ∧ (∀ j, ‖χ v j‖ = 1) ∧ pk.ℓA v = fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹) ∧
    ∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, ∀ v ∈ pk.T, pk.ℓA v = 1 ∧ pk.ℓB v = 1 ∧
      ∃ (Λ : FunctionalsOverPlaces (φ.F v)) (KN KD : ZZ (φ.F v) → ℂ) (c31 : Rep E n → ℂ) (κ : ℂ), κ ≠ 0 ∧
        ∃ fB : ℂ → LocalEvenUnitary n v.1 → FnL n v.1, d.fB v = (fun s => κ • fB s) ∧ X v Λ KN KD (pk.p v) (d.fA v) fB ∧
          ∀ σ, pk.c σ v = (c31 σ)⁻¹ * κ ∧ ∀ 𝒲 z, InT m σ0 σ 𝒲 z →
            FunctionalEquationHypothesis (ψ.at v.1) (φ.F v) Λ KN KD (𝒲 v.1) (ℒ.at σ v.1) (c31 σ)
theorem finish {φ : Datum σ0.S n b0} {Cand : Set (RealSubfieldPlacesOutside σ0.S)} {X} {T : Finset (RealSubfieldPlacesOutside σ0.S)} {v2 : RealSubfieldPlacesOutside σ0.S} (hv2 : v2 ∈ Cand)
    {Λ : ∀ v : RealSubfieldPlacesOutside σ0.S, FunctionalsOverPlaces (φ.F v)} {KN KD : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ} {χ : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v)}
    {c31 : Rep E n → RealSubfieldPlacesOutside σ0.S → ℂ}
    (hgood : ∀ v ∉ T, Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v) ∧ IsSat (φ.F v) (χ v) ∧ (∀ j, ‖χ v j‖ = 1))
    (hFE : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v, FunctionalEquationHypothesis (ψ.at v.1) (φ.F v) (Λ v) (KN v) (KD v) (𝒲 v.1) (ℒ.at σ v.1) (c31 σ v))
    (h : ∃ pk : LocalPack m σ0 φ, pk.T = T ∧ pk.v2 = v2 ∧
      (∀ v ∉ T, pk.ℓA v = fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹) ∧
      ∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, ∀ v ∈ T, pk.ℓA v = 1 ∧ pk.ℓB v = 1 ∧ ∃ κ : ℂ, κ ≠ 0 ∧
        ∃ fB : ℂ → LocalEvenUnitary n v.1 → FnL n v.1, d.fB v = (fun s => κ • fB s) ∧ X v (Λ v) (KN v) (KD v) (pk.p v) (d.fA v) fB ∧
          ∀ σ, pk.c σ v = (c31 σ v)⁻¹ * κ) : ExistsReferenceLocalPack (m := m) (ℒ := ℒ) φ Cand X := by
  obtain ⟨pk, hT, h2, hA, hd⟩ := h
  refine ⟨pk, h2 ▸ hv2, ⟨χ, fun v hv => ?_⟩, fun ξ hξ => ?_⟩
  · rw [hT] at hv; exact ⟨(hgood v hv).1, (hgood v hv).2.1, (hgood v hv).2.2.1, (hgood v hv).2.2.2, hA v hv⟩
  · obtain ⟨d, hd⟩ := hd ξ hξ
    refine ⟨d, fun v hv => ?_⟩
    rw [hT] at hv
    obtain ⟨e1, e2, κ, hκ, fB, e3, hx, e4⟩ := hd v hv
    exact ⟨e1, e2, Λ v, KN v, KD v, fun σ => c31 σ v, κ, hκ, fB, e3, hx, fun σ => ⟨e4 σ, fun 𝒲 z h => hFE σ 𝒲 z h v⟩⟩
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem S_closed : ∀ w ∈ σ0.S, cP w ∈ σ0.S := by
  classical
  intro w hw
  simp only [Sigma0.S, Finset.mem_union, Finset.mem_image] at hw ⊢
  rcases hw with h | ⟨u, hu, rfl⟩
  · exact Or.inr ⟨w, h, rfl⟩
  · exact Or.inl (by rwa [conjPlace_conjPlace₆])
theorem choices (H : Hyps) (φ : Datum σ0.S n b0) (n1 : 1 ≤ n) (hU : Unr E) :
    ∃ (Λ : ∀ v : RealSubfieldPlacesOutside σ0.S, FunctionalsOverPlaces (φ.F v)) (χ : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v)) (mn md : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ),
      (∀ v, IsUnramifiedAdditiveDatum (ψ.at v.1) ∧ IwasawaProperties n v.1 ∧ IsJacquetFunctionalOverPlaces (φ.F v) (ψ.at v.1) (Λ v) ∧ FlatFamilyAndSectionProperties (ψ.at v.1) (φ.F v) (Λ v) ∧
        StRat (ψ.at v.1) (φ.F v) ∧ CasselmanShalikaFamilies (ψ.at v.1) (φ.F v) ∧ UnramifiedZetaComputation n (ψ.at v.1)) ∧
      (∀ v, Odd (ψ.at v.1) → IsUnramifiedFamily (φ.F v) → IsSat (φ.F v) (χ v) ∧ (∀ j, ‖χ v j‖ = 1) ∧
        IntertwinerSphericalSectionFormula (ψ.at v.1) (φ.F v) (χ v) true (mn v) (md v)) := by
  have P := fun v : RealSubfieldPlacesOutside σ0.S => place H n1 hU ψ v.1 (φ.F v)
  have hΛ : ∀ v : RealSubfieldPlacesOutside σ0.S, ∃ Λ, IsJacquetFunctionalOverPlaces (φ.F v) (ψ.at v.1) Λ := fun v => (P v).2.2.1
  choose Λ hJ using hΛ
  have hχ : ∀ v : RealSubfieldPlacesOutside σ0.S, ∃ χ : ZZ (φ.F v), Odd (ψ.at v.1) → IsUnramifiedFamily (φ.F v) → IsSat (φ.F v) χ ∧ ∀ j, ‖χ j‖ = 1 :=
    fun v => by
      by_cases h : Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v)
      · obtain ⟨χ, h1, h2⟩ := (((P v).2.2.2.2.2.1 h.1).2 h.2).1
        exact ⟨χ, fun _ _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose χ hχ using hχ
  have hm : ∀ v : RealSubfieldPlacesOutside σ0.S, ∃ mn md : ZZ (φ.F v) → ℂ, Odd (ψ.at v.1) → IsUnramifiedFamily (φ.F v) →
      IntertwinerSphericalSectionFormula (ψ.at v.1) (φ.F v) (χ v) true mn md := fun v => by
    by_cases h : Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v)
    · obtain ⟨mn, md, h1, h2, h3, h4, -, h6⟩ := H.ms E n v.1 (ψ.at v.1) n1 (P v).1 (φ.F v) ⊥ h.1 h.2 (χ v)
        (hχ v h.1 h.2).1 (hχ v h.1 h.2).2 true
      exact ⟨mn, md, fun _ _ => ⟨h1, h2, h3, h4, h6⟩⟩
    · exact ⟨0, 0, fun a b => (h ⟨a, b⟩).elim⟩
  choose mn md hm using hm
  refine ⟨Λ, χ, mn, md, fun v => ⟨(P v).1, (P v).2.1, hJ v, (P v).2.2.2.1 _ (hJ v), (P v).2.2.2.2.1,
    (P v).2.2.2.2.2.1, (P v).2.2.2.2.2.2⟩, fun v ho hu => ⟨(hχ v ho hu).1, (hχ v ho hu).2, hm v ho hu⟩⟩
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
def BadPlaceHypotheses (φ : Datum σ0.S n b0) (Cand : Set (RealSubfieldPlacesOutside σ0.S))
    (X : ∀ v : RealSubfieldPlacesOutside σ0.S, FunctionalsOverPlaces (φ.F v) → (ZZ (φ.F v) → ℂ) → (ZZ (φ.F v) → ℂ) → (ℂ → ℂ) →
      (ℂ → LocalEvenUnitary n v.1 → FnL n v.1) → (ℂ → LocalEvenUnitary n v.1 → FnL n v.1) → Prop) : Prop :=
  (∀ v (Λ : FunctionalsOverPlaces (φ.F v)), IsJacquetFunctionalOverPlaces (φ.F v) (ψ.at v.1) Λ → ∀ KN KD, Laurent (residueCardAbove v.1) KN → Laurent (residueCardAbove v.1) KD → NonzeroOnDiagonalLines KD →
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v.1) p ∧ p ≠ 0 ∧ IsLocalZetaDatum (ψ.at v.1) (φ.F v) Λ (φ.Z v) b0 KN KD False False 1 1 p gen
      (X v Λ KN KD p)) ∧
  ∀ v ∈ Cand, ∀ (Λ : FunctionalsOverPlaces (φ.F v)), IsJacquetFunctionalOverPlaces (φ.F v) (ψ.at v.1) Λ → ∀ KN KD, Laurent (residueCardAbove v.1) KN →
    Laurent (residueCardAbove v.1) KD → NonzeroOnDiagonalLines KD → ((∃ σ 𝒲 z, InT m σ0 σ 𝒲 z) → ∀ χ, IsSat (φ.F v) χ → (∀ j, ‖χ j‖ = 1) →
      ∀ mn md, IntertwinerSphericalSectionFormula (ψ.at v.1) (φ.F v) χ true mn md →
        ∀ z, KN z * (md z * invAsaiLValueAtOne (yD (yV (φ.F v) χ z))) = mn z * invAsaiLValueAtOne (yV (φ.F v) χ z) * KD z) →
    ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v.1) p ∧ p ≠ 0 ∧ IsLocalZetaDatum (ψ.at v.1) (φ.F v) Λ (φ.Z v) b0 KN KD False True 1 1 p gen
      (X v Λ KN KD p)
theorem exists_referenceLocalPack_without_lift (H : Hyps) (φ : Datum σ0.S n b0) (n1 : 1 ≤ n) (hb0 : 0 ≤ b0) (hU : Unr E) {Cand : Set (RealSubfieldPlacesOutside σ0.S)}
    (hCand : Cand.Infinite) {X} (hP : BadPlaceHypotheses (m := m) φ Cand X) (h𝒯 : ¬ ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z) :
    ExistsReferenceLocalPack (m := m) (ℒ := ℒ) φ Cand X := by
  classical
  obtain ⟨Λ, χ, mn, md, hloc, hg⟩ := choices H φ n1 hU
  have hc := (pkCof E σ0.S n b0 φ ψ S_closed).1
  set Tb := (eventually_cofinite.1 hc).toFinset
  obtain ⟨v2, hv2C, hv2T⟩ := (hCand.diff Tb.finite_toSet).nonempty
  set T := insert v2 Tb
  have hTg : ∀ v ∉ T, Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v) := fun v hv => by
    have : v ∉ Tb := fun h => hv (Finset.mem_insert_of_mem h)
    simpa [Tb] using this
  set KN : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ := fun v => if v ∈ T then fun _ => 1 else fun z => mn v z * invAsaiLValueAtOne (yV (φ.F v) (χ v) z)
  set KD : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ := fun v => if v ∈ T then fun _ => 1 else
    fun z => md v z * invAsaiLValueAtOne (yD (yV (φ.F v) (χ v) z))
  have vac : ∀ σ 𝒲 z, ¬ InT m σ0 σ 𝒲 z := fun σ 𝒲 z h => h𝒯 ⟨σ, 𝒲, z, h⟩
  refine finish (c31 := fun _ _ => 1) (KN := KN) (KD := KD) (Λ := Λ) hv2C (T := T)
    (fun v hv => ⟨(hTg v hv).1, (hTg v hv).2, (hg v (hTg v hv).1 (hTg v hv).2).1, (hg v (hTg v hv).1 (hTg v hv).2).2.1⟩)
    (fun σ 𝒲 z h => (vac σ 𝒲 z h).elim) ?_
  refine core_gen φ n1 hb0 S_closed T v2 (Finset.mem_insert_self _ _) Λ KN KD χ mn md hloc
    (fun v p => X v (Λ v) (KN v) (KD v) p) (fun v hv => ?_) (fun v hv => ?_) (fun _ _ => 1) 0 1 one_ne_zero
    (fun σ 𝒲 z h => (vac σ 𝒲 z h).elim) (fun σ 𝒲 z h => (vac σ 𝒲 z h).elim) fun σ 𝒲 z h => (vac σ 𝒲 z h).elim
  · have e1 : KN v = fun _ => 1 := if_pos hv
    have e2 : KD v = fun _ => 1 := if_pos hv
    rw [e1, e2]
    by_cases h2 : v = v2
    · subst h2
      rw [eq_true (rfl : v = v)]
      exact hP.2 v hv2C (Λ v) (hloc v).2.2.1 _ _ (Laurent.const 1) (Laurent.const 1) (fun _ => ⟨0, one_ne_zero⟩)
        fun h => (h𝒯 h).elim
    · rw [eq_false h2]
      exact hP.1 v (Λ v) (hloc v).2.2.1 _ _ (Laurent.const 1) (Laurent.const 1) fun _ => ⟨0, one_ne_zero⟩
  · obtain ⟨ho, hu⟩ := hTg v hv
    obtain ⟨h1, h2, h3⟩ := hg v ho hu
    exact ⟨ho, hu, h1, h2, h3, if_neg hv, if_neg hv⟩
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
def gammaFactorProportionalityConstant (h31 : GammaFactorProportionality m σ0 ℒ) {σ' : Rep E n} {𝒲' : WMs E n} {z'} (h' : InT m σ0 σ' 𝒲' z') (σ : Rep E n) : V E → ℂ :=
  open Classical in
  if h : ∃ 𝒲 z, InT m σ0 σ 𝒲 z then Classical.choose (h31 σ h.choose h.choose_spec.choose σ' 𝒲' z'
    h.choose_spec.choose_spec h') else fun _ => 1
theorem gammaFactorProportionalityConstant_spec (H : Hyps) (n1 : 1 ≤ n) (hU : Unr E) (h31 : GammaFactorProportionality m σ0 ℒ) {σ' 𝒲' z'} (h' : InT m σ0 σ' 𝒲' z')
    {σ 𝒲 z} (h : InT m σ0 σ 𝒲 z) : (∀ v, gammaFactorProportionalityConstant h31 h' σ v ≠ 0) ∧
    (∀ v, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v → IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v → gammaFactorProportionalityConstant h31 h' σ v = 1) ∧ ∏ᶠ v, gammaFactorProportionalityConstant h31 h' σ v = 1 ∧
    ∀ v (𝔉 : FamilyOverPlaces n v) Λ a b a' b', IsJacquetFunctionalOverPlaces 𝔉 (ψ.at v) Λ → IsGamma 𝔉 Λ (𝒲 v) a b → IsGamma 𝔉 Λ (𝒲' v) a' b' →
      ∀ y, a y * gN 𝔉 (ℒ.at σ v) y * (b' y * gD 𝔉 (ℒ.at σ' v) y) =
        gammaFactorProportionalityConstant h31 h' σ v * (a' y * gN 𝔉 (ℒ.at σ' v) y) * (b y * gD 𝔉 (ℒ.at σ v) y) := by
  have hh : ∃ 𝒲 z, InT m σ0 σ 𝒲 z := ⟨𝒲, z, h⟩
  have e : gammaFactorProportionalityConstant h31 h' σ = Classical.choose (h31 σ hh.choose hh.choose_spec.choose σ' 𝒲' z'
    hh.choose_spec.choose_spec h') := by rw [gammaFactorProportionalityConstant, dif_pos hh]
  have sp := Classical.choose_spec (h31 σ hh.choose hh.choose_spec.choose σ' 𝒲' z' hh.choose_spec.choose_spec h')
  rw [← e] at sp
  have h1 := hh.choose_spec.choose_spec
  have eW : 𝒲 = hh.choose := H.comp E n ψ m σ 𝒲 _ n1 hU h.1 h.2.1 h.2.2.1 h1.2.2.1
  rw [eW]
  exact sp
theorem monomialTwistFactor_ne_zero (σ0 : Sigma0 ψ n κ) (k : Pl E → ℤ) (z : Pl E → ℂ) : monomialTwistFactor σ0 k z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w _ => by simp [Complex.cpow_eq_zero_iff, (residueCard_pos₃ w).ne']
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem exists_referenceLocalPack_of_lift (H : Hyps) (φ : Datum σ0.S n b0) (n1 : 1 ≤ n) (hb0 : 0 ≤ b0) (hU : Unr E) (hL : Lift m σ0 ℒ)
    (h31 : GammaFactorProportionality m σ0 ℒ) {Cand : Set (RealSubfieldPlacesOutside σ0.S)} (hCand : Cand.Infinite) {X} (hP : BadPlaceHypotheses (m := m) φ Cand X)
    {σ' 𝒲' z'} (h' : InT m σ0 σ' 𝒲' z') : ExistsReferenceLocalPack (m := m) (ℒ := ℒ) φ Cand X := by
  classical
  have q := fun v : RealSubfieldPlacesOutside σ0.S => q1 v.1
  obtain ⟨Λ, χ, mn, md, hloc, hg⟩ := choices H φ n1 hU
  have hcof := pkCof E σ0.S n b0 φ ψ S_closed
  have hgd' : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 := hcof.2.1 _ (hL.good σ' 𝒲' z' h')
  set Tb := (eventually_cofinite.1 (hcof.1.and hgd')).toFinset
  obtain ⟨v2, hv2C, hv2T⟩ := (hCand.diff Tb.finite_toSet).nonempty
  set T := insert v2 Tb
  have hTb : ∀ v ∉ Tb, (Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v)) ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 := fun v hv => by
    have : Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v) ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 := by simpa [Tb] using hv
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  have hTg : ∀ v ∉ T, (Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v)) ∧ IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 := fun v hv =>
    hTb v fun h => hv (Finset.mem_insert_of_mem h)
  have gam : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v : RealSubfieldPlacesOutside σ0.S, ∃ θ, 0 ≤ θ ∧ θ < 1 / 2 ∧ OddUnitaryExponentBound (𝒲 v.1) θ ∧
      ∃ a b, IsGamma (φ.F v) (Λ v) (𝒲 v.1) a b := fun σ 𝒲 z h v => by
    obtain ⟨θ, hθ, hE⟩ := hL.exp σ 𝒲 z h v.1
    exact ⟨max θ 0, le_max_right _ _, max_lt hθ (by norm_num), exponentBound_mono_of_le hE (le_max_left _ _),
      H.g24 E n v.1 (ψ.at v.1) n1 (hloc v).1 (φ.F v) (𝒲 v.1) θ hθ (h.2.2.1.1 v.1) hE (Λ v) (hloc v).2.2.1⟩
  have gam' := gam σ' 𝒲' z' h'
  choose θ' hθ0' hθ' hE' a' b' hab' using gam'
  have unr' : ∀ v : RealSubfieldPlacesOutside σ0.S, Odd (ψ.at v.1) → IsUnramifiedFamily (φ.F v) → IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v.1 → ∀ χ', IsSat (φ.F v) χ' →
      ∀ mn' md', IntertwinerSphericalSectionFormula (ψ.at v.1) (φ.F v) χ' true mn' md' → ∀ z,
        a' v z * gN (φ.F v) (ℒ.at σ' v.1) z * (md' z * invAsaiLValueAtOne (yD (yV (φ.F v) χ' z))) =
          mn' z * invAsaiLValueAtOne (yV (φ.F v) χ' z) * (b' v z * gD (φ.F v) (ℒ.at σ' v.1) z) :=
    fun v ho hu hG χ' hχ' mn' md' hM => H.unr E n v.1 (ψ.at v.1) n1 (hloc v).1 (φ.F v) ⊥ ho hu χ' hχ' mn' md' hM
      (𝒲' v.1) (ℒ.at σ' v.1) (Λ v) (a' v) (b' v) (θ' v) (hθ' v) (h'.2.2.1.1 v.1) (hE' v) hG.2 (hloc v).2.2.1 (hab' v)
  set KN : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ := fun v => if v ∈ T then fun z => a' v z * gN (φ.F v) (ℒ.at σ' v.1) z
    else fun z => mn v z * invAsaiLValueAtOne (yV (φ.F v) (χ v) z)
  set KD : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ := fun v => if v ∈ T then fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z
    else fun z => md v z * invAsaiLValueAtOne (yD (yV (φ.F v) (χ v) z))
  have lX : ∀ v, Laurent (residueCardAbove v.1) fun z => a' v z * gN (φ.F v) (ℒ.at σ' v.1) z := fun v =>
    (hab' v).1.mul (laurent_gammaNumerator _ _)
  have lY : ∀ v, Laurent (residueCardAbove v.1) fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z := fun v =>
    (hab' v).2.1.mul (lgD _ _)
  have nY : ∀ v, NonzeroOnDiagonalLines fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z := fun v =>
    nonzeroOnDiagonalLines_mul (q v) (hab' v).2.1 (lgD _ _) (hab' v).2.2.1 (basicL hL h' v.1 (φ.F v)).2.2
  obtain ⟨k, hk⟩ := constantsFromUnramifiedTwist_of_TNV H.nv E n κ ψ m σ0 ℒ n1 hU hL H.ok H.fl H.g24 H.tw σ' 𝒲' z' h'
  set c31 : Rep E n → RealSubfieldPlacesOutside σ0.S → ℂ := fun σ v => gammaFactorProportionalityConstant h31 h' σ v.1
  have hFE : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v, FunctionalEquationHypothesis (ψ.at v.1) (φ.F v) (Λ v) (KN v) (KD v) (𝒲 v.1) (ℒ.at σ v.1) (c31 σ v) ∧
      ZetaIntegralSphericalSection (ψ.at v.1) (φ.F v) (𝒲 v.1) := by
    intro σ 𝒲 z h v
    have sp := gammaFactorProportionalityConstant_spec H n1 hU h31 h' h
    obtain ⟨θ, hθ0, hθ, hE, a, b, hab⟩ := gam σ 𝒲 z h v
    have e31 := fun y => sp.2.2.2 v.1 (φ.F v) (Λ v) a b (a' v) (b' v) (hloc v).2.2.1 hab (hab' v) y
    refine ⟨⟨h.2.2.1.1 v.1, ⟨θ, hθ0, hθ, hE⟩, H.a22 E n v.1 (ψ.at v.1) n1 (hloc v).1 (φ.F v) (𝒲 v.1), sp.1 v.1,
      (basicL hL h v.1 (φ.F v)).1, a, b, hab, ?_⟩, H.c22 E n v.1 (ψ.at v.1) n1 (hloc v).1 (φ.F v) (𝒲 v.1)⟩
    by_cases hv : v ∈ T
    · intro y
      simp only [KN, KD, if_pos hv]
      linear_combination e31 y
    · obtain ⟨⟨ho, hu⟩, hG⟩ := hTg v hv
      obtain ⟨hχ, hn, hM⟩ := hg v ho hu
      simp only [KN, KD, if_neg hv]
      exact rel_good (a := a) (b := b) (gN := gN (φ.F v) (ℒ.at σ v.1)) (gD := gD (φ.F v) (ℒ.at σ v.1))
        (X := fun z => a' v z * gN (φ.F v) (ℒ.at σ' v.1) z) (Y := fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z)
        (K := fun z => md v z * invAsaiLValueAtOne (yD (yV (φ.F v) (χ v) z))) (N := fun z => mn v z * invAsaiLValueAtOne (yV (φ.F v) (χ v) z))
        (c := c31 σ v) hab.1 hab.2.1 (laurent_gammaNumerator _ _) (lgD _ _) (hM.2.1.mul (SphericalSections.laurent_iAs (SphericalSections.lyD (χ v) hn)))
        (hM.1.mul (SphericalSections.laurent_iAs (SphericalSections.lyV (χ v)))) (lY v) (ne_zero_of_nonzeroOnDiagonalLines (nY v)) (fun y => by linear_combination e31 y)
        fun y => by linear_combination unr' v ho hu hG (χ v) hχ (mn v) (md v) hM y
  refine finish (c31 := c31) (KN := KN) (KD := KD) (Λ := Λ) hv2C (T := T)
    (fun v hv => ⟨(hTg v hv).1.1, (hTg v hv).1.2, (hg v (hTg v hv).1.1 (hTg v hv).1.2).1,
      (hg v (hTg v hv).1.1 (hTg v hv).1.2).2.1⟩) (fun σ 𝒲 z h v => (hFE σ 𝒲 z h v).1) ?_
  refine core_gen φ n1 hb0 S_closed T v2 (Finset.mem_insert_self _ _) Λ KN KD χ mn md hloc
    (fun v p => X v (Λ v) (KN v) (KD v) p) (fun v hv => ?_) (fun v hv => ?_) c31 k (monomialTwistFactor σ0 k z') (monomialTwistFactor_ne_zero _ _ _)
    hFE (fun σ 𝒲 z h => ?_) fun σ 𝒲 z h => ?_
  · have e1 : KN v = fun z => a' v z * gN (φ.F v) (ℒ.at σ' v.1) z := if_pos hv
    have e2 : KD v = fun z => b' v z * gD (φ.F v) (ℒ.at σ' v.1) z := if_pos hv
    by_cases h2 : v = v2
    · subst h2
      rw [eq_true (rfl : v = v)]
      refine hP.2 v hv2C (Λ v) (hloc v).2.2.1 _ _ (e1 ▸ lX v) (e2 ▸ lY v) (e2 ▸ nY v) fun _ χ' hχ' _ mn' md' hM z => ?_
      obtain ⟨⟨ho, hu⟩, hG⟩ := hTb v hv2T
      rw [e1, e2]
      linear_combination unr' v ho hu hG χ' hχ' mn' md' hM z
    · rw [eq_false h2]
      exact hP.1 v (Λ v) (hloc v).2.2.1 _ _ (e1 ▸ lX v) (e2 ▸ lY v) (e2 ▸ nY v)
  · obtain ⟨⟨ho, hu⟩, -⟩ := hTg v hv
    obtain ⟨h1, h2, h3⟩ := hg v ho hu
    exact ⟨ho, hu, h1, h2, h3, if_neg hv, if_neg hv⟩
  · filter_upwards [hcof.2.1 _ (hL.good σ 𝒲 z h), hgd', hcof.1] with v hgs hgs' ⟨ho, hu⟩
    obtain ⟨hχ, hn, -⟩ := hg v ho hu
    refine ⟨(gammaFactorProportionalityConstant_spec H n1 hU h31 h' h).2.1 v.1 hgs hgs', hgs, fun W hW W' hW' h1 h2 => ?_,
      fun t ht w i => satakeParameterTrivialBound_holds E n v.1 (φ.F v) (χ v) (ℒ.at σ v.1) t n1 hu hχ hn ht (rootsL hL h v.1 (φ.F v)) w i⟩
    have hWM := h.2.2.1.1 v.1
    exact (H.sph E n v.1 (ψ.at v.1) n1 (hloc v).1 ho).2 (𝒲 v.1) ⟨hWM.1, fun W hW u hu g => hWM.2.1 W hW u hu g⟩
      W hW W' hW' h1 h2
  · have sp := gammaFactorProportionalityConstant_spec H n1 hU h31 h' h
    have fin : (Function.mulSupport (gammaFactorProportionalityConstant h31 h' σ)).Finite := by
      refine (eventually_cofinite.1 ((hL.good σ 𝒲 z h).and (hL.good σ' 𝒲' z' h'))).subset fun v hv => ?_
      simp only [Function.mem_mulSupport] at hv
      exact fun e => hv (sp.2.1 v e.1 e.2)
    rw [pkFin E n κ ψ σ0 _ fin sp.2.2.1, hk σ 𝒲 z h _ ⟨sp.1, sp.2.2.2⟩, mul_assoc, inv_mul_cancel₀ (monomialTwistFactor_ne_zero _ _ _),
      mul_one]
end UnitaryLift.Pk
end
end
