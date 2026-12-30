import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.HasseWeil
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.FieldTransport
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace ModularityOverCMFields
namespace ModularityOverSubfields
variable {K : Fld} [NumberField K]

theorem mem_iff_mem_place_asIdeal (P : Ideal Zb) (hP : P.IsMaximal) (x : 𝓞 K) (z : Zb) (hz : (z : Qb) = algebraMap K Qb x) :
    z ∈ P ↔ x ∈ (TotallyRealModularity.pl K P hP).asIdeal := by
  have e : z = algebraMap (𝓞 K) Zb x := RingOfIntegers.ext hz
  rw [e]; rfl

theorem brK (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) (P : Ideal Zb) (hP : P.IsMaximal) :
    EllipticTateModule.IsEllipticCurveOver K (W.map (algebraMap K Qb)) ∧ EllipticTateModule.normOfPlaceUnder K P = TotallyRealModularity.q (TotallyRealModularity.pl K P hP) ∧
      (TotallyRealModularity.Good W (TotallyRealModularity.pl K P hP) → EllipticTateModule.GoodAt K (W.map (algebraMap K Qb)) P (TotallyRealModularity.a W (TotallyRealModularity.pl K P hP))) :=
  let h := EllipticTateModule.br K (algebraMap K Qb) K W (TotallyRealModularity.pl K P hP) P
    (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩) hΔ hP (mem_iff_mem_place_asIdeal P hP)
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem ovr (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) : EllipticTateModule.IsEllipticCurveOver K (W.map (algebraMap K Qb)) := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
  exact (brK W hΔ P hP).1

theorem satakeParameter_curve_eq_pair (W : WeierstrassCurve K) (v : TotallyRealModularity.Pl K) {α β : ℂ} (ab : α * β = 1)
    (tr : ((√(TotallyRealModularity.q v) : ℝ) : ℂ) * (α + β) = TotallyRealModularity.a W v) : TotallyRealModularity.sE W v = {α, β} := by
  have ht : (TotallyRealModularity.a W v : ℂ) / ((√(TotallyRealModularity.q v) : ℝ) : ℂ) = α + β :=
    (div_eq_iff (TotallyRealModularity.ModularityQuadraticParameters.sqrt_ne (TotallyRealModularity.ModularityStatementComparison.q_pos v))).2 (by rw [← tr]; ring)
  have hp : (X ^ 2 - C (α + β) * X + 1 : ℂ[X]) = (X - C α) * (X - C β) := by
    have h1 : (1 : ℂ[X]) = C α * C β := by rw [← C_mul, ab, C_1]
    rw [h1, C_add]; ring
  rw [TotallyRealModularity.sE, ht, hp, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl

theorem of_pair (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) {A : AutomorphicTensorProduct.Isob K}
    (h : ∀ P hP a, EllipticTateModule.GoodAt K (W.map (algebraMap K Qb)) P a → AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt K P hP).v ∧
      ∃ α β : ℂ, AutomorphicTensorProduct.satI A (PolarisedDeformation.pt K P hP).v = {α, β} ∧ α * β = 1 ∧ (√(EllipticTateModule.normOfPlaceUnder K P) : ℝ) * (α + β) = a)
    (P : Ideal Zb) (hP : P.IsMaximal) (hg : TotallyRealModularity.Good W (TotallyRealModularity.pl K P hP)) :
    AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt K P hP).v ∧ TotallyRealModularity.sI A P hP = TotallyRealModularity.sE W (TotallyRealModularity.pl K P hP) := by
  obtain ⟨-, hq, h1⟩ := brK W hΔ P hP
  obtain ⟨s, α, β, e, ab, tr⟩ := h P hP _ (h1 hg)
  rw [hq] at tr
  exact ⟨s, e.trans (satakeParameter_curve_eq_pair W _ ab tr).symm⟩

theorem rat {W : WeierstrassCurve Qb} {f : EllipticTateModule.Pt W →+ EllipticTateModule.Pt W} (h : TotallyRealModularity.X.IsRational W f) : EllipticTateModule.RatEnd W f := by
  obtain ⟨p₁, p₂, d, hf⟩ := h
  refine ⟨p₁, d, p₂, d, hf.subset fun P hP hn => hP ?_⟩
  obtain ⟨x, y, h, h', e, hd, hfP⟩ := hn
  exact ⟨x, y, h, e, hd, hd, h', hfP⟩

theorem ent' {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (hE : EllipticTateModule.UnitaryHeckeCharacterCM.T.PartialLFunctionEntire) {A : AutomorphicTensorProduct.Isob k}
    (hU : AutomorphicTensorProduct.Unit A) (hi : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) (σ : k ≃+* F) (W : WeierstrassCurve F)
    (hk : ∀ v, TotallyRealModularity.Good W v → AutomorphicTensorProduct.SphI A (AutomorphicRepresentationsGL.plE σ v) ∧ AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v) = TotallyRealModularity.sE W v ∧
      SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v) = TotallyRealModularity.q v) : TotallyRealModularity.Ent W := by
  intro Sf hSf
  let e := AutomorphicRepresentationsGL.plE σ
  have mem : ∀ v, e v ∈ Sf.image e ↔ v ∈ Sf := fun v => by simp
  obtain ⟨L, hL, hP⟩ := hE k A (Sf.image e) hU (EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.no_abs hi) (fun u hu => by
      have h : e.symm u ∉ Sf := fun h => hu (Finset.mem_image.2 ⟨_, h, e.apply_symm_apply u⟩)
      have := (hk _ (hSf _ h)).1
      rwa [show AutomorphicRepresentationsGL.plE σ (e.symm u) = u from e.apply_symm_apply u] at this)
  refine ⟨L, hL, fun z hz => ?_⟩
  convert ((e.subtypeEquiv fun v => not_congr (mem v).symm).hasProd_iff).2 (hP z hz) using 2 with v
  obtain ⟨-, hs, hq⟩ := hk v.1 (hSf _ v.2)
  show _ = (((AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v.1)).map fun α => 1 - α * (SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v.1) : ℂ) ^ (1 / 2 - z)).prod)⁻¹
  rw [hq, TotallyRealModularity.RealJInvariantHasseWeil.factor W v.1 hs z]
end ModularityOverSubfields

theorem modFOf : ModFOf := by
  intro cmq asm big m2 l4 K _ _ W _
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hO := ModularityOverSubfields.ovr W hΔ
  by_cases hd : EllipticTateModule.IsDihedralCurve K (W.map (algebraMap K Qb))
  · obtain ⟨f, hr, hn⟩ := cmq K _ hO hd
    obtain ⟨A, hU, hk, hi, hg⟩ := asm K _ f hO (ModularityOverSubfields.rat hr) hn
    exact ⟨A, hU, hk, hi, ModularityOverSubfields.of_pair W hΔ hg⟩
  by_cases ha : IsModularByHeckeCharacters K (W.map (algebraMap K Qb))
  · obtain ⟨A, hU, -, hk, hi, hg⟩ := ha
    exact ⟨A, hU, hk, hi, ModularityOverSubfields.of_pair W hΔ hg⟩
  have hb := big K _ hO hd ha
  obtain ⟨π, hW, hM⟩ := m2 K W hb
  have hL := l4 K W hb π hW hM
  refine ⟨{AutomorphicTensorProduct.cf π two_pos}, ?_, ?_, ?_, fun P hP hg => ?_⟩
  · intro c hc
    rw [Multiset.mem_singleton] at hc
    subst hc
    exact hW.1
  · simp [AutomorphicTensorProduct.rank]
  · intro φ
    exact TotallyRealModularity.WeierstrassTwists.inf_A _ (fun w => by simpa [TotallyRealFunctoriality.coI] using hW.2.1 w) φ
  · obtain ⟨⟨_, hS⟩, h⟩ := hL P hP hg
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [Multiset.mem_singleton] at hc
      subst hc
      exact hS
    · simpa [TotallyRealModularity.sI, AutomorphicTensorProduct.satI] using h

theorem modTOf : ModTOf := by
  intro hE mf K _ _ _ W _
  obtain ⟨f, k, _, _, _, _, s, σ, -, -, -, hcm⟩ := RamanujanSelberg.ClauseTransportFieldIso.mod1 ℚ K
  have : IsCMField k := hcm inferInstance
  obtain ⟨A, hU, -, hi, hG⟩ := mf k (W.map (σ.symm : K →+* k))
  have hk := TotallyRealModularity.RealJInvariantHasseWeil.key σ W hG
  have hw := TotallyRealModularity.hw2 TotallyRealModularity.gm K W (TotallyRealModularity.RealJInvariantHasseWeil.hasse σ W W.isUnit_Δ.ne_zero) (ModularityOverSubfields.ent' hE hU hi σ W hk)
  obtain ⟨ple, hpl, S, hSU, hSS, hSI⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.trans σ.symm A hU
  have hp : ∀ v, ple (AutomorphicRepresentationsGL.plE σ v) = v := fun v => by
    refine HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
    rw [hpl]
    refine (AutomorphicRepresentationsGL.over_placeTransport σ v _).trans ?_
    have : RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (σ.symm : K →+* k) y) = y := by
      ext; simp
    rw [this]
  have hSat : ∀ v, TotallyRealModularity.Good W v → S.HasIsobaricSatakeParameters v (TotallyRealModularity.sE W v) := fun v hv => by
    obtain ⟨h1, h2, -⟩ := hk v hv
    have := hSS _ h1
    rwa [h2, hp] at this
  have : Infinite (HeightOneSpectrum (𝓞 K)) := CyclicBaseChange.TemperedSystemBasics.infinite_finitePlaces₂
  obtain ⟨v0, h0⟩ := ((TotallyRealModularity.gm K W).2).exists
  refine ⟨⟨S, ?_, hSU, fun τ => ?_, fun v hv => ?_⟩, hw⟩
  · have := EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.rank_of_sat (hSat v0 h0)
    obtain ⟨α, β, e, -⟩ := TotallyRealModularity.SatoTateDeduction.exists_sE_eq_pair_mul_eq_one W v0
    rw [e] at this
    simpa using this
  · have := hSI (τ.comp (σ : k →+* K))
    rw [hi, RingHom.comp_assoc] at this
    simpa using this
  · obtain ⟨α, β, e, ab, tr⟩ := TotallyRealModularity.SatoTateDeduction.exists_sE_eq_pair_mul_eq_one W v
    refine ⟨α, β, e ▸ hSat v hv, ab, ?_⟩
    rw [tr]
    field_simp [TotallyRealModularity.ModularityQuadraticParameters.sqrt_ne (TotallyRealModularity.ModularityStatementComparison.q_pos v)]

end ModularityOverCMFields
