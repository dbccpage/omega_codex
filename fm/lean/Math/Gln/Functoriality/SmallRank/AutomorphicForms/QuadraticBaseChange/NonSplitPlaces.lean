import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.MellinTransforms
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)

namespace CharacterTwistFactors
variable {X : Pt} {ψ : AddChar X.K Circle}

theorem lp_mv (G : GoodPsi X ψ) {μ θ ν : Chr X} (hμ : Continuous μ) (hθ : Continuous θ) (hν : Continuous ν) :
    AutomorphicTensorProduct.InverseLocalLPolynomial ψ (ch μ) (ch (θ * ν)) = AutomorphicTensorProduct.InverseLocalLPolynomial ψ (ch (θ * μ)) (ch ν) := by
  have cμ := cuspidal_charClass hμ
  have cν := cuspidal_charClass hν
  rw [← twist_charClass θ ν, ← AutomorphicTensorProduct.lp_tw_move G cμ.pos cν.pos (cμ.gp G) (cν.gp G) hθ, twist_charClass]

theorem localLPoly_dual_char_mul_swap (G : GoodPsi X ψ) {μ θ ν : Chr X} (hμ : Continuous μ) (hθ : Continuous θ) (hν : Continuous ν) :
    AutomorphicTensorProduct.InverseLocalLPolynomial ψ (mirrorClass (ch μ)) (mirrorClass (ch (θ * ν))) = AutomorphicTensorProduct.InverseLocalLPolynomial ψ (mirrorClass (ch (θ * μ))) (mirrorClass (ch ν)) := by
  rw [classDual_character, classDual_character, classDual_character, classDual_character, mul_inv θ ν, mul_inv θ μ]
  exact lp_mv G (cont_inv' hμ) (cont_inv' hθ) (cont_inv' hν)

theorem gam_mv (G : GoodPsi X ψ) {μ θ ν : Chr X} (hμ : Continuous μ) (hθ : Continuous θ) (hν : Continuous ν) :
    gam (ch μ) (ch (θ * ν)) ψ = gam (ch (θ * μ)) (ch ν) ψ := by
  have cμ := cuspidal_charClass hμ
  have cν := cuspidal_charClass hν
  rw [← twist_charClass θ ν, ← gam_tw_move G hθ cμ.pos cν.pos (cμ.gp G) (cν.gp G), twist_charClass]
end CharacterTwistFactors

theorem nonsplit_local_factors [Fact AutomorphicRepresentationsGL.CharCusp] (gl : Glob) (ex : LocalExponentBounds) : NonsplitLocalFactorsMatch := by
  intro k k' _ _ s σ η C π Sg θ μ c v w uπ uS uθ uμ hov hs H
  obtain rfl : und C.le w = v := mem_placesOver₆.1 (hov ▸ Finset.mem_singleton_self w)
  set v := und C.le w with hv
  obtain ⟨Z, hZ, hb, -⟩ := sph_supp gl ex uπ hs
  have hDw := Dw_eq_map_of_supp_eq_unramified (h := C.le) (θ := θ) hs hZ
  have G := WeilDeligneTheory.F.psi_good (ptV k v)
  have G' := WeilDeligneTheory.F.psi_good (ptV k' w)
  have cθ := continuous_heckeChar_localChar θ w
  have cμ := continuous_heckeChar_localChar μ w
  have cτ : Continuous (lch θ w * lch μ w) := by
    rw [← localChar_mul]; exact continuous_heckeChar_localChar _ w
  obtain ⟨-, -, -, hdS, kS, -⟩ := gl k 2 Sg v two_pos
  obtain ⟨-, -, -, hdπ, kπ, -⟩ := gl k 2 π v two_pos
  have hS : 0 < dm (localComponentClass Sg v) := by rw [hdS]; norm_num
  have hπ : 0 < dm (localComponentClass π v) := by rw [hdπ]; norm_num
  set D : Multiset (Cl (ptV k v)) := Z.map fun z => ch (nu (ptV k v) z) with hD
  have hgen : AutomorphicTensorProduct.AllClassesGenericPosDim (ψv v) D := fun b m => by
    obtain ⟨z', -, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨(cuspidal_charClass (nu_cont z')).pos, (cuspidal_charClass (nu_cont z')).gp G⟩
  have irr : IrrM (ψv v) D := irr_nu Z hb
  have sp : supp (localComponentClass π v) = D.bind supp := by
    have : D.bind supp = D.bind fun b => {b} := Multiset.bind_congr fun b m => by
      obtain ⟨z', -, rfl⟩ := Multiset.mem_map.1 m
      exact (cuspidal_charClass (nu_cont z')).supp
    rw [this, Multiset.bind_singleton, Multiset.map_id', hZ]
  choose! ε' hQ using fun b (m : b ∈ D) => AutomorphicTensorProduct.lp_spec' G hS (hgen b m).1 kS (hgen b m).2
  obtain ⟨ε₀, d₀⟩ := AutomorphicTensorProduct.lp_spec' G hS hπ kS kπ
  obtain ⟨e1, e2, -⟩ := GL2ConverseAnalysis.gammaData_irreducible_product G hgen irr sp hQ (d₀.symm G)
  have uτ : (θ.hmul μ).cusp.Unitary := hecke_unit fun a => by simp [Hecke.hmul, uθ a, uμ a]
  have H1 : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (fun s' => gam (localComponentClass (θ.hmul μ).cusp w) (ch (cN C.le w χ)) (ψv w) s')
      fun s' => c v * (({cf Sg two_pos} : Isob k).map fun π' => gam (localComponentClass π'.f v) (ch χ) (ψv v) s').prod := fun χ cχ => by
    simpa only [hov, Finset.prod_singleton] using H χ cχ
  have key : ∀ z ∈ Z,
      (∀ t, evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (ch (lch μ w)) (ch (lch θ w * nu (ptV k' w) z))) t =
        evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (localComponentClass Sg v) (ch (nu (ptV k v) z))) t) ∧
      (∀ t, evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (mirrorClass (ch (lch μ w))) (mirrorClass (ch (lch θ w * nu (ptV k' w) z)))) t =
        evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (localComponentClass Sg v)) (mirrorClass (ch (nu (ptV k v) z)))) t) := by
    intro z m
    have cν : Continuous (nu (ptV k' w) z) := nu_cont z
    have cχ : Continuous (nu (ptV k v) z) := nu_cont z
    have cu' := cuspidal_charClass cν
    have cu := cuspidal_charClass cχ
    have ct := cuspidal_charClass cτ
    obtain ⟨ε₁, d₁⟩ := AutomorphicTensorProduct.lp_spec' G' ct.pos cu'.pos (ct.gp G') (cu'.gp G')
    obtain ⟨ε₂, d₂⟩ := AutomorphicTensorProduct.lp_spec' G hS cu.pos kS (cu.gp G)
    rw [← localChar_mul, ← BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂] at d₁
    have := g1L gl ex k k' 2 s σ η C Nat.prime_two v w hov (cf (θ.hmul μ).cusp one_pos) {cf Sg two_pos} (c v) uτ
      (fun _ h => Multiset.mem_singleton.1 h ▸ uS) H1 (nu _ z) _ _ ε₁ (fun _ => _) (fun _ => _) (fun _ => ε₂) cχ
      ((SupportCharacterSeparation.localData_iff_classRankinSelbergData gl (continuous_compNorm rfl cχ)).2 (by rw [characterCompNorm_nu rfl]; exact d₁))
      (fun π' m' => by rw [Multiset.mem_singleton.1 m']; exact (SupportCharacterSeparation.localData_iff_classRankinSelbergData gl cχ).2 d₂)
    simp only [Multiset.map_singleton, Multiset.prod_singleton] at this
    rw [CharacterTwistFactors.lp_mv G' cμ cθ cν, CharacterTwistFactors.localLPoly_dual_char_mul_swap G' cμ cθ cν, ← localChar_mul, ← BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂]
    exact ⟨this.1, this.2.1⟩
  have hcard : Multiset.card Z = 2 := by
    have e : rk (Z.map fun z => ch (nu (ptV k v) z)) = Multiset.card Z := by
      simp [rk, Multiset.map_map, Function.comp, dim_charClass (nu_cont _)]
    rw [← e, ← hD, ← hZ, rk_supp hπ, hdπ]
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · rw [hDw, e1, GL2ConverseAnalysis.evq_multiset_prod₂, hD, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z m => (key z m).1 t)
  · rw [hDw, e2, GL2ConverseAnalysis.evq_multiset_prod₂, hD, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z m => (key z m).2 t)
  · have hg : MeromorphicEq (gam (localComponentClass Sg v) (localComponentClass π v) (ψv v))
        (fun t => (Z.map fun z => gam (localComponentClass Sg v) (ch (nu (ptV k v) z)) (ψv v) t).prod) := by
      rw [gam_comm G hS hπ kS kπ]
      refine (gam_supp_left G hπ hS kπ kS).trans (MeromorphicEq.of_eq fun t => ?_)
      rw [hZ, hD]
      simp only [multisetGammaFactor, Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_map, Function.comp]
      refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
      have cu := cuspidal_charClass (nu_cont z (x := ptV k v))
      rw [gam_comm G cu.pos hS (cu.gp G) kS]
    have step : MeromorphicEq (fun t => (Z.map fun z => gam (ch (lch μ w)) (ch (lch θ w * nu (ptV k' w) z)) (ψv w) t).prod)
        (fun t => (Z.map fun z => c v * gam (localComponentClass Sg v) (ch (nu (ptV k v) z)) (ψv v) t).prod) := by
      refine MeromorphicEq.mprod Z (F := fun z t => gam (ch (lch μ w)) (ch (lch θ w * nu (ptV k' w) z)) (ψv w) t)
        (G := fun z t => c v * gam (localComponentClass Sg v) (ch (nu (ptV k v) z)) (ψv v) t) fun z _ => ?_
      have cχ : Continuous (nu (ptV k v) z) := nu_cont z
      have h := H1 _ cχ
      simp only [Multiset.map_singleton, Multiset.prod_singleton] at h
      rw [characterCompNorm_nu rfl, BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂, localChar_mul] at h
      rw [CharacterTwistFactors.gam_mv G' cμ cθ (nu_cont z)]
      exact h
    rw [hDw]
    simp only [Multiset.map_map, Function.comp]
    refine step.trans ?_
    have hg' := hg
    filter_upwards [hg'] with t ht
    rw [ht, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
end BaseChangeAndInduction.QuadraticBaseChangeDatum
