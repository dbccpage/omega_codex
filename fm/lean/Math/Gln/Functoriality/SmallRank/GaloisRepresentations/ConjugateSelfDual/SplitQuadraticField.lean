import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ImaginaryQuadraticFields
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.DescentSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
open NumberField
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem dec_le {P : Ideal Zb} [P.IsMaximal] {r d' : ℕ} (hr : r.Prime) (hrP : (r : Zb) ∈ P) (h8 : 8 ∣ d' + 1)
    (hrd : r ∣ d' + 1) {δ' : Qb} (hδ' : δ' ^ 2 = -(d' : Qb)) : Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ'}) :=
  fun g hg => by
    rw [mem_Gal_adjoin]
    by_contra hne
    obtain ⟨y, -, h1, h2⟩ := key hr hrP h8 hrd hδ' g ((galois_apply_sqrt_neg_eq_or_eq_neg g hδ').resolve_left hne)
    exact h2 ((smul_mem_iff_of_Dec hg y).2 h1)

theorem splitE {k' : Fld} [NumberField k'] [IsCMField k'] {r d' : ℕ} (hr : r.Prime) (h8 : 8 ∣ d' + 1)
    (hrd : r ∣ d' + 1) {δ' : Qb} (hδ' : δ' ^ 2 = -(d' : Qb)) (d0 : 0 < d')
    (hle : IntermediateField.adjoin ℚ {δ'} ≤ k') (w : AutomorphicTensorProduct.Pl k') (hw : (r : 𝓞 k') ∈ w.asIdeal) :
    SplitE (IntermediateField.adjoin ℚ {δ'}) w := by
  obtain ⟨P, hP, hPw⟩ := WeilDeligneTheory.exists_over k' w
  have hrP : (r : Zb) ∈ P := (nat_mem_under k' P r).1 (hPw ▸ hw)
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  obtain ⟨y, hyA, h1, h2⟩ := key hr hrP h8 hrd hδ' c (imag hc d0 hδ')
  obtain ⟨a, ha⟩ := exists_alg (k := k') y (hle hyA)
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [← hPw]; show algebraMap (𝓞 k') Zb a ∈ P; rw [ha]; exact h1
  · rw [← coe_alg, ha]; exact hyA
  · intro hm
    have hm' : IsCMField.ringOfIntegersComplexConj k' a ∈ w.asIdeal := hm
    apply h2
    have : c • y = algebraMap (𝓞 k') Zb (IsCMField.ringOfIntegersComplexConj k' a) :=
      RingOfIntegers.ext (by
        rw [CharactersWithLocalConditions.coe_smul, coe_alg, ← ha, coe_alg, IsCMField.coe_ringOfIntegersComplexConj]
        exact (AutomorphicRepresentationsGL.La.cc_eq hc _).symm)
    rw [this]
    rw [← hPw] at hm'
    exact hm'

theorem stQ : StQ := by
  intro k E₀ _ _ R hb hu hR
  obtain ⟨d, δ, h7, hδ, hd⟩ := hb.two
  have d0 : 0 < d := by omega
  have hM : 2 ≤ 8 * ∏ r ∈ R, r := by
    have := Finset.prod_pos (fun r hr => (hR r hr).pos); omega
  obtain ⟨d', dp, hMd, δ', hδ', hout⟩ := exists_dp k (8 * ∏ r ∈ R, r) hM
  have d0' := dp.pos
  have h8 : 8 ∣ d' + 1 := (Dvd.intro _ rfl).trans hMd
  have hrd : ∀ r ∈ R, r ∣ d' + 1 := fun r hr =>
    ((Finset.dvd_prod_of_mem _ hr).trans (Dvd.intro_left _ rfl)).trans hMd
  have h7' : d' % 8 = 7 := by obtain ⟨t, ht⟩ := h8; omega
  obtain ⟨fd, cm⟩ := cmK (k := k) hb.iq hd d0 hδ' d0'
  have nK := nf (RealAdjoinCompositum k E₀ δ δ')
  have hle' : k ≤ RealAdjoinCompositum k E₀ δ δ' := le_K hb.le hδ hd d0
  have hidx := idx hb.le hδ hd d0 hδ' d0' hout
  obtain ⟨s, σ, η, c⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) hle' hidx
  have hloc : ∀ r ∈ R, ∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → loc k P ≤ Gal (RealAdjoinCompositum k E₀ δ δ') :=
    fun r hr P hP hrP g ⟨gD, gk⟩ => by
      have := hP
      exact (mem_K hb.le hδ hd d0 gk).2 (mem_Gal_adjoin.1 (dec_le (hR r hr) hrP h8 (hrd r hr) hδ' gD))
  refine ⟨IntermediateField.adjoin ℚ {δ'}, RealAdjoinCompositum k E₀ δ δ', nK, cm, s, σ, η, c,
    ⟨⟨d', δ', d0', hδ', rfl⟩, le_E hδ hd d0, ?_, ⟨d', δ', h7', IntermediateField.mem_adjoin_simple_self ℚ δ', hδ'⟩⟩,
    unramifiedCM_compositum hb.le hd d0 hδ' d0' hu, fun r hr => ⟨?_, ?_, hloc r hr⟩⟩
  · obtain ⟨m, x, hm, hx, e⟩ := hb.rq
    exact ⟨m, x, hm, hle' hx, e⟩
  · intro w hw
    rw [BaseChangeAndInduction.Q.splitIn_iff]
    intro P hP hPw
    exact hloc r hr P hP ((nat_mem_under k P r).1 (hPw ▸ hw))
  · intro w hw
    exact splitE (hR r hr) h8 (hrd r hr) hδ' d0' (le_E hδ hd d0) w hw

end UnitarySimilitudeShimura.ImaginaryQuadraticFields₂

namespace UnitarySimilitudeShimura
theorem stQ : StQ := ImaginaryQuadraticFields₂.stQ
end UnitarySimilitudeShimura
