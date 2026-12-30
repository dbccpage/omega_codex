import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.NonabelianDescent
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.FiniteOrderPoints
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.BasePointCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharFieldExtFamilyAxis
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem prime_mem_asIdeal_of_over {B : Base} {K K' : Fld} [NumberField K] [NumberField K'] {v : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl K'}
    (hv : (B.p : 𝓞 K) ∈ v.asIdeal) (ho : PlaceLiesAbove w v) : (B.p : 𝓞 K') ∈ w.asIdeal := by
  obtain ⟨Q, _, h1, h2⟩ := ho
  rw [← h2, Ideal.under, Ideal.mem_comap, map_natCast] at hv
  rw [← h1, Ideal.under, Ideal.mem_comap, map_natCast]
  exact hv

theorem heckePolynomial_coeff_at {B : Base} {D : Datum B} {c : Coef B} {w : RamanujanSelberg.Pl D.K} {n : ℕ}
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (i : ℕ) :
    ((LimitHeckePolynomial₂ D c fun _ => w).coeff i).at n = (LevelHeckePolynomial D c n ⟨w, hw⟩).coeff i := by
  unfold LimitHeckePolynomial₂
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ Finset.range (D.N + 1)
  · rw [Finset.sum_eq_single_of_mem i hi fun b _ hb => Polynomial.coeff_monomial_of_ne _ hb.symm,
      Polynomial.coeff_monomial_same]
    exact dif_pos hw
  · rw [Finset.sum_eq_zero fun b hb => Polynomial.coeff_monomial_of_ne _ (show i ≠ b from fun e => hi (e ▸ hb))]
    simp only [LevelHeckePolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_neg hi]
    rfl

theorem isIntegrallyClosed_axisRing {B : Base} {D : Datum B} (A : F0 D) (c : Coef B) : IsIntegrallyClosed (A.AxisIwasawaAlgebra c) := by
  obtain ⟨_, _, _⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  infer_instance

variable [CanP] {B : Base} {D : Datum B} (A : F0 D) (c : Coef B)
variable {K2 : Fld} [NumberField K2] (h : D.kF ≤ K2) (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) (hS : D.S0p) (hv : A.ValIn c)
  (hK : ∀ g ∈ Gal K2, g ∈ Gal D.K) (hO : CoefficientRingProperties) (aS : WeightRingProperties) (h0 : AxisWeightMapUnique) (hdesc : DescentsExistUnique) (hform : DescentsToralLevelZero)
  (hok : D.SatisfiesStandingConditions) (hkw : A.IsCharFieldExtension K2)
include hv hK hO aS h0 hdesc hform hok hkw hS hj

theorem character_trivial_of_anchor (hins : AutomorphicInputs) {φ2 : RamanujanSelberg.G K2 B.p → ℂ} (h2 : A.IsDescE 1 K2 φ2)
    {χ : Arith (D.noR K2 h)} (ha : Anchor χ φ2) : χ.μ = 1 ∧ χ.δ = 1 := by
  obtain ⟨-, hold, hfμ, hδ, -⟩ := ha
  have hA : A.Ari 1 := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 IsOfFinOrder.one
  obtain ⟨-, -, -, hunr, -⟩ := hform B D A 1 hA hok hS K2 (mid_of_isCharFieldExtension A h hkw) φ2 h2
  have hS' := aS B (D.noR K2 h) c
  obtain ⟨χ', h1, h2', h3, -⟩ := hS'.2.2.2.1 χ.μ 1 hfμ IsOfFinOrder.one
  have e : χ' = χ := hS'.2.2.2.2.1 χ' χ h1 (h2'.trans hδ.symm)
  exact ⟨mu_one A h hins hkw ⟨h2.1, ArtinGaloisProofs.F8F_rec.sph_of_form hold.1⟩ (hunr rfl) hold.1 (e ▸ h3), hδ⟩

theorem pt_eq (hins : AutomorphicInputs) {φ2 : RamanujanSelberg.G K2 B.p → ℂ} (h2 : A.IsDescE 1 K2 φ2)
    {𝔊 : Loci (D.noR K2 h) c} (𝓕 : FamilyThroughAnchor 𝔊 φ2) :
    (evU 1 ⊤ (one_triv A)).comp (phi A c h j hj hS hv hK hO aS) = 𝓕.x0.comp 𝓕.π := by
  obtain ⟨hμ, hδ⟩ := character_trivial_of_anchor A c h j hj hS hv hK hO aS h0 hdesc hform hok hkw hins h2 𝓕.anc
  obtain ⟨⟨-, f, hf, hlim⟩, -⟩ := 𝓕.hx0
  refine RingHom.ext fun t => tendsto_nhds_unique
    (isLim_phi A c h j hj hS hv hK hO aS 1 IsOfFinOrder.one ⊤ (one_triv A) t) ((hlim t).congr' ?_)
  filter_upwards [hf] with n hn
  rw [eq_evU_comp_phn_of_evF A c h j hj hS hv hK hO aS h0 hdesc hform hok hkw h2 𝓕.χ0 hμ hδ n (f n) hn.2]

omit hS hv hK hO aS h0 hdesc hform hok hkw in
theorem sig_inj (hi : Function.Injective j) : Function.Injective (sig (K2 := K2) A c h j hj.1) := by
  unfold sig iwasawaAlgebraMap
  intro x y e
  have e1 := ArtinSoluble.Iwasawa.push_injective (p := B.p) (fun a b hab => ?_) e
  · simpa [ArtinSoluble.Iwasawa.mapCoeff_id] using e1
  · exact Prod.ext (hi hab) (Subsingleton.elim _ _)

set_option maxHeartbeats 800000 in
theorem main (hins : AutomorphicInputs) (hup : Up) (hF : FamilyThroughAnchorTheorems) (hRec : ApiRec) {φ2 : RamanujanSelberg.G K2 B.p → ℂ} (h2 : A.IsDescE 1 K2 φ2)
    (𝔊 : Loci (D.noR K2 h) c) (𝓕 : FamilyThroughAnchor 𝔊 φ2) :
    ∃ α : 𝓕.TT →+* A.AxisIwasawaAlgebra c, Function.Injective α ∧
      (∀ s, α (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕) s) = sig A c h j hj.1 s) ∧
      ∀ w P f, (B.p : 𝓞 K2) ∉ w.asIdeal → Lies P w → IsFrob K2 P f →
        (𝓕.FamilyHeckePolynomial fun _ => w).map α = (A.InducedAxisMatrix c f⁻¹).charpolyRev := by
  obtain ⟨H, C, rfl, h0c, -⟩ := hup.spec B (D.noR K2 h) c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, hgood, hfin, -⟩ := (hF B (D.noR K2 h) c H C 𝓕.can h0c).2 φ2 𝓕
  obtain ⟨-, ⟨l, hl, hlim⟩, -⟩ := aS B (D.noR K2 h) c
  have hinj : Function.Injective (sig A c h j hj.1) := sig_inj A c h j hj ((h0 B D A).2 j hj).1
  obtain ⟨-, g, hg⟩ := (hRec B (D.noR K2 h) c C.loci φ2 𝓕).2 (A.AxisIwasawaAlgebra c) (phi A c h j hj hS hv hK hO aS) (sig A c h j hj.1)
    (fun s x hx => phi_levelwiseAlgebraMap_eq_sig A c h j hj hS hv hK hO aS s x hx)
    (fun r hr => by
      obtain ⟨η, U, hU, hf, hne⟩ := dense_ev r hr
      exact ⟨_, inferInstance, evU η U hU, hne,
        occ_evU_comp_phi_of_isOfFinOrder A c h j hj hS hv hK hO aS h0 hdesc hform hok hkw hRec C.loci 𝓕 η hf U hU⟩)
    (by
      refine ⟨_, inferInstance, evU 1 ⊤ (one_triv A), ?_⟩
      rw [pt_eq A c h j hj hS hv hK hO aS h0 hdesc hform hok hkw hins h2 𝓕]
      exact ⟨hgood, fun a ha => by
        rw [RingHom.mem_ker] at ha ⊢
        rw [RingHom.comp_apply, ha, map_zero]⟩)
  have := isIntegrallyClosed_axisRing A c
  let back : integralClosure (A.AxisIwasawaAlgebra c) (FractionRing (A.AxisIwasawaAlgebra c)) →+* A.AxisIwasawaAlgebra c :=
    (RingEquiv.ofBijective (algebraMap (A.AxisIwasawaAlgebra c) (integralClosure (A.AxisIwasawaAlgebra c) (FractionRing (A.AxisIwasawaAlgebra c))))
      ⟨fun a b e => IsFractionRing.injective (A.AxisIwasawaAlgebra c) (FractionRing (A.AxisIwasawaAlgebra c)) (congrArg Subtype.val e),
        fun z => by
          obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 z.2
          exact ⟨a, Subtype.ext ha⟩⟩).symm.toRingHom
  let α : 𝓕.TT →+* A.AxisIwasawaAlgebra c := back.comp g
  have hα : α.comp 𝓕.πT = phi A c h j hj hS hv hK hO aS := RingHom.ext fun t => by
    show back (g (𝓕.πT t)) = _
    rw [show g (𝓕.πT t) = _ from RingHom.congr_fun hg t]
    exact RingEquiv.symm_apply_apply _ _
  have hs : ∀ s, α (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕) s) = sig A c h j hj.1 s := fun s => by
    obtain ⟨s', rfl⟩ := hl s
    have hx := (hlim s' (l s')).2 rfl
    have e := 𝓕.compat s' (l s') hx
    rw [← phi_levelwiseAlgebraMap_eq_sig A c h j hj hS hv hK hO aS s' (l s') hx, ← hα]
    show _ = α (algebraMap 𝓕.A 𝓕.TT (𝓕.π _))
    rw [e]
    rfl
  refine ⟨α, ?_, hs, fun w P f hw hP hfr => ?_⟩
  · letI := FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕
    have : Module.Finite (WeightDiamondIwasawaAlgebra (D.noR K2 h) c) 𝓕.TT := hfin
    rw [RingHom.injective_iff_ker_eq_bot]
    have : (RingHom.ker α).IsPrime := RingHom.ker_isPrime α
    refine Ideal.eq_bot_of_comap_eq_bot (R := WeightDiamondIwasawaAlgebra (D.noR K2 h) c) (eq_bot_iff.2 fun s hs' => ?_)
    rw [Ideal.mem_comap, RingHom.mem_ker, hs] at hs'
    exact hinj (hs'.trans (map_zero _).symm)
  · unfold FamilyThroughAnchor.FamilyHeckePolynomial
    rw [Polynomial.map_map, hα]
    ext i
    rw [Polynomial.coeff_map]
    refine ev_ext fun η U hU hf => ?_
    have hA := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hf
    obtain ⟨φ1, h1⟩ := (hdesc B D A η hA K2 (mid_of_isCharFieldExtension A h hkw)).1
    obtain ⟨-, -, hunr, -⟩ := hform B D A η hA hok hS K2 (mid_of_isCharFieldExtension A h hkw) φ1 h1
    obtain ⟨a, ha⟩ := hunr w fun ⟨v, hv', hov⟩ => hw (prime_mem_asIdeal_of_over (mem_P hv') hov)
    have hwn : ∀ n, ¬ (D.noR K2 h).LiesAbovePlaceSet₂ (↑(D.noR K2 h).S0 ∪ (D.noR K2 h).AuxiliaryPlaceSet₂ n) w := fun n => by
      rintro ⟨v, hv', hov⟩
      rw [ArtinGaloisProofs.HeckePolysInterpolate.limitPrimes_noR_eq_empty, Set.union_empty] at hv'
      exact hw (prime_mem_asIdeal_of_over ((hS v).1 hv') hov)
    refine tendsto_nhds_unique (isLim_phi A c h j hj hS hv hK hO aS η hf U hU _) (tendsto_const_nhds.congr' ?_)
    refine Eventually.of_forall fun n => ?_
    have e1 : (((LimitHeckePolynomial₂ (D.noR K2 h) c fun _ => w).coeff i : bT (D.noR K2 h) c) n) =
        (LevelHeckePolynomial (D.noR K2 h) c n ⟨w, hwn n⟩).coeff i := heckePolynomial_coeff_at (hwn n) i
    obtain ⟨P', hP', hf'⟩ := frob_spec w
    have e2 := pol_at A c η U hU hdesc hA (mid_of_isCharFieldExtension A h hkw) hkw hv h1 hw hP hfr ha
    have e3 := pol_at A c η U hU hdesc hA (mid_of_isCharFieldExtension A h hkw) hkw hv h1 hw hP' hf' ha
    have e4 := congrArg (fun q => Polynomial.coeff q i) (e2.trans e3.symm)
    have e5 := congrArg (fun q => Polynomial.coeff q i) (map_phn_Hn_eq_cI A c h j hj.1 hS hv hK hO n ⟨w, hwn n⟩)
    simp only [Polynomial.coeff_map] at e4 e5
    show _ = evU η U hU (heckeToAxisRing A c h j hj.1 hS hv hK hO n _)
    rw [e1, e5]
    exact e4

end ArtinGaloisProofs.CharFieldExtFamilyAxis
