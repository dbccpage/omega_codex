import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.LimitUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.NonabelianDescent
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.F10_one
open ArtinGalois.Fam ArtinGalois.Fam.F10_one Filter Topology Polynomial NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open LocalCorrespondence (lf)
open scoped Classical

variable [CanP] {B : Base} {D : Datum B} {A : F0 D} {c : Coef B} {j : WeightGroup D →* A.Wax}

theorem exists_evaluation_one : ∃ e : A.AxisIwasawaAlgebra c →+* Ql B.p, A.EvI 1 e := exists_evaluation_of_isOfFinOrder₂ IsOfFinOrder.one

theorem point (hup : Up) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hRec : ApiRec) (h0 : AxisWeightMapUnique) (h104 : AxisCharacterTheorem)
    (h4 : DescentsToralLevelZero) (h101 : TwistedFormsAreAnchors) (hD : D.SatisfiesStandingConditions) (hS0 : D.S0p) (hv : A.ValIn c) (hj : A.IsWeightToAxisArtinMap j)
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {H : Type} {C : Cx D c H} (h0c : C.FamilyComplexHypotheses) (𝓕 : FamilyThroughAnchor C.loci φ0)
    {η : A.Wax →* (Ql B.p)ˣ} (hf : IsOfFinOrder η) {e : A.AxisIwasawaAlgebra c →+* Ql B.p} (he : A.EvI η e) :
    C.OccursInDegree D.β (e.comp (phi hS hv j hj.1)) ∧
    ∀ φ, A.IsPi η φ → ∃ χ : Arith D, χ.μ = η.comp j ∧ Anchor χ φ ∧ C.Good (e.comp (phi hS hv j hj.1)) ∧
      EvSr χ (e.comp (sR j hj.1 : WeightDiamondIwasawaAlgebra D c →+* A.AxisIwasawaAlgebra c)) ∧ LimOf χ (e.comp (phi hS hv j hj.1)) fun _ => φ := by
  have main : ∀ φ, A.IsPi η φ → ∃ χ : Arith D, χ.μ = η.comp j ∧ Anchor χ φ ∧
      C.OccursInDegree D.β (e.comp (phi hS hv j hj.1)) ∧
      EvSr χ (e.comp (sR j hj.1 : WeightDiamondIwasawaAlgebra D c →+* A.AxisIwasawaAlgebra c)) ∧ LimOf χ (e.comp (phi hS hv j hj.1)) fun _ => φ := by
    intro φ hφ
    obtain ⟨-, h2, h3⟩ := h101 B D A η φ hD hS0 hf hφ
    obtain ⟨χ, hμ, ha, -⟩ := h3 j hj
    obtain ⟨-, hold, hfμ, hδ, -⟩ := id ha
    have hl := limOf hO hS hS0 hv hf he hj.1 hμ hδ hold h2
    exact ⟨χ, hμ, ha, (hRec B D c C.loci φ0 𝓕).1 χ _ _ hfμ hl, evSr hO hf he hj.1 hμ hδ, hl⟩
  constructor
  · obtain ⟨φ, hφ, -⟩ := h104 B D A η hD.1 hD.2 hS0 hf
    obtain ⟨χ, -, -, h, -⟩ := main φ hφ
    exact h
  · intro φ hφ
    obtain ⟨χ, hμ, ha, hocc, hev, hl⟩ := main φ hφ
    obtain ⟨hinv, hold, hfμ, hδ, hna, -⟩ := id ha
    refine ⟨χ, hμ, ha, ?_, hev, hl⟩
    exact ((hup.f72 B D c H C h0c χ _ hδ hfμ ⟨_, hev, fun s x hx => congrArg e (phi_S hS hv hj.1 s x hx)⟩ hocc).2.2 φ
      hold.1.1 (ArtinGaloisProofs.F8F_rec.sph_of_form hold.1) (sysF hO hS h0 h4 h101 hD hS0 hv hj.1 hf he hφ)).2.2.2.2
      𝓕.ok.2 hinv hold hna

theorem pt_seed (hO : CoefficientRingProperties) (hS : WeightRingProperties) (h101 : TwistedFormsAreAnchors) (hD : D.SatisfiesStandingConditions) (hS0 : D.S0p) (hv : A.ValIn c) (hj : A.IsWeightToAxisArtinMap j)
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hφ : A.IsPi 1 φ0) (hu : ∀ w, UnrAt w φ0) {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (hor : 𝓕.χ0.IsOrigin) {e : A.AxisIwasawaAlgebra c →+* Ql B.p} (he : A.EvI 1 e) :
    e.comp (phi hS hv j hj.1) = 𝓕.x0.comp 𝓕.π := by
  obtain ⟨-, hold, hfμ, hδ, -⟩ := 𝓕.anc
  refine lim_unique' hS hu (limOf hO hS hS0 hv IsOfFinOrder.one he hj.1 ?_ hδ hold
    (h101 B D A 1 φ0 hD hS0 IsOfFinOrder.one hφ).2.1) 𝓕.hx0.1.2
  rw [hor.1]; rfl

theorem lift (hup : Up) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (hRec : ApiRec) (h0 : AxisWeightMapUnique) (h104 : AxisCharacterTheorem)
    (h4 : DescentsToralLevelZero) (h101 : TwistedFormsAreAnchors) (hD : D.SatisfiesStandingConditions) (hS0 : D.S0p) (hv : A.ValIn c) (hj : A.IsWeightToAxisArtinMap j)
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hφ : A.IsPi 1 φ0) (hu : ∀ w, UnrAt w φ0) {H : Type} {C : Cx D c H} (h0c : C.FamilyComplexHypotheses)
    (𝓕 : FamilyThroughAnchor C.loci φ0) (hor : 𝓕.χ0.IsOrigin) :
    ∃ α : 𝓕.TT →+* A.AxisIwasawaAlgebra c, α.comp 𝓕.πT = phi hS hv j hj.1 ∧ ∀ s, α (algebraMap (WeightDiamondIwasawaAlgebra D c) _ s) = sR j hj.1 s := by
  obtain ⟨-, -, -, -, hgood, -⟩ := (hF B D c H C 𝓕.can h0c).2 φ0 𝓕
  have := ArtinGaloisProofs.HeckePolysInterpolate.isDomain_axisRing A c
  obtain ⟨-, g, hg⟩ := (hRec B D c C.loci φ0 𝓕).2 (A.AxisIwasawaAlgebra c) (phi hS hv j hj.1) (sR j hj.1)
    (fun s x hx => phi_S hS hv hj.1 s x hx)
    (fun r hr => by
      obtain ⟨η, hf, e, he, hne⟩ := exists_evaluation_ne_zero r hr
      exact ⟨_, inferInstance, e, hne, (point hup hO hS hRec h0 h104 h4 h101 hD hS0 hv hj h0c 𝓕 hf he).1⟩)
    (by
      obtain ⟨e, he⟩ := exists_evaluation_one (A := A) (c := c)
      refine ⟨_, inferInstance, e, ?_⟩
      rw [pt_seed hO hS h101 hD hS0 hv hj hφ hu 𝓕 hor he]
      exact ⟨hgood, fun a ha => by
        rw [RingHom.mem_ker] at ha ⊢
        rw [RingHom.comp_apply, ha, map_zero]⟩)
  have : IsIntegrallyClosed (A.AxisIwasawaAlgebra c) := by
    obtain ⟨_, _, _⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
    infer_instance
  let back : integralClosure (A.AxisIwasawaAlgebra c) (FractionRing (A.AxisIwasawaAlgebra c)) →+* A.AxisIwasawaAlgebra c :=
    (RingEquiv.ofBijective (algebraMap (A.AxisIwasawaAlgebra c) (integralClosure (A.AxisIwasawaAlgebra c) (FractionRing (A.AxisIwasawaAlgebra c))))
      ⟨fun a b e => IsFractionRing.injective (A.AxisIwasawaAlgebra c) (FractionRing (A.AxisIwasawaAlgebra c)) (congrArg Subtype.val e),
        fun z => by
          obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 z.2
          exact ⟨a, Subtype.ext ha⟩⟩).symm.toRingHom
  have hα : (back.comp g).comp 𝓕.πT = phi hS hv j hj.1 := RingHom.ext fun t => by
    show back (g (𝓕.πT t)) = _
    rw [show g (𝓕.πT t) = _ from RingHom.congr_fun hg t]
    exact RingEquiv.symm_apply_apply _ _
  refine ⟨back.comp g, hα, fun s => ?_⟩
  obtain ⟨-, ⟨l, hl, hlim⟩, -⟩ := hS B D c
  obtain ⟨s', rfl⟩ := hl s
  have hx := (hlim s' (l s')).2 rfl
  rw [← phi_S hS hv hj.1 s' (l s') hx, ← hα]
  show _ = (back.comp g) (algebraMap 𝓕.A 𝓕.TT (𝓕.π _))
  rw [𝓕.compat s' (l s') hx]
  rfl

theorem plain_limit_mul {p : ℕ} [Fact p.Prime] {P P' : ℕ → (Ql p)[X]} {Q Q' : (Ql p)[X]} (h : PolynomialTendsto P Q) (h' : PolynomialTendsto P' Q') :
    PolynomialTendsto (fun n => P n * P' n) (Q * Q') := by
  intro i
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun x _ => (h x.1).mul (h' x.2)

theorem rn_off_p (hS0 : D.S0p) {i : Fin D.r} {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n)) :
    (B.p : 𝓞 D.K) ∉ w.asIdeal := fun hp => by
  refine D.qS i n ((hS0 _).2 ?_)
  rw [← under_eq_of_liesOver h, Ideal.mem_comap, map_natCast]
  exact hp

theorem blocks_hp (hins : AutomorphicInputs) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hcu : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl D.K} {Φ : (lf w).W} (hdeg : LocalCorrespondence.LF.deg Φ = -1)
    {U : Fin D.N → LocalCorrespondence.WD (lf w) 1} (hV : ∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V ∧ LocalCorrespondence.WD.IsSum U 0 V) (hu : UnrAt w φ)
    {M : (Ql B.p)[X]} {P : Ideal Zb} {f : AbsGaloisRat}
    (polarization_condition : ∀ a, (B.p : 𝓞 D.K) ∉ w.asIdeal → Lies P w → IsFrob D.K P f → SatAt w φ a → hp B a = M)
    (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) (hP : Lies P w) (hf : IsFrob D.K P f) {g : ℕ → Ql B.p}
    (hg : ∀ k, g k = M.coeff k) (k : ℕ) :
    ((∏ j with j.val < B.b + 1, (1 - Polynomial.C (B.iC.symm ((U j).ρ Φ 0 0)) * X)) *
      ∏ j with B.b + 1 ≤ j.val, (1 - Polynomial.C (B.iC.symm ((U j).ρ Φ 0 0)) * X : (Ql B.p)[X])).coeff k = g k := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨V, hV, hsum⟩ := hV
  have hr : (V.ρ Φ).charpoly.roots = a :=
    ((((hins.smo D.K D.N φ B.fp.out.pos hcu).1 ar ε r hL w).2.2 V a hV).1 ha).2 _ hdeg
  rw [hg, ← polarization_condition a hw hP hf ha, ← hr, ArtinGaloisProofs.F13_zero.sum_roots hsum, hp, Multiset.map_map]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin D.N)) (fun j => j.val < B.b + 1)
    (fun j => (1 - Polynomial.C (B.iC.symm ((U j).ρ Φ 0 0)) * X : (Ql B.p)[X]))
  simp only [not_lt] at hsplit
  exact congrArg (fun q : (Ql B.p)[X] => q.coeff k) hsplit

theorem blocks_frob (hins : AutomorphicInputs) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (h0 : AxisWeightMapUnique) (h104 : AxisCharacterTheorem)
    (h4 : DescentsToralLevelZero) (h101 : TwistedFormsAreAnchors) (hD : D.SatisfiesStandingConditions) (hS0 : D.S0p) (hv : A.ValIn c) (hj : A.IsWeightToAxisArtinMap j)
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {H : Type} {C : Cx D c H} (𝓕 : FamilyThroughAnchor C.loci φ0)
    (α : 𝓕.TT →+* A.AxisIwasawaAlgebra c)
    (hcl : ∀ η e φ, IsOfFinOrder η → A.EvI η e → A.IsPi η φ → ∃ χ, 𝓕.Appr χ (e.comp α) fun _ => φ)
    (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (Φ : ∀ n, (lf (w n)).W) (Hp Hm : 𝓕.TT[X]) (hov : OvR D i w)
    (hdeg : ∀ n, LocalCorrespondence.LF.deg (Φ n) = -1) (hblk : 𝓕.IsBlk w Φ Hp Hm) : A.IsInducedFrobeniusPolynomial c w ((Hp * Hm).map α) := by
  intro P f hPf k
  suffices h : ultralimitRingHom hS A c (fun n => (A.InducedAxisMatrix c (f n)⁻¹).charpolyRev.coeff k) = ((Hp * Hm).map α).coeff k from
    h ▸ ultralimitRingHom_spec hS _
  refine eq_of_forall_evaluation_eq fun η hf e he => ?_
  obtain ⟨φ, hφ, -⟩ := h104 B D A η hD.1 hD.2 hS0 hf
  obtain ⟨χ, ha⟩ := hcl η e φ hf he hφ
  obtain ⟨ar, ε, r, hL⟩ := hins.llc.2.2.1
  obtain ⟨h1, h2⟩ := hblk.2.2.2.2 χ _ _ ha ar ε r hL
  let U : ∀ n, Fin D.N → LocalCorrespondence.WD (lf (w n)) 1 := fun n =>
    if h : ∃ U, Blocks r (Φ n) φ U then h.choose else fun _ => ⟨1, 0, by simp, IsNilpotent.zero, fun _ => by simp, fun _ => by simp⟩
  have hU : ∀ᶠ n in NatHyperfilter₂, Blocks r (Φ n) φ (U n) := h1.mono fun n hn => by
    simp only [U, dif_pos hn]; exact hn.choose_spec
  obtain ⟨hp', hm'⟩ := h2 U hU
  refine tendsto_nhds_unique (tendsto_evaluation_of_ultralimit hO hf he (ultralimitRingHom_spec hS _)) ?_
  have hlim := plain_limit_mul hp' hm'.1 k
  rw [← Polynomial.map_mul, show ((Hp * Hm).map (e.comp α)).coeff k = e (((Hp * Hm).map α).coeff k) by
    rw [coeff_map, coeff_map]; rfl] at hlim
  refine hlim.congr' ?_
  obtain ⟨χ', -, ha', -⟩ := (h101 B D A η φ hD hS0 hf hφ).2.2 j hj
  filter_upwards [hU, hov] with n hn ho
  exact blocks_hp hins hL ⟨ha'.2.1.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form ha'.2.1.1⟩ (hdeg n) hn.1
    (unr_off h0 h4 h101 hD hS0 hf hφ (w n) (rn_off_p hS0 ho))
    ((h101 B D A η φ hD hS0 hf hφ).2.1 (w n) (P n) (f n)) (rn_off_p hS0 ho) (hPf n).1 (hPf n).2
    (fun k => coeff_ev hv he (inv_mem (hPf n).2.1) k) k

end ArtinGaloisProofs.F10_one
