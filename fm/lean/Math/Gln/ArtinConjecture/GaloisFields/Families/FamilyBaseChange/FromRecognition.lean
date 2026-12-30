import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.BasePointPullback
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam ArtinGalois.Fam.F9_one

set_option maxHeartbeats 800000 in
theorem map_HT_eq_map_HW_lv [CanP] {B : Base} {D D' : Datum B} {c : Coef B} (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥)
    {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ0') (τT : bT (D'.lv nn hnn) c →+* bT D c) (f : 𝓕'.TT →+* 𝓕.TT)
    (hf : ∀ t : bT D' c, f (𝓕'.πT t) = 𝓕.πT (τT t)) (w' : ℕ → RamanujanSelberg.Pl D'.K) :
    (𝓕'.FamilyHeckePolynomial w').map f = (LimitHeckePolynomial₂ (D'.lv nn hnn) c w').map (𝓕.πT.comp τT) := by
  ext i
  rw [FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.map_map, coeff_map, coeff_map]
  exact hf _

set_option maxHeartbeats 800000 in
theorem stage_rec [CanP] (hUp : Up) (hIns : AutomorphicInputs) (hS : WeightRingProperties) (hFk : FamilyThroughAnchorTheorems) (hRec : ApiRec) (hTow : BaseChangeTowerProperties)
    {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    {D' : Datum B} (L : DatumLiesOver D D') (hGal' : D'.IsGal) {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ0') (hBC : IsCuspidalBaseChange₃ φ0 φ0') (hμ : ∀ g, 𝓕'.χ0.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1)
    (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) (hle : nn ≤ D'.nn)
    (hForm : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ),
      IsOfFinOrder χ.μ → IsForm n χ φ → (∀ w, Toral w φ) → IsCuspidalBaseChange₃ φ φ' →
      ∃ (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) ∧
        IsForm n χ' ψ ∧ (∀ w, Toral w ψ) ∧ (D.IsGal → (D'.lv nn hnn).IsGal → IsInv φ → IsInv ψ))
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D'.lv nn hnn) c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT (D'.lv nn hnn) c →+* bT D c)
    (hτ : ∀ t n, (τT t).at n = τ n (t.at n))
    (hlim : ∀ s' x', IsLimS (D'.lv nn hnn) c s' x' →
      ∃ s, τT (levelwiseAlgebraMap (D'.lv nn hnn) c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s ((lvL L nn hnn).sm c x'))
    (hev : ∀ᶠ n in NatHyperfilter₂, (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e, LiesOverWithResidueDegree w'.1 w.1 e →
        PowRoots D.N e (LevelHeckePolynomial D c n w) ((LevelHeckePolynomial (D'.lv nn hnn) c n w').map (τ n))) ∧
      ∀ (χ : Arith D) (χ' : Arith (D'.lv nn hnn)) (φ : RamanujanSelberg.G D.K D.N → ℂ)
        (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p), χ.Lev n →
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) →
        (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' →
          ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n)))
    {𝔊'' : Loci (D'.lv nn hnn) c} (𝓕'' : FamilyThroughAnchor 𝔊'' φ0') (hμ'' : ∀ g : WeightGroup D', 𝓕''.χ0.μ g = 𝓕'.χ0.μ g) :
    ∃ fA : 𝓕''.A →+* 𝓕.A, fA.comp 𝓕''.π = 𝓕.π.comp τT ∧ ∃ fT : 𝓕''.TT →+* 𝓕.TT,
      fT.comp 𝓕''.πT = (algebraMap 𝓕.A 𝓕.TT).comp (𝓕.π.comp τT) := by
  have := tcD D
  have hcompat : ∀ s x, IsLimS (D'.lv nn hnn) c s x →
      (𝓕.π.comp τT) (levelwiseAlgebraMap (D'.lv nn hnn) c s) = ((algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A).comp ((lvL L nn hnn).sm c)) x := by
    intro s x hsx
    obtain ⟨s0, hs0, hs02⟩ := hlim s x hsx
    simp only [RingHom.comp_apply]
    rw [hs0]
    exact 𝓕.compat s0 _ hs02
  have hpt'' : 𝓕''.x0.comp 𝓕''.π = (𝓕.x0.comp 𝓕.π).comp τT :=
    pt_eq hIns hS hTow (lvL L nn hnn) τ τT hτ (hev.mono fun n h => h.2) 𝓕.anc.2.2.2.1 𝓕.hx0.1.2 hBC
      (fun g => (hμ'' g).trans (hμ g)) 𝓕''.anc.2.2.2.1 (unramified_outside_of_isOld 𝓕''.anc.2.1)
      ⟨_, 𝓕''.hx0.1.2.choose_spec.1.mono fun n h => h.2, 𝓕''.hx0.1.2.choose_spec.2⟩
  have hgood : ∃ (L : Type) (_ : Field L) (y : 𝓕.A →+* L), 𝔊''.good L (y.comp (𝓕.π.comp τT)) ∧
      RingHom.ker 𝓕''.π ≤ RingHom.ker (y.comp (𝓕.π.comp τT)) := by
    refine ⟨_, inferInstance, 𝓕.x0, ?_, ?_⟩
    · have := good_x0 hUp hFk 𝓕''
      rw [hpt''] at this
      exact this
    · intro t ht
      rw [RingHom.mem_ker] at ht ⊢
      have := DFunLike.congr_fun hpt'' t
      simp only [RingHom.comp_apply, ht, map_zero] at this
      exact this.symm
  have hdens := dens hUp hFk hIns hTow hS 𝓕 (lvL L nn hnn) hGal' hForm τ τT hτ (hev.mono fun n h => h.2)
    (hRec B (D'.lv nn hnn) c 𝔊'' φ0' 𝓕'').1 hBC
  obtain ⟨⟨fA, hfA⟩, fT, hfT⟩ := (hRec B (D'.lv nn hnn) c 𝔊'' φ0' 𝓕'').2 𝓕.A (𝓕.π.comp τT)
    ((algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A).comp ((lvL L nn hnn).sm c)) hcompat hdens hgood
  exact ⟨fA, hfA, fT, hfT⟩

set_option maxHeartbeats 800000 in
theorem stage_pt [CanP] (hIns : AutomorphicInputs) (hS : WeightRingProperties) (hTow : BaseChangeTowerProperties) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    {D' : Datum B} (L : DatumLiesOver D D') (hGal' : D'.IsGal) {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ0') (hBC : IsCuspidalBaseChange₃ φ0 φ0') (hμ : ∀ g, 𝓕'.χ0.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1)
    (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) (hle : nn ≤ D'.nn)
    (hForm : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ),
      IsOfFinOrder χ.μ → IsForm n χ φ → (∀ w, Toral w φ) → IsCuspidalBaseChange₃ φ φ' →
      ∃ (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) ∧
        IsForm n χ' ψ ∧ (∀ w, Toral w ψ) ∧ (D.IsGal → (D'.lv nn hnn).IsGal → IsInv φ → IsInv ψ))
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D'.lv nn hnn) c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT (D'.lv nn hnn) c →+* bT D c)
    (hτ : ∀ t n, (τT t).at n = τ n (t.at n))
    (hlim : ∀ s' x', IsLimS (D'.lv nn hnn) c s' x' →
      ∃ s, τT (levelwiseAlgebraMap (D'.lv nn hnn) c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s ((lvL L nn hnn).sm c x'))
    (hev : ∀ᶠ n in NatHyperfilter₂, (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e, LiesOverWithResidueDegree w'.1 w.1 e →
        PowRoots D.N e (LevelHeckePolynomial D c n w) ((LevelHeckePolynomial (D'.lv nn hnn) c n w').map (τ n))) ∧
      ∀ (χ : Arith D) (χ' : Arith (D'.lv nn hnn)) (φ : RamanujanSelberg.G D.K D.N → ℂ)
        (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p), χ.Lev n →
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) →
        (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' →
          ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n)))
    {𝔊'' : Loci (D'.lv nn hnn) c} (𝓕'' : FamilyThroughAnchor 𝔊'' φ0') (hμ'' : ∀ g : WeightGroup D', 𝓕''.χ0.μ g = 𝓕'.χ0.μ g) :
    𝓕''.x0.comp 𝓕''.π = (𝓕.x0.comp 𝓕.π).comp τT :=
  pt_eq hIns hS hTow (lvL L nn hnn) τ τT hτ (hev.mono fun n h => h.2) 𝓕.anc.2.2.2.1 𝓕.hx0.1.2 hBC
    (fun g => (hμ'' g).trans (hμ g)) 𝓕''.anc.2.2.2.1 (unramified_outside_of_isOld 𝓕''.anc.2.1)
    ⟨_, 𝓕''.hx0.1.2.choose_spec.1.mono fun n h => h.2, 𝓕''.hx0.1.2.choose_spec.2⟩

set_option maxHeartbeats 800000 in
theorem baseChange_map_properties [CanP] (hUp : Up) (hIns : AutomorphicInputs) (hS : WeightRingProperties) (hFk : FamilyThroughAnchorTheorems) (hTow : BaseChangeTowerProperties) (hPow : HeckePolynomialRootPowers)
    {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    {D' : Datum B} (L : DatumLiesOver D D') (hGal' : D'.IsGal) {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ0') (hBC : IsCuspidalBaseChange₃ φ0 φ0') (hμ : ∀ g, 𝓕'.χ0.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1)
    (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) (hle : nn ≤ D'.nn)
    (hForm : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ),
      IsOfFinOrder χ.μ → IsForm n χ φ → (∀ w, Toral w φ) → IsCuspidalBaseChange₃ φ φ' →
      ∃ (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) ∧
        IsForm n χ' ψ ∧ (∀ w, Toral w ψ) ∧ (D.IsGal → (D'.lv nn hnn).IsGal → IsInv φ → IsInv ψ))
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D'.lv nn hnn) c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT (D'.lv nn hnn) c →+* bT D c)
    (hτ : ∀ t n, (τT t).at n = τ n (t.at n))
    (hlim : ∀ s' x', IsLimS (D'.lv nn hnn) c s' x' →
      ∃ s, τT (levelwiseAlgebraMap (D'.lv nn hnn) c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s ((lvL L nn hnn).sm c x'))
    (hev : ∀ᶠ n in NatHyperfilter₂, (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e, LiesOverWithResidueDegree w'.1 w.1 e →
        PowRoots D.N e (LevelHeckePolynomial D c n w) ((LevelHeckePolynomial (D'.lv nn hnn) c n w').map (τ n))) ∧
      ∀ (χ : Arith D) (χ' : Arith (D'.lv nn hnn)) (φ : RamanujanSelberg.G D.K D.N → ℂ)
        (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p), χ.Lev n →
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) →
        (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' →
          ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n)))
    {𝔊'' : Loci (D'.lv nn hnn) c} (𝓕'' : FamilyThroughAnchor 𝔊'' φ0') (hμ'' : ∀ g : WeightGroup D', 𝓕''.χ0.μ g = 𝓕'.χ0.μ g)
    (fA : 𝓕''.A →+* 𝓕.A) (hfA : fA.comp 𝓕''.π = 𝓕.π.comp τT) (f : 𝓕'.TT →+* 𝓕.TT)
    (hf : ∀ t : bT D' c, f (𝓕'.πT t) = 𝓕.πT (τT t))
    (e : 𝓕'.A →+* 𝓕''.A) (he : ∀ t : bT D' c, e (𝓕'.π t) = 𝓕''.π t)
    (hpt' : ∀ t : bT D' c, 𝓕'.x0 (𝓕'.π t) = 𝓕.x0 (𝓕.π (τT t)))
    (hpt'' : 𝓕''.x0.comp 𝓕''.π = (𝓕.x0.comp 𝓕.π).comp τT) : IsFamilyBaseChangeMap 𝓕' 𝓕 L f := by
  have happr := appr hUp hFk hIns hTow hS 𝓕 L hGal' 𝓕' hBC nn hnn hle 𝓕'' hForm τ τT hτ (hev.mono fun n h => h.2)
    hlim f hf fA hfA e he hpt' hpt''
  refine baseChangeMap_of_parts hS 𝓕 L 𝓕' τT hlim f ?_ hpt' hf happr
  intro w' w e' hw' hw he'
  rw [map_HT_eq_map_HW_lv nn hnn 𝓕 𝓕' τT f hf w']
  exact hPow hUp hS hFk B D c 𝔊 φ0 𝓕 (D'.lv nn hnn) τ τT hτ (hev.mono fun n h => h.1) w' w e' hw' hw he'

set_option maxHeartbeats 800000 in
theorem stage_fin [CanP] (hUp : Up) (hIns : AutomorphicInputs) (hS : WeightRingProperties) (hFk : FamilyThroughAnchorTheorems) (hTow : BaseChangeTowerProperties) (hPow : HeckePolynomialRootPowers)
    {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    {D' : Datum B} (L : DatumLiesOver D D') (hGal' : D'.IsGal) {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ0') (hBC : IsCuspidalBaseChange₃ φ0 φ0') (hμ : ∀ g, 𝓕'.χ0.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1)
    (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) (hle : nn ≤ D'.nn)
    (hForm : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ),
      IsOfFinOrder χ.μ → IsForm n χ φ → (∀ w, Toral w φ) → IsCuspidalBaseChange₃ φ φ' →
      ∃ (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) ∧
        IsForm n χ' ψ ∧ (∀ w, Toral w ψ) ∧ (D.IsGal → (D'.lv nn hnn).IsGal → IsInv φ → IsInv ψ))
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D'.lv nn hnn) c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT (D'.lv nn hnn) c →+* bT D c)
    (hτ : ∀ t n, (τT t).at n = τ n (t.at n))
    (hlim : ∀ s' x', IsLimS (D'.lv nn hnn) c s' x' →
      ∃ s, τT (levelwiseAlgebraMap (D'.lv nn hnn) c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s ((lvL L nn hnn).sm c x'))
    (hev : ∀ᶠ n in NatHyperfilter₂, (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e, LiesOverWithResidueDegree w'.1 w.1 e →
        PowRoots D.N e (LevelHeckePolynomial D c n w) ((LevelHeckePolynomial (D'.lv nn hnn) c n w').map (τ n))) ∧
      ∀ (χ : Arith D) (χ' : Arith (D'.lv nn hnn)) (φ : RamanujanSelberg.G D.K D.N → ℂ)
        (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p), χ.Lev n →
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) →
        (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' →
          ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n)))
    {𝔊'' : Loci (D'.lv nn hnn) c} (𝓕'' : FamilyThroughAnchor 𝔊'' φ0') (hμ'' : ∀ g : WeightGroup D', 𝓕''.χ0.μ g = 𝓕'.χ0.μ g)
    (hker'' : ∀ t : bT D' c, 𝓕''.π t = 0 ↔ 𝓕'.π t = 0)
    (fA : 𝓕''.A →+* 𝓕.A) (hfA : fA.comp 𝓕''.π = 𝓕.π.comp τT) (fT : 𝓕''.TT →+* 𝓕.TT)
    (hfT : fT.comp 𝓕''.πT = (algebraMap 𝓕.A 𝓕.TT).comp (𝓕.π.comp τT)) :
    ∃ f, IsFamilyBaseChangeMap 𝓕' 𝓕 L f := by
  have hpt'' := stage_pt hIns hS hTow 𝓕 L hGal' 𝓕' hBC hμ nn hnn hle hForm τ τT hτ hlim hev 𝓕'' hμ''
  have hpt' := pt_prime hIns hS hTow L nn hnn τ τT hτ (hev.mono fun n h => h.2) 𝓕 𝓕' hBC hμ
  obtain ⟨g, hg⟩ := tt_map' (R := bT D' c) 𝓕'.π 𝓕''.π 𝓕'.surj 𝓕''.surj fun t => (hker'' t).symm
  obtain ⟨e, he⟩ := quot_map (R := bT D' c) 𝓕'.π 𝓕''.π 𝓕'.surj fun t => (hker'' t).symm
  let f : 𝓕'.TT →+* 𝓕.TT := fT.comp g
  have hf : ∀ t : bT D' c, f (𝓕'.πT t) = 𝓕.πT (τT t) := by
    intro t
    show fT (g (algebraMap 𝓕'.A _ (𝓕'.π t))) = _
    rw [hg t]
    exact DFunLike.congr_fun hfT t
  exact ⟨f, baseChange_map_properties hUp hIns hS hFk hTow hPow 𝓕 L hGal' 𝓕' hBC hμ nn hnn hle hForm τ τT hτ hlim hev 𝓕'' hμ''
    fA hfA f hf e he hpt' hpt''⟩

end ArtinGaloisProofs.F9_one
