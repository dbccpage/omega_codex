import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.QuotientCompatibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam

set_option maxHeartbeats 800000 in
theorem appr [CanP] (hUp : Up) (hFk : FamilyThroughAnchorTheorems) (hI : AutomorphicInputs) (hTow : BaseChangeTowerProperties) (hS : WeightRingProperties)
    {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    {D' : Datum B} (L : DatumLiesOver D D') (hGal' : D'.IsGal) {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ0') (hBC : IsCuspidalBaseChange₃ φ0 φ0') (nn : Ideal (𝓞 D'.F)) (hnn : nn ≠ ⊥) (hle : nn ≤ D'.nn)
    {𝔊'' : Loci (D'.lv nn hnn) c} (𝓕'' : FamilyThroughAnchor 𝔊'' φ0')
    (hForm : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ),
      IsOfFinOrder χ.μ → IsForm n χ φ → (∀ w, Toral w φ) → IsCuspidalBaseChange₃ φ φ' →
      ∃ (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) ∧
        IsForm n χ' ψ ∧ (∀ w, Toral w ψ) ∧ (D.IsGal → (D'.lv nn hnn).IsGal → IsInv φ → IsInv ψ))
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D'.lv nn hnn) c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT (D'.lv nn hnn) c →+* bT D c)
    (hτ : ∀ t n, (τT t).at n = τ n (t.at n))
    (hev : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (χ' : Arith (D'.lv nn hnn)) (φ : RamanujanSelberg.G D.K D.N → ℂ)
        (φ' : RamanujanSelberg.G (D'.lv nn hnn).K (D'.lv nn hnn).N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p), χ.Lev n →
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ ((lvL L nn hnn).ν g).1 * χ.δ ((lvL L nn hnn).ν g).2) →
        (∀ (w' : PlaceOutsideLevel (D'.lv nn hnn) n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' →
          ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n)))
    (hlim : ∀ s' x', IsLimS D' c s' x' → ∃ s, τT (levelwiseAlgebraMap D' c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s (L.sm c x'))
    (f : 𝓕'.TT →+* 𝓕.TT) (hf : ∀ t, f (𝓕'.πT t) = 𝓕.πT (τT t))
    (fA : 𝓕''.A →+* 𝓕.A) (hfA : fA.comp 𝓕''.π = 𝓕.π.comp τT)
    (e : 𝓕'.A →+* 𝓕''.A) (he : ∀ t : bT D' c, e (𝓕'.π t) = 𝓕''.π t)
    (hpt' : ∀ t : bT D' c, 𝓕'.x0 (𝓕'.π t) = 𝓕.x0 (𝓕.π (τT t)))
    (hpt'' : 𝓕''.x0.comp 𝓕''.π = (𝓕.x0.comp 𝓕.π).comp τT) :
    ∃ h : 𝓕.A, 𝓕.x0 h ≠ 0 ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap 𝓕.A 𝓕.TT h) ≠ 0 →
      ∃ χ' Fs', 𝓕'.Appr χ' (x.comp f) Fs' ∧ ∀ᶠ n in NatHyperfilter₂, IsCuspidalBaseChange₃ (Fs n) (Fs' n) := by
  have hx0' : 𝓕.x0.comp (fA.comp e) = 𝓕'.x0 := by
    refine RingHom.ext fun z => ?_
    obtain ⟨t, rfl⟩ := 𝓕'.surj z
    have h2 : fA (𝓕''.π t) = 𝓕.π (τT t) := DFunLike.congr_fun hfA t
    show 𝓕.x0 (fA (e (𝓕'.π t))) = 𝓕'.x0 (𝓕'.π t)
    rw [he t, h2, hpt' t]
  have hx0'' : 𝓕.x0.comp fA = 𝓕''.x0 := by
    refine RingHom.ext fun z => ?_
    obtain ⟨t, rfl⟩ := 𝓕''.surj z
    have h2 := DFunLike.congr_fun hfA t
    have h3 := DFunLike.congr_fun hpt'' t
    simp only [RingHom.comp_apply] at h2 h3 ⊢
    rw [h2, h3]
  obtain ⟨b', hb'0, hb'⟩ := good_comp_of_apply_ne_zero hUp hFk hS 𝓕' (fA.comp e) 𝓕.x0 hx0'
  obtain ⟨b'', hb''0, hb''⟩ := good_comp_of_apply_ne_zero hUp hFk hS 𝓕'' fA 𝓕.x0 hx0''
  obtain ⟨hT, hT0, hTx⟩ := exists_test_element_eventually_baseChange hUp hFk hTow 𝓕 (K' := (D'.lv nn hnn).K) (lvL L nn hnn).reach hBC
  refine ⟨hT * b' * b'', by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hT0 hb'0) hb''0, ?_⟩
  intro χ x Fs hA hx
  rw [map_mul, map_mul, map_mul, map_mul] at hx
  have hxb'' := right_ne_zero_of_mul hx
  have hxT := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hxb' := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  obtain ⟨χ'', ψ, fs, hrel, hfin'', -, hevs, hLim⟩ := approximants_baseChange hI hTow hS 𝓕 (lvL L nn hnn) hGal' hForm τ τT hτ hev hA
    (toral_appr hUp hFk 𝓕 hA) (hTx χ x Fs hA hxT)
  let xA := x.comp (algebraMap 𝓕.A 𝓕.TT)
  have hy'' : (xA.comp fA).comp 𝓕''.π = (x.comp 𝓕.πT).comp τT := by
    rw [RingHom.comp_assoc, hfA]; rfl
  have hy'A : (xA.comp (fA.comp e)).comp 𝓕'.π = (x.comp f).comp 𝓕'.πT := by
    refine RingHom.ext fun t => ?_
    have h2 : fA (𝓕''.π t) = 𝓕.π (τT t) := DFunLike.congr_fun hfA t
    show x (algebraMap 𝓕.A 𝓕.TT (fA (e (𝓕'.π t)))) = x (f (𝓕'.πT t))
    rw [he t, h2, hf t]
    rfl
  have hyy : ∀ t : bT (D'.lv nn hnn) c, ((x.comp f).comp 𝓕'.πT) t = ((xA.comp fA).comp 𝓕''.π) t := by
    intro t
    have h2 : fA (𝓕''.π t) = 𝓕.π (τT t) := DFunLike.congr_fun hfA t
    show x (f (𝓕'.πT t)) = x (algebraMap 𝓕.A 𝓕.TT (fA (𝓕''.π t)))
    rw [hf t, h2]
    rfl
  have hG'' : 𝔊''.good _ ((xA.comp fA).comp 𝓕''.π) := hb'' _ xA hxb''
  have hG' : 𝔊'.good _ ((x.comp f).comp 𝓕'.πT) := by rw [← hy'A]; exact hb' _ xA hxb'
  let χ' : Arith D' := ofSmallerLevel nn hnn χ''
  have hrel' : ∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L.ν g).1 * χ.δ (L.ν g).2 := hrel
  have hES' := weightPoint_comp_pullback L hrel' hA.1.2.2
  have hES'' := weightPoint_comp_pullback (lvL L nn hnn) hrel hA.1.2.2
  have hsr' : (x.comp f).comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) =
      (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)).comp (L.sm c) := RingHom.ext fun a => by
    simp only [RingHom.comp_apply, map_algebraMap_TT_eq_algebraMap_sm hS L 𝓕 𝓕' τT hlim f hf a]
  have hO : LiesOverCharacter χ' ((x.comp f).comp 𝓕'.πT) := by
    refine ⟨_, hES', fun s a hsa => ?_⟩
    rw [← hsr']
    simp only [RingHom.comp_apply]
    congr 2
    show algebraMap 𝓕'.A 𝓕'.TT (𝓕'.π (levelwiseAlgebraMap D' c s)) = algebraMap 𝓕'.A 𝓕'.TT (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A a)
    rw [𝓕'.compat s a hsa]
  obtain ⟨Fs', hL', hSI'⟩ := exists_spherical_invariant_approximants hUp 𝓕' χ' _ hfin'' hO hG'
  refine ⟨χ', Fs', ⟨⟨hG', hfin'', by rw [hsr']; exact hES'⟩, hL', hSI'.mono fun n h => h.2⟩, ?_⟩
  have hsrA : (xA.comp fA).comp (algebraMap (WeightDiamondIwasawaAlgebra (D'.lv nn hnn) c) 𝓕''.A) =
      (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)).comp ((lvL L nn hnn).sm c) := RingHom.ext fun a => by
    simp only [RingHom.comp_apply, xA, map_algebraMap_A_eq_algebraMap_sm hS (lvL L nn hnn) 𝓕 𝓕'' τT hlim fA hfA a]
    rfl
  have hL2 : LimOf χ'' ((xA.comp fA).comp 𝓕''.π) Fs' := limOf_lv' hle hyy hL'
  have hL1 : LimOf χ'' ((xA.comp fA).comp 𝓕''.π) ψ := by rw [hy'']; exact hLim
  have huniq := approximants_eigensystem_unique hUp hFk 𝓕'' χ'' (xA.comp fA) hG'' hfin'' (by rw [hsrA]; exact hES'') ψ Fs' hL1
    (hevs.mono fun n h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩) hL2 hSI'
  have hw := hL2.choose_spec.1
  filter_upwards [huniq, hevs, hw, hSI'] with n hu hv hwn hsn
  have heq := hu _ _ hv.2.2.2.2.2.2 hwn.2
  rw [← heq] at hwn
  exact baseChange_of_same_eigensystem hv.2.2.1 hv.2.2.2.2.2.2 hwn.2 hwn.1.1 hsn.1

end ArtinGaloisProofs.F9_one
