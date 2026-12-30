import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ConjugateParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Twist
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open LocalCorrespondence (lf)
open ArtinGalois.Fam (IsGaloisConjugateForm IsAlmostSphericalCuspForm Lies HasEmbeddingParameter)
open AutomorphicRepresentationsGL (plE completionTransportEquiv cpE tau coE)

variable {K : Fld} [NumberField K] {n : ℕ} {φ φ' : RamanujanSelberg.G K n → ℂ} {g : AbsGaloisRat} {s : K ≃+* K}

theorem ex_aut (h : ∀ x ∈ K, g x ∈ K) : ∃ s : K ≃+* K, ∀ x : K, (s x : Qb) = g x := by
  let f : K →ₐ[ℚ] K := (g.toAlgHom.comp K.val).codRestrict K.toSubalgebra fun x => h x x.2
  exact ⟨(AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)).toRingEquiv, fun x => rfl⟩

theorem lies_img (hs : ∀ x : K, (s x : Qb) = g x) {w : RamanujanSelberg.Pl K} {P : Ideal Zb} (hP : Lies P w) :
    Lies (g • P) (plE s.symm w) := by
  refine ⟨WeilDeligneTheory.max_smul g hP.1, Ideal.ext fun a => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b : 𝓞 K, RingOfIntegers.mapRingEquiv s b = a :=
    (RingOfIntegers.mapRingEquiv s).surjective a
  have e : algebraMap (𝓞 K) Zb (RingOfIntegers.mapRingEquiv s b) = g • algebraMap (𝓞 K) Zb b :=
    RingOfIntegers.ext (hs _)
  rw [Ideal.under_def, Ideal.mem_comap, e, Ideal.smul_mem_pointwise_smul_iff, AutomorphicRepresentationsGL.over_placeTransport s.symm w]
  rw [← Ideal.mem_comap, ← Ideal.under_def, hP.2]
  rw [show RingOfIntegers.mapRingHom s.symm.toRingHom (RingOfIntegers.mapRingEquiv s b) = b from
    RingOfIntegers.ext (s.symm_apply_apply _)]

theorem lies_eq {w w' : RamanujanSelberg.Pl K} {P : Ideal Zb} (h : Lies P w) (h' : Lies P w') : w = w' :=
  HeightOneSpectrum.ext (h.2.symm.trans h'.2)

theorem exists_cuspidal_conjugate (hg : ∀ x ∈ K, g x ∈ K) (h : IsAlmostSphericalCuspForm φ) : ∃ φ', IsAlmostSphericalCuspForm φ' ∧ IsGaloisConjugateForm g φ φ' := by
  obtain ⟨s, hs⟩ := ex_aut hg
  refine ⟨mv (cjM s.symm) 1 φ, (good_conjugateMap s.symm).cu h, Eventually.of_forall fun w P w' a hP hP' ha => ?_⟩
  rw [lies_eq hP' (lies_img hs hP)]
  exact satake_conjugate s.symm w ha

theorem rel_of_conjugate (hs : ∀ x : K, (s x : Qb) = g x) (t : IsGaloisConjugateForm g φ φ') : Rel (plE s.symm) (fun _ a => a) φ φ' := by
  filter_upwards [t] with w hw a ha
  obtain ⟨P, hP⟩ := ex_lies w
  exact hw P _ a hP (lies_img hs hP) ha

theorem complexCharacter_conj₃ (k : ℤ) (u z : ℂ) : AutomorphicRepresentationsGL.chC k u (starRingEnd ℂ z) = AutomorphicRepresentationsGL.chC (-k) u z := by
  by_cases hz : z = 0
  · subst hz
    rcases eq_or_ne k 0 with hk | hk
    · simp [AutomorphicRepresentationsGL.chC, hk]
    · simp [AutomorphicRepresentationsGL.chC, _root_.zero_zpow _ hk, _root_.zero_zpow _ (neg_ne_zero.2 hk)]
  · have h0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
    have e : starRingEnd ℂ z / (‖z‖ : ℂ) = (z / (‖z‖ : ℂ))⁻¹ := by
      rw [inv_div, div_eq_div_iff h0 hz, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    simp only [AutomorphicRepresentationsGL.chC, RCLike.norm_conj, e, _root_.inv_zpow']

theorem archimedean_transport_complexConj (a : Fin n → ℤ × ℂ) : InfMv AutomorphicRepresentationsGL.Loc.cjG (fun X => X.map (starRingEnd ℂ))
    (fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2) (fun i => AutomorphicRepresentationsGL.chC (-(a i).1) (a i).2) where
  ku _ h := AutomorphicRepresentationsGL.Loc.conjGL_mem_unitaryMaximalCompact h
  exp X t := by
    refine Units.ext ?_
    refine (AutomorphicRepresentationsGL.Loc.map_matrix_exp (starRingEnd ℂ).mapMatrix (continuous_id.matrix_map Complex.continuous_conj) _).trans
      (congrArg _ (Matrix.ext fun i j => ?_))
    simp
  inv := AutomorphicRepresentationsGL.Loc.conjGL_conjGL₃
  principalSeriesCompMemSpan f hf := Submodule.subset_span (by
    simpa only [complexCharacter_conj₃, neg_neg] using AutomorphicRepresentationsGL.Loc.comp_cjG_mem_prin hf)

theorem complexParameter_of_conjugate (hs : ∀ x : K, (s x : Qb) = g x) (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ') (t : IsGaloisConjugateForm g φ φ') (u : AutomorphicRepresentationsGL.CP K)
    (Q : Multiset (ℤ × ℂ)) (hQ : ArtinGalois.Aut.HasComplexLocalParameter u.1 u.2 φ Q) :
    (tau s.symm u = RingHom.id ℂ → ArtinGalois.Aut.HasComplexLocalParameter (cpE s.symm u).1 (cpE s.symm u).2 φ' Q) ∧
    (tau s.symm u = starRingEnd ℂ →
      ArtinGalois.Aut.HasComplexLocalParameter (cpE s.symm u).1 (cpE s.symm u).2 φ' (Q.map fun x => (-x.1, x.2))) := by
  obtain ⟨a, ha, rfl, hm⟩ := hQ
  have R := rel_of_conjugate hs t
  constructor
  · intro ht
    refine (good_conjugateMap s.symm).complexParameter_transfer h.2 R h'.1.ne (θ := MonoidHom.id _) (d := id) (fun x => ?_) (fun _ => rfl)
      (inf_id _) (fun _ hg => hg) ha hm
    exact (conjGL_infiniteEmbedding s.symm u x).trans (congrArg _ (Units.ext (Matrix.ext fun _ _ => RingHom.congr_fun ht _)))
  · intro ht
    rw [Multiset.map_map]
    refine (good_conjugateMap s.symm).complexParameter_transfer h.2 R h'.1.ne (θ := AutomorphicRepresentationsGL.Loc.cjG) (d := fun X => X.map (starRingEnd ℂ)) (fun x => ?_)
      (fun _ => rfl) (archimedean_transport_complexConj a) (fun f hf => ?_) ha hm
    · exact (conjGL_infiniteEmbedding s.symm u x).trans (congrArg _ (Units.ext (Matrix.ext fun _ _ => RingHom.congr_fun ht _)))
    · have e : Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2) ≤
          (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (-(a i).1) (a i).2)).comap (LinearMap.funLeft ℂ ℂ AutomorphicRepresentationsGL.Loc.cjG) :=
        Submodule.span_le.2 fun f hf => by
          have := (archimedean_transport_complexConj fun i => (-(a i).1, (a i).2)).principalSeriesCompMemSpan f
          simp only [neg_neg] at this
          exact this hf
      exact e hf

theorem embeddingParameter_of_conjugate (hs : ∀ x : K, (s x : Qb) = g x) (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ') (t : IsGaloisConjugateForm g φ φ') (e : K →+* ℂ)
    (P : Multiset (ℤ × ℂ)) (hP : HasEmbeddingParameter (e.comp s.toRingHom) φ P) : HasEmbeddingParameter e φ' P := by
  intro v hv
  obtain ⟨u, hu⟩ := (cpE s.symm).surjective ⟨v, hv⟩
  obtain rfl : (cpE s.symm u).1 = v := congrArg Subtype.val hu
  have key : ∀ y : K, tau s.symm u ((cpE s.symm u).1.embedding (s y)) = u.1.embedding y := fun y =>
    (AutomorphicRepresentationsGL.complexEmbedding_transport s.symm u (s y)).trans (congrArg _ (s.symm_apply_apply y))
  have nn : (P.map fun x : ℤ × ℂ => (-x.1, x.2)).map (fun x => (-x.1, x.2)) = P := by simp [Multiset.map_map]
  rcases AutomorphicRepresentationsGL.tau_or s.symm u with ht | ht <;> refine ⟨fun he => ?_, fun he => ?_⟩ <;> subst he
  · refine (complexParameter_of_conjugate hs h h' t u _ ((hP u.1 u.2).1 (RingHom.ext fun y => ?_))).1 ht
    simpa [ht] using key y
  · refine (complexParameter_of_conjugate hs h h' t u _ ((hP u.1 u.2).2 (RingHom.ext fun y => ?_))).1 ht
    simpa [ht, ComplexEmbedding.conjugate_coe_eq] using congrArg (starRingEnd ℂ) (key y)
  · have e1 := (complexParameter_of_conjugate hs h h' t u _ ((hP u.1 u.2).2 (RingHom.ext fun y => ?_))).2 ht
    · rwa [nn] at e1
    · simpa [ht, ComplexEmbedding.conjugate_coe_eq] using congrArg (starRingEnd ℂ) (key y)
  · refine (complexParameter_of_conjugate hs h h' t u _ ((hP u.1 u.2).1 (RingHom.ext fun y => ?_))).2 ht
    simpa [ht, ComplexEmbedding.conjugate_coe_eq] using key y

end ArtinGaloisProofs.F8B_tw
