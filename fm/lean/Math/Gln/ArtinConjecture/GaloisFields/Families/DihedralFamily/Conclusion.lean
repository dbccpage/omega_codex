import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.NonabelianDescent
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.TrivialEvaluation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckePolysInterpolate
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem reach_le {K K' : Fld} (h : Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => obtain ⟨e, he⟩ := h; exact ih.trans he.1

theorem off_of_prime_notMem {B : Base} (D : Datum B) (hS0 : D.S0p) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1)
    (w : RamanujanSelberg.Pl K1) (hw : (B.p : 𝓞 K1) ∉ w.asIdeal) : Off (D.noR K1 h) (fun _ => w) := by
  refine Filter.Eventually.of_forall fun n => ?_
  rw [limitPrimes_noR_eq_empty, Set.union_empty]
  rintro ⟨v, hv, P, -, hPK, hPF⟩
  apply hw
  have hv' : (B.p : 𝓞 D.F) ∈ v.asIdeal := (hS0 v).1 hv
  rw [← hPF] at hv'
  rw [← hPK]
  simp only [Ideal.under, Ideal.mem_comap, map_natCast] at hv' ⊢
  exact hv'

theorem powRoots_map {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') {N e : ℕ} {P Q : R[X]}
    (h : PowRoots N e P Q) : PowRoots N e (P.map g) (Q.map g) := fun L _ _ y => by
  obtain ⟨α, h1, h2⟩ := h L (y.comp g)
  exact ⟨α, by rw [Polynomial.map_map]; exact h1, by rw [Polynomial.map_map]; exact h2⟩

set_option maxHeartbeats 800000 in
theorem join : N_join := by
  unfold N_join ArtinGalois.Fam.HeckePolysInterpolateImplication
  intro hK2 hAlg hPt hC _ up ins coefficientRingProperties₂ weightRingProperties₂ apiD apiF axisWeightMapUnique₂ l7b l8a f91 fdesc fform fax2 B D A hOK hS0
  obtain ⟨c, hcV, -, hcOI⟩ := hC B D A hOK hS0
  obtain ⟨K2, _, h2, L, hKw, hMid2, hMidK, hReach, hGaloisCompatibilityAwayFromEll, hGal1, hContainsBadPlacesAbove, hsm, hFr⟩ := hK2 B D A hOK hS0
  obtain ⟨⟨j, hj, -⟩, -⟩ := axisWeightMapUnique₂ B D A
  have hAri1 : A.Ari 1 := arithmetic_one A c weightRingProperties₂ j hj
  obtain ⟨φ1, hφ1⟩ := (fdesc B D A 1 hAri1 D.K hMidK).1
  obtain ⟨φ2, hφ2⟩ := (fdesc B D A 1 hAri1 K2 hMid2).1
  have hBC : IsCuspidalBaseChange₃ φ1 φ2 := (fdesc B D A 1 hAri1 D.K hMidK).2.2.1 K2 φ1 φ2 hReach hMid2 hφ1 hφ2
  have hF1 := fform B D A 1 hAri1 hOK hS0 D.K hMidK φ1 hφ1
  have hF2 := fform B D A 1 hAri1 hOK hS0 K2 hMid2 φ2 hφ2
  obtain ⟨χ1, hχ1μ, hχ1δ, -, -⟩ := (weightRingProperties₂ B (D.noR D.K (kF_le D)) c).2.2.2.1 1 1 IsOfFinOrder.one IsOfFinOrder.one
  obtain ⟨χ2, hχ2μ, -, -, -⟩ := (weightRingProperties₂ B (D.noR K2 h2) c).2.2.2.1 1 1 IsOfFinOrder.one IsOfFinOrder.one
  have hnonabelianTwo : NonAbS B.p (sphericalHeckePolynomial B φ2) :=
    nonAb_desc l8a A K2 hMid2.1 (fun f hf => ((hKw f).1 hf).2) φ2 hφ2 hBC.2.2.2.1
  have hNA2 : NonAb B φ2 := ⟨sphericalHeckePolynomial B φ2, sysOf_sphericalHeckePolynomial B hBC.2.1.ne hBC.2.2.2.1, hnonabelianTwo⟩
  have hNA1 : NonAb B φ1 := ⟨sphericalHeckePolynomial B φ1, sysOf_sphericalHeckePolynomial B hBC.1.ne hBC.2.2.1,
    nonAb_down l7b (reach_le hReach) φ1 φ2 hBC hnonabelianTwo⟩
  have hanc1 : Anchor χ1 φ1 := ⟨hF1.2.2.2.2.1 hGal1,
    isOld_of_isForm_zero D D.K (kF_le D) χ1 φ1 (hF1.2.2.2.2.2 j χ1 hj (by rw [hχ1μ]; ext; rfl)),
    hχ1μ ▸ IsOfFinOrder.one, hχ1δ, hNA1, hF1.2.1⟩
  obtain ⟨hOH1, hIc1⟩ := hcOI φ1 hφ1 χ1 ⟨hχ1μ, hχ1δ⟩
  obtain ⟨𝔊1, hcan1⟩ := up.ex B (D.noR D.K (kF_le D)) c hF1.1
  obtain ⟨H1, C1, rfl, h0_1, -⟩ := up.spec B _ c 𝔊1 hF1.1 hcan1
  obtain ⟨𝓕1, h𝓕1χ⟩ := (apiF B _ c H1 C1 hcan1 h0_1).1 χ1 φ1 hF1.1 hGal1 hanc1 hOH1 hIc1
  obtain ⟨𝔊2, hcan2⟩ := up.ex B (D.noR K2 h2) c hF2.1
  obtain ⟨H2, C2, rfl, h0_2, -⟩ := up.spec B _ c 𝔊2 hF2.1 hcan2
  have hform2 := hF2.2.2.2.2.2 j χ2 hj (by rw [hχ2μ]; ext; rfl)
  have hU2 : HasLevelFixedVector (D.noR K2 h2) φ2 := hform2.2.2.2.2.1
  have hMassChainUnramifiedUpToFactor : ∀ w, ¬ (D.noR K2 h2).LiesAbovePlaceSet₂ (D.noR K2 h2).S0 w → ArtinGalois.Aut.Unr w φ2 := fun w hw =>
    hform2.2.2.2.1 w (by rw [limitPrimes_noR_eq_empty, Set.union_empty]; exact hw)
  have f91' := f91 B (D.noR D.K (kF_le D)) c C1.loci φ1 𝓕1 (D.noR K2 h2) L hContainsBadPlacesAbove hF2.1 hGaloisCompatibilityAwayFromEll φ2 hBC hU2 hMassChainUnramifiedUpToFactor hNA2
  obtain ⟨𝓕2, h𝓕2μ⟩ := (f91'.2 C2.loci hcan2).1
  obtain ⟨f, hf, -⟩ := (f91'.2 C2.loci hcan2).2 𝓕2 h𝓕2μ
  obtain ⟨α, hαi, hαS, hαH⟩ := (fax2 B D A c hOK hS0 hcV K2 h2 φ2 hKw hφ2).2 C2.loci 𝓕2 j hj
  have _ : IsDomain (A.AxisIwasawaAlgebra c) := isDomain_axisRing A c
  have hfin1 := (apiF B _ c H1 C1 hcan1 h0_1).2 φ1 𝓕1
  have hfin2 := (apiF B _ c H2 C2 hcan2 h0_2).2 φ2 𝓕2
  have hfi : Function.Injective f ∧ f.Finite := by
    have key := hAlg.1
    refine @key (WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) 𝓕1.TT 𝓕2.TT _ _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕1)
      (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕2) f ?_ hfin1.2.2.2.2.2.1
      (@Algebra.IsIntegral.of_finite _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕2) hfin2.2.2.2.2.2.1) fun s => ?_
    · intro x y hxy
      apply 𝓕1.inj
      apply IsFractionRing.injective 𝓕1.A (FractionRing 𝓕1.A)
      exact congrArg Subtype.val hxy
    · have := hf.1.1 s
      rw [hsm c s] at this
      exact this
  obtain ⟨R, _, _, ι, g, hιi, hιf, -, hgf, hlift⟩ := hAlg.2 𝓕1.TT 𝓕2.TT (A.AxisIwasawaAlgebra c) f α hfi.1 hfi.2 hαi
  have hO1 : 𝓕1.χ0.IsOrigin := h𝓕1χ ▸ ⟨hχ1μ, hχ1δ⟩
  have hO2 : 𝓕2.χ0.IsOrigin := by
    refine ⟨MonoidHom.ext fun x => ?_, MonoidHom.ext fun x => ?_⟩
    · rw [h𝓕2μ x, h𝓕1χ, hχ1μ]; rfl
    · rw [Subsingleton.elim x 1, map_one]; rfl
  have hpt := hPt up ins coefficientRingProperties₂ weightRingProperties₂ apiD apiF axisWeightMapUnique₂ fdesc fform B D A c hOK hS0 hcV K2 h2 L hKw hMid2 (hsm c)
    C1.loci φ1 𝓕1 C2.loci φ2 𝓕2 hφ1 hφ2 hO1 hO2 f α j hj hf hαi hαS hαH
  have h3 : ∀ η e (x : R →+* Ql B.p) φ, A.Ari η → A.EvI η e → x.comp ι = e → A.IsDescE η D.K φ →
      ∀ w a, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a → ((𝓕1.FamilyHeckePolynomial fun _ => w).map g).map x = hp B a := by
    intro η e x φ hη he hx hφ w a hw ha
    rw [Polynomial.map_map]
    exact hpt η e (x.comp g) φ hη he (by rw [RingHom.comp_assoc, hgf, ← RingHom.comp_assoc, hx]) hφ w a hw ha
  have h1 : ∀ w P f, (B.p : 𝓞 D.K) ∉ w.asIdeal → Lies P w → IsFrob D.K P f → A.ω f = -1 →
      PowRoots D.N 2 ((𝓕1.FamilyHeckePolynomial fun _ => w).map g) ((A.InducedAxisMatrix c (f⁻¹ ^ 2)).charpolyRev.map ι) := by
    intro w P f' hw hP hf' hω
    obtain ⟨w', hP', hw', -, h2'⟩ := hFr w P f' hP hf'
    obtain ⟨hf2, hdeg⟩ := h2' hω
    have hpr := hf.1.2 (fun _ => w') (fun _ => w) 2 (off_of_prime_notMem D hS0 K2 h2 w' (hw' hw)) (off_of_prime_notMem D hS0 D.K (kF_le D) w hw)
      (Filter.Eventually.of_forall fun _ => hdeg)
    have := powRoots_map g hpr
    rw [Polynomial.map_map, hgf, ← Polynomial.map_map, hαH w' P (f' ^ 2) (hw' hw) hP' hf2, ← inv_pow] at this
    exact this
  refine ⟨c, R, inferInstance, inferInstance, ι, fun w => (𝓕1.FamilyHeckePolynomial fun _ => w).map g, hcV, hιi, hιf, ?_, h3⟩
  intro w P f' hw hP hf' hω
  refine ⟨h1 w P f' hw hP hf' hω, ?_⟩
  have hfK : f'⁻¹ ∈ Gal D.K := inv_mem hf'.1
  have hdet2 : (A.InducedAxisMatrix c (f'⁻¹ ^ 2)).det = (A.InducedAxisMatrix c f'⁻¹).det ^ 2 := by
    rw [pow_two, induced_axis_mul_of_valIn A c hcV hfK hfK, Matrix.det_mul, pow_two]
  set r : R := (-1) ^ D.N * ((𝓕1.FamilyHeckePolynomial fun _ => w).map g).coeff D.N with hr
  set s : R := ι (A.InducedAxisMatrix c f'⁻¹).det with hs
  have hsq : r ^ 2 = s ^ 2 := by
    let Lc := AlgebraicClosure (FractionRing R)
    let y : R →+* Lc := (algebraMap (FractionRing R) Lc).comp (algebraMap R (FractionRing R))
    have hy : Function.Injective y :=
      (algebraMap (FractionRing R) Lc).injective.comp (IsFractionRing.injective R (FractionRing R))
    obtain ⟨α', e1, e2⟩ := h1 w P f' hw hP hf' hω Lc y
    have c1 := congrArg (fun q => q.coeff D.N) e1
    have c2 := congrArg (fun q => q.coeff D.N) e2
    simp only [Polynomial.coeff_map] at c1 c2
    rw [fin_coeff] at c1
    rw [fin_coeff, charpolyRev_coeff, hdet2, Finset.prod_pow] at c2
    apply hy
    have hu : ((-1 : Lc) ^ D.N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [map_pow, map_mul, map_neg, map_one, hr, hs, Polynomial.coeff_map] at c1 c2 ⊢
    rw [c1]
    have hY : y (ι (A.InducedAxisMatrix c f'⁻¹).det) ^ 2 = (∏ i, α' i) ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) c2
    rw [hY]
    linear_combination (∏ i, α' i) ^ 2 * (((-1 : Lc) ^ D.N) ^ 2 + 1) * hu
  have hrs : r = s ∨ r = -s := by
    have h0 : (r - s) * (r + s) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hrs with h | h
  · exact h
  exfalso
  obtain ⟨e1, he1⟩ := ev_one B A c
  obtain ⟨x, hx⟩ := hlift (Ql B.p) e1
  obtain ⟨-, ψ, hψ, hψ0, a, ha⟩ := hφ1.2.1 w hw
  have hSat : SatAt w φ1 a := ⟨ψ, hψ, hψ0, ha⟩
  have hx3 := h3 1 e1 x φ1 hAri1 he1 hx hφ1 w a hw hSat
  have hca : Multiset.card a = D.N := ha.1
  have hd0 := ((fdesc B D A 1 hAri1 D.K hMidK).2.2.2 φ1 w P f' a hφ1 hw hP hf' hSat).1
  have hdU : (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) f'⁻¹).val.det ≠ 0 :=
    (Matrix.isUnits_det_units _).ne_zero
  have hval : (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) f'⁻¹).val.det = e1 (A.InducedAxisMatrix c f'⁻¹).det := by
    rw [indRep_val A c hcV he1 hfK, RingHom.map_det]; rfl
  have hxs : x s = e1 (A.InducedAxisMatrix c f'⁻¹).det := by rw [hs, ← RingHom.comp_apply, hx]
  have hc : x (((𝓕1.FamilyHeckePolynomial fun _ => w).map g).coeff D.N) = (-1) ^ D.N * B.iC.symm a.prod := by
    rw [← Polynomial.coeff_map, hx3]
    have := hp_coeff B a
    rw [hca] at this
    exact this
  have hxr : x r = e1 (A.InducedAxisMatrix c f'⁻¹).det := by
    rw [hr, map_mul, hc, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul,
      hd0, hval]
  rw [h, map_neg, hxs] at hxr
  have h2' : (2 : Ql B.p) * e1 (A.InducedAxisMatrix c f'⁻¹).det = 0 := by linear_combination -hxr
  exact hdU (by rw [hval]; exact (mul_eq_zero.1 h2').resolve_left two_ne_zero)

end ArtinGaloisProofs.HeckePolysInterpolate
