import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.FiniteCentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.AdelicAutomorphisms
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.FixedIdeles
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrescribedInfinityComponent
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
noncomputable section
namespace ArtinSoluble.X.A12
open NumberField Filter ArtinGaloisProofs
namespace CentralCharacter₃
open AutomorphicRepresentationsGL BaseChangeAndInduction.QuadraticCharacterInduction CharactersWithLocalConditions
variable {k : Fld} [NumberField k] [IsCMField k]

theorem triv (ω : Hecke k) (nm : ∀ x, ω.χ x * ω.χ (cjI (IsCMField.complexConj k).toRingEquiv x) = 1) (sg : ∀ w, ω.χ (iC w (-1)) = 1)
    {z : IdeleGroup₃ k} (hz : cjI (IsCMField.complexConj k).toRingEquiv z = z) : ω.χ z = 1 := by
  classical
  obtain ⟨F, _, _, le, two⟩ : ∃ (F : Fld) (_ : NumberField F), IsTotallyReal F ∧ F ≤ k ∧ (Gal k).relIndex (Gal F) = 2 :=
    ⟨AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k, inferInstance, inferInstance, AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k, AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two k⟩
  obtain ⟨⟨rk, _⟩, ε, -, ε1, ε2, -⟩ := UnitaryTraceFormula.PolarisableRepresentation.eta le two
  obtain ⟨s, σ, η, C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) le two
  let _ := (incl le).toAlgebra
  let g : k ≃ₐ[F] k := .ofRingEquiv (f := (IsCMField.complexConj k).toRingEquiv) (UnitaryTraceFormula.PolarisableRepresentation.conj_fix' le)
  have g1 : g ≠ 1 := fun e => IsCMField.complexConj_ne_one k (AlgEquiv.ext fun x => congr($e x))
  have gen (x) : x ∈ Subgroup.zpowers g := mem_zpowers_of_prime_card (p := 2) ((IsGalois.card_aut_eq_finrank F k).trans rk) g1
  obtain ⟨y, rfl⟩ := NonSolubleDescent.CoboundaryLemmas.exists_iI_eq_of_cjI_fixed gen hz
  have ker (χ : Hecke F) (h : ∀ x : IdeleGroup₃ k, χ.χ (nmI F x) = 1) (y) (e : η.χ y = 1) : χ.χ y = 1 := by
    obtain ⟨a, b, hb, rfl⟩ := ((AutomorphicTensorProduct.cycN' C Nat.prime_two).ker y).1 e
    obtain ⟨x, rfl⟩ := (LocalCoefficients.Lift.nN_range (BaseChangeAndInduction.Q.galOver C) b).1 hb
    exact (map_mul χ.χ (principalIdele₂ F a) (nmI F x)).trans (by rw [χ.triv, h, one_mul])
  have pm {u : ℂˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := (sq_eq_one_iff.1 (show (u : ℂ) ^ 2 = 1 from congrArg Units.val h)).imp (Units.ext ·) (Units.ext ·)
  have sq (y) : η.χ y ^ 2 = 1 := by
    obtain ⟨χ, kχ, a⟩ := C.eta
    exact AutomorphicRepresentationsGL.IsArt.pow (AutomorphicRepresentationsGL.cont_fin (N := k) inferInstance fun g => (kχ g).2) a 2
      (fun g => by rw [← map_pow, kχ]; exact Subgroup.sq_mem_of_index_two two g) y
  have inf (x : IdeleGroup₃ k) (h : x.2 = 1) (e : x ^ 2 = 1) : ω.χ x = 1 := by
    have : x = ∏ w, iC w (x.1.2 w) := Prod.ext (Prod.ext (funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2).elim)
      (funext fun w => by simp [Prod.fst_prod, Prod.snd_prod, iC, Pi.mulSingle_apply])) (by simp [Prod.snd_prod, iC, h])
    rw [this, map_prod]
    refine Finset.prod_eq_one fun w _ => ?_
    obtain h | h := pm (u := x.1.2 w) (congrArg (·.1.2 w) e) <;> rw [h]
    exacts [by rw [iC, Pi.mulSingle_one]; exact map_one ω.χ, sg w]
  have key := ker (res ω) fun x => by
    rw [res_apply, CharacterNormComposite.inc_two gen (AlgEquiv.ext (IsCMField.complexConj_apply_apply k)) g1, map_mul]; exact nm x
  refine (pm (sq y)).elim (key y) fun e => ?_
  obtain ⟨w⟩ : Nonempty (RP F) := ⟨Classical.arbitrary _, IsTotallyReal.isReal _⟩
  have a : η.χ (iR w (-1)) = -1 := (pm (sq _)).resolve_left fun h => by simpa using (ε2 w).symm.trans (ker ε ε1 _ h)
  have := key (y * iR w (-1)) (by simp [e, a])
  rwa [map_mul, res_apply, res_apply, inf (iI F k (iR w (-1))) ((iI_snd_eq_map_incF _).trans (map_one _))
    (by rw [← map_pow, show iR w (-1) ^ 2 = 1 by simp [iR, ← Pi.mulSingle_pow], map_one]), mul_one] at this

open CharacterNormComposite F8B_cen in
theorem exists_hecke {K : Type} [Field K] [NumberField K] (f : RamanujanSelberg.Form K) : ∃ ω : Hecke K,
    (∀ z g, f.φ (RamanujanSelberg.blockScalarDiagonal f.n z * g) = ω.χ (toI K z) * f.φ g) ∧ ∀ v a, RamanujanSelberg.Sat v f.φ a → ω.loc v (SymplecticTransfer.unif v) = a.prod := by
  obtain ⟨g, hg⟩ : ∃ g, f.φ g ≠ 0 := Function.ne_iff.1 f.cusp.ne
  let c : (RamanujanSelberg.Ad K)ˣ →* ℂ := ⟨⟨F8B_cen.cc f.φ g, F8B_cen.cc_one hg⟩, F8B_cen.cc_mul f.cusp hg⟩
  have co : Continuous c := (f.cusp.cont.comp (F8B_cen.continuous_scalarGL.mul continuous_const)).div_const _
  let ω := toH ⟨c.toHomUnits, Units.continuous_iff.2 ⟨co, co.comp continuous_inv⟩, fun x => Units.ext (centralCharacter_principal_eq_one f.cusp hg x)⟩
  have h (z x) : f.φ (RamanujanSelberg.blockScalarDiagonal f.n z * x) = ω.χ (toI K z) * f.φ x := (cc_spec f.cusp hg z x).trans (congrArg (c · * _) (ofIdeleModel_toIdeleModel z).symm)
  refine ⟨ω, h, fun v a s => mul_right_cancel₀ hg ?_⟩
  rw [Hecke.loc_apply, ← toIdeleModel_localIdele, ← h, ← apply_dia_uniformizer_mul_of_satake s _ ((GT.Loc.unif_iff' _).1 ((GT.Loc.unif_iff _).2 (SymplecticTransfer.norm_unif v))), ← localEmbedding_scalarGL]
  exact congrArg (f.φ <| · * g) (CyclicBaseChange.CentralCharacterForm.emb_scalarGL₂ _ _).symm

theorem toIdele_complexUnit {K : Type} [Field K] [NumberField K] (w : CP K) (x : ℂˣ) :
    CharacterNormComposite.toI K (CyclicBaseChange.CentralCharacterForm.uI w.1 (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2) x) = iC w x := by
  classical
  set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2
  have h : (CyclicBaseChange.CentralCharacterForm.uI w.1 e x).1 = _ := Matrix.det_fin_one _
  generalize CyclicBaseChange.CentralCharacterForm.uI w.1 e x = z at h
  have a (v) : z.1.1 v = 1 + Pi.single (M := fun w : InfinitePlace K => w.Completion) w.1 (e.symm (x - 1)) v := by rw [h]; rfl
  refine Prod.ext (Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)) (Units.ext ((congrArg Prod.snd h).trans (add_zero _)))
  · change InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2 (z.1.1 v.1) = 1
    rw [a, Pi.single_eq_of_ne (InfinitePlace.ne_of_isReal_isComplex v.2 w.2), add_zero, map_one]
  · change InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2 (z.1.1 v.1) = _
    obtain rfl | ne := eq_or_ne v w
    · rw [a, Pi.single_eq_same, map_add, map_one, e.apply_symm_apply]; simp [iC]
    · rw [a, Pi.single_eq_of_ne (Subtype.val_injective.ne ne)]; simp [iC, ne]

end CentralCharacter₃

open ArtinGalois.AutomorphicAnalyticInputs in
theorem cenF (T : Tree) (I : ArtinGalois.BaseChangeLemmaOfInputs.CenInf) : ArtinGalois.BaseChangeLemmaOfInputs.FiniteCentralCharacterProperty := by
  rintro k _ _ c f hc ⟨sph, alg, dual⟩ ⟨m, odd⟩ z hz g
  obtain ⟨ω, cen, sat⟩ := CentralCharacter₃.exists_hecke f
  have fix := CharacterNormComposite.toIdeleModel_map_adelicExtension (c := (IsCMField.complexConj k).toRingEquiv) hc z
  rw [show Units.map c.toRingHom.toMonoidHom z = z from Units.ext hz] at fix
  suffices ω.χ (CharacterNormComposite.toI k z) = 1 by rw [cen, this, Units.val_one, one_mul]
  refine CentralCharacter₃.triv ω (fun x => (mul_one _).symm.trans (TotallyRealModularity.PrescribedInfinityComponent.glob (le_refl k) (ω := .one k) (Eventually.mono dual fun v ⟨a, s, t⟩ => ?_) x))
    (fun w => ?_) fix.symm
  · have t := sat _ _ (t (AutomorphicTensorProduct.cv v) fun x y e => by
      rw [AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below]
      exact iff_of_eq (congrArg _ (RingOfIntegers.ext (show (x : k) = IsCMField.complexConj k y by rw [e, IsCMField.complexConj_apply_apply]))))
    rw [Multiset.prod_map_inv', ← sat _ _ s] at t
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply (.one k)]
    exact Units.ext (by simp [t, AutomorphicRepresentationsGL.Hecke.one])
  have int (τ) : (formInfinitesimalCharacter f τ).sum ∈ (Int.castRingHom ℂ).range := by
    obtain ⟨l, hl, -, h⟩ := alg τ
    have a : HasFormInfinitesimalCharacter f τ l := ⟨f.φ, Submodule.subset_span ⟨sph, f.cusp, .of_forall fun _ _ h => h⟩, f.cusp.ne, hl⟩
    have u := (T.conductorInfCharCompat₂ k f sph).2.1 τ
    rw [formInfinitesimalCharacter, dif_pos u.exists, u.unique u.exists.choose_spec a]
    exact multiset_sum_mem _ fun z k => (h z k).elim fun j e => ⟨j + m, by simp [e, odd]⟩
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (int w.1.embedding) (int (ComplexEmbedding.conjugate w.1.embedding))
  obtain ⟨g, hg⟩ : ∃ g, f.φ g ≠ 0 := Function.ne_iff.1 f.cusp.ne
  have un : (b : ℂ) = -a := by
    have le (z) : ‖(ω.χ (CharacterNormComposite.toI k z) : ℂ)‖ ≤ 1 := not_lt.1 fun h => by
      obtain ⟨M, hM⟩ := f.cusp.bdd
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / ‖f.φ g‖) h
      exact hn.not_ge ((le_div_iff₀ (norm_pos_iff.2 hg)).2 (by
        have := hM (RamanujanSelberg.blockScalarDiagonal f.n (z ^ n) * g); rwa [cen, map_pow, map_pow, Units.val_pow_eq_pow_val, norm_mul, norm_pow] at this))
    have (t : ℝ) : t * a + t * b ≤ 0 := by
      have := I k f sph w.1 t g
      rw [ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂, CyclicBaseChange.CentralCharacterForm.infinitePlaceEmbedding_scalarGL, F8B_cen.mul_scalarMatrix_comm, cen, ← ha, ← hb] at this
      simpa [Complex.norm_exp] using (congrArg norm (mul_right_cancel₀ hg this)).ge.trans (le _)
    exact_mod_cast (by linarith [this 1, this (-1)] : (b : ℝ) = -a)
  have := I k f sph w.1 (Real.pi * .I) g
  rw [show Units.mk0 (Complex.exp (Real.pi * .I)) _ = -1 from Units.ext Complex.exp_pi_mul_I, ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂, CyclicBaseChange.CentralCharacterForm.infinitePlaceEmbedding_scalarGL,
    F8B_cen.mul_scalarMatrix_comm, cen, CentralCharacter₃.toIdele_complexUnit, ← ha, ← hb] at this
  exact Units.ext ((mul_right_cancel₀ hg this).trans (Complex.exp_eq_one_iff.2 ⟨a, by simp [un]; ring⟩))

theorem centralCharacter_trivial_of_polarised : ArtinGalois.BaseChangeLemmaOfInputs.FiniteCentralCharacterOfInputs := fun _ T _ _ _ _ _ => cenF T

end ArtinSoluble.X.A12
