import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.CentralCharacterAtInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeilRepresentation.PoissonSummation
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.StandardCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField Filter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.Par ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
variable {k : Fld} [NumberField k] [IsCMField k] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec}

namespace AdditiveCharacterChange₄
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)

theorem exists_delta {r} (Z : Fix k r) : ∃ δ : k, δ ≠ 0 ∧ ∀ v y, Z.ψl v y = psi v (algebraMap k (lf v).K δ * y) := by
  classical
  let χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct k) ℂ := Circle.coeHom.compAddChar (Z.ψ.compAddMonoidHom (ArtinGaloisProofs.QuadraticAdeleIso.psi k).symm.toAddMonoidHom)
  have ap (z) : χ (ArtinGaloisProofs.QuadraticAdeleIso.psi k z) = Z.ψ z := congrArg (fun x => (Z.ψ x : ℂ)) ((ArtinGaloisProofs.QuadraticAdeleIso.psi k).symm_apply_apply z)
  obtain ⟨δ, n, e⟩ := ArtinGaloisProofs.AdelicPoissonSummation.classify χ (continuous_subtype_val.comp (Z.cont.comp (ArtinGaloisProofs.QuadraticAdeleIso.psi_symm_cont k)))
    (fun q => by rw [← ArtinGaloisProofs.QuadraticAdeleIso.psi_alg, ap, Z.triv]; rfl) ((AddChar.ne_one_iff.1 Z.ne).elim fun x h => ⟨_, (ap x).trans_ne (mt Circle.coe_eq_one.1 h)⟩)
  have f (x : AutomorphicRepresentationsGL.FiniteAdeles₄ k) : Z.ψ (0, x) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar (algebraMap k _ δ * x) := Circle.ext <| (ap (0, x)).symm.trans <| (e _).trans <|
    (congrArg (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k) (show LocalHarmonicAnalysis.FlathNumberField.φK k δ * ArtinGaloisProofs.QuadraticAdeleIso.psi k (0, x) = (0, algebraMap k _ δ * x) from
      Prod.ext (mul_eq_zero_of_right _ (InfiniteAdeleRing.ringEquiv_mixedSpace k).map_zero) rfl)).trans (by simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI])
  refine ⟨δ, n, fun v y => (f _).trans ((congrArg _ (AutomorphicRepresentationsGL.ext_ev fun w => ?_)).trans (LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update v _))⟩
  change algebraMap k (lf w).K δ * (Pi.single v y : ∀ u : RamanujanSelberg.Pl k, (lf u).K) w = (Pi.single v (algebraMap k (lf v).K δ * y) : ∀ u : RamanujanSelberg.Pl k, (lf u).K) w
  obtain rfl | h := eq_or_ne w v
  · simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne h, mul_zero]

theorem exists_std (h : LocalCorrespondence.LLC) : ∃ D : ∀ v : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (lf v), StdPsi D ∧ ∀ v, (D v).ψ = psi v := by
  choose D hD using fun v : RamanujanSelberg.Pl k => (h.2.1.1 (lf v)).2.1 (psi v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
  refine ⟨D, ⟨.of_forall fun v y hy => by rw [hD v]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v y hy, fun y => ?_⟩, hD⟩
  have h := (CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := k) 1).triv y
  have e (v : RamanujanSelberg.Pl k) : (CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := k) 1).ψ v = (D v).ψ := by rw [hD v]; ext z; simp [CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux]
  simp only [e] at h
  rw [show ((CompletedLFunctionTheory.StandardAdditiveCharacters.stdAux (F := k) 1).c : k) = 1 from rfl, one_mul] at h
  exact (ArtinGaloisProofs.e_loc.prod_iff (fun v => (D v).ψ) y).1 h

theorem eps_shift (h : LocalCorrespondence.LLC) (ps : ArtinGalois.DeligneLocalConstants.EpsPsi) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {x} (D : LocalCorrespondence.Ms x) (ψ : AddChar x.K Circle) (w) (e : ∀ y, ψ y = D.ψ (a x w * y))
    (n) (V : LocalCorrespondence.WD x n) (Φ s) (d : LocalCorrespondence.LF.deg Φ = -1) : V.eps ε Φ ψ s = (V.ρ w).det * (x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * n * (s - 1 / 2)) * V.eps ε Φ D.ψ s := by
  have pr := AddChar.IsPrimitive.of_ne_one D.ne
  obtain rfl : ψ = D.ψ.mulShift (a x w) := AddChar.ext _ _ e
  obtain ⟨D', e⟩ := (h.2.1.1 x).2.1 (D.ψ.mulShift (a x w)) (D.cont.comp (continuous_const_mul _)) (pr (a x w).ne_zero)
  obtain ⟨b, hb, H⟩ := ps a ε rr hL x D D'
  rw [← e]
  exact H w n V Φ s (Units.ext (AddChar.to_mulShift_inj_of_isPrimitive pr (e.symm.trans (AddChar.ext _ _ hb)))) d

theorem det_tensor_weilDeligne {x n m l} {V : LocalCorrespondence.WD x n} {V' : LocalCorrespondence.WD x m} {U : LocalCorrespondence.WD x l} (h : V.IsTensorProductWD V' U) (w) : (U.ρ w).det = (V.ρ w).det ^ m * (V'.ρ w).det ^ n := by
  obtain ⟨rfl, t, sp, h⟩ := h
  have s : Function.Surjective (TensorProduct.lift t) := LinearMap.range_eq_top.1 (top_unique (sp.ge.trans (Submodule.span_le.2 fun _ ⟨a, b, e⟩ => ⟨a ⊗ₜ b, e.symm⟩)))
  let e := LinearEquiv.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 s, s⟩
  have : (U.ρ w).toLin' = (e.toLinearMap ∘ₗ TensorProduct.map (V.ρ w).toLin' (V'.ρ w).toLin') ∘ₗ e.symm.toLinearMap :=
    (LinearEquiv.eq_comp_toLinearMap_symm _ _).2 (TensorProduct.ext' fun a b => (h a b).2 w)
  rw [← LinearMap.det_toLin', this, LinearMap.comp_assoc, LinearMap.det_conj, ← LinearMap.det_toMatrix ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin m))),
    TensorProduct.toMatrix_map, Matrix.det_kronecker]
  simp

theorem finiteEpsilon_eq (T : ArtinGalois.AutomorphicAnalyticInputs.Tree) (h : LocalCorrespondence.IsLocalLanglandsData a ε rr) {f g : RamanujanSelberg.Form k} (hf : ArtinGalois.Aut.Sph f.φ) (hg : ArtinGalois.Aut.Sph g.φ) {φ ψ η D Φ} (h1 : OfForm rr f φ)
    (h2 : OfForm rr g ψ) (h3 : ArtinGalois.Par.IsTensorFamily₃ φ ψ η) (hD : StdPsi (F := k) D) (hΦ : IsGeometricFrobeniusFamily (F := k) Φ) (s) : ArtinGalois.AsaiFamilyMasses.epsF f g s = ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s := by
  unfold ArtinGalois.AsaiFamilyMasses.epsF
  split_ifs with ex
  · exact (ex.choose_spec a ε rr h φ ψ η D Φ h1 h2 h3 hD hΦ s).symm
  · exact (ex ⟨fun s => ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s, fun _ _ _ h' _ _ _ _ _ a1 a2 a3 a4 a5 =>
      ArtinGaloisProofs.EpsilonGammaBounds.prod_indep T.llc T.comp h' h hf hg a1 a2 a3 h1 h2 h3 a4 hD a5 hΦ⟩).elim

theorem one_lt_q (v : RamanujanSelberg.Pl k) : 1 < (lf v).q := NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem norm_ae {δ : k} (n : δ ≠ 0) : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ‖algebraMap k (lf v).K δ‖ = 1 := by
  have le (x : k) : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ‖algebraMap k (lf v).K x‖ ≤ 1 :=
    (algebraMap k (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) x).2.mono fun v h => (Valued.toNormedField.norm_le_one_iff (x := algebraMap k (v.adicCompletion k) x)).2 h
  filter_upwards [le δ, le δ⁻¹] with v a b
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero _).2 n))] at b
  exact a.antisymm b
end AdditiveCharacterChange₄

theorem eps_psi (hP : ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises) (hC : ArtinGalois.BaseChangeLemmaOfInputs.CenInf) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) (Tw : Tower2 k) {r : ℕ} (Z : Fix k r)
    {π : RamanujanSelberg.Form k} (hπ : ArtinGalois.Aut.Sph π.φ) {χ : ArtinGalois.Par.Fam k} (hχ : OfForm rr π χ) :
    ∃ C : ℂ → ℂ, Continuous C ∧ (∀ s, C s ≠ 0) ∧ ∀ e t f φ η Φ, Tw.Member e t f → OfForm rr f φ → ArtinGalois.Par.IsTensorFamily₃ φ χ η → IsGeometricFrobeniusFamily Φ →
      ∃ S : Finset (RamanujanSelberg.Pl k), (∀ v ∉ S, ∀ s, (η.fin v).eps ε (Φ v) (Z.ψl v) s = 1) ∧
        ∀ s, ∏ v ∈ S, (η.fin v).eps ε (Φ v) (Z.ψl v) s = C s * ArtinGalois.AsaiFamilyMasses.epsF f π s := by
  obtain ⟨T, -, -, -, -, -, -, ⟨ps, mono, ex⟩, -⟩ := id hP
  obtain ⟨δ, n, hδ⟩ := AdditiveCharacterChange₄.exists_delta Z
  obtain ⟨D, std, hD⟩ := AdditiveCharacterChange₄.exists_std (k := k) T.llc
  have (v : RamanujanSelberg.Pl k) : ∃ w, (a (lf v) w).val = algebraMap k (lf v).K δ := ((hL.1 (lf v)).1 (.mk0 (algebraMap k _ δ) ((map_ne_zero _).2 n))).imp fun _ => congrArg Units.val
  choose w hw using this
  have sh (v : RamanujanSelberg.Pl k) := AdditiveCharacterChange₄.eps_shift T.llc ps hL (D v) (Z.ψl v) (w v) (by rw [hw, hD]; exact hδ v)
  obtain ⟨c, c0, hc⟩ := prod_det hP hC hL Tw δ w hw
  have dg : ∀ᶠ v in cofinite, LocalCorrespondence.LF.deg (w v) = 0 := (AdditiveCharacterChange₄.norm_ae n).mono fun v h => by
    rw [← hw, (hL.1 _).2.1] at h
    exact (zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (Nat.cast_ne_one.2 (AdditiveCharacterChange₄.one_lt_q v).ne')).1 h
  have un (φ : ArtinGalois.Par.Fam k) : ∀ᶠ v in cofinite, (φ.fin v).ρ (w v) = 1 := by
    filter_upwards [dg, φ.unr] with v d u
    refine Matrix.ext_iff_mulVec.2 fun y => ?_
    have : y ∈ (φ.fin v).inv := u.2.ge trivial
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf] at this
    simpa [Matrix.sub_mulVec, sub_eq_zero] using this _ d
  have off {P : RamanujanSelberg.Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ S : Finset (RamanujanSelberg.Pl k) in atTop, ∀ v ∉ S, P v :=
    (eventually_ge_atTop (eventually_cofinite.1 h).toFinset).mono fun S le v n => by_contra fun m => n (le ((Set.Finite.mem_toFinset _).2 m))
  obtain ⟨S₀, h₀⟩ := (off (dg.and (un χ))).exists
  have q (v : RamanujanSelberg.Pl k) : ((lf v).q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt (AdditiveCharacterChange₄.one_lt_q v))
  refine ⟨fun s => c ^ χ.n * ∏ v ∈ S₀, ((χ.fin v).ρ (w v)).det ^ Tw.N * ((lf v).q : ℂ) ^ ((LocalCorrespondence.LF.deg (w v) : ℂ) * (Tw.N * χ.n : ℕ) * (s - 1 / 2)),
    continuous_const.mul (continuous_finset_prod _ fun v _ => continuous_const.mul (.const_cpow (by fun_prop) (.inl (q v)))),
    fun s => mul_ne_zero (pow_ne_zero _ c0) (Finset.prod_ne_zero_iff.2 fun v _ => mul_ne_zero
      (pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit (w v)).map (χ.fin v).ρ)).ne_zero) (Complex.cpow_ne_zero_iff.2 (.inl (q v)))),
    fun e t f φ η Φ m hφ ten fr => ?_⟩
  have one : ∀ᶠ v in cofinite, ∀ s, (η.fin v).eps ε (Φ v) (D v).ψ s = 1 := by
    filter_upwards [η.unr, std.1, (ex k).2 D std] with v using (mono a ε rr hL _ (D v) _ (η.fin v) _ (fr v)).2
  obtain ⟨S, le, rfl, h⟩ := ((eventually_ge_atTop S₀).and ((hc e t f φ m hφ).and (off (one.and (dg.and (un η)))))).exists
  refine ⟨S, fun v n s => by rw [sh v _ _ _ _ (fr v)]; simp [h v n], fun s => ?_⟩
  beta_reduce
  rw [AdditiveCharacterChange₄.finiteEpsilon_eq T hL m.1.2.2.1 hπ hφ hχ ten std fr, finprod_eq_prod_of_mulSupport_subset (s := S) _ (Function.mulSupport_subset_iff'.2 fun v n => (h v n).1 s),
    Finset.prod_subset le fun v _ n => by simp [h₀ v n], ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [sh v _ _ _ _ (fr v), AdditiveCharacterChange₄.det_tensor_weilDeligne (ten.1 v), show Tw.N = φ.n from m.1.1.symm.trans hφ.1, ← (ten.1 v).1]
  simp only [mul_assoc]

end ArtinSoluble.X.L7
