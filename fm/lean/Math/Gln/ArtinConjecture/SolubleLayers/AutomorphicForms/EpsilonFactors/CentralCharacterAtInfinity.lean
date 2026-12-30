import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ProductPieces
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.InfinitesimalCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CentralCharacterUnique
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField Filter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.Par ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
variable {k : Fld} [NumberField k] [IsCMField k] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec}

namespace EpsDet
open ArtinGaloisProofs.F8B_cen (evF evI loc cut evalFinite_truncateAdele evalInfinite_truncateAdele)
open ArtinGaloisProofs.FamilyCount (ccU cuspForm_scalar_mul_eq_centralCharacter_mul pt_ne)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (z : (RamanujanSelberg.Ad F)ˣ)

theorem cc_eq {c : ℂ} (h : ∀ g, f.φ (g * RamanujanSelberg.blockScalarDiagonal f.n z) = c * f.φ g) : ccU f.cusp z = c :=
  mul_right_cancel₀ (pt_ne f.cusp) (by rw [← cuspForm_scalar_mul_eq_centralCharacter_mul, ← ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, h])

theorem prod_fin (sph : ArtinGalois.Aut.Sph f.φ) :
    ∀ᶠ S : Finset (RamanujanSelberg.Pl F) in atTop, ∏ v ∈ S, ccU f.cusp (loc v (Units.map (evF v) z)) = ccU f.cusp (cut .univ false z) := by
  let P (z : (RamanujanSelberg.Ad F)ˣ) (v) := evF v z.1 ∈ v.adicCompletionIntegers F ∧ evF v z⁻¹.1 ∈ v.adicCompletionIntegers F
  have ev : ∀ᶠ v in cofinite, P z v := z.1.2.2.and z⁻¹.1.2.2
  have key (A v) (h : ¬ ¬ P z v) : P (cut A false z) v := by
    simp only [P, ← MonoidHom.map_inv, cut, Units.coe_map, evalFinite_truncateAdele]
    split_ifs; exacts [not_not.1 h, ⟨one_mem _, one_mem _⟩]
  have pr : HasProd (fun v => loc v (Units.map (evF v) z)) (cut .univ false z) := by
    refine (ArtinGaloisProofs.F8B_cen.tendsto_idele (l := atTop) (u := fun S : Finset (RamanujanSelberg.Pl F) => cut S false z) (eventually_cofinite.1 ev) (.of_forall fun _ => key _) (key _)
      (fun v => tendsto_nhds_of_eventually_eq ((eventually_ge_atTop {v}).mono fun S h => ?_)) fun v => tendsto_const_nhds (x := 1)).congr fun S => ?_
    · simp [cut, evalFinite_truncateAdele, Finset.singleton_subset_iff.1 h]
    refine Units.ext (ArtinGaloisProofs.F8B_cen.ad_ext (fun u => ?_) fun u => ?_) <;> rw [Units.coe_prod, map_prod]
    · have this (v) : evF u (loc v (Units.map (evF v) z)).1 = if u = v then evF u z.1 else 1 := by
        refine (ArtinGaloisProofs.F8B_cen.evalFinite_localToAdele ..).trans ?_
        split_ifs with h
        · subst h; exact RestrictedProduct.mulSingle_eq_same ..
        · exact RestrictedProduct.mulSingle_eq_of_ne _ _ h
      simp [this, cut, evalFinite_truncateAdele]
    · exact (Finset.prod_eq_one fun _ _ => rfl).symm
  have one : ∀ᶠ v in cofinite, ccU f.cusp (loc v (Units.map (evF v) z)) = 1 := (ev.and sph).mono fun v ⟨p, _, s⟩ => by
    refine Units.ext (cc_eq f _ fun g => ?_)
    rw [← ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, Units.val_one, one_mul]
    refine s.2.1 _ ⟨RamanujanSelberg.blockScalarDiagonal f.n ⟨⟨_, p.1⟩, ⟨_, p.2⟩, Subtype.ext (Units.map (evF v) z).3, Subtype.ext (Units.map (evF v) z).4⟩, Units.ext ?_⟩ g
    rw [ArtinGaloisProofs.F8B_cen.val_scalarGL]
    exact (congrArg (v.adicCompletionIntegers F).subtype.mapMatrix (ArtinGaloisProofs.F8B_cen.val_scalarGL _)).trans (Matrix.diagonal_map rfl)
  have co : Continuous (ccU f.cusp) := Units.isEmbedding_val₀.continuous_iff.2 ((f.cusp.cont.comp (ArtinGaloisProofs.F8B_cen.continuous_scalarGL.mul continuous_const)).div_const _)
  filter_upwards [eventually_ge_atTop (eventually_cofinite.1 one).toFinset] with S h
  have := pr.map (ccU f.cusp) co
  rw [Function.comp_def] at this
  exact HasProd.unique (hasProd_prod_of_ne_finset_one (f := fun v => ccU f.cusp (loc v (Units.map (evF v) z))) fun v n => not_not.1 fun e => n (h ((Set.Finite.mem_toFinset _).2 e))) this

theorem prod_inf (e : ∀ w : InfinitePlace F, w.Completion ≃+* ℂ) :
    ∃ x : InfinitePlace F → ℂ, cut .univ false z * ∏ w, CyclicBaseChange.CentralCharacterForm.uI w (e w) (.mk0 _ (x w).exp_ne_zero) = z := by
  have val (w) (x : ℂˣ) : (CyclicBaseChange.CentralCharacterForm.uI w (e w) x).1 = 1 + @id (RamanujanSelberg.Ad F) (Pi.single (M := fun w : InfinitePlace F => w.Completion) w ((e w).symm (x - 1)), 0) :=
    Matrix.det_fin_one _
  refine ⟨fun w => (e w (evI w z)).log, Units.ext (ArtinGaloisProofs.F8B_cen.ad_ext (fun u => ?_) fun u => ?_)⟩ <;> rw [Units.val_mul, MonoidHom.map_mul, Units.coe_prod, map_prod]
  · have this (w x) : evF u (CyclicBaseChange.CentralCharacterForm.uI w (e w) x).1 = 1 := by rw [val]; exact add_zero _
    simp [this, cut, evalFinite_truncateAdele]
  · have this (w x) : evI u (CyclicBaseChange.CentralCharacterForm.uI w (e w) x).1 = if u = w then (e u).symm x else 1 := by
      rw [val]
      change 1 + Pi.single (M := fun w : InfinitePlace F => w.Completion) w ((e w).symm (x - 1)) u = _
      obtain rfl | h := eq_or_ne u w <;> simp [*]
    simp [this, cut, evalInfinite_truncateAdele, Complex.exp_log ((e u).map_ne_zero_iff.2 (ArtinGaloisProofs.F8B_cen.evalInfinite_ne_zero z u))]

theorem det_cast {x n m} (h : n = m) (V : LocalCorrespondence.WD x n) {U} (i : (h ▸ V : LocalCorrespondence.WD x m).Iso U) (u) : (U.ρ u).det = (V.ρ u).det := by
  subst h
  obtain ⟨X, -, e⟩ := i
  rw [X.eq_mul_inv_iff_mul_eq.2 (e u), Matrix.det_units_conj]

end EpsDet

open ArtinGaloisProofs.FamilyCount (ccU) in
theorem prod_det (hP : ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises) (hC : ArtinGalois.BaseChangeLemmaOfInputs.CenInf) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) (Tw : Tower2 k) (δ : k)
    (w : ∀ v : RamanujanSelberg.Pl k, (lf v).W) (hw : ∀ v, (a (lf v) (w v)).val = algebraMap k (lf v).K δ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ e t f φ, Tw.Member e t f → OfForm rr f φ →
      ∀ᶠ S : Finset (RamanujanSelberg.Pl k) in atTop, ∏ v ∈ S, ((φ.fin v).ρ (w v)).det = c := by
  obtain rfl | ne := eq_or_ne δ 0
  · exact ⟨1, one_ne_zero, fun _ _ _ _ _ _ => .of_forall fun _ => Finset.prod_eq_one fun v _ => (Units.ne_zero _ ((hw v).trans (RingHom.map_zero _))).elim⟩
  let z := ArtinGaloisProofs.F8B_cen.principalIdeleHom (.mk0 δ ne)
  obtain ⟨x, hx⟩ := EpsDet.prod_inf z fun w => InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  let s (τ) : ℂ := ((Tw.l τ).map fun m : ℤ => (m : ℂ)).sum
  refine ⟨(∏ u, (x u * s u.embedding + star (x u) * s (ComplexEmbedding.conjugate u.embedding)).exp)⁻¹,
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _), fun e t f φ m o => ?_⟩
  have sph := m.1.2.2.1
  have inf (τ) : (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum = s τ := by
    have u := (hP.1.conductorInfCharCompat₂ k f sph).2.1 τ
    rw [ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter, dif_pos u.exists,
      u.unique u.exists.choose_spec ⟨f.φ, Submodule.subset_span ⟨sph, f.cusp, .of_forall fun _ _ h => h⟩, f.cusp.ne, m.2.1 τ⟩]
  refine (EpsDet.prod_fin f z sph).mono fun S h => eq_inv_of_mul_eq_one_left ?_
  have one : (ccU f.cusp z : ℂ) = 1 := ArtinGaloisProofs.F8B_cen.centralCharacter_principal_eq_one f.cusp (ArtinGaloisProofs.FamilyCount.pt_ne _) _
  rw [← one, ← hx, MonoidHom.map_mul, ← h, map_prod, Units.val_mul, Units.coe_prod, Units.coe_prod]
  refine congrArg₂ _ (Finset.prod_congr rfl fun v _ => ?_) (Finset.prod_congr rfl fun u _ => (EpsDet.cc_eq f _ fun g => ?_).symm)
  · obtain ⟨ex, -, par⟩ := hP.1.compF a ε rr hL k f sph
    obtain ⟨σ, l, -⟩ := (ex v).1
    obtain ⟨n, par⟩ := par φ o
    rw [EpsDet.det_cast n (rr _ _ σ) ((par v _).1 ⟨σ, l, 1, by simp, by simp⟩), hL.2.2.cc _ _ _ _ (ArtinGaloisProofs.FamilyCount.isCentralCharacter_local_component f v σ l)]
    exact congrArg (fun y => (ccU f.cusp (ArtinGaloisProofs.F8B_cen.loc v y) : ℂ)) (Units.ext (hw v))
  · have := hC k f sph u (x u) g
    rwa [ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂, CyclicBaseChange.CentralCharacterForm.infinitePlaceEmbedding_scalarGL, inf, inf] at this

end ArtinSoluble.X.L7
