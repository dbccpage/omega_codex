import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.TrivialFamily
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialFamilyDeterminant
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem det_of_tr {x : LocalCorrespondence.LF} {n m : ℕ} (V : WD x n) (U : WD x m) (e : V.tr = U.tr) (w : x.W) :
    (V.ρ w).det = (U.ρ w).det := by
  obtain rfl := ArtinGaloisProofs.WeilDeligneDecomposition.dim_of_tr e
  obtain ⟨_, g, hg⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.iso_of_tr V U e
  have h := congrArg Matrix.det (hg w)
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at h
  exact mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero h

def detRep {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ) (g : AbsGaloisRat) : GL (Fin 1) ℂ :=
  Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom (Matrix.GeneralLinearGroup.det (ρ g))

theorem detRep_val {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ) (g : AbsGaloisRat) :
    (detRep ρ g).val = Matrix.scalar (Fin 1) ((ρ g).val.det) := rfl

theorem artinRep_detRep {F : Fld} {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} (h : ArtinRep F ρ) : ArtinRep F (detRep ρ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, detRep_val, detRep_val, detRep_val, h.1 a ha b hb, Units.val_mul, Matrix.det_mul, map_mul]
  · have hc : Continuous fun M : Matrix (Fin n) (Fin n) ℂ => Matrix.scalar (Fin 1) M.det :=
      Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id.matrix_det)
    exact hc.comp_continuousOn h.2

theorem det_one_tr {n : ℕ} (hn : n = 1) (M : Matrix (Fin n) (Fin n) ℂ) : M.det = M.trace := by
  subst hn
  rw [Matrix.det_fin_one, Matrix.trace_fin_one]

theorem roots_sq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M * M = 1) (z : ℂ) (hz : z ∈ M.charpoly.roots) :
    z = 1 ∨ z = -1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.charpoly_isEmpty, Polynomial.roots_one] at hz
    exact absurd hz (Multiset.notMem_zero z)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hs : z ∈ spectrum ℂ M := Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hz)
  have h2 : z ^ 2 ∈ spectrum ℂ (M ^ 2) := spectrum.pow_image_subset M 2 ⟨z, hs, rfl⟩
  rw [sq M, hM, spectrum.one_eq, Set.mem_singleton_iff, sq] at h2
  exact mul_self_eq_one_iff.1 h2

def sgn (z : ℂ) : ℤ := if z = -1 then -1 else 1

theorem sgn_cast {z : ℂ} (h : z = 1 ∨ z = -1) : (sgn z : ℂ) = z := by
  rcases h with rfl | rfl
  · have : (1 : ℂ) ≠ -1 := by norm_num
    simp [sgn, this]
  · simp [sgn]

theorem realDet_map_signs (R : Multiset ℂ) :
    detReal (R.map fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))) = ((R.map sgn).prod, 0) := by
  unfold detReal
  simp [Multiset.map_map, Function.comp_def]
  rfl

theorem detR_eq_detR_scalar_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M * M = 1) :
    detReal (M.charpoly.roots.map fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))) =
      detReal ((Matrix.scalar (Fin 1) M.det).charpoly.roots.map
        fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))) := by
  have h1 : (Matrix.scalar (Fin 1) M.det).charpoly.roots = {M.det} := by
    have : (Matrix.scalar (Fin 1) M.det).charpoly = Polynomial.X - Polynomial.C M.det := by
      simp [Matrix.charpoly]
    rw [this, Polynomial.roots_X_sub_C]
  rw [realDet_map_signs, realDet_map_signs, h1]
  have hall := roots_sq M hM
  have hd2 : M.det = 1 ∨ M.det = -1 := by
    have : M.det * M.det = 1 := by rw [← Matrix.det_mul, hM, Matrix.det_one]
    exact mul_self_eq_one_iff.1 this
  have hmap : (M.charpoly.roots.map fun z => ((sgn z : ℤ) : ℂ)) = M.charpoly.roots := by
    conv_rhs => rw [← Multiset.map_id M.charpoly.roots]
    exact Multiset.map_congr rfl fun z hz => sgn_cast (hall z hz)
  congr 1
  apply Int.cast_injective (α := ℂ)
  rw [Multiset.map_singleton, Multiset.prod_singleton, sgn_cast hd2, Int.cast_multiset_prod, Multiset.map_map]
  rw [show ((Int.cast : ℤ → ℂ) ∘ sgn) = fun z => ((sgn z : ℤ) : ℂ) from rfl, hmap,
    ← Matrix.det_eq_prod_roots_charpoly]

section art
variable {F : Fld} [NumberField F] {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ}

theorem artin_det_finite_eq (hρ : ArtinRep F ρ) {θ A : Fam F} (hθ : OfArtin F ρ θ) (hA : OfArtin F (detRep ρ) A)
    (v : RamanujanSelberg.Pl F) (w : (lf v).W) : ((θ.fin v).ρ w).det = ((A.fin v).ρ w).det := by
  obtain ⟨hn, hf, -⟩ := hθ
  obtain ⟨hn', hf', -⟩ := hA
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex v
  obtain ⟨U, -, hU⟩ := ArtinGaloisProofs.e_loc3.res_ex hρ hi
  obtain ⟨g, hg, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi w
  have htr : (θ.fin v).tr = U.tr := funext fun w' => by
    obtain ⟨g', hg', -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi w'
    rw [(hf v i hi).2 w' g' hg']
    show _ = (U.ρ w').trace
    rw [hU w' g' hg']
  rw [det_of_tr _ _ htr w, hU w g hg, det_one_tr hn' ((A.fin v).ρ w)]
  show _ = (A.fin v).tr w
  rw [(hf' v i hi).2 w g hg, detRep_val]
  simp

theorem artin_realDet_eq (hρ : ArtinRep F ρ) {θ A : Fam F} (hθ : OfArtin F ρ θ) (hA : OfArtin F (detRep ρ) A)
    (w : InfinitePlace F) (hw : w.IsReal) : detReal (θ.re w hw) = detReal (A.re w hw) := by
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.e_ranks.ext_emb F w.embedding
  obtain ⟨c, hc0⟩ := ArtinGaloisProofs.e_ranks.img j (starRingAut : ℂ ≃+* ℂ)
  have hjc : ∀ z, j (c z) = star (j z) := hc0
  have hcF : c ∈ DworkFamily.St.Gal F := by
    intro a
    apply j.injective
    show j (c (a : DworkFamily.St.Qb)) = j (a : DworkFamily.St.Qb)
    rw [hjc, hj]
    exact RingHom.congr_fun (InfinitePlace.isReal_iff.1 hw) a
  have hjw : w = InfinitePlace.mk (j.comp (algebraMap F DworkFamily.St.Qb)) := by
    rw [show j.comp (algebraMap F DworkFamily.St.Qb) = w.embedding from RingHom.ext hj, InfinitePlace.mk_embedding]
  rw [hθ.2.2.1 w hw c j hcF hjc hjw, hA.2.2.1 w hw c j hcF hjc hjw, detRep_val]
  have hcc : c * c = 1 := AlgEquiv.ext fun z => j.injective (by
    rw [AlgEquiv.mul_apply, hjc, hjc, star_star]
    rfl)
  apply detR_eq_detR_scalar_det
  rw [← Units.val_mul, ← hρ.1 c hcF c hcF, hcc, ArtinGaloisProofs.e_loc3.map_one' hρ, Units.val_one]

theorem artin_complexDet_eq {θ A : Fam F} (hθ : OfArtin F ρ θ) (hA : OfArtin F (detRep ρ) A)
    (w : InfinitePlace F) (hw : w.IsComplex) : detComplex (θ.co w hw) = detComplex (A.co w hw) := by
  rw [hθ.2.2.2 w hw, hA.2.2.2 w hw]
  simp [detComplex]

theorem artin_det_family_heckeCharacter (hM : Main) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hρ : ArtinRep F ρ)
    {θ : Fam F} (hθ : OfArtin F ρ θ) :
    ∃ (f : RamanujanSelberg.Form F) (A : Fam F), f.n = 1 ∧ Sph f.φ ∧ OfForm r f A ∧
      (∀ v w, ((θ.fin v).ρ w).det = ((A.fin v).ρ w).det) ∧ (∀ w hw, detReal (θ.re w hw) = detReal (A.re w hw)) ∧
      ∀ w hw, detComplex (θ.co w hw) = detComplex (A.co w hw) := by
  obtain ⟨f, hf1, hfs, hP⟩ := (hM.cft F).1 (detRep ρ) (artinRep_detRep hρ)
  obtain ⟨A, hA, hAf⟩ := hP a ε r hL
  exact ⟨f, A, hf1, hfs, hAf, artin_det_finite_eq hρ hθ hA, fun w hw => artin_realDet_eq hρ hθ hA w hw,
    fun w hw => artin_complexDet_eq hθ hA w hw⟩

end art

end ArtinGaloisProofs.TrivialFamilyDeterminant
