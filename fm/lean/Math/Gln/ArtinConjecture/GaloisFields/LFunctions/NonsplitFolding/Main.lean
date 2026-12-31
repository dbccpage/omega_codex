import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitFolding.DoubleCosets
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitFolding.UnipotentChart
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitFolding.QuadraticCoordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.a5y_fold
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem unipotentMatrix_isUnipotentOverBase {G : Glob F k} (Q : QL G) {n : ℕ} (u : Tri n → Q.y.K) : ArtinGalois.EllipticWhittakerLocal.IsUpperUnitriangularBase Q (uM u) :=
  ⟨fun i j (h : j < i) => by
    rw [uniT_uM u i j h.le]; exact one_apply_ne h.ne',
  fun i => by rw [uniT_uM u i i le_rfl]; exact one_apply_eq i⟩

theorem fold_st : ArtinGalois.EllipticWhittakerLocal.FoldSt (F := F) (k := k) := by
  intro G r' Q _ _ C V hC hCd hV
  classical
  generalize r' + 1 = n at C V hC hCd hV ⊢
  have := Q.Dx.haar
  have := Q.Dy.haar
  have : BorelSpace Q.x.K := ⟨rfl⟩
  have : BorelSpace Q.y.K := ⟨rfl⟩
  have : SecondCountableTopology (Q.x.G n) := SymplecticTransfer.glSecondCountable
  have : SecondCountableTopology (Q.y.G n) := SymplecticTransfer.glSecondCountable
  have : BorelSpace (Q.x.G n) := ⟨rfl⟩
  have : BorelSpace (Q.y.G n) := ⟨rfl⟩
  let μx : Measure (Q.x.G n) := hG Q.x n
  let μy : Measure (Q.y.G n) := hG Q.y n
  let i : Q.y.G n →* Q.x.G n := Matrix.GeneralLinearGroup.map Q.e.f
  have hi : Continuous i := up_cont Q
  obtain ⟨K, Ko, Kc, KV⟩ := exists_sub (x := Q.x) (n := n) (U := Units.val ⁻¹' V)
    ((Units.continuous_val (M := Matrix (Fin n) (Fin n) Q.x.K)).continuousAt.preimage_mem_nhds (by
      rwa [Units.val_one]))
  let toG : C → Q.x.G n := fun c => GeneralLinearGroup.mkOfDetNeZero c.1 (hCd c.1 c.2)
  have htoG : Continuous toG := by
    refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
    have e : (fun c => ((toG c)⁻¹).val) = fun c : C => (c.1.det)⁻¹ • c.1.adjugate := funext fun c => by
      rw [GeneralLinearGroup.coe_inv, Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    show Continuous fun c => ((toG c)⁻¹).val
    rw [e]
    exact ((continuous_subtype_val.matrix_det).inv₀ fun c => hCd c.1 c.2).smul
      (continuous_subtype_val.matrix_adjugate)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have := QuotientGroup.discreteTopology Ko
  have hfin : (Set.range fun c => ((toG c : Q.x.G n) : Q.x.G n ⧸ K)).Finite :=
    (isCompact_range (QuotientGroup.continuous_mk.comp htoG)).finite_of_discrete
  obtain ⟨A, hA, hAS⟩ := reps i K (hfin.toFinset.image Quotient.out)
  obtain ⟨cx, cx0, hcx⟩ := haar_intN_eq_mul_integral Q.Dx μx
  obtain ⟨cy, cy0, hcy⟩ := haar_intN_eq_mul_integral Q.Dy μy
  obtain ⟨cF, cF0, hcF⟩ := fold_int Q (n := n)
  have So : ∀ g, IsOpen (stab i K g : Set (Q.y.G n)) := fun g => by
    have e : (stab i K g : Set (Q.y.G n)) = (fun h => g⁻¹ * i h * g) ⁻¹' (K : Set (Q.x.G n)) :=
      Set.ext fun h => mem_stab i K
    rw [e]
    exact Ko.preimage ((continuous_const.mul hi).mul continuous_const)
  have Sc : ∀ g, IsCompact (stab i K g : Set (Q.y.G n)) := fun g => by
    have h1 : IsCompact (upG Q (r := n) ⁻¹' ((fun k => g * k * g⁻¹) '' (K : Set (Q.x.G n)))) :=
      up_preimage Q (Kc.image ((continuous_const.mul continuous_id).mul continuous_const))
    refine h1.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (So g)) fun h hh => ?_
    exact ⟨_, (mem_stab i K).1 hh, by simp [mul_assoc]; rfl⟩
  refine ⟨A, fun g => cx * cF * ((μx K).toReal : ℂ) / (cy * ((μy (stab i K g)).toReal : ℂ)),
    fun φ hU hK hsupp habs => ?_⟩
  have hP : Continuous fun u : Tri n → Q.y.K => i (uM u) := hi.comp continuous_unipotentChart
  obtain ⟨β, β0, βK, β1⟩ := exists_beta (pm (n := n) Q.Dy) (fun u => i (uM u)) hP
    (fun C' hC' => isCompact_uM_preimage (up_preimage Q hC')) 0 (by rw [unipotentMatrix_zero₂, map_one])
    (fun v w => (exists_uM_eq_mul v w).imp fun z hz => by rw [hz, map_mul])
    (fun v => (exists_uM_eq_inv v).imp fun z hz => by rw [hz, map_inv])
    (fun w g hg => by
      simp only [← map_mul]
      exact lintegral_uM_mul_right Q.Dy w (fun h => g (i h)) (hg.comp hi.measurable)) K Ko Kc
  have φK : ∀ g, ∀ p ∈ K, φ (g * p) = φ g := fun g p hp => hK g p (KV hp)
  set f : Q.x.G n → ℂ := fun g => φ g * (β g : ℂ) with hf
  have fK : ∀ g, ∀ p ∈ K, f (g * p) = f g := fun g p hp => by simp only [hf, φK g p hp, βK g p hp]
  have fc : Continuous f := cont_of_right K Ko f fK
  have φc : Continuous φ := cont_of_right K Ko φ φK
  have φN : ∀ u g, φ (i (uM u) * g) = φ g := fun u g => hU _ g (unipotentMatrix_isUnipotentOverBase Q u)
  have avg : ∀ g, ∫ u, f (i (uM u) * g) ∂pm Q.Dy = φ g := fun g => by
    simp only [hf, φN]
    rw [integral_const_mul, integral_complex_ofReal, (β1 g).2, Complex.ofReal_one, mul_one]
  have gi : ∀ g, Integrable (fun h => f (i h * g)) μy := fun g =>
    finite_of_abs Q.Dy μy _ (fun h => φ (i h * g)) (fun h => β (i h * g)) (fun h => β0 _) (fun h => rfl)
      (fc.comp (hi.mul continuous_const)) (φc.comp (hi.mul continuous_const))
      (fun b h => by rw [map_mul, mul_assoc, φN])
      (fun h => by simp only [map_mul, mul_assoc]; exact β1 _)
      (habs g)
  have gK : ∀ g, ∀ h, ∀ s ∈ stab i K g, f (i (h * s) * g) = f (i h * g) := fun g h s hs => by
    have := fK (i h * g) _ ((mem_stab i K).1 hs)
    rw [← this]
    simp [mul_assoc]
  have gs : ∀ g, Summable fun q : Q.y.G n ⧸ stab i K g => f (i q.out * g) := fun g =>
    (coset_int μy (stab i K g) (So g) (Sc g) (fun h => f (i h * g)) (gK g)).1 (gi g)
  have gN : ∀ g, LocalCorrespondence.iwasawaIntegral₂ Q.Dy (fun h => φ (i h * g)) =
      cy * (((μy (stab i K g)).toReal : ℂ) * ∑' q : Q.y.G n ⧸ stab i K g, f (i q.out * g)) := fun g => by
    rw [hcy _ (gi g) _ fun a p => ?_, (coset_int μy (stab i K g) (So g) (Sc g) (fun h => f (i h * g)) (gK g)).2.2 (gi g)]
    simp only [map_mul, mul_assoc]
    exact (avg _).symm
  obtain ⟨fs, ft⟩ := glue i K A hA f fK (fun a ha => by
    obtain ⟨h, c, hc, e⟩ := hsupp a (left_ne_zero_of_mul ha)
    have ea : a = i h * toG ⟨c, hc⟩ := Units.ext e
    obtain ⟨g, hg, hgs⟩ := hAS _ (Finset.mem_image_of_mem Quotient.out
      (hfin.mem_toFinset.2 ⟨⟨c, hc⟩, rfl⟩))
    refine ⟨g, hg, hgs.trans i K ?_⟩
    obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul K (toG ⟨c, hc⟩)
    refine ⟨h, (p : Q.x.G n)⁻¹, K.inv_mem p.2, ?_⟩
    rw [ea]
    show _ = i h * (toG ⟨c, hc⟩ : Q.x.G n ⧸ K).out * _
    rw [hp]
    simp [mul_assoc]) fun g _ => gs g
  have fi : Integrable f μx := (coset_int μx K Ko Kc f fK).2.1 fs
  have hL : LocalCorrespondence.iwasawaIntegral₂ Q.Dx (fun a : Q.x.G n => ∫ b : Tri n → Q.y.K, LocalCorrespondence.ev φ (Q.unipotentQuotientRepresentative b * a.val) ∂pm Q.Dy) =
      cx * ∫ g, cF * f g ∂μx := by
    refine hcx _ (fi.const_mul cF) _ fun a p => ?_
    rw [integral_const_mul, ← hcF f fc _ (slices Q.Dx μx K Ko f fK fc fi a p)]
    refine integral_congr_ae (.of_forall fun b => ?_)
    show LocalCorrespondence.ev φ (Q.unipotentQuotientRepresentative b * (pt a p).val) = ∫ u, f (i (uM u) * pG Q b * pt a p) ∂pm Q.Dy
    simp only [mul_assoc]
    rw [avg, ← quadraticUnipotentElement_val, ← Units.val_mul, LocalCorrespondence.LocalFunctionalEquation.ev_val]
  refine hL.trans ?_
  rw [integral_const_mul, (coset_int μx K Ko Kc f fK).2.2 fi, ft, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  show _ = _ * LocalCorrespondence.iwasawaIntegral₂ Q.Dy fun h => φ (i h * g)
  rw [gN g]
  have p0 : ((μy (stab i K g)).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos ((So g).measure_pos μy ⟨1, (stab i K g).one_mem⟩).ne' (Sc g).measure_lt_top.ne).ne'
  field_simp

end ArtinGaloisProofs.a5y_fold

theorem ArtinGalois.EllipticWhittakerLocal.yFold_holds : ArtinGalois.EllipticWhittakerLocal.InertFoldingAllFields := by
  intro F k _ _ _ _ _
  exact ArtinGaloisProofs.a5y_fold.fold_st
