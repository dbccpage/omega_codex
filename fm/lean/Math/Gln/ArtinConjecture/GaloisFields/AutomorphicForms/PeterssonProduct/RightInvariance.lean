import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.FiniteVolumeStatement
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.PeterssonRightInvariance
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding Matrix ArtinGalois.AutomorphicAnalyticInputs NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open ArtinGaloisProofs.MeanTestUnfolding (absDet_eq_ideleNorm_det absDet_rational_mul)
open ArtinGaloisProofs.IdeleNormCharacters₂ (nA fin ideleNorm_mul₅ ideleNorm_pos₄ ideleNorm_one₄ continuous_ideleNorm₅)

variable {k : Fld} [NumberField k]

theorem countable_rationalPoints₅ (N : ℕ) : Countable (RationalGeneralLinear k N) := by
  have : Countable k := (Module.finBasis ℚ k).equivFun.toEquiv.countable_iff.2 inferInstance
  have : Countable (Matrix (Fin N) (Fin N) k) := inferInstanceAs (Countable (Fin N → Fin N → k))
  have : Countable (GL (Fin N) k) := Function.Injective.countable (f := fun u : GL (Fin N) k => u.val) Units.val_injective
  exact (Set.countable_range _).to_subtype

theorem det_scalarMatrix₂ (N : ℕ) (z : (RamanujanSelberg.Ad k)ˣ) : Matrix.GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = z ^ N := by
  ext1
  show Matrix.det (diagonal fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1) = _
  simp [Matrix.det_diagonal]

variable [IsCMField k]

theorem ab_mul {N : ℕ} (x y : RamanujanSelberg.G k N) : ab (x * y) = ab x * ab y := by
  rw [absDet_eq_ideleNorm_det, absDet_eq_ideleNorm_det, absDet_eq_ideleNorm_det, map_mul, ideleNorm_mul₅]

theorem ab_pos {N : ℕ} (x : RamanujanSelberg.G k N) : 0 < ab x := by
  rw [absDet_eq_ideleNorm_det]; exact ideleNorm_pos₄ _

theorem ideleNorm_pow₃ (z : (RamanujanSelberg.Ad k)ˣ) : ∀ n : ℕ, nA (z ^ n) = nA z ^ n
  | 0 => by simp [ideleNorm_one₄]
  | n + 1 => by rw [pow_succ, pow_succ, ideleNorm_mul₅, ideleNorm_pow₃ z n]

theorem ab_cont (N : ℕ) : Continuous (ab : RamanujanSelberg.G k N → ℝ) := by
  have : Continuous fun x : RamanujanSelberg.G k N => nA (Matrix.GeneralLinearGroup.det x) :=
    continuous_ideleNorm₅.comp (Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩)
  convert this using 1
  funext x
  exact absDet_eq_ideleNorm_det x

theorem exists_ideleNorm_eq_sq {c : ℝ} (hc : 0 < c) : ∃ z : (RamanujanSelberg.Ad k)ˣ, nA z = c ^ 2 := by
  obtain ⟨w0⟩ := (inferInstance : Nonempty (InfinitePlace k))
  have hw : ∀ w : InfinitePlace k, IsComplex w := IsTotallyComplex.isComplex
  let e := fun w : InfinitePlace k => isometryEquivComplexOfIsComplex (hw w)
  let f : InfiniteAdeleRing k := fun w => (e w).symm (if w = w0 then (c : ℂ) else 1)
  have hn : ∀ w, ‖f w‖ = if w = w0 then c else 1 := by
    intro w
    have : ‖f w‖ = ‖(if w = w0 then (c : ℂ) else 1)‖ :=
      (e w).symm.isometry.norm_map_of_map_zero ((ringEquivComplexOfIsComplex (hw w)).symm.map_zero) _
    rw [this]
    split_ifs <;> simp [abs_of_pos hc]
  have hf : IsUnit f := Pi.isUnit_iff.2 fun w => isUnit_iff_ne_zero.2 fun h => by
    have := hn w
    rw [h, norm_zero] at this
    split_ifs at this <;> linarith
  have hu : IsUnit ((f, 1) : RamanujanSelberg.Ad k) := Prod.isUnit_iff.2 ⟨hf, isUnit_one⟩
  refine ⟨hu.unit, ?_⟩
  have h1 : fin hu.unit = 1 := Units.ext rfl
  show (∏ w : InfinitePlace k, ‖f w‖ ^ w.mult) * AutomorphicRepresentationsGL.abF (fin hu.unit) = _
  rw [h1, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one]
  rw [Finset.prod_eq_single w0 (fun w _ h => by rw [hn, if_neg h, one_pow]) (fun h => absurd (Finset.mem_univ w0) h),
    hn, if_pos rfl, (hw w0).mult_eq_two]

theorem exists_cen {N : ℕ} (hN : 0 < N) (t : RamanujanSelberg.G k N) :
    ∃ z : (RamanujanSelberg.Ad k)ˣ, ab (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) * ab t = 1 := by
  have hc : 0 < (ab t)⁻¹ := inv_pos.2 (ab_pos t)
  obtain ⟨z, hz⟩ := exists_ideleNorm_eq_sq (k := k) (c := (ab t)⁻¹ ^ (((2 * N : ℕ) : ℝ)⁻¹)) (Real.rpow_pos_of_pos hc _)
  refine ⟨z, ?_⟩
  rw [absDet_eq_ideleNorm_det (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N), det_scalarMatrix₂, ideleNorm_pow₃, hz, ← pow_mul, Real.rpow_inv_natCast_pow hc.le (by omega),
    inv_mul_cancel₀ (ab_pos t).ne']

theorem norm_cen {N : ℕ} {φ : RamanujanSelberg.G k N → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {z : (RamanujanSelberg.Ad k)ˣ} {c : ℂ}
    (hc : ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x) : ‖c‖ = 1 := by
  obtain ⟨x₀, h0⟩ := Function.ne_iff.1 h.ne
  obtain ⟨C, hC⟩ := h.bdd
  have hp : 0 < ‖φ x₀‖ := norm_pos_iff.2 h0
  have hz : ∀ (n : ℕ) x, φ ((RamanujanSelberg.blockScalarDiagonal N z) ^ n * x) = c ^ n * φ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ', mul_assoc, hc, ih, pow_succ', mul_assoc]
  refine le_antisymm (le_of_not_gt fun h1 => ?_) (le_of_not_gt fun h1 => ?_)
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖φ x₀‖) h1
    have := hC ((RamanujanSelberg.blockScalarDiagonal N z) ^ n * x₀)
    rw [hz, norm_mul, norm_pow] at this
    exact (lt_irrefl C) (((div_lt_iff₀ hp).1 hn).trans_le this)
  · have hC0 : 0 < C := hp.trans_le (hC x₀)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hp hC0) h1
    have e := hz n (((RamanujanSelberg.blockScalarDiagonal N z) ^ n)⁻¹ * x₀)
    rw [mul_inv_cancel_left] at e
    have : ‖φ x₀‖ ≤ ‖c‖ ^ n * C := by
      rw [e, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
    exact (lt_irrefl ‖φ x₀‖) (this.trans_lt ((lt_div_iff₀ hC0).1 hn))

theorem shift {N : ℕ} (Z : Fix k N) [hr : Z.μ.IsMulRightInvariant] (a t : RamanujanSelberg.G k N)
    (ha : ∀ y, a * y = y * a) (hat : ab a * ab t = 1) (F : RamanujanSelberg.G k N → ℂ)
    (hF : ∀ γ ∈ RationalGeneralLinear k N, ∀ x, F (γ * x) = F x) :
    ∫ x in Z.D ∩ determinantSlab₂, F (a * x * t) ∂Z.μ = ∫ x in Z.D ∩ determinantSlab₂, F x ∂Z.μ := by
  have := Z.h
  have : BorelSpace (RamanujanSelberg.G k N) := ⟨rfl⟩
  have := countable_rationalPoints₅ (k := k) N
  have : MeasurableConstSMul (RationalGeneralLinear k N) (RamanujanSelberg.G k N) := ⟨fun c => (continuous_const_mul (c : RamanujanSelberg.G k N)).measurable⟩
  have : SMulInvariantMeasure (RationalGeneralLinear k N) (RamanujanSelberg.G k N) Z.μ := ⟨fun c s _ => measure_preimage_mul Z.μ (c : RamanujanSelberg.G k N) s⟩
  let T : RamanujanSelberg.G k N ≃ₜ RamanujanSelberg.G k N := (Homeomorph.mulRight t).trans (Homeomorph.mulLeft a)
  have hT : ∀ x, T x = a * x * t := fun x => (mul_assoc a x t).symm
  have mp : MeasurePreserving T Z.μ Z.μ :=
    (measurePreserving_mul_left Z.μ a).comp (measurePreserving_mul_right Z.μ t)
  have mps : MeasurePreserving T.symm Z.μ Z.μ := mp.symm T.toMeasurableEquiv
  have hD : IsFundamentalDomain (RationalGeneralLinear k N) (T '' Z.D) Z.μ := by
    refine Z.fd.image_of_equiv T.toEquiv mps.quasiMeasurePreserving (Equiv.refl _) fun γ x => ?_
    show T ((γ : RamanujanSelberg.G k N) * x) = (γ : RamanujanSelberg.G k N) * T x
    rw [hT, hT, ← mul_assoc a, ha]; simp only [mul_assoc]
  have hS : MeasurableSet (determinantSlab₂ : Set (RamanujanSelberg.G k N)) :=
    (measurableSet_le measurable_const (ab_cont N).measurable).inter
      (measurableSet_le (ab_cont N).measurable measurable_const)
  have hsl : ∀ x, T x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) ↔ x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) := by
    intro x
    show (1 ≤ ab (T x) ∧ ab (T x) ≤ 2) ↔ (1 ≤ ab x ∧ ab x ≤ 2)
    rw [hT, ab_mul, ab_mul, mul_right_comm, hat, one_mul]
  let G : RamanujanSelberg.G k N → ℂ := (determinantSlab₂ : Set (RamanujanSelberg.G k N)).indicator F
  have hG : ∀ (γ : RationalGeneralLinear k N) x, G (γ • x) = G x := by
    intro γ x
    show G ((γ : RamanujanSelberg.G k N) * x) = G x
    have h1 : (γ : RamanujanSelberg.G k N) * x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) ↔ x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) := by
      show (1 ≤ ab _ ∧ ab _ ≤ 2) ↔ _
      rw [absDet_rational_mul k N _ γ.2 x]; rfl
    simp only [G, Set.indicator_apply, h1, hF _ γ.2 x]
  have hGT : (fun x => G (T x)) = (determinantSlab₂ : Set (RamanujanSelberg.G k N)).indicator fun x => F (a * x * t) := by
    funext x
    have h1 : a * x * t ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) ↔ x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) := hT x ▸ hsl x
    simp only [G, Set.indicator_apply, hT x, h1]
  rw [← setIntegral_indicator hS, ← setIntegral_indicator hS, ← hGT]
  have := mp.setIntegral_image_emb T.toMeasurableEquiv.measurableEmbedding G Z.D
  rw [← this]
  exact hD.setIntegral_eq Z.fd hG

end ArtinGaloisProofs.PeterssonRightInvariance

namespace ArtinGalois.AutomorphicHeckeAnalysis.PtR2
open DworkFamily.St ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGaloisProofs.PeterssonRightInvariance

theorem petersson_right_invariance_holds : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.PeterssonRightInvariant := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PtR2.PeterssonRightInvariant
  intro _ hU k _ _ g N φ ψ hN hφ hψ hs t
  have := (hU k N (g.Z N)).1
  obtain ⟨z, hz⟩ := exists_cen hN t
  obtain ⟨c, hc⟩ := hs z
  have h1 : c * conj c = 1 := by
    rw [Complex.mul_conj']; simp [norm_cen hφ (fun x => (hc x).1)]
  have hinv : ∀ γ ∈ RationalGeneralLinear k N, ∀ x, φ (γ * x) * conj (ψ (γ * x)) = φ x * conj (ψ x) := by
    rintro _ ⟨γ, rfl⟩ x
    rw [hφ.inv γ x, hψ.inv γ x]
  have key := shift (g.Z N) (RamanujanSelberg.blockScalarDiagonal N z) t (fun y => ArtinGaloisProofs.MeanTestUnfolding.adelicScalar_comm_centre z y) hz
    (fun x => φ x * conj (ψ x)) hinv
  rw [peterssonProduct, peterssonProduct, ← key]
  refine congrArg _ (funext fun x => ?_)
  rw [mul_assoc, (hc (x * t)).1, (hc (x * t)).2, map_mul, mul_mul_mul_comm, h1, one_mul]

end ArtinGalois.AutomorphicHeckeAnalysis.PtR2
