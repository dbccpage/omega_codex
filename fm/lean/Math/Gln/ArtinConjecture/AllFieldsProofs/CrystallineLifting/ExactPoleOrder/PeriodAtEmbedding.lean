import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LeavingOrdinaryComponent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
open scoped TensorProduct Matrix
open PadicHodge
namespace ArtinAllFieldsProofs.ExactPoleOrder
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem embeddingComponent_map_padicInt_period (σ : Sg E) (b : BmaxPlusWithCoefficients p ℤ_[p]) :
    G.piD σ (io (integers_isCoefficientRing E) ((mx (Algebra.ofId ℤ_[p] (OE E))).B b)) = Z.ιp b := by
  rw [io_naturality G.coef_padicInt₂ (integers_isCoefficientRing E) (mx (Algebra.ofId ℤ_[p] (OE E))) (fun _ h => h) b, ← Z.jD_iota_eq_io]
  exact (congrArg (G.piD σ) (xD_jD_eq_jD _ _)).trans (G.deRhamProj_inclusion _ _)

theorem embeddingComponent_coefficient (σ : Sg E) (a : OE E) :
    G.piD σ (io (integers_isCoefficientRing E) (BreuilKisin.aB (OE E) a)) = G.fD p (σ (G.toE E a)) := by
  rw [← G.deRhamProj_coeff σ a, ← io_rB_eq_rD (integers_isCoefficientRing E)]; rfl

theorem bridge {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)} {g : ℕ}
    {k : Sg E → ℕ} (h : PeriodModule.HasPer H V (AlgHom.id ℤ_[p] (OE E)) g k) (σ : Sg E)
    (hσ : ∀ h ∈ H, ∀ i j, σ (G.toE E (V h i j)) = ((V h i j : OE E) : Qp p)) :
    ∃ v : ι → ArtinSoluble.P.BdRScalarExtension p, v ≠ 0 ∧ (∀ i, v i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
      (∀ h ∈ H, ((V h).map fun a : OE E => algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) (a : Qp p)) *ᵥ
        (fun i => ArtinSoluble.P.DeRhamPeriods₂.ga h (v i)) = v) ∧
      ∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (v i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(g : ℤ) + k σ) := by
  classical
  obtain ⟨x, ⟨hφ, hh, hk⟩, hx⟩ := h
  have hA : BreuilKisin.FF p (OE E) := PeriodModule.DualNumberPeriodSplitting.ff_ringOfIntegers
  have := hA.1; have := hA.2
  let e := Module.finBasis ℤ_[p] (OE E)
  have hF := ((BreuilKisin.fn p) (OE E) hA).2 _ e
  let J : BmaxPlusWithCoefficients p ℤ_[p] →+* BmaxPlusWithCoefficients p (OE E) := (mx (Algebra.ofId ℤ_[p] (OE E))).B
  let S : (Fin _ → BmaxPlusWithCoefficients p ℤ_[p]) → BmaxPlusWithCoefficients p (OE E) := fun b => ∑ l, BreuilKisin.aB (OE E) (e l) * J (b l)
  have inj : Function.Injective S := hF.B.1
  choose b hb using fun i => hF.B.2 (x i)
  have hb : ∀ i, S (b i) = x i := hb
  let s : OE E →+* Qp p := (σ : E →+* Qp p).comp (G.toE E)
  have sz : ∀ z : ℤ_[p], s (algebraMap ℤ_[p] (OE E) z) = algebraMap ℤ_[p] (Qp p) z := fun z =>
    σ.commutes (z : ℚ_[p])
  let F : BmaxPlusWithCoefficients p ℤ_[p] → BdR p := fun m => ArtinSoluble.P.DeRhamPeriods₂.tt p (-(g : ℤ)) * W.dD p (Z.ιp m)
  let L : (Fin _ → BmaxPlusWithCoefficients p ℤ_[p]) → ArtinSoluble.P.BdRScalarExtension p := fun c => ∑ l, s (e l) ⊗ₜ[ℤ_[p]] F (c l)
  have Fz : ∀ (z : ℤ_[p]) m, F (W.zB p ℤ_[p] z * m) = z • F m := fun z m => by
    simp only [F, map_mul, Z.ιp_z, Algebra.smul_def]
    rw [ArtinSoluble.P.DeRhamPeriods₂.dD_fD_eq_al, ArtinSoluble.P.DeRhamPeriods₂.al_algebraMap_padicInt]; ring
  have hmul : ∀ (a : OE E) (c : Fin _ → BmaxPlusWithCoefficients p ℤ_[p]),
      let d := fun m => ∑ l, W.zB p ℤ_[p] (e.repr (a * e l) m) * c l
      BreuilKisin.aB (OE E) a * S c = S d ∧ s a • L c = L d := by
    intro a c
    have r : ∀ l, a * e l = ∑ m, algebraMap ℤ_[p] (OE E) (e.repr (a * e l) m) * e m := fun l => by
      conv_lhs => rw [← e.sum_repr (a * e l)]
      simp only [Algebra.smul_def]
    refine ⟨?_, ?_⟩
    · simp only [S, J, map_sum, map_mul, Finset.mul_sum, PeriodModule.DualNumberPeriodSplitting.mx_zB_eq_zB]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, ← (BreuilKisin.aB (p := p) (OE E)).map_mul]
      conv_lhs => rw [r l, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, PeriodModule.BlockWedgeComponents.aB_alg, mul_comm (W.zB p (OE E) _), mul_assoc]
    · simp only [L, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, ← map_mul]
      have : ∀ m, F (∑ l, W.zB p ℤ_[p] (e.repr (a * e l) m) * c l) = ∑ l, e.repr (a * e l) m • F (c l) := fun m => by
        have : F (∑ l, W.zB p ℤ_[p] (e.repr (a * e l) m) * c l) = ∑ l, F (W.zB p ℤ_[p] (e.repr (a * e l) m) * c l) := by
          simp only [F, map_sum, Finset.mul_sum]
        simp only [this, Fz]
      simp only [this, TensorProduct.tmul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show s (a * e l) = ∑ m, algebraMap ℤ_[p] (Qp p) (e.repr (a * e l) m) * s (e m) by
        conv_lhs => rw [r l]
        simp only [map_sum, map_mul, sz], TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Algebra.smul_def, TensorProduct.smul_tmul]
  have hph : ∀ i l, (mφ p ℤ_[p]).B (b i l) = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ g * b i l := fun i => by
    have e1 : S (fun l => BreuilKisin.fB ℤ_[p] (b i l)) = S (fun l => (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ g * b i l) := by
      have h1 := hφ i
      rw [← hb i] at h1
      simp only [S, J, map_sum, map_mul, BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient, PeriodModule.FrobeniusFixedPeriods.frobenius_baseChange_ofId, Finset.mul_sum] at h1
      simp only [S, J, map_mul, map_pow, map_natCast]
      rw [h1]
      exact Finset.sum_congr rfl fun l _ => by ring
    exact congrFun (inj e1)
  have be_b : ∀ i l, F (b i l) ∈ ArtinSoluble.P.DeRhamPeriods₂.be p := fun i l => ArtinSoluble.P.DeRhamPeriods₂.mem_Be_of_frobenius_eq_pow_mul (hph i l)
  have cpL : ∀ c, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (L c) = ArtinSoluble.P.DeRhamPeriods₂.tt p (-(g : ℤ)) * W.dD p (G.piD σ (iota p (OE E) (S c))) := fun c => by
    simp only [L, S, J, map_sum, ← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E), map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [embeddingComponent_coefficient, embeddingComponent_map_padicInt_period, ArtinSoluble.P.DeRhamPeriods₂.component_tmul, ArtinSoluble.P.DeRhamPeriods₂.dD_fD_eq_al, show σD (1 : Γ p) (F (c l)) = F (c l) by simp]
    change ArtinSoluble.P.DeRhamPeriods₂.al (σ (G.toE E (e l))) * (ArtinSoluble.P.DeRhamPeriods₂.tt p (-(g : ℤ)) * _) = _
    ring
  refine ⟨fun i => L (b i), fun z => hx (funext fun i => ?_), fun i => sum_mem fun l _ => ArtinSoluble.P.DeRhamPeriods₂.tmul_mem_ee _ (be_b i l),
    fun h hh' => funext fun i => ?_, fun i => ?_⟩
  · have li : LinearIndependent ℚ_[p] fun l => s (e l) := by
      refine (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 ?_
      let sl : OE E →ₗ[ℤ_[p]] Qp p :=
        { toFun := s, map_add' := map_add s, map_smul' := fun z a => by
            simp only [Algebra.smul_def, map_mul, sz, RingHom.id_apply] }
      exact e.linearIndependent.map' sl (LinearMap.ker_eq_bot.2 fun a a' h => by
        have := σ.toRingHom.injective (a₁ := G.toE E a) (a₂ := G.toE E a') h
        exact Subtype.ext (congrArg (fun t : E => (t : Qp p)) this))
    have h0 : ArtinSoluble.P.DeRhamPeriods₂.cp 1 (L (b i)) = 0 := by rw [show L (b i) = 0 from congrFun z i, map_zero]
    simp only [L, map_sum, ArtinSoluble.P.DeRhamPeriods₂.component_tmul] at h0
    have hz := ArtinSoluble.P.DeRhamPeriods₂.Be_linearlyDisjoint li Finset.univ (fun l => F (b i l)) (be_b i) (by simpa using h0)
    rw [← hb i]
    refine Finset.sum_eq_zero fun l hl => ?_
    have h2 : W.dD p (Z.ιp (b i l)) = 0 := (mul_eq_zero.1 (hz l hl)).resolve_left (ArtinSoluble.P.DeRhamPeriods₂.tt_ne _)
    have h3 : b i l = 0 := Z.ιp_inj (W.dD_injective (by rw [h2, map_zero, map_zero]))
    simp [J, h3]
  · have h1 := congrFun (hh h hh') i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at h1
    have sq : ∀ c, BreuilKisin.gB (OE E) h (S c) = S fun l => BreuilKisin.gB ℤ_[p] h (c l) := fun c => by
      simp only [S, J, map_sum, map_mul, PeriodModule.FrobeniusFixedPeriods.galoisAction_coeff_eq, PeriodModule.FrobeniusFixedPeriods.gB_mx_ofId_comm]
    have zS : W.zB p (OE E) (chi h) ^ g * x i = S fun l => W.zB p ℤ_[p] (chi h ^ g) * b i l := by
      rw [← hb i, ← map_pow]
      simp only [S, J, map_mul, PeriodModule.DualNumberPeriodSplitting.mx_zB_eq_zB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [zS] at h1
    simp only [← hb, sq, (hmul _ _).1] at h1
    simp only [S] at h1
    rw [Finset.sum_comm] at h1
    simp only [← Finset.mul_sum, ← map_sum] at h1
    have h2 := congrArg L (inj h1)
    have hL : ∀ (c : ι → Fin _ → BmaxPlusWithCoefficients p ℤ_[p]), L (fun l => ∑ j, c j l) = ∑ j, L (c j) := fun c => by
      simp only [L, F, map_sum, Finset.mul_sum, TensorProduct.tmul_sum]
      exact Finset.sum_comm
    have gaL : ∀ c, L (fun l => BreuilKisin.gB ℤ_[p] h (c l)) =
        (algebraMap ℤ_[p] (Qp p) (chi h ^ g)) • ArtinSoluble.P.DeRhamPeriods₂.ga h (L c) := fun c => by
      simp only [L, map_sum, ArtinSoluble.P.DeRhamPeriods₂.galoisAction_tmul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [algebraMap_smul, ← TensorProduct.tmul_smul]
      congr 1
      simp only [F, map_mul, ArtinSoluble.P.DeRhamPeriods₂.σ_tt, BreuilKisin.gB, Z.ιp_σ, W.sD_d, cyclotomicCharacter_val_eq_algebraMap, Algebra.smul_def, ← ArtinSoluble.P.DeRhamPeriods₂.al_algebraMap_padicInt, map_pow, zpow_neg, zpow_natCast]
      rw [← mul_assoc, ← mul_assoc, ← map_pow, ← map_mul, ← cyclotomicCharacter_val_eq_algebraMap, mul_inv_cancel₀ (pow_ne_zero _ (epsL h).ne_zero), map_one, one_mul]
    rw [hL] at h2
    simp only [← (hmul _ _).2, gaL] at h2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Algebra.smul_def]
    have e3 : L (fun l => W.zB p ℤ_[p] (chi h ^ g) * b i l) = algebraMap ℤ_[p] (Qp p) (chi h ^ g) • L (b i) := by
      simp only [L, Fz, Finset.smul_sum, TensorProduct.tmul_smul, algebraMap_smul]
    rw [e3] at h2
    have c0 : algebraMap ℤ_[p] (Qp p) (chi h ^ g) ≠ 0 := by
      rw [map_pow, ← cyclotomicCharacter_val_eq_algebraMap]; exact pow_ne_zero _ (epsL h).ne_zero
    refine smul_right_injective (ArtinSoluble.P.BdRScalarExtension p) c0 ?_
    change _ • _ = _ • L (b i)
    rw [← h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm, show s (V h i j) = ((V h i j : OE E) : Qp p) from hσ h hh' i j]
  · have hd := hk σ i
    rw [xD_id_apply] at hd
    have hd' := map_dvd (G.piD σ) hd
    rw [map_pow, G.deRhamProj_xi, map_mul, G.deRhamProj_embeddingIdempotent, if_pos rfl, one_mul, ← hb i] at hd'
    rw [cpL]
    exact ArtinSoluble.P.DeRhamPeriods₂.fil_mul ((ArtinSoluble.P.DeRhamPeriods₂.leadingTerm_tt_one _).mem) (ArtinSoluble.P.DeRhamPeriods₂.fil_of_dvd hd')

end ArtinAllFieldsProofs.ExactPoleOrder
