import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.CharacterProducts
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.AtkinOperatorPrincipalSeries
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.LatticeCuspMeans
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Patching
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Crystallinity
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.FrobeniusApproximation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.UnramifiedPrincipalSeriesConstituent
open GT
open AutomorphicRepresentationsGL (HeckeM borel triv)
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

def nc (v : Pl K) (z : ℂ) : (Fv K v)ˣ →* ℂˣ where
  toFun u := Units.mk0 (((‖(u : Fv K v)‖ : ℝ) : ℂ) ^ z) (by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp)
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    simp only [Units.val_mul, norm_mul, Complex.ofReal_mul, Units.val_mk0]
    exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) z

theorem nc_eq_norm_cpow (z : ℂ) (u : (Fv K v)ˣ) : ((nc v z u : ℂˣ) : ℂ) = (((‖(u : Fv K v)‖ : ℝ) : ℂ) ^ z) := rfl

theorem inQ {A : Type} [CommRing A] (y : A) (a d : Aˣ) :
    TwoCharacterPrincipalSeries.bl.HasLeviComponent (fun i => GeneralLinearGroup.scalar (TwoCharacterPrincipalSeries.bl.B i) (![a, d] i)) (n y * diag a d) := by
  refine ⟨fun p q h => ?_, fun i p q => ?_⟩
  · have h' : q < p := h
    obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 0 := by omega
    simp [n, GT.diag]
  · obtain ⟨p, hp⟩ := p
    obtain ⟨q, hq⟩ := q
    obtain rfl : p = i := hp
    obtain rfl : q = p := hq
    fin_cases q <;> simp [n, GT.diag, GeneralLinearGroup.scalar]

theorem det_s {A : Type} [CommRing A] (i : Fin 2) (z : Aˣ) :
    (GeneralLinearGroup.scalar (TwoCharacterPrincipalSeries.bl.B i) z).val.det = z := by
  simp [GeneralLinearGroup.scalar]

abbrev TrivialCoefficientTensor (v : Pl K) := ⨂[ℂ] i : Fin TwoCharacterPrincipalSeries.bl.r, (triv (GLv (TwoCharacterPrincipalSeries.bl.B i) v)).Y
def el : TrivialCoefficientTensor v ≃ₗ[ℂ] ℂ := (PiTensorProduct.constantBaseRingEquiv (Fin 2) ℂ).toLinearEquiv

theorem ind_mem (z : Fin 2 → ℂ) {f : GLv (Fin 2) v → TrivialCoefficientTensor v}
    (hf : f ∈ SymplecticTransfer.Ind TwoCharacterPrincipalSeries.bl (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (triv (GLv (TwoCharacterPrincipalSeries.bl.B i) v)).π (l i)) z) :
    (fun g => el (f g)) ∈ PS (nc v (z 0)) (nc v (z 1)) := by
  refine Submodule.subset_span ⟨?_, fun y a d g => ?_⟩
  · have e : {h | SymplecticTransfer.rt h (fun g => el (f g)) = fun g => el (f g)} = {h | SymplecticTransfer.rt h f = f} := by
      ext h
      exact ⟨fun k => funext fun g => el.injective (congrFun k g), fun k => funext fun g => congrArg el (congrFun k g)⟩
    rw [SymplecticTransfer.FSmooth, e]; exact hf.1
  · show el (f _) = _ * el (f g)
    have h2 := hf.2 _ _ g (inQ y a d)
    have m1 : (PiTensorProduct.map fun i => (triv (GLv (TwoCharacterPrincipalSeries.bl.B i) v)).π
        (GeneralLinearGroup.scalar (TwoCharacterPrincipalSeries.bl.B i) (![a, d] i))) = 1 := PiTensorProduct.map_one
    beta_reduce at h2
    rw [h2, m1, Module.End.one_apply, map_smul, smul_eq_mul, Fin.prod_univ_two, det_s, det_s, TwoCharacterPrincipalSeries.rho0, TwoCharacterPrincipalSeries.rho1]
    have pa : (0 : ℝ) < ‖(a : Fv K v)‖ := norm_pos_iff.2 a.ne_zero
    have pd : (0 : ℝ) < ‖(d : Fv K v)‖ := norm_pos_iff.2 d.ne_zero
    have sq := TwoCharacterPrincipalSeries.sq_eq pa pd
    rw [zero_add, zero_add] at sq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nc_eq_norm_cpow]
    rw [Complex.cpow_add _ _ (by exact_mod_cast pa.ne'), Complex.cpow_add _ _ (by exact_mod_cast pd.ne'), ← sq]
    ring

theorem subquotient_principalSeries_of_induced {ρ : Rp (GLv (Fin 2) v)} {z : Fin 2 → ℂ} (h : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel 2) (fun _ => triv _) z) ρ) :
    AutomorphicComparison.IsSubquotientRep (PS (nc v (z 0)) (nc v (z 1))) ρ := by
  refine TwoCharacterPrincipalSeries.subquotient_map el (fun f hf => ?_) h
  let L : (GLv (Fin 2) v → TrivialCoefficientTensor v) →ₗ[ℂ] (GLv (Fin 2) v → ℂ) :=
    (LinearEquiv.piCongrRight fun _ => el).toLinearMap
  have s : (AutomorphicComparison.ParabolicInducedSpace (borel 2) (fun _ => triv _) z).map L ≤ PS (nc v (z 0)) (nc v (z 1)) :=
    (Submodule.map_span_le L _ _).2 fun f hf => ind_mem z hf
  exact s ⟨f, hf, rfl⟩

theorem ps_cen {k : Type} [NormedField k] {χ₁ χ₂ : kˣ →* ℂˣ} (u : kˣ) {f : G2 k → ℂ} (hf : f ∈ PS χ₁ χ₂) :
    rt (GT.diag u u) f = ((χ₁ u * χ₂ u : ℂˣ) : ℂ) • f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    funext g
    have c : g * GT.diag u u = n 0 * GT.diag u u * g := by
      rw [PrincipalSeriesHeckeU.n_zero, one_mul]
      refine Loc.g2_ext ?_ ?_ ?_ ?_ <;> simp [GT.diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    have s : √(‖(u : k)‖ / ‖(u : k)‖) = 1 := by
      rw [div_self (norm_ne_zero_iff.2 u.ne_zero), Real.sqrt_one]
    simp only [rt, Pi.smul_apply, smul_eq_mul, c, h.2, s, Units.val_mul]
    simp
  | zero => funext g; simp [rt]
  | add a b _ _ ha hb => rw [SymplecticTransfer.rightTranslate_add, ha, hb, smul_add]
  | smul c a _ ha => rw [SymplecticTransfer.rightTranslate_smul, ha, smul_comm]

theorem cen_all {k : Type} [NormedField k] {ρ : Rp (G2 k)} {χ₁ χ₂ : kˣ →* ℂˣ} (h : AutomorphicComparison.IsSubquotientRep (PS χ₁ χ₂) ρ) (u : kˣ) (y : ρ.Y) :
    ρ.π (GT.diag u u) y = ((χ₁ u * χ₂ u : ℂˣ) : ℂ) • y := by
  obtain ⟨A, hA, hR, T, hT, hTi⟩ := h
  obtain ⟨f, hf, rfl⟩ : y ∈ A.map T := hT ▸ Submodule.mem_top
  rw [← hTi _ _ hf, ps_cen u (hA hf), map_smul]

theorem alg {r q c₁ c₂ β β' : ℂ} (hr : r ^ 2 = q) (hq : q ≠ 0) (hc : c₁ * c₂ ≠ 0)
    (hβ : β = 0 ∨ β = r * c₁ ∨ β = r * c₂) (hβ' : β' = 0 ∨ β' = r * c₁ ∨ β' = r * c₂)
    (hp : β * β' = q * (c₁ * c₂)) : β + β' = r * (c₁ + c₂) := by
  have h0 : q * (c₁ * c₂) ≠ 0 := mul_ne_zero hq hc
  have h1 : c₁ ≠ 0 := left_ne_zero_of_mul hc
  have h2 : c₂ ≠ 0 := right_ne_zero_of_mul hc
  rcases hβ with rfl | rfl | rfl <;> rcases hβ' with rfl | rfl | rfl
  all_goals first | ring1 | (exfalso; apply h0; rw [← hp]; ring1) | skip
  · have : q * c₁ * (c₁ - c₂) = 0 := by linear_combination hp - c₁ ^ 2 * hr
    obtain rfl : c₁ = c₂ := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hq h1))
    ring
  · have : q * c₂ * (c₂ - c₁) = 0 := by linear_combination hp - c₂ ^ 2 * hr
    obtain rfl : c₂ = c₁ := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hq h2))
    ring

theorem nc_uniformizer {ι : Type} [Fintype ι] {b : ι → Fv K v} {ϖ : (Fv K v)ˣ} (hb : Reps b) (hϖ : Unif ϖ) (z : ℂ) :
    ((nc v z ϖ : ℂˣ) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  have hq : ‖(ϖ : Fv K v)‖ = (SymplecticTransfer.qv v)⁻¹ := ((locF K v).2.1 ϖ).1.1 hϖ
  have p : (0 : ℝ) < SymplecticTransfer.qv v := lt_trans zero_lt_one (SymplecticTransfer.one_lt_residueCard₇ v)
  rw [nc_eq_norm_cpow, hq, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg p.le]; exact Real.pi_ne_zero.symm), Complex.cpow_neg]

theorem hecke_T {ρ : Rp (GLv (Fin 2) v)} {α : Fin 2 → ℂ} (hH : HeckeM ρ α) (hsm : SymplecticTransfer.Smooth ρ.π) (nf : NoFix ρ)
    {ι : Type} [Fintype ι] {b : ι → Fv K v} {ϖ : (Fv K v)ˣ} (hb : Reps b) (hϖ : Unif ϖ)
    {y : ρ.Y} (y0 : y ≠ 0) (hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ρ.π k y = y) {a s : ℂ}
    (he : UOp ρ ϖ b y + ρ.π (GT.diag 1 ϖ) y = a • y) (hs : ρ.π (GT.diag ϖ ϖ) y = s • y) :
    a = (√(Fintype.card ι : ℝ) : ℂ) * (α 0 + α 1) ∧ s = α 0 * α 1 := by
  obtain ⟨-, z, hsq, hα⟩ := hH
  have P := subquotient_principalSeries_of_induced hsq
  have c0 : ((nc v (z 0) ϖ : ℂˣ) : ℂ) = α 0 := by rw [nc_uniformizer hb hϖ, hα]
  have c1 : ((nc v (z 1) ϖ : ℂˣ) : ℂ) = α 1 := by rw [nc_uniformizer hb hϖ, hα]
  set ω : ℂ := ((nc v (z 0) ϖ * nc v (z 1) ϖ : ℂˣ) : ℂ) with hωd
  have ωα : ω = α 0 * α 1 := by rw [hωd, Units.val_mul, c0, c1]
  have ω0 : ω ≠ 0 := Units.ne_zero _
  have hω : ρ.π (GT.diag ϖ ϖ) = ω • 1 := LinearMap.ext fun x => cen_all P ϖ x
  refine ⟨?_, ?_⟩
  swap
  · rw [← ωα]
    exact smul_left_injective ℂ y0 (hs.symm.trans (cen_all P ϖ y))
  have hN : NFix ρ y := fun x hx => hy _ (Loc.n_mem_K hx)
  have q0 := Loc.card_ne hb
  set q : ℂ := ((Fintype.card ι : ℕ) : ℂ) with hq
  set D := GT.diag (1 : (Fv K v)ˣ) ϖ with hD
  set y' := ρ.π D y with hy'
  have f' : NFix ρ y' := fun x hx => by
    have e : n x * D = D * n (x * ϖ) := by
      rw [hD, Loc.diag_n', mul_div_cancel_right₀ _ ϖ.ne_zero]
    rw [hy', ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hN]
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hϖ.1.le
  have hUy' : UOp ρ ϖ b y' = (q * ω) • y := by
    unfold UOp
    have : ∀ i, ρ.π (n (b i) * GT.diag ϖ 1) y' = ω • y := fun i => by
      have e : n (b i) * GT.diag ϖ 1 * D = n (b i) * GT.diag ϖ ϖ := by
        rw [mul_assoc]; congr 1
        refine Loc.g2_ext ?_ ?_ ?_ ?_ <;> simp [hD, GT.diag, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hy', ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hω]
      rw [LinearMap.smul_apply, Module.End.one_apply, map_smul, hN _ (hb.1 i)]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, hq, mul_smul, Nat.cast_smul_eq_nsmul]
  have hlin : ∀ β : ℂ, UOp ρ ϖ b (β • y - y') = β • UOp ρ ϖ b y - UOp ρ ϖ b y' := fun β => by
    simp [UOp, Finset.sum_sub_distrib, Finset.smul_sum]
  have hUy : UOp ρ ϖ b y = a • y - y' := eq_sub_of_add_eq he
  have eig : ∀ β β' : ℂ, β + β' = a → β * β' = q * ω →
      β = 0 ∨ β = √(Fintype.card ι) * α 0 ∨ β = √(Fintype.card ι) * α 1 := fun β β' h1 h2 => by
    have := auxiliary_property locF K v ρ (nc v (z 0)) (nc v (z 1)) ι b ϖ β hsm P hb hϖ ⟨β • y - y', fun h => ?_, fun x hx => ?_, ?_⟩
    · rwa [c0, c1] at this
    · have hβ : β ≠ 0 := by
        rintro rfl
        exact mul_ne_zero q0 ω0 (by rw [← h2, zero_mul])
      exact y0 (nf y (Loc.fix_of_eig hϖ.1 (Loc.diag_n' ϖ) hβ hN (sub_eq_zero.1 h).symm))
    · rw [map_sub, map_smul, hN x hx, f' x hx]
    · rw [hlin, hUy, hUy', ← h1, ← h2]; module
  obtain ⟨S, hS⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * (q * ω)) (n := 2) two_pos
  have b1 := eig ((a + S) / 2) ((a - S) / 2) (by ring) (by linear_combination -hS / 4)
  have b2 := eig ((a - S) / 2) ((a + S) / 2) (by ring) (by linear_combination -hS / 4)
  have hr : ((√(Fintype.card ι : ℝ) : ℝ) : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp [hq]
  have := alg hr q0 (by rw [← ωα]; exact ω0) b1 b2 (by rw [← ωα]; linear_combination -hS / 4)
  rw [← this]; ring
end HilbertGaloisRepresentation.UnramifiedPrincipalSeriesConstituent
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.RealPlaceParameter
open GT AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.CM (exp_D std_le)

theorem realCharacter_exp (e : ℕ) (u : ℂ) (t : ℝ) : chR e u (Real.exp t) = Complex.exp (t * u) := by
  have p := Real.exp_pos t
  simp only [chR, abs_of_pos p, sign_pos p, SignType.coe_one, ofReal_one, one_pow, one_mul]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'), ← Complex.ofReal_log p.le, Real.log_exp]

theorem norm_exp_cpow (w : ℂ) (t : ℝ) : ((‖Real.exp t‖ : ℝ) : ℂ) ^ w = Complex.exp (t * w) := by
  have p := Real.exp_pos t
  rw [Real.norm_eq_abs, abs_of_pos p, Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'),
    ← Complex.ofReal_log p.le, Real.log_exp]

theorem lie_D {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {f : G2 ℝ → ℂ} (h : f ∈ principalSeriesKFinite fun i => chR (e i) (u i)) :
    lieDerivativeAlong (MonoidHom.id _) !![1, 0; 0, 1] f = (u 0 + u 1) • f := by
  funext g
  have key : (fun t : ℝ => f (g * (MonoidHom.id _) (matrixExpGL !![(1 : ℝ), 0; 0, 1] t))) =
      fun t : ℝ => Complex.exp (t * (u 0 + u 1)) * f g := by
    funext t
    have c : g * matrixExpGL !![(1 : ℝ), 0; 0, 1] t = matrixExpGL !![(1 : ℝ), 0; 0, 1] t * g := by
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, exp_D]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    have b : (matrixExpGL !![(1 : ℝ), 0; 0, 1] t).val.BlockTriangular id := fun i j hij => by
      rw [exp_D]; fin_cases i <;> fin_cases j <;> simp_all
    simp only [MonoidHom.id_apply, c, h.2.2 _ g b, exp_D, Fin.prod_univ_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, mul_one,
      realCharacter_exp, norm_exp_cpow, Module.finrank_self, rhoB]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]; ring
  simp only [lieDerivativeAlong, key, Pi.smul_apply, smul_eq_mul]
  have d : HasDerivAt (fun t : ℝ => Complex.exp (t * (u 0 + u 1)) * f g) ((u 0 + u 1) * f g) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (u 0 + u 1)) (1 * (u 0 + u 1)) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const _
    have h2 := (h1.cexp).mul_const (f g)
    simpa using h2
  exact d.deriv

theorem par_D {β : SymplecticTransfer.Blocks 2} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε : Fin β.r → ℕ}
    (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (h0 : ∀ i, (a i).2 = 0) {f : G2 ℝ → ℂ} (hf : f ∈ realStandardModule β a ε)
    (hC : ∀ c : ℂ, casimir LR f = c • f → c = 0)
    (hZ : ∀ c : ℂ, lieDerivativeAlong (MonoidHom.id _) !![1, 0; 0, 1] f = c • f → c = 0) :
    Finset.univ.val.map a = {(.inr (1, 0), 0)} := by
  by_cases e : β.blk 0 = β.blk 1
  · have : Fintype.card (β.B (β.blk 0)) = 2 := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem (by simp [Fin.forall_fin_two, e])]; simp
    rw [hc] at this
    rcases ha : a (β.blk 0) with ⟨c | c, y⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
    have y0 : y = 0 := by simpa [ha] using h0 (β.blk 0)
    subst y0
    have le := std_le β a ε hf
    rw [RealLieAlgebraWeight.standard_characters_of_discreteBlock e ha] at le
    have k1 := hC _ (RealLieAlgebraWeight.casimir_eq_smul_of_mem_prin le)
    have k2 := hZ _ (lie_D le)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at k1 k2
    have sq : (((c.1 : ℕ) : ℂ)) ^ 2 = 1 := by linear_combination -4 * k1
    have hk : (c.1 : ℕ) = 1 := by
      have : (c.1 : ℕ) ^ 2 = 1 := by exact_mod_cast sq
      simpa using this
    have ht : c.2 = 0 := by
      have := congrArg Complex.im k2
      simp at this
      linarith
    have hc1 : c = (1, 0) := Prod.ext (PNat.coe_eq_one_iff.1 hk) ht
    have hu : (Finset.univ : Finset (Fin β.r)) = {β.blk 0} := Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_univ _, fun i _ => by
        obtain ⟨j, rfl⟩ := β.surj i
        fin_cases j
        · rfl
        · exact e.symm⟩
    rw [hu, Finset.singleton_val, Multiset.map_singleton, ha, hc1]
  · exfalso
    have inj : Function.Injective β.blk := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [e, Ne.symm e]
    have : ∀ i, ∃ c, a (β.blk i) = (.inl c, 0) := fun i => by
      have : Fintype.card (β.B (β.blk i)) = 1 :=
        Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun j => Subtype.ext (inj j.2)⟩
      rw [hc] at this
      have y0 := h0 (β.blk i)
      rcases ha : a (β.blk i) with ⟨c | c, y⟩
      · rw [ha] at y0; exact ⟨c, by rw [show y = 0 from y0]⟩
      · simp [ha, SymmetricPowerDeduction.RI.dim] at this
    choose c hy using this
    have ch : realInducingCharacter β a ε = fun i => chR (c i).1.toNat ((c i).2 * I) := funext fun i => by
      simp only [realInducingCharacter, hy]; simp
    have le := std_le β a ε hf
    rw [ch] at le
    have k1 := hC _ (RealLieAlgebraWeight.casimir_eq_smul_of_mem_prin le)
    have key : ((1 / 4 + (((c 0).2 - (c 1).2) / 2) ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← k1]; push_cast; linear_combination ((((c 0).2 : ℂ) - (c 1).2) / 2) ^ 2 * I_sq
    have key' : (1 / 4 + (((c 0).2 - (c 1).2) / 2) ^ 2 : ℝ) = 0 := by exact_mod_cast key
    nlinarith [sq_nonneg (((c 0).2 - (c 1).2) / 2)]
end HilbertGaloisRepresentation.RealPlaceParameter
namespace HilbertGaloisRepresentation
open GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace WeightTwoLocalParameters
variable {K : Type} [Field K] [NumberField K]

theorem exp_identity_eq_diag (t : ℝ) : matrixExpGL !![(1 : ℝ), 0; 0, 1] t =
    GT.diag (Units.mk0 (Real.exp t) (Real.exp_pos t).ne') (Units.mk0 (Real.exp t) (Real.exp_pos t).ne') := by
  refine Units.ext ?_
  rw [AutomorphicRepresentationsGL.CM.exp_D]
  ext i j; fin_cases i <;> fin_cases j <;> simp [GT.diag]

theorem real (φ : G K → ℂ) (e : G K ≃ₜ* AdelicGLTwo₄ K) (he : IsE e) (π : Cusp K (Fin 2)) B (hS : Ses (RealPlaceSelbergFunctional.pb e φ) π B)
    (hψ : ∃ ψ ∈ π.fin, B (RealPlaceSelbergFunctional.pb e φ) ψ ≠ 0) (ht : AllRankTwoTempered K) (hU : π.Unitary) (w : AutomorphicRepresentationsGL.RP K)
    (W : IsSmoothWeightTwoAt φ w.1 w.2) : π.parR w = {(.inr (1, 0), 0)} := by
  set φ' := RealPlaceSelbergFunctional.pb e φ
  obtain ⟨β, a, ε, T, hc, hpar, hgk, hTm, f, hf, hne⟩ := GT.stdR K π (B φ') w hψ
  have ha : ∀ i, (a i).2 = 0 := fun i =>
    (ht π hU).1.1 w _ hpar _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val i))
  have hj : ∀ h, e (jInf w.1 (ringEquivRealOfIsReal w.2) h) = jR w h := (isoB K e he).2.2.1 w
  have hsm : ContDiffTwoAlong (jR w) φ' := RealPlaceSelbergFunctional.contDiffTwoAlong_pullback hj W.smooth
  have zero : ∀ c : ℂ, B φ' (T (c • f)) = 0 → c = 0 := fun c h => by
    rw [map_smul, map_smulₛₗ, smul_eq_mul] at h
    simpa using (mul_eq_zero.1 h).resolve_right hne
  obtain ⟨ι, _, c, X, Y, hAd, hD, hL⟩ := realCasimir_invariantTensor
  have E := pass weak GT.calc K φ' π B ℝ (jR w) _ T ι c X Y 0 hS (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) hgk hTm hAd hsm
    (fun g => by rw [← hD, RealPlaceSelbergFunctional.casimir_pullback (RealPlaceSelbergFunctional.lie_pullback hj), W.casimir, zero_mul]) f hf
  rw [hL, zero_mul] at E
  have hC : ∀ c : ℂ, casimir LR f = c • f → c = 0 := fun c h => zero c (by rw [← h]; exact E)
  have hZ : ∀ c : ℂ, lieDerivativeAlong (MonoidHom.id _) !![1, 0; 0, 1] f = c • f → c = 0 := fun c h => by
    have d := hS.der ℝ (jR w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) hgk hTm f hf !![1, 0; 0, 1] 1
    have r1 : rt 1 φ' = φ' := funext fun g => by simp [rt]
    have cst : (fun t : ℝ => B (rt 1 φ') (rt (jR w (matrixExpGL !![1, 0; 0, 1] t)) (T f))) = fun _ => B φ' (T f) := by
      funext t
      rw [r1]
      have := RealPlaceSelbergFunctional.eig hS (x := jR w (matrixExpGL !![1, 0; 0, 1] t)) (c := 1) (fun g => by
        rw [one_mul]
        exact (RealPlaceSelbergFunctional.pullback_mul_embedding hj φ g _).trans (by rw [exp_identity_eq_diag]; exact W.scalar _ _)) (hTm f hf).1
      rwa [one_mul] at this
    rw [cst, r1] at d
    exact zero c (by rw [← h]; exact d.unique (hasDerivAt_const _ _))
  exact ((LocalHarmonicAnalysis.parR_iff π w _).1 hpar).symm.trans (RealPlaceParameter.par_D hc ha hf hC hZ)
theorem fin (φ : G K → ℂ) (e : G K ≃ₜ* AdelicGLTwo₄ K) (he : IsE e) (π : Cusp K (Fin 2)) B (hS : Ses (RealPlaceSelbergFunctional.pb e φ) π B)
    (hψ : ∃ ψ ∈ π.fin, B (RealPlaceSelbergFunctional.pb e φ) ψ ≠ 0) (v : HeightOneSpectrum (𝓞 K)) (ϖ : (v.adicCompletion K)ˣ) (a s : ℂ)
    (hv : Valued.v ϖ.val = WithZero.exp (-1 : ℤ))
    (hk : ∀ (k : GL (Fin 2) (v.adicCompletionIntegers K)) g,
      φ (g * jFin v (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype k)) = φ g)
    (hT : ∀ g, heckeT v ϖ φ g = a * φ g) (hs : ∀ g, φ (g * jFin v (GT.diag ϖ ϖ)) = s * φ g) :
    ∃ α : Fin 2 → ℂ, HeckeM (π.loc v) α ∧
      a = ((√(Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) * (α 0 + α 1) ∧ s = α 0 * α 1 := by
  set φ' := RealPlaceSelbergFunctional.pb e φ with hφ'
  obtain ⟨-, hj, -⟩ := isoB K e he
  have key : ∀ k g, φ' (g * finitePlaceEmbeddingGL v k) = φ (e.symm g * jFin v k) := fun k g => by
    simp only [hφ', RealPlaceSelbergFunctional.pb]
    rw [map_mul, ← hj v k, e.symm_apply_apply]
  obtain ⟨hc, hu, -, ⟨hf, hr⟩, hK⟩ := locF K v
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hr' := hr
  have hU := (hu ϖ).2.2 hv
  have hkK : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, φ' (g * finitePlaceEmbeddingGL v k) = φ' g := fun k hk' g => by
    obtain ⟨k', rfl⟩ := (hK k).1 hk'
    rw [key]
    exact hk k' _
  obtain ⟨ρ, y, hl, hy, hrel⟩ := finV K φ' π B v hS hψ (Asf.stabOpen hkK)
  have fx : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ρ.π k y = y := fun k hk' => Asf.fix hrel (hkK k hk')
  have hTg : ∀ g, ∑ i : 𝓞 K ⧸ v.asIdeal, φ' (g * finitePlaceEmbeddingGL v (n (algebraMap (𝓞 K) (Fv K v) i.out) * GT.diag ϖ 1)) +
      φ' (g * finitePlaceEmbeddingGL v (GT.diag 1 ϖ)) = a * φ' g := fun g => by
    have h := hT (e.symm g)
    simp only [heckeT, heckeU, finsum_eq_sum_of_fintype] at h
    simp only [key]
    exact h
  have ee := Asf.eig hrel (κ := Option (𝓞 K ⧸ v.asIdeal))
    (fun o => o.elim (GT.diag 1 ϖ) fun i => n (algebraMap (𝓞 K) (Fv K v) i.out) * GT.diag ϖ 1) a
    (fun x => by simpa [Fintype.sum_option, add_comm] using hTg x)
  have e1 : UOp ρ ϖ (fun i : 𝓞 K ⧸ v.asIdeal => algebraMap (𝓞 K) (Fv K v) i.out) y + ρ.π (GT.diag 1 ϖ) y = a • y := by
    simpa [Fintype.sum_option, add_comm, UOp] using ee
  have e2 : ρ.π (GT.diag ϖ ϖ) y = s • y := by
    have := Asf.eig hrel (κ := Unit) (fun _ => GT.diag ϖ ϖ) s (fun x => by
      simp only [Finset.univ_unique, Finset.sum_singleton, key]
      exact hs _)
    simpa using this
  have L := LocalHarmonicAnalysis.locAll.1 K 2 π v
  have hloc : π.IsLoc v (π.loc v) := L.1
  obtain ⟨E, hE⟩ := L.2.2.1 ρ hl
  have y2 : E y ≠ 0 := by simpa using hy
  have fx2 : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), (π.loc v).π k (E y) = E y := fun k hk' => by rw [← hE, fx k hk']
  have e1' : UOp (π.loc v) ϖ (fun i : 𝓞 K ⧸ v.asIdeal => algebraMap (𝓞 K) (Fv K v) i.out) (E y) +
      (π.loc v).π (GT.diag 1 ϖ) (E y) = a • E y := by
    rw [← map_smul, ← e1, map_add, hE]
    simp only [UOp, map_sum, hE]
  have e2' : (π.loc v).π (GT.diag ϖ ϖ) (E y) = s • E y := by rw [← map_smul, ← e2, hE]
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex hloc.1 ⟨E y, y2, fx2⟩
  obtain ⟨h1, h2⟩ := UnramifiedPrincipalSeriesConstituent.hecke_T hα hloc.1.1 (noF K π v _ hloc) hr' hU y2 fx2 e1' e2'
  exact ⟨α, hα, by rwa [hc _ _ hr'] at h1, h2⟩
end WeightTwoLocalParameters
theorem brA : WeightTwoConstituentExists := by
  intro F _ _ _ φ hφ hw
  obtain ⟨e, he⟩ := isoA F
  have hcb : IsAdelicCuspFormGLTwo (RealPlaceSelbergFunctional.pb e φ) := isoC isoB F e φ he hφ
  obtain ⟨π, B, hU, hS, ψ, hψ, h0⟩ := RealPlaceSelbergFunctional.setup spec1 spec2 _ hcb
  have ht : AllRankTwoTempered F := allRankTwoTempered_of_isTotallyReal_or_isCMField (Or.inl inferInstance)
  exact ⟨π, ⟨hU, fun w => WeightTwoLocalParameters.real φ e he π B hS ⟨ψ, hψ, h0⟩ ht hU w (hw w.1 w.2)⟩,
    fun v ϖ a s hv hk hT hs => WeightTwoLocalParameters.fin φ e he π B hS ⟨ψ, hψ, h0⟩ v ϖ a s hv hk hT hs⟩
end HilbertGaloisRepresentation
end
end
section
namespace HilbertGaloisRepresentation
theorem main_from (gu : A.UnitaryGaloisCompatibilityAwayFromL) (bc : QuaternionJacquetLanglands.WeightTwoTotallyRealBaseChangeCuspidal) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (ue : QuaternionJacquetLanglands.UnitaryCharacterExtension) (ur : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (exq : QuaternionJacquetLanglands.ExQ) : Main :=
  main_of (galGL_of patchG (splitCMFieldFamilyExists_holds exq) (locK gu bc ji ue ur BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds)) brA brT
end HilbertGaloisRepresentation
end
