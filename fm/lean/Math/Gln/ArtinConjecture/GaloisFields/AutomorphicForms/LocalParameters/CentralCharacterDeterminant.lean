import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.WeilDeligneBasics
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.ArchimedeanCentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.FamilyOfForm
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
set_option autoImplicit false
open Matrix NumberField NumberField.InfinitePlace
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_comp
open ArtinGalois.Par ArtinGaloisProofs.InducedSatakeParameters ArtinGaloisProofs.HeckeCharacterOfForm

theorem emb_scalar₂ {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (ι : A →ₙ+* B) (a : Aˣ) :
    RamanujanSelberg.emb (n := n) ι (RamanujanSelberg.blockScalarDiagonal n a) = RamanujanSelberg.blockScalarDiagonal n (uu ι a) := by
  refine Units.ext ?_
  show (1 + ((RamanujanSelberg.blockScalarDiagonal n a : GL (Fin n) A).val - 1).map ι : Matrix (Fin n) (Fin n) B) = _
  rw [scalarMatrix_val, scalarMatrix_val, nonUnitalUnitsMap_val]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {r : LocalCorrespondence.Rec}

def uI {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) : (RamanujanSelberg.Ad F)ˣ :=
  GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w e (RamanujanSelberg.blockScalarDiagonal 1 x))

theorem jInf_scalar₂ {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) :
    (RamanujanSelberg.infinitePlaceEmbedding (n := n) w e (RamanujanSelberg.blockScalarDiagonal n x) : RamanujanSelberg.G F n) = RamanujanSelberg.blockScalarDiagonal n (uI w e x) := emb_scalar₂ _ x

theorem jFin_scalar₃ (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) :
    (RamanujanSelberg.finitePlaceEmbedding (n := n) v (RamanujanSelberg.blockScalarDiagonal n x) : RamanujanSelberg.G F n) = RamanujanSelberg.blockScalarDiagonal n (uF v x) :=
  emb_scalar₂ _ x

def IsCentralCharacterOf (π : AutomorphicRepresentation.Rep F n) (χ : (RamanujanSelberg.Ad F)ˣ →* Circle) : Prop :=
  ∀ φ ∈ π.V, ∀ z g, φ (g * RamanujanSelberg.blockScalarDiagonal n z) = (χ z : ℂ) * φ g

theorem cc_exists (hfl : AutomorphicRepresentation.FormLink) {π : AutomorphicRepresentation.Rep F n} (hc : π.Cuspidal) (hu : π.Unitary) :
    ∃ χ, ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ ∧ IsCentralCharacterOf π χ := by
  obtain ⟨hcf, -, f, hfV, hf0, -⟩ := (hfl F).1 n π hc hu
  obtain ⟨g0, h0⟩ : ∃ g0, f g0 ≠ 0 := by by_contra hne; exact hf0 (funext fun g => not_not.1 (not_exists.1 hne g))
  choose c hc1 hc2 using hu
  have hc' : ∀ φ ∈ π.V, ∀ z g, φ (g * RamanujanSelberg.blockScalarDiagonal n z) = c z * φ g := by
    intro φ hφ z g
    have e := hc2 z φ hφ
    rw [hc.2.1, Submodule.mem_bot, sub_eq_zero] at e
    exact congrFun e g
  have hcz : ∀ z, c z = f (g0 * RamanujanSelberg.blockScalarDiagonal n z) / f g0 := fun z => by
    rw [hc' f hfV, mul_div_cancel_right₀ _ h0]
  have m1 : c 1 = 1 := by rw [hcz, diagonalUnit_one₃, mul_one, div_self h0]
  have mm : ∀ x y, c (x * y) = c x * c y := fun x y => by
    refine mul_right_cancel₀ h0 ?_
    rw [← hc' f hfV, diagonalUnit_mul₄, ← mul_assoc, hc' f hfV, hc' f hfV]
    ring
  let χ : (RamanujanSelberg.Ad F)ˣ →* Circle :=
    { toFun := fun z => ⟨c z, mem_sphere_zero_iff_norm.2 (hc1 z)⟩
      map_one' := Subtype.ext m1
      map_mul' := fun x y => Subtype.ext (mm x y) }
  refine ⟨χ, ⟨?_, fun y => Subtype.ext ?_⟩, hc'⟩
  · refine Continuous.subtype_mk ?_ _
    show Continuous c
    rw [show c = fun z => f (g0 * RamanujanSelberg.blockScalarDiagonal n z) / f g0 from funext hcz]
    exact ((hcf f hfV hf0).cont.comp (continuous_const.mul continuous_diagonalUnit)).div_const _
  · show c _ = 1
    rw [hcz, ← scalarMatrix_mul_comm₆]
    have e := (hcf f hfV hf0).inv (RamanujanSelberg.blockScalarDiagonal n y) g0
    rw [map_diagonalUnit] at e
    exact (congrArg (fun t => t / f g0) e).trans (div_self h0)

theorem det_fin {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {π : AutomorphicRepresentation.Rep F n} (hc : π.Cuspidal)
    {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (hχ : IsCentralCharacterOf π χ) {ψ : AutomorphicRepresentation.Fam F n} (hr : π.RecFin r ψ) (v : RamanujanSelberg.Pl F)
    (w : (LocalCorrespondence.lf v).W) : ((ψ.fin v).ρ w).det = (χ (uF v (a (LocalCorrespondence.lf v) w)) : ℂ) := by
  obtain ⟨σ, ⟨T, ⟨y0, hy0⟩, hT⟩, hiso⟩ := hr v
  rw [← iso_det hiso]
  have hW := hc.2.1
  have hT' : ∀ g y, T (σ.π g y) = AutomorphicRepresentation.rt (RamanujanSelberg.finitePlaceEmbedding v g) (T y) := fun g y => by
    have e := (hT y).2 g
    rwa [hW, Submodule.mem_bot, sub_eq_zero] at e
  have inj : ∀ y, T y = 0 → y = 0 := by
    let K : Subrepresentation σ.π := ⟨LinearMap.ker T, fun g {y} hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      rw [hT', hy]
      rfl⟩
    have := σ.irr
    rcases IsSimpleOrder.eq_bot_or_eq_top K with e | e
    · intro y hy
      have h1 : y ∈ K.toSubmodule := hy
      rw [e] at h1
      exact (Submodule.mem_bot ℂ).1 h1
    · refine absurd ?_ hy0
      have h1 : y0 ∈ K.toSubmodule := by rw [e]; exact Submodule.mem_top
      rw [show T y0 = 0 from h1]
      exact Submodule.zero_mem _
  have uFm : ∀ x y, uF v (x * y) = uF v x * uF v y := fun x y => by
    rw [uF, uF, uF, ← map_mul, ← map_mul, ← diagonalUnit_mul₄]
  let ω : (LocalCorrespondence.lf v).Kˣ →* ℂˣ :=
    (Circle.toUnits.comp χ).comp (MonoidHom.mk' (fun x => uF v x) uFm)
  have hσ : σ.IsCentralCharacter ω := by
    intro z y
    refine sub_eq_zero.1 (inj _ ?_)
    rw [map_sub, map_smul, sub_eq_zero, hT']
    funext g
    show T y (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n z)) = _
    erw [jFin_scalar₃, hχ _ (hT y).1]
    rfl
  rw [hL.2.2.cc _ _ σ ω hσ w]
  rfl

theorem apply_mul_dia_of_mem_prin {𝕜 : Type} [RCLike 𝕜] {ch : Fin n → 𝕜 → ℂ} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ ArchimedeanLanglandsParameter.principalSeries ch)
    (x : 𝕜ˣ) (g : GL (Fin n) 𝕜) : f (g * RamanujanSelberg.blockScalarDiagonal n x) = (∏ i, ch i (x : 𝕜)) * f g := by
  have hS : ∑ a : Fin n, (((n : ℂ) - 1) / 2 - (a.val : ℂ)) = 0 := by
    have h : ∑ a : Fin n, (((n : ℂ) - 1) / 2 - (a.val : ℂ)) = ∑ a : Fin n, -(((n : ℂ) - 1) / 2 - (a.val : ℂ)) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun a => ?_
      rw [Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Finset.sum_neg_distrib] at h
    linear_combination h / 2
  have hx : ((‖(x : 𝕜)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 x.ne_zero)
  rw [← scalarMatrix_mul_comm₆, hf.2.2 (RamanujanSelberg.blockScalarDiagonal n x) g (fun i j hij => by
    rw [scalarMatrix_val]
    simp [Matrix.one_apply, ne_of_gt (show j < i from hij)])]
  congr 1
  have e : ∀ a : Fin n, (RamanujanSelberg.blockScalarDiagonal n x : GL (Fin n) 𝕜).val a a = (x : 𝕜) := fun a => by rw [scalarMatrix_val]; simp
  simp only [e]
  rw [Finset.prod_mul_distrib]
  simp only [Complex.cpow_def_of_ne_zero hx]
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Finset.mul_sum, hS]
  simp

theorem realCharacter_map_mul (e : ℕ) (u : ℂ) (x y : ℝ) : ArchimedeanLanglandsParameter.realQuasiCharacter e u (x * y) = ArchimedeanLanglandsParameter.realQuasiCharacter e u x * ArchimedeanLanglandsParameter.realQuasiCharacter e u y := by
  simp only [ArchimedeanLanglandsParameter.realQuasiCharacter, sign_mul, SignType.coe_mul, abs_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (abs_nonneg x) (abs_nonneg y), mul_pow]
  ring

theorem complexCharacter_map_mul (l : ℤ) (u : ℂ) (x y : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u (x * y) = ArchimedeanLanglandsParameter.complexQuasiCharacter l u x * ArchimedeanLanglandsParameter.complexQuasiCharacter l u y := by
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg x) (norm_nonneg y), mul_div_mul_comm, mul_zpow]
  ring

theorem det_real {π : AutomorphicRepresentation.Rep F n} (hc : π.Cuspidal) {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (hχ : IsCentralCharacterOf π χ)
    {τ : F →+* ℂ} (E : (InfinitePlace.mk τ).Completion ≃+* ℝ) {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}
    (h : π.RecAt τ a) : ∃ P, HasRealParameter₂ a P ∧ (P.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = n ∧
      ∀ x : ℝˣ, (χ (uI _ E x) : ℂ) = RealUnitsCharacter (detReal P) (x : ℝ) := by
  obtain ⟨b, l, u, e, x', hd, hR⟩ := recR_standard_module_data (h.1 E)
  obtain ⟨hn, hp⟩ := real_param hd
  refine ⟨_, isR_sum_pr_of_isRealStandardData hd, hn, fun x => ?_⟩
  refine central π hc.2.1 (RamanujanSelberg.infinitePlaceEmbedding _ E) (fun φ hφ => ((aut_smooth (π.aut φ hφ) _).1 E))
    (fun z => (χ (uI _ E z) : ℂ)) (fun φ hφ z g => by rw [jInf_scalar₂, hχ φ hφ])
    (fun z => RealUnitsCharacter (detReal (∑ i, pr l u e i)) (z : ℝ))
    (fun y z => by
      simp only [Units.val_mul]
      rw [← hp _ (mul_ne_zero y.ne_zero z.ne_zero), ← hp _ y.ne_zero, ← hp _ z.ne_zero, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => realCharacter_map_mul _ _ _ _)
    ((detReal (∑ i, pr l u e i)).2) (fun t => ?_) (fun f hf z g => ?_) hR x
  · have h0 := Real.exp_pos t
    simp only [RealUnitsCharacter, ex, Units.val_mk0, RCLike.ofReal_real_eq_id, id, abs_of_pos h0]
    erw [if_neg (not_lt.2 h0.le)]
    rw [one_mul, Complex.cpow_def_of_ne_zero (by exact_mod_cast h0.ne'), ← Complex.ofReal_log h0.le, Real.log_exp]
  · rw [apply_mul_dia_of_mem_prin hf.1, hp _ z.ne_zero]

theorem det_complex {π : AutomorphicRepresentation.Rep F n} (hc : π.Cuspidal) {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (hχ : IsCentralCharacterOf π χ)
    {τ : F →+* ℂ} (E : (InfinitePlace.mk τ).Completion ≃+* ℂ) (cE : Continuous E)
    (hE : ∀ y : F, E (algebraMap F _ y) = τ y) {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} (h : π.RecAt τ a)
    {P : ComplexParameter₅} (hP : HasComplexParameter₂ a P) (x : ℂˣ) : (χ (uI _ E x) : ℂ) = ArchimedeanLanglandsParameter.complexQuasiCharacter (detComplex P).1 (detComplex P).2 (x : ℂ) := by
  obtain ⟨b, l, u, hW, hR⟩ := h.2 E cE hE
  obtain rfl := has_unique (has_of_isC hP) (has_of_wt hW)
  have hp : ∀ z : ℂ, z ≠ 0 → ∏ i, ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i) z =
      ArchimedeanLanglandsParameter.complexQuasiCharacter (detComplex (Finset.univ.val.map fun i => (l i, u i))).1
        (detComplex (Finset.univ.val.map fun i => (l i, u i))).2 z := fun z hz => by
    rw [show detComplex (Finset.univ.val.map fun i => (l i, u i)) = ∑ i, (l i, u i) from rfl]
    exact prod_complexCharacter₃ Finset.univ (fun i => (l i, u i)) hz
  refine central π hc.2.1 (RamanujanSelberg.infinitePlaceEmbedding _ E) (fun φ hφ => ((aut_smooth (π.aut φ hφ) _).2 E cE))
    (fun z => (χ (uI _ E z) : ℂ)) (fun φ hφ z g => by rw [jInf_scalar₂, hχ φ hφ])
    (fun z => ArchimedeanLanglandsParameter.complexQuasiCharacter (detComplex (Finset.univ.val.map fun i => (l i, u i))).1
        (detComplex (Finset.univ.val.map fun i => (l i, u i))).2 (z : ℂ))
    (fun y z => complexCharacter_map_mul _ _ _ _)
    (2 * (detComplex (Finset.univ.val.map fun i => (l i, u i))).2) (fun t => ?_) (fun f hf z g => ?_) hR x
  · have h0 := Real.exp_pos t
    simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, ex, Units.val_mk0]
    rw [show (RCLike.ofReal (Real.exp t) : ℂ) = ((Real.exp t : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h0, div_self (by exact_mod_cast h0.ne'), _root_.one_zpow, one_mul,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast h0.ne'), ← Complex.ofReal_log h0.le, Real.log_exp]
  · rw [apply_mul_dia_of_mem_prin hf, hp _ z.ne_zero]

end ArtinGaloisProofs.e_comp
