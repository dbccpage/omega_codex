import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.ArchimedeanFunctionalEquation
section
open NumberField Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp)
section arch
variable {𝕜 : Type} [RCLike 𝕜]
def dk (𝕜 : Type) [RCLike 𝕜] : ℝ := Module.finrank ℝ 𝕜
def d1 (x : 𝕜) : GL (Fin 2) 𝕜 := toGL !![x, 0; 0, 1]
def hG (g : GL (Fin 2) 𝕜) : ℝ := 1 + ∑ i, ∑ j, (‖g.val i j‖ + ‖(g⁻¹).val i j‖)
variable [MeasureSpace 𝕜]
def Zk (F μ : 𝕜 → ℂ) (s : ℂ) : ℂ := ∫ x : 𝕜, F x * μ x * (‖x‖ : ℂ) ^ (dk 𝕜 * (s - 1 / 2) - dk 𝕜)
structure LocW (ω : 𝕜ˣ →* ℂˣ) (α : ℝ) (𝒲 : Set (GL (Fin 2) 𝕜 → ℂ)) : Prop where
  rt : ∀ W ∈ 𝒲, ∀ g, SymplecticTransfer.rt g W ∈ 𝒲
  cont : ∀ W ∈ 𝒲, Continuous W
  wh : ∀ W ∈ 𝒲, ∀ (x : 𝕜) g, W (toGL !![1, x; 0, 1] * g) = cexp (2 * Real.pi * I * (dk 𝕜 * RCLike.re x : ℝ)) * W g
  cen : ∀ W ∈ 𝒲, ∀ z g, W (Matrix.GeneralLinearGroup.scalar _ z * g) = ω z * W g
  ne : ∃ W ∈ 𝒲, W 1 ≠ 0
  bd : ∀ W ∈ 𝒲, ∃ A : ℕ, ∀ N : ℕ, ∃ (C : ℝ) (B : ℕ), ∀ (x : 𝕜) g, x ≠ 0 →
    ‖W (d1 x * g)‖ * ‖x‖ ^ A * (1 + ‖x‖) ^ N ≤ C * hG g ^ B
  int : ∀ W ∈ 𝒲, ∀ σ : ℝ, α < σ → Integrable fun x : 𝕜 => ‖W (d1 x)‖ * ‖x‖ ^ (dk 𝕜 * (σ - 1 / 2) - dk 𝕜)
def FEk (α : ℝ) (𝒲 : Set (GL (Fin 2) 𝕜 → ℂ)) (μ μ' : 𝕜 → ℂ) (g : ℂ → ℂ) : Prop := ∀ W ∈ 𝒲, ∀ s : ℂ, α < s.re → s.re < 1 - α →
  Zk (fun x => W (SymplecticTransfer.Jn 2 𝕜 * d1 x⁻¹)) μ' (1 - s) = μ (-1) * g s * Zk (fun x => W (d1 x)) μ s
end arch
def gR (e : ℕ) (u s : ℂ) : ℂ := I ^ (e % 2) * RankinSelbergTheory.iR e (s + u) / RankinSelbergTheory.iR e (1 - s - u)
def gC (l : ℤ) (u s : ℂ) : ℂ := I ^ l.natAbs * RankinSelbergTheory.iC l (s + u) / RankinSelbergTheory.iC l (1 - s - u)
def PSC : Prop := ∀ (l₁ l₂ : ℤ) (u₁ u₂ : ℂ) (α : ℝ) (ω : ℂˣ →* ℂˣ), |u₁.re| ≤ α → |u₂.re| ≤ α → α < 1 / 2 →
  (∀ z, (ω z : ℂ) = chC (l₁ + l₂) (u₁ + u₂) z) → ∃ 𝒲, LocW ω α 𝒲 ∧ ∀ (l : ℤ) (t : ℝ),
    FEk α 𝒲 (chC l (t * I)) (chC (-l) (-(t * I))) fun s => gC (l₁ + l) (u₁ + t * I) s * gC (l₂ + l) (u₂ + t * I) s
def DSR : Prop := ∀ (l : ℤ) (r : ℝ) (ω : ℝˣ →* ℂˣ), (∀ x, (ω x : ℂ) = chR (l.natAbs + 1) (2 * r * I) x) →
  ∃ (𝒲 : _) (c : ℂ), c ≠ 0 ∧ LocW ω 0 𝒲 ∧ ∀ (e : ℕ) (t : ℝ),
    FEk 0 𝒲 (chR e (t * I)) (chR e (-(t * I))) fun s => c * gC l ((r + t) * I) s
section
variable {k : Fld} [NumberField k]
def AtInf (μ : Hecke k) (e : RP k → ℕ) (t : RP k → ℝ) (l : CP k → ℤ) (r : CP k → ℝ) : Prop :=
  (∀ w x, (μ.re w x : ℂ) = chR (e w) (t w * I) x) ∧ ∀ w x, (μ.co w x : ℂ) = chC (l w) (r w * I) x
def Nice2 {S : Finset (AutomorphicTensorProduct.Pl k)} (φ : CD S 2) (α x₀ : ℝ) (γR : RP k → ℕ → ℝ → ℂ → ℂ) (γC : CP k → ℤ → ℝ → ℂ → ℂ) : Prop :=
  ∃ (c : ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ), ∀ (μ : Hecke k) e t l r, UH μ → (∀ u ∈ S, μ.Unr u) → AtInf μ e t l r →
  ∃ E Ed : ℂ → ℂ, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧ ∀ P Pd ε, φ.LE μ.cusp P Pd ε →
    (∀ s : ℂ, x₀ ≤ s.re →
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E s) ∧
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (Ed s)) ∧
    ∀ s : ℂ, α < s.re → s.re < 1 - α → E s = c * (∏ u ∈ S, ((μ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u) *
      (∏ w, γR w (e w) (t w) s) * (∏ w, γC w (l w) (r w) s) *
      (∏ᶠ v : {v // v ∉ S}, ((φ.D v).map fun a => ε v a s).prod) * Ed (1 - s)
end
def CPS2 : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) (φ : CD S 2) (ω : Hecke k) (α x₀ : ℝ)
  (𝒲R : RP k → Set (GL (Fin 2) ℝ → ℂ)) (𝒲C : CP k → Set (GL (Fin 2) ℂ → ℂ)) γR γC, S.Nonempty → 0 ≤ α → α < 1 / 2 → UH ω →
  (∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v) →
  (∀ w, LocW (ω.re w) α (𝒲R w) ∧ ∀ e (t : ℝ), FEk α (𝒲R w) (chR e (t * I)) (chR e (-(t * I))) (γR w e t)) →
  (∀ w, LocW (ω.co w) α (𝒲C w) ∧ ∀ l (t : ℝ), FEk α (𝒲C w) (chC l (t * I)) (chC (-l) (-(t * I))) (γC w l t)) →
  Nice2 φ α x₀ γR γC → ∃ A : Isob k, rank A = 2 ∧ ∀ v ∉ S, isobaricSupport A v = (φ.D v).bind supp ∧ (UnrS (φ.D v) → SphI A v)
def TateG : Prop := ∀ (k : Fld) [NumberField k] (χ : Hecke k), UH χ → (∃ e t l r, AtInf χ e t l r) ∧
  ∀ e t l r a b, AtInf χ e t l r → RankinSelbergTheory.Gam χ.cusp (Hecke.one k).cusp a b → ∀ s : ℂ, 0 < s.re → s.re < 1 →
    a s = b s * (∏ w, gR (e w) (t w * I) s) * ∏ w, gC (l w) (r w * I) s
def Mul22 : Prop := ∀ (k : Fld) [NumberField k] (ρ π : Cusp k (Fin 2)) (χ : Cusp k (Fin 1)) e u₁ u₂ a b a₁ b₁,
  ρ.Unitary → π.Unitary → χ.Unitary → (∀ t, ¬ RankinSelbergTheory.Du ρ π t) → RankinSelbergTheory.MaassInf π e u₁ u₂ → |(u₁ - u₂).re| < 1 →
  RankinSelbergTheory.SgnInf χ (fun _ => e) → RankinSelbergTheory.Gam ρ π a b → RankinSelbergTheory.Gam ρ χ a₁ b₁ →
  ∀ s, a s * (b₁ (s + u₁) * b₁ (s + u₂)) = b s * (a₁ (s + u₁) * a₁ (s + u₂))
def QuadraticExtensionWithCharacter (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] s σ η, CycExt k k' 2 s σ η → Prop) : Prop :=
  ∀ (k k' : Fld) [NumberField k] [NumberField k'] s σ η (C : CycExt k k' 2 s σ η), IsTotallyComplex k' → P k k' s σ η C
def AI2 : Prop := QuadraticExtensionWithCharacter fun _ k' _ _ _ _ _ C => ∀ b : CF k', b.rk = 1 → b.f.Unitary → HasAutomorphicInduction C.le {b}
def BC2 : Prop := QuadraticExtensionWithCharacter fun k _ _ _ _ _ _ C => ∀ (π : Cusp k (Fin 2)) (e : ℕ) (u₁ u₂ : ℂ), π.Unitary → RankinSelbergTheory.MaassInf π e u₁ u₂ →
  |(u₁ - u₂).re| < 1 → (∀ v, ¬ SplitIn C.le v → (π.loc v).Sph) → HasBaseChange C.le {cf π two_pos}
def Arch2 : Prop := QuadraticExtensionWithCharacter fun k k' _ _ _ _ _ C => Fintype.card (InfinitePlace k) = 1 →
  ∀ (π : Cusp k (Fin 2)) (π' : Cusp k' (Fin 2)) (e : ℕ) (u₁ u₂ : ℂ), π.Unitary → π'.Unitary → RankinSelbergTheory.MaassInf π e u₁ u₂ →
  |(u₁ - u₂).re| < 1 → WBC C.le {cf π two_pos} {cf π' two_pos} →
  (u₁ + u₂).re = 0 ∧ (RankinSelbergTheory.MaassInf π' 0 u₁ u₂ ∨ RankinSelbergTheory.MaassInf π' 0 u₂ u₁)
end BaseChangeAndInduction
end
end
section
open MeasureTheory Complex Filter Set
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
noncomputable section
namespace BaseChangeAndInduction.Pc
theorem det_mul (t : ℂ) : LinearMap.det (LinearMap.mulLeft ℝ t) = ‖t‖ ^ 2 := by
  have : LinearMap.mulLeft ℝ t = Algebra.lmul ℝ ℂ t := rfl
  rw [this, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
theorem map_mul_vol {t : ℂ} (ht : t ≠ 0) :
    Measure.map (fun b : ℂ => t * b) volume = ENNReal.ofReal (‖t‖ ^ 2)⁻¹ • (volume : Measure ℂ) := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) (f := LinearMap.mulLeft ℝ t)
    (by rw [det_mul]; positivity)
  rw [det_mul] at h
  rw [abs_of_pos (by positivity)] at h
  exact h
theorem emb_mul {t : ℂ} (ht : t ≠ 0) : MeasurableEmbedding fun b : ℂ => t * b :=
  (Homeomorph.mulLeft₀ t ht).measurableEmbedding
theorem int_scale {t : ℂ} (ht : t ≠ 0) (F : ℂ → ℂ) : ∫ b, F (t * b) = ((‖t‖ ^ 2)⁻¹ : ℝ) * ∫ b, F b := by
  have := (emb_mul ht).integral_map (μ := volume) F
  rw [map_mul_vol ht, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at this
  rw [← this]; simp
theorem int_scale_r {t : ℂ} (ht : t ≠ 0) (F : ℂ → ℝ) : ∫ b, F (t * b) = (‖t‖ ^ 2)⁻¹ * ∫ b, F b := by
  have := (emb_mul ht).integral_map (μ := volume) F
  rw [map_mul_vol ht, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at this
  rw [← this]; simp
theorem integrable_scale {t : ℂ} (ht : t ≠ 0) {F : ℂ → ℂ} : Integrable (fun b => F (t * b)) ↔ Integrable F := by
  have := (emb_mul ht).integrable_map_iff (μ := volume) (g := F)
  rw [map_mul_vol ht, integrable_smul_measure (by simpa using ht) (by simp)] at this
  exact this.symm
theorem ae_ne0 : ∀ᵐ z : ℂ, z ≠ 0 := by
  simp [ae_iff, measure_singleton]
theorem int_inv (h : ℂ → ℂ) : ∫ y, ((‖y‖ ^ 4)⁻¹ : ℝ) * h y⁻¹ = ∫ y, h y := by
  have hs : MeasurableSet ({0}ᶜ : Set ℂ) := (measurableSet_singleton 0).compl
  have key := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ) hs (f := fun z : ℂ => z⁻¹)
    (f' := fun z => ((ContinuousLinearMap.mul ℂ ℂ (-(z ^ 2)⁻¹))).restrictScalars ℝ) (fun z hz => by
      have := (hasDerivAt_inv (show z ≠ 0 by simpa using hz)).hasFDerivAt.restrictScalars ℝ
      refine HasFDerivAt.hasFDerivWithinAt ?_
      convert this using 1
      ext v; simp [mul_comm]) (fun a _ b _ e => inv_injective e) h
  have im : (fun z : ℂ => z⁻¹) '' {0}ᶜ = {0}ᶜ := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hz; exact ⟨z⁻¹, by simpa using hz, by simp⟩
  rw [im, Measure.restrict_eq_self_of_ae_mem (s := ({0}ᶜ : Set ℂ)) ae_ne0] at key
  rw [key]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e : ((ContinuousLinearMap.restrictScalars ℝ ((ContinuousLinearMap.mul ℂ ℂ) (-(y ^ 2)⁻¹))).det)
      = ‖-(y ^ 2)⁻¹‖ ^ 2 := by
    rw [← det_mul]; rfl
  simp only [e, norm_neg, norm_inv, norm_pow, real_smul]
  rw [abs_of_nonneg (by positivity)]
  congr 2
  field_simp
theorem wint {a b : ℝ} (ha : -2 < a) (hb : a - b < -2) :
    Integrable fun y : ℂ => ‖y‖ ^ a * (1 + ‖y‖) ^ (-b) := by
  refine (integrable_fun_norm_addHaar volume (f := fun r : ℝ => r ^ a * (1 + r) ^ (-b))).2 ?_
  simp only [Complex.finrank_real_complex, smul_eq_mul]
  have hb0 : 0 < b := by linarith
  have hm : Measurable fun r : ℝ => r ^ (2 - 1) * (r ^ a * (1 + r) ^ (-b)) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun r : ℝ => r ^ (1 + a)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine Integrable.mono' h1 hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_))
    have r0 : 0 < r := hr.1
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_add r0, Real.rpow_one]
    have : (1 + r) ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have p : 0 ≤ r * r ^ a := by positivity
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left this p
  · have h1 : IntegrableOn (fun r : ℝ => r ^ (1 + a - b)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine Integrable.mono' h1 hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_))
    have r0 : 0 < r := lt_trans one_pos hr
    rw [Real.norm_of_nonneg (by positivity), sub_eq_add_neg, Real.rpow_add r0, Real.rpow_add r0, Real.rpow_one]
    have : (1 + r) ^ (-b) ≤ r ^ (-b) := Real.rpow_le_rpow_of_nonpos r0 (by linarith) (by linarith)
    have p : 0 ≤ r * r ^ a := by positivity
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left this p
theorem dec_le {x C : ℝ} (hx : 0 ≤ x) {M : ℕ} {f : ℝ} (h : f * (1 + x) ^ M ≤ C) : f ≤ C * (1 + x) ^ (-(M : ℝ)) := by
  have p : 0 < (1 + x) ^ M := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ p]
  exact h
theorem int_dec {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume) {M : ℕ} {C : ℝ} (hC : ∀ z, ‖f z‖ * (1 + ‖z‖) ^ M ≤ C)
    (k : ℤ) {v : ℂ} (h1 : -1 < v.re) (h2 : 2 * v.re - M < -2) : Integrable fun z => f z * chC k v z := by
  have w := (wint (a := 2 * v.re) (b := M) (by linarith) h2).const_mul C
  refine Integrable.mono' w (hf.mul (LocalHarmonicAnalysis.Lr.Z.measurable_chC₂ k v).aestronglyMeasurable) ?_
  filter_upwards [ae_ne0] with z hz
  rw [norm_mul, LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ hz]
  have := mul_le_mul_of_nonneg_right (dec_le (norm_nonneg z) (hC z)) (by positivity : 0 ≤ ‖z‖ ^ (2 * v.re))
  linarith
theorem shear {K : ℂ × ℂ → ℂ} (hm : Measurable K) (hK : Integrable K (volume.prod volume)) :
    Integrable (fun p : ℂ × ℂ => K (p.1, p.2 * p.1) * ((‖p.1‖ ^ 2 : ℝ) : ℂ)) (volume.prod volume) ∧
      ∫ p : ℂ × ℂ, K (p.1, p.2 * p.1) * ((‖p.1‖ ^ 2 : ℝ) : ℂ) ∂(volume.prod volume) = ∫ p, K p ∂(volume.prod volume) := by
  have m2 : Measurable fun p : ℂ × ℂ => K (p.1, p.2 * p.1) * ((‖p.1‖ ^ 2 : ℝ) : ℂ) := by
    refine (hm.comp ?_).mul ?_ <;> fun_prop
  have sc : ∀ b : ℂ, b ≠ 0 → ∀ F : ℂ → ℂ, ∫ t, F (t * b) * ((‖b‖ ^ 2 : ℝ) : ℂ) = ∫ a, F a := by
    intro b hb F
    simp only [mul_comm _ b]
    rw [integral_mul_const, int_scale hb]
    have : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by simpa using hb
    push_cast; field_simp
  have i2 : Integrable (fun p : ℂ × ℂ => K (p.1, p.2 * p.1) * ((‖p.1‖ ^ 2 : ℝ) : ℂ)) (volume.prod volume) := by
    refine (integrable_prod_iff m2.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hK.prod_right_ae, ae_ne0] with b h hb
      simp only [mul_comm _ b]
      exact ((integrable_scale hb).2 h).mul_const _
    · refine (hK.norm.integral_prod_left).congr ?_
      filter_upwards [ae_ne0] with b hb
      have := sc b hb fun a => ((‖K (b, a)‖ : ℝ) : ℂ)
      simp only [norm_mul, Complex.norm_real, norm_pow, norm_norm]
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← this]
      congr 1; ext t; push_cast; ring
  refine ⟨i2, ?_⟩
  rw [integral_prod _ i2, integral_prod _ hK]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0] with b hb
  exact sc b hb fun a => K (b, a)
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
noncomputable section
namespace BaseChangeAndInduction.Pc
def psi (z : ℂ) : ℂ := cexp (2 * Real.pi * I * ((2 * z.re : ℝ) : ℂ))
theorem psi_cont : Continuous psi := by unfold psi; fun_prop
@[simp] theorem norm_psi (z : ℂ) : ‖psi z‖ = 1 := by
  have : (2 * Real.pi * I * ((2 * z.re : ℝ) : ℂ)) = ((2 * Real.pi * (2 * z.re) : ℝ) : ℂ) * I := by push_cast; ring
  rw [psi, this, Complex.norm_exp_ofReal_mul_I]
theorem psi_add (a b : ℂ) : psi (a + b) = psi a * psi b := by
  simp only [psi, add_re, ← Complex.exp_add]; congr 1; push_cast; ring
theorem psi_zero : psi 0 = 1 := by simp [psi]
theorem psi_neg (a : ℂ) : psi (-a) = (psi a)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← psi_add]; simp [psi_zero])
def FT (f : ℂ → ℂ) (y : ℂ) : ℂ := ∫ z, f z * psi (z * y)
def TT (l : ℤ) (w : ℂ) (f : ℂ → ℂ) : ℂ := ∫ z, f z * chC l (w - 1) z
structure TC (f : ℂ → ℂ) : Prop where
  ms : Measurable f
  dec : ∃ C : ℝ, ∀ z, ‖f z‖ * (1 + ‖z‖) ^ 3 ≤ C
theorem TC.int {f} (h : TC f) : Integrable f := by
  obtain ⟨C, hC⟩ := h.dec
  have := int_dec h.ms.aestronglyMeasurable hC 0 (v := 0) (by simp) (by simp; norm_num)
  refine this.congr ?_
  filter_upwards [ae_ne0] with z hz
  simp [chC]
theorem TC.tt {f} (h : TC f) (l : ℤ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) : Integrable fun z => f z * chC l (w - 1) z := by
  obtain ⟨C, hC⟩ := h.dec
  exact int_dec h.ms.aestronglyMeasurable hC l (by simpa using h0) (by simp; linarith)
theorem TC.tt' {f} (h : TC f) (l : ℤ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) : Integrable fun z => f z * chC l (-w) z := by
  have := h.tt l (w := 1 - w) (by simpa using h1) (by simpa using h0)
  simpa using this
theorem ch_mul (k v a b) : chC k v (a * b) = chC k v a * chC k v b := (complexCharHom k v).map_mul a b
theorem om_comp_eq_mul_closed_quotient {b : ℂ} (hb : b ≠ 0) (l : ℤ) (w : ℂ) :
    chC (-l) (-w) b * chC l (w - 1) b * ((‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by
  rw [chC_mul _ _ _ _ hb]
  simp only [neg_add_cancel, show -w + (w - 1) = -1 by ring, chC, zpow_zero, one_mul]
  have : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by simpa using hb
  rw [show (2 * (-1) : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, cpow_intCast]
  push_cast; field_simp
theorem tt_mul {f G : ℂ → ℂ} (hf : TC f) (hG : TC G) (l : ℤ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    TT l w f * TT (-l) (1 - w) G = ∫ t, chC l (w - 1) t * ∫ b, f (t * b) * G b := by
  set χ := chC l (w - 1)
  set χ' := chC (-l) (-w)
  have e1 : TT (-l) (1 - w) G = ∫ z, G z * χ' z := by simp [TT, χ']
  have K := ((hG.tt' (-l) h0 h1)).mul_prod (hf.tt l h0 h1)
  have mχ := LocalHarmonicAnalysis.Lr.Z.measurable_chC₂ l (w - 1)
  have mχ' := LocalHarmonicAnalysis.Lr.Z.measurable_chC₂ (-l) (-w)
  have mK : Measurable fun p : ℂ × ℂ => (G p.1 * χ' p.1) * (f p.2 * χ p.2) :=
    ((hG.ms.comp measurable_fst).mul (mχ'.comp measurable_fst)).mul
      ((hf.ms.comp measurable_snd).mul (mχ.comp measurable_snd))
  obtain ⟨i2, e2⟩ := shear mK K
  have sw := integral_integral_swap (f := fun b t : ℂ => (G b * χ' b) * (f (t * b) * χ (t * b)) * ((‖b‖ ^ 2 : ℝ) : ℂ)) i2
  rw [integral_prod _ i2] at e2
  rw [e1, TT, mul_comm, ← integral_prod_mul (f := fun z => G z * χ' z) (g := fun z => f z * χ z), ← e2]
  simp only at sw ⊢
  rw [sw]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0] with b hb
  simp only [χ, ch_mul]
  have := om_comp_eq_mul_closed_quotient hb l w
  simp only [χ'] 
  linear_combination (G b * f (t * b) * chC l (w - 1) t) * this
theorem mult_formula {f g : ℂ → ℂ} (hf : Integrable f) (hg : Integrable g) {t : ℂ} (ht : t ≠ 0) :
    ∫ b, f (t * b) * FT g b = ∫ b, g (t * b) * FT f b := by
  have f1 : Integrable fun b => f (t * b) := (integrable_scale ht).2 hf
  have I0 := f1.mul_prod hg
  have pc : Continuous fun p : ℂ × ℂ => psi (p.2 * p.1) := psi_cont.comp (by fun_prop)
  have I1 : Integrable (fun p : ℂ × ℂ => f (t * p.1) * g p.2 * psi (p.2 * p.1)) (volume.prod volume) :=
    I0.mul_bdd (c := 1) pc.aestronglyMeasurable (.of_forall fun p => by simp)
  calc ∫ b, f (t * b) * FT g b = ∫ b, ∫ c, f (t * b) * g c * psi (c * b) := by
        refine integral_congr_ae (.of_forall fun b => ?_)
        simp only [FT, ← integral_const_mul, mul_assoc]
    _ = ∫ c, ∫ b, f (t * b) * g c * psi (c * b) := integral_integral_swap I1
    _ = ∫ c, g c * (((‖t‖ ^ 2)⁻¹ : ℝ) * FT f (c / t)) := by
        refine integral_congr_ae (.of_forall fun c => ?_)
        have := int_scale ht fun b => f b * psi (b * (c / t))
        have e : ∀ b, t * b * (c / t) = c * b := fun b => by field_simp
        simp only [e] at this
        have e3 : FT f (c / t) = ∫ b, f b * psi (b * (c / t)) := rfl
        beta_reduce
        rw [e3, ← this, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun b => ?_)
        simp only; ring
    _ = ∫ b, g (t * b) * FT f b := by
        have := int_scale ht fun c => g c * FT f (c / t)
        have e : ∀ b, t * b / t = b := fun b => by field_simp
        simp only [e] at this
        rw [this, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun c => ?_)
        simp only; ring
theorem tate_swap {f g : ℂ → ℂ} (hf : TC f) (hg : TC g) (hf' : TC (FT f)) (hg' : TC (FT g)) (l : ℤ) {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re < 1) : TT l w f * TT (-l) (1 - w) (FT g) = TT l w g * TT (-l) (1 - w) (FT f) := by
  rw [tt_mul hf hg' l h0 h1, tt_mul hg hf' l h0 h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0] with t ht
  rw [mult_formula hf.int hg.int ht]
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set MvPolynomial
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z RankinSelbergTheory.E1
open scoped Real
noncomputable section
namespace BaseChangeAndInduction.Pc
theorem tateC' (k : ℤ) {v : ℂ} (hv : -1 < v.re) :
    ∫ z : ℂ, cexp (-π * (‖z‖ : ℂ) ^ 2) * chC k v z = if k = 0 then π * Gammaℝ (2 * v + 2) else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      (g := fun p : ℝ × ℝ => ((p.1 : ℂ) ^ (2 * v + 2 - 1) * cexp (-π * (p.1 : ℂ) ^ 2)) * cexp (k * I * p.2)),
    setIntegral_prod_mul (fun r : ℝ => (r : ℂ) ^ (2 * v + 2 - 1) * cexp (-π * (r : ℂ) ^ 2)) fun θ : ℝ => cexp (k * I * θ),
    rad (by simp; linarith), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  · split_ifs with h
    · simp [h]; ring
    · rw [integral_exp_mul_complex (by simpa using h)]
      have : cexp (k * I * (π : ℝ)) = cexp (k * I * (-π : ℝ)) := by
        rw [exp_eq_exp_iff_exists_int]; exact ⟨k, by push_cast; ring⟩
      rw [this]; simp
  · rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    have r0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    simp only [chC, norm_polarCoord_symm, abs_of_pos hr, real_smul]
    rw [Complex.polarCoord_symm_apply, mul_div_cancel_left₀ _ r0, ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_int_mul,
      show 2 * v + 2 - 1 = 1 + 2 * v by ring, cpow_add _ _ r0, cpow_one, show (k : ℂ) * (θ * I) = k * I * θ by ring]
    ring
abbrev M1 := Mt ℂ 1
def eM : ℂ ≃L[ℝ] M1 :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ (Fin 1 → ℂ)).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ)).symm
theorem eM_ap (z : ℂ) (i j) : eM z i j = z := rfl
def μ1 : Measure M1 := Measure.map eM volume
instance : μ1.IsAddHaarMeasure := eM.isAddHaarMeasure_map volume
theorem int_M1 (F : M1 → ℂ) : ∫ x, F x ∂μ1 = ∫ z, F (eM z) :=
  eM.toHomeomorph.measurableEmbedding.integral_map F
def p0 : Pos 1 := (0, 0)
theorem FF_pow (m : ℕ) : RankinSelbergTheory.E1.FF (n := 1) (dC (-I)) ((X (false, p0) : PP Bool 1) ^ m) = I ^ m • (X (true, p0) : PP Bool 1) ^ m := by
  induction m with
  | zero => 
    have := RankinSelbergTheory.E1.FF_map_C (n := 1) (dC (-I)) 1
    simpa using this
  | succ m ih =>
    rw [pow_succ, RankinSelbergTheory.E1.FF_mul_X, ih]
    simp [DF, DD_apply, dC, rv2, p0, pderiv_X_of_ne]
    have e : (X (true, ((0 : Fin 1), (0 : Fin 1))) : PP Bool 1) ^ (m + 1) = X (true, (0, 0)) * X (true, (0, 0)) ^ m := pow_succ' _ _
    have p : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [e, ← Complex.coe_smul π, smul_smul, smul_smul, ← neg_smul]
    congr 1
    rw [pow_succ]; field_simp
def tau (m : ℕ) (z : ℂ) : ℂ := (starRingEnd ℂ z) ^ m * cexp (-π * (‖z‖ : ℂ) ^ 2)
theorem gs_eM (z : ℂ) : gs π (eM z) = cexp (-π * (‖z‖ : ℂ) ^ 2) := by
  simp [gs, qq, eM_ap]
theorem ep_eM (z y : ℂ) : ep (eM z) (eM (2 * y)) = psi (z * y) := by
  simp only [ep, br, psi, eM_ap]
  have : (∑ p : Pos 1, z * (2 * y)) = z * (2 * y) := by simp
  rw [this]
  congr 3
  simp [mul_re]; ring
theorem ev_eM (m : ℕ) (z : ℂ) : LocalHarmonicAnalysis.Lr.Z.ev τC (eM z) ((X (false, p0) : PP Bool 1) ^ m) = (starRingEnd ℂ z) ^ m := by
  simp [LocalHarmonicAnalysis.Lr.Z.ev, τC, eM_ap]
theorem gs_one : ∫ x, gs π x ∂μ1 = 1 := by
  rw [int_M1]
  simp only [gs_eM]
  have := tateC' 0 (v := 0) (by simp)
  simp [chC] at this
  simp only [neg_mul]
  rw [this, Gammaℝ_def]
  have p : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  norm_num [cpow_neg_one, Complex.Gamma_one]
theorem ft_tau (m : ℕ) (y : ℂ) : FT (tau m) y = I ^ m * (2 * y) ^ m * cexp (-π * (‖2 * y‖ : ℂ) ^ 2) := by
  have := ft tauC μ1 ((X (false, p0) : PP Bool 1) ^ m) (eM (2 * y))
  rw [gs_one, int_M1, FF_pow] at this
  simp only [ev_eM, ep_eM, gs_eM] at this
  have e : FT (tau m) y = ∫ z, (starRingEnd ℂ) z ^ m * cexp (-π * (‖z‖ : ℂ) ^ 2) * psi (z * y) := rfl
  rw [e, this]
  simp [LocalHarmonicAnalysis.Lr.Z.ev, τC, eM_ap]
theorem gnorm (r : ℝ) : ‖cexp (-π * (r : ℂ) ^ 2)‖ = Real.exp (-π * r ^ 2) := by
  rw [show -(π : ℂ) * (r : ℂ) ^ 2 = ((-π * r ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, Complex.norm_real]
  simp [Real.exp_pos]
theorem gdec (K : ℕ) (r : ℝ) (hr : 0 ≤ r) : (1 + r) ^ K * Real.exp (-π * r ^ 2) ≤ K.factorial * Real.exp 2 := by
  have h1 := Real.pow_div_factorial_le_exp (1 + r) (by linarith) K
  have f : (0 : ℝ) < K.factorial := by positivity
  rw [div_le_iff₀ f] at h1
  have h2 : Real.exp (1 + r) * Real.exp (-π * r ^ 2) ≤ Real.exp 2 := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [Real.pi_gt_three, sq_nonneg r, sq_nonneg (r - 1)]
  calc _ ≤ (Real.exp (1 + r) * K.factorial) * Real.exp (-π * r ^ 2) := by gcongr
    _ = K.factorial * (Real.exp (1 + r) * Real.exp (-π * r ^ 2)) := by ring
    _ ≤ _ := by gcongr
theorem formalLogarithmData_levelTaylor_property (m : ℕ) : TC (tau m) := by
  refine ⟨by unfold tau; fun_prop, (m + 3).factorial * Real.exp 2, fun z => ?_⟩
  have := gdec (m + 3) ‖z‖ (norm_nonneg z)
  refine le_trans ?_ this
  simp only [tau, norm_mul, norm_pow, Complex.norm_conj, gnorm]
  have e : ‖z‖ ^ m ≤ (1 + ‖z‖) ^ m := by gcongr; linarith
  calc _ = ‖z‖ ^ m * (1 + ‖z‖) ^ 3 * Real.exp (-π * ‖z‖ ^ 2) := by ring
    _ ≤ (1 + ‖z‖) ^ m * (1 + ‖z‖) ^ 3 * Real.exp (-π * ‖z‖ ^ 2) := by gcongr
    _ = _ := by ring
theorem TC_fourier_of_schwartz_tau (m : ℕ) : TC (FT (tau m)) := by
  have e : FT (tau m) = fun y => I ^ m * (2 * y) ^ m * cexp (-π * (‖2 * y‖ : ℂ) ^ 2) := funext (ft_tau m)
  rw [e]
  refine ⟨by fun_prop, (m + 3).factorial * Real.exp 2, fun y => ?_⟩
  have := gdec (m + 3) ‖2 * y‖ (norm_nonneg _)
  refine le_trans ?_ this
  simp only [norm_mul, norm_pow, gnorm, norm_I, one_pow, one_mul]
  have t : ‖(2 : ℂ)‖ = 2 := by simp
  rw [t]
  have e1 : (2 * ‖y‖) ^ m ≤ (1 + 2 * ‖y‖) ^ m := by gcongr; linarith
  have e2 : (1 + ‖y‖) ^ 3 ≤ (1 + 2 * ‖y‖) ^ 3 := by gcongr; linarith [norm_nonneg y]
  calc _ ≤ (1 + 2 * ‖y‖) ^ m * Real.exp (-π * (2 * ‖y‖) ^ 2) * (1 + 2 * ‖y‖) ^ 3 := by gcongr
    _ = _ := by ring
theorem tt_tau (m : ℕ) {w : ℂ} (h : 0 < w.re) : TT m w (tau m) = π * Gammaℝ (2 * w + m) := by
  have := tateC' 0 (v := w - 1 + m / 2) (by simp; have : (0 : ℝ) ≤ m := by positivity
                                            linarith)
  simp only [if_true] at this
  rw [show 2 * (w - 1 + m / 2) + 2 = 2 * w + m by ring] at this
  rw [← this, TT]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0] with z hz
  have c := chC_pow 0 m hz
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, zero_sub] at c
  rw [tau, c, mul_right_comm, chC_mul _ _ _ _ hz]
  simp [add_comm]; ring
theorem half_ch (m : ℕ) (w : ℂ) : chC (-(m : ℤ)) (-w) (1 / 2) = (2 : ℂ) ^ (2 * w) := by
  have e : ((1 / 2 : ℂ) / ((‖(1 / 2 : ℂ)‖ : ℝ) : ℂ)) = 1 := by simp
  rw [chC, e, one_zpow, one_mul]
  have : ((‖(1 / 2 : ℂ)‖ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by simp
  rw [this, mul_neg, cpow_neg, inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_pos.ne), inv_inv]
theorem tt_ft (m : ℕ) {w : ℂ} (h : w.re < 1) :
    TT (-(m : ℤ)) (1 - w) (FT (tau m)) = I ^ m * ((2 : ℂ) ^ (2 * w) / 4) * (π * Gammaℝ (2 - 2 * w + m)) := by
  have t := tateC' 0 (v := m / 2 - w) (by simp; have : (0 : ℝ) ≤ m := by positivity
                                          linarith)
  simp only [if_true] at t
  rw [show 2 * ((m : ℂ) / 2 - w) + 2 = 2 - 2 * w + m by ring] at t
  rw [← t, TT]
  have s := int_scale (t := 2) two_ne_zero
    fun u => I ^ m * u ^ m * cexp (-π * (‖u‖ : ℂ) ^ 2) * chC (-(m : ℤ)) (-w) (u * (1 / 2))
  have e1 : (fun z => FT (tau m) z * chC (-(m : ℤ)) (1 - w - 1) z) =
      fun b : ℂ => I ^ m * (2 * b) ^ m * cexp (-π * (‖2 * b‖ : ℂ) ^ 2) * chC (-(m : ℤ)) (-w) (2 * b * (1 / 2)) := by
    ext z
    rw [ft_tau]
    congr 2
    · ring
    · ring
  rw [e1, s]
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [n2, show (((2 : ℝ) ^ 2)⁻¹ : ℝ) = 1 / 4 by norm_num]
  have hFG : ∫ u, I ^ m * u ^ m * cexp (-π * (‖u‖ : ℂ) ^ 2) * chC (-(m : ℤ)) (-w) (u * (1 / 2)) =
      (I ^ m * (2 : ℂ) ^ (2 * w)) * ∫ z : ℂ, cexp (-π * (‖z‖ : ℂ) ^ 2) * chC 0 ((m : ℂ) / 2 - w) z := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne0] with u hu
    have c := chC_pow m 0 hu
    simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, sub_zero] at c
    rw [ch_mul, half_ch, c]
    have c2 := chC_mul (-(m : ℤ)) (-w) m (m / 2) hu
    simp only [neg_add_cancel] at c2
    rw [show (m : ℂ) / 2 - w = -w + m / 2 by ring, ← c2]
    ring
  rw [hFG]; push_cast; ring
theorem gam_id (m : ℕ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    ((2 : ℂ) ^ (2 * w) / 4) * Gammaℝ (2 - 2 * w + m) / Gammaℝ (2 * w + m) =
      (1 / 2) * ((Gammaℂ (w + m / 2))⁻¹ / (Gammaℂ (1 - w + m / 2))⁻¹) := by
  have m0 : (0 : ℝ) ≤ m := by positivity
  set a := w + (m : ℂ) / 2 with ha
  set b := 1 - w + (m : ℂ) / 2 with hb
  have a0 : 0 < a.re := by simp [ha]; linarith
  have b0 : 0 < b.re := by simp [hb]; linarith
  have ga := Complex.Gamma_ne_zero_of_re_pos a0
  have gb := Complex.Gamma_ne_zero_of_re_pos b0
  rw [show 2 - 2 * w + (m : ℂ) = 2 * b by rw [hb]; ring, show 2 * w + (m : ℂ) = 2 * a by rw [ha]; ring]
  simp only [Gammaℝ_def, Gammaℂ_def, mul_div_cancel_left₀ _ (two_ne_zero' ℂ), neg_div]
  have two : ((2 : ℂ) * (π : ℂ)) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) := by norm_num
  have p : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have q (x : ℂ) : (2 * (π : ℂ)) ^ x = (2 : ℂ) ^ x * (π : ℂ) ^ x := by
    rw [two, mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]; norm_num
  simp only [q, cpow_neg]
  have e : (2 : ℂ) ^ (2 * w) = 2 * (2 : ℂ) ^ a / (2 : ℂ) ^ b := by
    rw [mul_div_assoc, ← cpow_sub _ _ two_ne_zero, show a - b = 2 * w - 1 by rw [ha, hb]; ring, cpow_sub _ _ two_ne_zero, cpow_one]
    field_simp
  have z2 (x : ℂ) : (2 : ℂ) ^ x ≠ 0 := by simp [cpow_eq_zero_iff]
  have zp (x : ℂ) : (π : ℂ) ^ x ≠ 0 := by simp [cpow_eq_zero_iff, p]
  rw [e]
  have := z2 a; have := z2 b; have := zp a; have := zp b
  field_simp
  ring
theorem tate_nat {f : ℂ → ℂ} (hf : TC f) (hf' : TC (FT f)) (m : ℕ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    TT (-(m : ℤ)) (1 - w) (FT f) = (gC m 0 w / 2) * TT m w f := by
  have key := tate_swap hf (formalLogarithmData_levelTaylor_property m) hf' (TC_fourier_of_schwartz_tau m) m h0 h1
  rw [tt_tau m h0, tt_ft m h1] at key
  have m0 : (0 : ℝ) ≤ m := by positivity
  have g0 : Gammaℝ (2 * w + m) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have p : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have gi := gam_id m h0 h1
  have : gC m 0 w = I ^ m * ((Gammaℂ (w + m / 2))⁻¹ / (Gammaℂ (1 - w + m / 2))⁻¹) := by
    simp [gC, RankinSelbergTheory.iC]; ring
  rw [this, show I ^ m * ((Gammaℂ (w + m / 2))⁻¹ / (Gammaℂ (1 - w + m / 2))⁻¹) / 2 =
    I ^ m * ((1 / 2) * ((Gammaℂ (w + m / 2))⁻¹ / (Gammaℂ (1 - w + m / 2))⁻¹)) by ring, ← gi]
  field_simp at key ⊢
  linear_combination -key
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real
noncomputable section
namespace BaseChangeAndInduction.Pc
theorem int_conj (F : ℂ → ℂ) : ∫ z, F (starRingEnd ℂ z) = ∫ z, F z :=
  ((Complex.conjLIE.measurePreserving).integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding F)
theorem psi_conj (z : ℂ) : psi (starRingEnd ℂ z) = psi z := by simp [psi]
theorem ft_conj (f : ℂ → ℂ) (y : ℂ) : FT (fun z => f (starRingEnd ℂ z)) y = FT f (starRingEnd ℂ y) := by
  have := int_conj fun z => f (starRingEnd ℂ z) * psi (z * y)
  simp only [FT]
  rw [← this]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Complex.conj_conj]
  rw [← psi_conj (_ * y)]
  simp
theorem tt_conj (l : ℤ) (w : ℂ) (f : ℂ → ℂ) : TT l w (fun z => f (starRingEnd ℂ z)) = TT (-l) w f := by
  have := int_conj fun z => f (starRingEnd ℂ z) * chC l (w - 1) z
  simp only [TT]
  rw [← this]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0] with z hz
  simp only [Complex.conj_conj]
  rw [chC_conj _ _ hz]
theorem TC.conj {f} (h : TC f) : TC fun z => f (starRingEnd ℂ z) := by
  obtain ⟨C, hC⟩ := h.dec
  exact ⟨h.ms.comp (by fun_prop), C, fun z => by simpa using hC (starRingEnd ℂ z)⟩
theorem gC_neg (l : ℤ) (u s : ℂ) : gC (-l) u s = gC l u s := by
  simp [gC, RankinSelbergTheory.iC]
theorem tate {f : ℂ → ℂ} (hf : TC f) (hf' : TC (FT f)) (l : ℤ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    TT (-l) (1 - w) (FT f) = (gC l 0 w / 2) * TT l w f := by
  obtain ⟨m, rfl | rfl⟩ := l.eq_nat_or_neg
  · exact tate_nat hf hf' m h0 h1
  · have e : FT (fun z => f (starRingEnd ℂ z)) = fun y => FT f (starRingEnd ℂ y) := funext (ft_conj f)
    have := tate_nat hf.conj (by rw [e]; exact hf'.conj) m h0 h1
    rw [e, tt_conj, tt_conj] at this
    simpa [gC_neg] using this
theorem ch_neg (l : ℤ) (v z : ℂ) : chC l v (-z) = (-1) ^ l * chC l v z := by
  rw [← neg_one_mul, ch_mul]
  simp [chC]
theorem tt_neg (l : ℤ) (w : ℂ) (h : ℂ → ℂ) : TT l w (fun y => h (-y)) = (-1) ^ l * TT l w h := by
  have := integral_neg_eq_self (fun z => h (-z) * chC l (w - 1) z) volume
  simp only [TT]
  rw [← this, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [neg_neg, ch_neg]; ring
theorem neg1_inv (l : ℤ) : ((-1 : ℂ) ^ l)⁻¹ = (-1) ^ l := by
  rw [← inv_zpow]; norm_num
theorem tate_m {f : ℂ → ℂ} (hf : TC f) (hf' : TC (FT f)) (l : ℤ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    TT (-l) (1 - w) (fun y => FT f (-y)) = (-1) ^ l * (gC l 0 w / 2) * TT l w f := by
  rw [tt_neg, tate hf hf' l h0 h1, zpow_neg, neg1_inv, mul_assoc]
theorem iC_ne (l : ℤ) {s : ℂ} (h : 0 < s.re) : RankinSelbergTheory.iC l s ≠ 0 := by
  have : 0 < (s + (l.natAbs : ℂ) / 2).re := by
    have := abs_nonneg (l : ℝ)
    simp; linarith
  have g := Complex.Gamma_ne_zero_of_re_pos this
  have p : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [RankinSelbergTheory.iC, ne_eq, inv_eq_zero, Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) g
  simp [cpow_eq_zero_iff, Real.pi_ne_zero]
theorem gC_mul (l : ℤ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) : gC l 0 w * gC l 0 (1 - w) = (-1) ^ l := by
  have a := iC_ne l (s := w) h0
  have b := iC_ne l (s := 1 - w) (by simpa using h1)
  simp only [gC, add_zero, sub_zero, sub_sub_cancel]
  have e : (I ^ l.natAbs) * (I ^ l.natAbs) = (-1) ^ l := by
    rw [← mul_pow, I_mul_I]
    obtain ⟨m, rfl | rfl⟩ := l.eq_nat_or_neg
    · simp
    · rw [zpow_neg, neg1_inv]; simp
  rw [← e]; field_simp
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set SchwartzMap
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction.Pc
section gen
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def Sn (m : ℕ) (B : ℝ) (a : 𝓢(V, ℂ)) : Prop := ∀ i ≤ m, ∀ j ≤ m, SchwartzMap.seminorm ℝ i j a ≤ B
theorem Sn.nonneg {m B} {a : 𝓢(V, ℂ)} (h : Sn m B a) : 0 ≤ B := (apply_nonneg _ _).trans (h 0 m.zero_le 0 m.zero_le)
theorem sn_ex (m) (a : 𝓢(V, ℂ)) : ∃ B, Sn m B a :=
  ⟨(Finset.Iic (m, m)).sup (schwartzSeminormFamily ℝ V ℂ) a, fun i hi j hj =>
    Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ V ℂ) (i := (i, j)) (s := Finset.Iic (m, m)) (Finset.mem_Iic.2 ⟨hi, hj⟩)⟩
theorem Sn.ap {m B} {a : 𝓢(V, ℂ)} (h : Sn m B a) {k n : ℕ} (hk : k ≤ m) (hn : n ≤ m) (y : V) :
    (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ n a y‖ ≤ 2 ^ m * B := by
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, m)) hk hn a y
  exact this.trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le h.nonneg fun p hp =>
    h _ (Finset.mem_Iic.1 hp).1 _ (Finset.mem_Iic.1 hp).2) (by positivity))
theorem schwartzSeminormsBounded_continuousLinearMap (T : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ)) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a B, Sn m B a → Sn k (C * B) (T a) := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ V ℂ)
    (((Finset.Iic (k, k)).sup (schwartzSeminormFamily ℝ V ℂ)).comp (T.restrictScalars ℝ).toLinearMap)
    ((Seminorm.continuous_finsetSup fun p _ => (schwartz_withSeminorms ℝ V ℂ).continuous_seminorm p).comp T.continuous)
  refine ⟨s.sup fun p => max p.1 p.2, C, C.2, fun a B hB i hi j hj => ((Seminorm.le_finset_sup_apply
    (p := schwartzSeminormFamily ℝ V ℂ) (i := (i, j)) (s := Finset.Iic (k, k)) (Finset.mem_Iic.2 ⟨hi, hj⟩)).trans (h a)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le hB.nonneg fun p hp => ?_) C.2
  have := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  exact hB _ ((le_max_left _ _).trans this) _ ((le_max_right _ _).trans this)
theorem nrm_comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : W →L[ℝ] V) {f : V → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (x : W) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp
end gen
abbrev C2 := ℂ × ℂ
def sl (x : ℂ) : 𝓢(C2, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  SchwartzMap.compCLM ℂ (g := fun z : ℂ => (x, z))
    (by
      have := ((ContinuousLinearMap.inr ℝ ℂ ℂ).hasTemperateGrowth).add (Function.HasTemperateGrowth.const ((x, 0) : C2))
      convert this using 1
      ext z <;> simp)
    ⟨1, 1, fun z => by
      have : ‖z‖ ≤ ‖((x, z) : C2)‖ := le_max_right _ _
      simp only [pow_one, one_mul]; linarith⟩
theorem sl_ap (x z : ℂ) (Ψ : 𝓢(C2, ℂ)) : sl x Ψ z = Ψ (x, z) := rfl
theorem sl_der (x z : ℂ) (Ψ : 𝓢(C2, ℂ)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (sl x Ψ) z‖ ≤ ‖iteratedFDeriv ℝ n Ψ (x, z)‖ := by
  have e : (sl x Ψ : ℂ → ℂ) = (fun p : C2 => Ψ (p + (x, 0))) ∘ (ContinuousLinearMap.inr ℝ ℂ ℂ) := by
    ext z; simp [sl_ap]
  have hG : ContDiff ℝ (⊤ : ℕ∞) fun p : C2 => Ψ (p + (x, 0)) := (Ψ.smooth ⊤).comp (by fun_prop)
  rw [e]
  refine (nrm_comp _ hG n z).trans ?_
  have i1 : ‖ContinuousLinearMap.inr ℝ ℂ ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Prod.norm_def]
  rw [iteratedFDeriv_comp_add_right]
  have : (ContinuousLinearMap.inr ℝ ℂ ℂ z + (x, 0) : C2) = (x, z) := by ext <;> simp
  rw [this]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) i1)
theorem sl_Sn {m M : ℕ} {B : ℝ} {Ψ : 𝓢(C2, ℂ)} (h : Sn (m + M) B Ψ) (x : ℂ) :
    Sn m (2 ^ (m + M) * B / (1 + ‖x‖) ^ M) (sl x Ψ) := by
  have B0 := h.nonneg
  intro k hk n hn
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun z => ?_
  rw [le_div_iff₀ (by positivity)]
  have a := h.ap (k := k + M) (n := n) (by omega) (by omega) (x, z)
  have n1 : ‖z‖ ≤ 1 + ‖((x, z) : C2)‖ := by
    have : ‖z‖ ≤ ‖((x, z) : C2)‖ := le_max_right _ _
    linarith
  have n2 : 1 + ‖x‖ ≤ 1 + ‖((x, z) : C2)‖ := by
    have : ‖x‖ ≤ ‖((x, z) : C2)‖ := le_max_left _ _
    linarith
  calc _ ≤ (1 + ‖((x, z) : C2)‖) ^ k * ‖iteratedFDeriv ℝ n Ψ (x, z)‖ * (1 + ‖((x, z) : C2)‖) ^ M := by
        have := sl_der x z Ψ n
        gcongr
    _ = (1 + ‖((x, z) : C2)‖) ^ (k + M) * ‖iteratedFDeriv ℝ n Ψ (x, z)‖ := by ring
    _ ≤ _ := a
theorem ft_eq (f : 𝓢(ℂ, ℂ)) (y : ℂ) : FT f y = (𝓕 f) (-2 * starRingEnd ℂ y) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun z => ?_)
  have : inner ℝ z (-2 * starRingEnd ℂ y) = -2 * (z * y).re := by
    rw [Complex.inner]; simp [mul_re]; ring
  simp only [this, psi, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast; ring
theorem ftdec (M : ℕ) : ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(ℂ, ℂ)) B, Sn m B f → ∀ y, ‖FT f y‖ * (1 + ‖y‖) ^ M ≤ C * B := by
  obtain ⟨m, C, C0, h⟩ := schwartzSeminormsBounded_continuousLinearMap (SchwartzMap.fourierTransformCLM ℂ : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ)) M
  refine ⟨m, 2 ^ M * C, by positivity, fun f B hB y => ?_⟩
  have a := (h f B hB).ap (k := M) (n := 0) le_rfl M.zero_le (-2 * starRingEnd ℂ y)
  rw [norm_iteratedFDeriv_zero] at a
  have b : ‖y‖ ≤ ‖-2 * starRingEnd ℂ y‖ := by
    simp; linarith [norm_nonneg y]
  rw [ft_eq, mul_comm, mul_assoc (2 ^ M)]
  refine le_trans ?_ a
  simp only [SchwartzMap.fourierTransformCLM_apply]
  gcongr
def Bf (Ψ : 𝓢(C2, ℂ)) (x y : ℂ) : ℂ := FT (sl x Ψ) (-y)
theorem Bdec (M : ℕ) : ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Ψ : 𝓢(C2, ℂ)) B, Sn m B Ψ → ∀ x y,
    ‖Bf Ψ x y‖ * (1 + ‖x‖) ^ M * (1 + ‖y‖) ^ M ≤ C * B := by
  obtain ⟨m, C, C0, h⟩ := ftdec M
  refine ⟨m + M, C * 2 ^ (m + M), by positivity, fun Ψ B hB x y => ?_⟩
  have a := h _ _ (sl_Sn hB x) (-y)
  rw [norm_neg] at a
  have p : 0 < (1 + ‖x‖) ^ M := by positivity
  rw [Bf]
  calc _ = (‖FT (sl x Ψ) (-y)‖ * (1 + ‖y‖) ^ M) * (1 + ‖x‖) ^ M := by ring
    _ ≤ (C * (2 ^ (m + M) * B / (1 + ‖x‖) ^ M)) * (1 + ‖x‖) ^ M := by gcongr
    _ = _ := by field_simp
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set SchwartzMap Topology
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction.Pc
abbrev G2 := GL (Fin 2) ℂ
def Rf (A : Matrix (Fin 2) (Fin 2) ℂ) (p : C2) : C2 := (p.1 * A 0 0 + p.2 * A 1 0, p.1 * A 0 1 + p.2 * A 1 1)
theorem Rf_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (p : C2) : Rf B (Rf A p) = Rf (A * B) p := by
  ext <;> simp [Rf, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem Rf_one (p : C2) : Rf 1 p = p := by
  ext <;> simp [Rf]
def Rl (A : Matrix (Fin 2) (Fin 2) ℂ) : C2 →L[ℝ] C2 := LinearMap.toContinuousLinearMap
  { toFun := Rf A
    map_add' := fun p q => by ext <;> simp [Rf] <;> ring
    map_smul' := fun c p => by ext <;> simp [Rf] <;> ring }
theorem Rl_ap (A p) : Rl A p = Rf A p := rfl
def R (g : G2) : C2 ≃L[ℝ] C2 := ContinuousLinearEquiv.equivOfInverse (Rl g.val) (Rl (g⁻¹).val)
  (fun p => by simp only [Rl_ap, Rf_mul]; simp [Rf_one]) (fun p => by simp only [Rl_ap, Rf_mul]; simp [Rf_one])
theorem R_ap (g : G2) (p : C2) : R g p = Rf g.val p := rfl
def act (g : G2) (Ψ : 𝓢(C2, ℂ)) : 𝓢(C2, ℂ) := compCLMOfContinuousLinearEquiv ℂ (R g) Ψ
theorem act_ap (g : G2) (Ψ : 𝓢(C2, ℂ)) (p : C2) : act g Ψ p = Ψ (Rf g.val p) := rfl
theorem act_mul (h g : G2) (Ψ : 𝓢(C2, ℂ)) : act (h * g) Ψ = act h (act g Ψ) := by
  ext p
  simp only [act_ap, Units.val_mul, Rf_mul]
theorem one_le_hG (g : G2) : 1 ≤ hG g := by
  unfold hG
  have : 0 ≤ ∑ i, ∑ j, (‖g.val i j‖ + ‖(g⁻¹).val i j‖) := by positivity
  linarith
theorem Rf_le (g : G2) (p : C2) : ‖Rf g.val p‖ ≤ hG g * ‖p‖ ∧ ‖Rf (g⁻¹).val p‖ ≤ hG g * ‖p‖ := by
  have a1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have a2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have e : ∀ a b : ℂ, ‖p.1 * a + p.2 * b‖ ≤ (‖a‖ + ‖b‖) * ‖p‖ := fun a b => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_comm, mul_comm ‖p.2‖]
    gcongr
  simp only [hG, Fin.sum_univ_two]
  have n0 := norm_nonneg p
  have nn := fun i j => norm_nonneg (g.val i j)
  have nn' := fun i j => norm_nonneg ((g⁻¹).val i j)
  constructor <;> rw [Prod.norm_def] <;> refine max_le ?_ ?_ <;> simp only [Rf] <;>
    refine (e _ _).trans (mul_le_mul_of_nonneg_right ?_ n0) <;>
    linarith [nn 0 0, nn 0 1, nn 1 0, nn 1 1, nn' 0 0, nn' 0 1, nn' 1 0, nn' 1 1]
theorem le_Rf (g : G2) (p : C2) : ‖p‖ ≤ hG g * ‖Rf g.val p‖ := by
  have := (Rf_le g (Rf g.val p)).2
  rw [Rf_mul] at this
  simpa [Rf_one] using this
theorem Sn_act {m : ℕ} {B : ℝ} {Φ : 𝓢(C2, ℂ)} (h : Sn m B Φ) (g : G2) : Sn m (hG g ^ (2 * m) * B) (act g Φ) := by
  have B0 := h.nonneg
  have h1 := one_le_hG g
  intro k hk n hn
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun p => ?_
  have a := nrm_comp ((R g : C2 ≃L[ℝ] C2) : C2 →L[ℝ] C2) (Φ.smooth ⊤) n p
  have b : ‖((R g : C2 ≃L[ℝ] C2) : C2 →L[ℝ] C2)‖ ≤ hG g :=
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun p => (Rf_le g p).1
  have c := le_Rf g p
  have d := (SchwartzMap.le_seminorm ℝ k n Φ (R g p)).trans (h k hk n hn)
  have e : (act g Φ : C2 → ℂ) = Φ ∘ ((R g : C2 ≃L[ℝ] C2) : C2 →L[ℝ] C2) := rfl
  rw [e]
  have e2 : ((R g : C2 ≃L[ℝ] C2) : C2 →L[ℝ] C2) p = R g p := rfl
  rw [e2] at a
  calc _ ≤ (hG g * ‖Rf g.val p‖) ^ k * (‖iteratedFDeriv ℝ n Φ (R g p)‖ * hG g ^ n) := by
        gcongr
        exact a.trans (by gcongr)
    _ = hG g ^ (k + n) * (‖R g p‖ ^ k * ‖iteratedFDeriv ℝ n Φ (R g p)‖) := by rw [R_ap]; ring
    _ ≤ hG g ^ (2 * m) * B := by
        have : hG g ^ (k + n) ≤ hG g ^ (2 * m) := pow_le_pow_right₀ h1 (by omega)
        gcongr
theorem BB (Φ : 𝓢(C2, ℂ)) (M : ℕ) : ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ (g : G2) x y,
    ‖Bf (act g Φ) x y‖ * (1 + ‖x‖) ^ M * (1 + ‖y‖) ^ M ≤ C * hG g ^ b := by
  obtain ⟨m, C, C0, h⟩ := Bdec M
  obtain ⟨B, hB⟩ := sn_ex m Φ
  have B0 := hB.nonneg
  refine ⟨C * B, 2 * m, by positivity, fun g x y => ?_⟩
  have := h _ _ (Sn_act hB g) x y
  calc _ ≤ _ := this
    _ = _ := by ring
theorem Phi_dec (Φ : 𝓢(C2, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : G2) (x z : ℂ),
    ‖Φ (Rf g.val (x, z))‖ * (1 + ‖z‖) ^ 3 ≤ C * hG g ^ 3 := by
  obtain ⟨B, hB⟩ := sn_ex 3 Φ
  have B0 := hB.nonneg
  refine ⟨2 ^ 3 * B, by positivity, fun g x z => ?_⟩
  have a := hB.ap (k := 3) (n := 0) le_rfl (by omega) (Rf g.val (x, z))
  rw [norm_iteratedFDeriv_zero] at a
  have h1 := one_le_hG g
  have c := le_Rf g (x, z)
  have d : ‖z‖ ≤ ‖((x, z) : C2)‖ := le_max_right _ _
  have n0 := norm_nonneg (Rf g.val (x, z))
  have e : 1 + ‖z‖ ≤ hG g * (1 + ‖Rf g.val (x, z)‖) := by nlinarith
  calc _ ≤ ‖Φ (Rf g.val (x, z))‖ * (hG g * (1 + ‖Rf g.val (x, z)‖)) ^ 3 := by gcongr
    _ = ((1 + ‖Rf g.val (x, z)‖) ^ 3 * ‖Φ (Rf g.val (x, z))‖) * hG g ^ 3 := by ring
    _ ≤ _ := by gcongr
theorem gl_el (i j : Fin 2) : Continuous fun g : G2 => g.val i j := by
  have c0 : Continuous (Units.val : G2 → Matrix (Fin 2) (Fin 2) ℂ) := Units.continuous_val
  exact c0.matrix_elem i j
theorem hG_cont : Continuous (hG : G2 → ℝ) := by
  unfold hG
  have c1 := gl_el
  have c2 : ∀ i j, Continuous fun g : G2 => (g⁻¹).val i j := fun i j =>
    (c1 i j).comp continuous_inv
  refine continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact (c1 i j).norm.add (c2 i j).norm
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set SchwartzMap Topology
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction.Pc
instance g2SC : SecondCountableTopology G2 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
instance g2FC : FirstCountableTopology G2 := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
theorem secondFactorIntegratedOperator_apply (Ψ : 𝓢(C2, ℂ)) (x y : ℂ) : Bf Ψ x y = ∫ z, Ψ (x, z) * psi (z * -y) := rfl
theorem dom_gen {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {F : X × ℂ → ℂ} (cF : Continuous F)
    {h : X → ℝ} (hc : Continuous h) {C : ℝ} (C0 : 0 ≤ C) (h1 : ∀ q, 0 ≤ h q) (hb : ∀ q z, ‖F (q, z)‖ * (1 + ‖z‖) ^ 3 ≤ C * h q ^ 3) :
    Continuous fun q => ∫ z, F (q, z) := by
  rw [continuous_iff_continuousAt]
  intro q0
  have hnb : ∀ᶠ q : X in 𝓝 q0, h q < h q0 + 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp)
  have := wint (a := 0) (b := 3) (by norm_num) (by norm_num)
  have h0 := h1 q0
  refine continuousAt_of_dominated (F := fun q z => F (q, z))
    (bound := fun z => (C * (h q0 + 1) ^ 3) * (‖z‖ ^ (0 : ℝ) * (1 + ‖z‖) ^ (-((3 : ℕ) : ℝ)))) ?_ ?_ ?_ ?_
  · exact .of_forall fun q => (cF.comp (by fun_prop : Continuous fun z : ℂ => (q, z))).aestronglyMeasurable
  · filter_upwards [hnb] with q hq
    refine .of_forall fun z => ?_
    rw [Real.rpow_zero, one_mul]
    refine dec_le (norm_nonneg z) ((hb q z).trans ?_)
    have := h1 q
    gcongr
  · exact (by simpa using this : Integrable fun z : ℂ => ‖z‖ ^ (0 : ℝ) * (1 + ‖z‖) ^ (-((3 : ℕ) : ℝ))).const_mul _
  · exact .of_forall fun z => (cF.comp (by fun_prop : Continuous fun q : X => (q, z))).continuousAt
theorem cF (Φ : 𝓢(C2, ℂ)) : Continuous fun r : (G2 × ℂ × ℂ) × ℂ => Φ (Rf r.1.1.val (r.1.2.1, r.2)) * psi (r.2 * -r.1.2.2) := by
  have e : ∀ i j, Continuous fun r : (G2 × ℂ × ℂ) × ℂ => r.1.1.val i j := fun i j =>
    (gl_el i j).comp (continuous_fst.comp continuous_fst)
  have a : Continuous fun r : (G2 × ℂ × ℂ) × ℂ => r.1.2.1 := continuous_fst.comp (continuous_snd.comp continuous_fst)
  have b : Continuous fun r : (G2 × ℂ × ℂ) × ℂ => r.1.2.2 := continuous_snd.comp (continuous_snd.comp continuous_fst)
  have c : Continuous fun r : (G2 × ℂ × ℂ) × ℂ => r.2 := continuous_snd
  refine (Φ.continuous.comp ?_).mul (psi_cont.comp (c.mul b.neg))
  exact ((a.mul (e 0 0)).add (c.mul (e 1 0))).prodMk ((a.mul (e 0 1)).add (c.mul (e 1 1)))
theorem continuous_sum_conj_mul (Φ : 𝓢(C2, ℂ)) : Continuous fun q : G2 × ℂ × ℂ => Bf (act q.1 Φ) q.2.1 q.2.2 := by
  obtain ⟨C, C0, hC⟩ := Phi_dec Φ
  have := dom_gen (cF Φ) (hG_cont.comp continuous_fst) C0 (fun q => by have := one_le_hG q.1; simp only [Function.comp]; linarith)
    (fun q z => by
      simp only [Function.comp, norm_mul, norm_psi, mul_one]
      exact hC q.1 q.2.1 z)
  exact this
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set SchwartzMap Topology
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction.Pc
theorem shear_inv {K : ℂ × ℂ → ℂ} (hm : Measurable K) (hK : Integrable K (volume.prod volume)) :
    Integrable (fun p : ℂ × ℂ => K (p.1, p.2 * p.1⁻¹) * ((‖p.1⁻¹‖ ^ 2 : ℝ) : ℂ)) (volume.prod volume) ∧
      ∫ p : ℂ × ℂ, K (p.1, p.2 * p.1⁻¹) * ((‖p.1⁻¹‖ ^ 2 : ℝ) : ℂ) ∂(volume.prod volume) = ∫ p, K p ∂(volume.prod volume) := by
  have m2 : Measurable fun p : ℂ × ℂ => K (p.1, p.2 * p.1⁻¹) * ((‖p.1⁻¹‖ ^ 2 : ℝ) : ℂ) := by
    refine (hm.comp ?_).mul ?_ <;> fun_prop
  have sc : ∀ b : ℂ, b ≠ 0 → ∀ F : ℂ → ℂ, ∫ t, F (t * b⁻¹) * ((‖b⁻¹‖ ^ 2 : ℝ) : ℂ) = ∫ a, F a := by
    intro b hb F
    have hb' := inv_ne_zero hb
    simp only [mul_comm _ b⁻¹]
    rw [integral_mul_const, int_scale hb']
    have : ‖b⁻¹‖ ≠ 0 := by simpa using hb
    generalize ‖b⁻¹‖ = q at this ⊢
    have : (q : ℂ) ≠ 0 := by exact_mod_cast this
    push_cast; field_simp
  have i2 : Integrable (fun p : ℂ × ℂ => K (p.1, p.2 * p.1⁻¹) * ((‖p.1⁻¹‖ ^ 2 : ℝ) : ℂ)) (volume.prod volume) := by
    refine (integrable_prod_iff m2.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hK.prod_right_ae, ae_ne0] with b h hb
      simp only [mul_comm _ b⁻¹]
      exact ((integrable_scale (inv_ne_zero hb)).2 h).mul_const _
    · refine (hK.norm.integral_prod_left).congr ?_
      filter_upwards [ae_ne0] with b hb
      have := sc b hb fun a => ((‖K (b, a)‖ : ℝ) : ℂ)
      simp only [norm_mul, Complex.norm_real, norm_pow, norm_norm]
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← this]
      congr 1; ext t; push_cast; ring
  refine ⟨i2, ?_⟩
  rw [integral_prod _ i2, integral_prod _ hK]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0] with b hb
  exact sc b hb fun a => K (b, a)
def Dec (D : C2 → ℂ) (M : ℕ) (A : ℝ) : Prop := ∀ u v, ‖D (u, v)‖ * (1 + ‖u‖) ^ M * (1 + ‖v‖) ^ M ≤ A
def wM (M : ℕ) (z : ℂ) : ℂ := (((1 + ‖z‖) ^ M : ℝ) : ℂ)⁻¹
theorem wM_ms (M) : Measurable (wM M) := by unfold wM; fun_prop
theorem wM_norm (M) (z : ℂ) : ‖wM M z‖ = ((1 + ‖z‖) ^ M)⁻¹ := by
  simp only [wM, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity)]
theorem wM_int (M : ℕ) (k : ℤ) {v : ℂ} (h1 : -1 < v.re) (h2 : 2 * v.re - M < -2) : Integrable fun z => wM M z * chC k v z :=
  int_dec (wM_ms M).aestronglyMeasurable (C := 1) (fun z => by
    rw [wM_norm, inv_mul_cancel₀ (by positivity)]) k h1 h2
theorem Dec.le {D M A} (h : Dec D M A) (u v : ℂ) : ‖D (u, v)‖ ≤ A * (‖wM M u‖ * ‖wM M v‖) := by
  rw [wM_norm, wM_norm, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_assoc]
  exact h u v
theorem unf {D : C2 → ℂ} (hm : Measurable D) {M : ℕ} {A : ℝ} (hD : Dec D M A) (k₁ k₂ : ℤ) {v₁ v₂ : ℂ}
    (a1 : -1 < v₁.re) (a2 : -1 < v₂.re) (b1 : 2 * v₁.re - M < -2) (b2 : 2 * v₂.re - M < -2) :
    Integrable (fun a => chC k₁ v₁ a * ∫ y, D (a / y, y) * chC (k₂ - k₁) (v₂ - v₁ - 1) y) ∧
    ∫ a, chC k₁ v₁ a * ∫ y, D (a / y, y) * chC (k₂ - k₁) (v₂ - v₁ - 1) y = ∫ x, chC k₁ v₁ x * ∫ y, D (x, y) * chC k₂ v₂ y := by
  set χ₁ := chC k₁ v₁
  set χ₂ := chC k₂ v₂
  set e := chC (k₂ - k₁) (v₂ - v₁ - 1)
  have m1 : Measurable χ₁ := LocalHarmonicAnalysis.Lr.Z.measurable_chC₂ _ _
  have m2 : Measurable χ₂ := LocalHarmonicAnalysis.Lr.Z.measurable_chC₂ _ _
  have P := (wM_int M k₂ a2 b2).mul_prod (wM_int M k₁ a1 b1)
  have mK : Measurable fun p : ℂ × ℂ => D (p.2, p.1) * χ₁ p.2 * χ₂ p.1 :=
    ((hm.comp (by fun_prop)).mul (m1.comp measurable_snd)).mul (m2.comp measurable_fst)
  have A0 : 0 ≤ A := le_trans (by positivity) (hD 0 0)
  have K : Integrable (fun p : ℂ × ℂ => D (p.2, p.1) * χ₁ p.2 * χ₂ p.1) (volume.prod volume) := by
    refine Integrable.mono' (P.norm.const_mul A) mK.aestronglyMeasurable (.of_forall fun p => ?_)
    simp only [norm_mul]
    have := hD.le p.2 p.1
    calc _ ≤ A * (‖wM M p.2‖ * ‖wM M p.1‖) * ‖χ₁ p.2‖ * ‖χ₂ p.1‖ := by gcongr
      _ = _ := by ring
  obtain ⟨i2, e2⟩ := shear_inv mK K
  have key : ∀ a y : ℂ, y ≠ 0 → (D (a * y⁻¹, y) * χ₁ (a * y⁻¹) * χ₂ y) * ((‖y⁻¹‖ ^ 2 : ℝ) : ℂ) = χ₁ a * (D (a / y, y) * e y) := by
    intro a y hy
    have c0 : χ₁ y⁻¹ * χ₂ y * ((‖y⁻¹‖ ^ 2 : ℝ) : ℂ) = e y := by
      simp only [χ₁, χ₂, e]
      rw [chC_inv _ _ hy, chC_mul _ _ _ _ hy]
      have : ((‖y⁻¹‖ ^ 2 : ℝ) : ℂ) = chC 0 (-1) y := by
        simp only [chC, zpow_zero, one_mul]
        rw [show (2 * (-1) : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, cpow_intCast]
        simp [zpow_neg]
      rw [this, chC_mul _ _ _ _ hy]
      congr 1
      · ring
      · ring
    have hc : χ₁ (a * y⁻¹) = χ₁ a * χ₁ y⁻¹ := ch_mul _ _ _ _
    rw [hc, div_eq_mul_inv, ← c0]
    ring
  have sw := integral_integral_swap (f := fun y a : ℂ => (D (a * y⁻¹, y) * χ₁ (a * y⁻¹) * χ₂ y) * ((‖y⁻¹‖ ^ 2 : ℝ) : ℂ)) i2
  have pa : ∀ a : ℂ, ∫ y, (D (a * y⁻¹, y) * χ₁ (a * y⁻¹) * χ₂ y) * ((‖y⁻¹‖ ^ 2 : ℝ) : ℂ) = χ₁ a * ∫ y, D (a / y, y) * e y := by
    intro a
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne0] with y hy
    exact key a y hy
  constructor
  · have := i2.swap.integral_prod_left
    simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk] at this
    refine this.congr (.of_forall fun a => pa a)
  · simp only [← pa]
    rw [← sw, ← integral_prod _ i2, e2, integral_prod_symm _ K]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only; ring
theorem alg (s t q : ℝ) (K : ℕ) : (s * t) ^ K * (s ^ 2 * q) * t ^ 5 = s ^ (K + 2) * t ^ (K + 5) * q := by
  rw [mul_pow]; ring
theorem alg2 (s t q : ℝ) (K : ℕ) : s ^ (K + 2) * s ^ 3 * t ^ (K + 5) * q = s ^ (K + 5) * t ^ (K + 5) * q := by
  ring
theorem ker_le {D : C2 → ℂ} {K : ℕ} {A : ℝ} (hD : Dec D (K + 5) A) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖D (x / y, y)‖ ≤ A * ((1 + ‖x‖) ^ K)⁻¹ * (‖x‖ ^ 2)⁻¹ * (‖y‖ ^ 2 * ((1 + ‖y‖) ^ 5)⁻¹) := by
  have h := hD (x / y) y
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have y0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set r := ‖x / y‖ with hr
  have r1 : r * ‖y‖ = ‖x‖ := by rw [hr, norm_div]; field_simp
  have r0 : 0 ≤ r := norm_nonneg _
  have c1 : 1 + ‖x‖ ≤ (1 + r) * (1 + ‖y‖) := by nlinarith
  have c2 : ‖x‖ ^ 2 ≤ (1 + r) ^ 2 * ‖y‖ ^ 2 := by
    rw [← r1, mul_pow]; gcongr; linarith
  have c3 : (1 : ℝ) ≤ (1 + r) ^ 3 := one_le_pow₀ (by linarith)
  have big : (1 + ‖x‖) ^ K * ‖x‖ ^ 2 * (1 + ‖y‖) ^ 5 ≤ (1 + r) ^ (K + 5) * (1 + ‖y‖) ^ (K + 5) * ‖y‖ ^ 2 := by
    calc _ ≤ ((1 + r) * (1 + ‖y‖)) ^ K * ((1 + r) ^ 2 * ‖y‖ ^ 2) * (1 + ‖y‖) ^ 5 := by gcongr
      _ = (1 + r) ^ (K + 2) * (1 + ‖y‖) ^ (K + 5) * ‖y‖ ^ 2 := alg _ _ _ _
      _ ≤ (1 + r) ^ (K + 2) * (1 + r) ^ 3 * (1 + ‖y‖) ^ (K + 5) * ‖y‖ ^ 2 := by
          have : (1 + r) ^ (K + 2) ≤ (1 + r) ^ (K + 2) * (1 + r) ^ 3 := le_mul_of_one_le_right (by positivity) c3
          gcongr
      _ = _ := alg2 _ _ _ _
  have d0 : 0 < (1 + ‖x‖) ^ K * ‖x‖ ^ 2 * (1 + ‖y‖) ^ 5 := by positivity
  have n0 := norm_nonneg (D (x / y, y))
  rw [show A * ((1 + ‖x‖) ^ K)⁻¹ * (‖x‖ ^ 2)⁻¹ * (‖y‖ ^ 2 * ((1 + ‖y‖) ^ 5)⁻¹) =
    A * ‖y‖ ^ 2 / ((1 + ‖x‖) ^ K * ‖x‖ ^ 2 * (1 + ‖y‖) ^ 5) by field_simp, le_div_iff₀ d0]
  calc _ ≤ ‖D (x / y, y)‖ * ((1 + r) ^ (K + 5) * (1 + ‖y‖) ^ (K + 5) * ‖y‖ ^ 2) := by gcongr
    _ = (‖D (x / y, y)‖ * (1 + r) ^ (K + 5) * (1 + ‖y‖) ^ (K + 5)) * ‖y‖ ^ 2 := by ring
    _ ≤ _ := by gcongr
def Wt (v : ℂ) : ℝ := ∫ y : ℂ, ‖y‖ ^ (2 * v.re + 2) * (1 + ‖y‖) ^ (-((5 : ℕ) : ℝ))
theorem ker_int {D : C2 → ℂ} {K : ℕ} {A : ℝ} (hD : Dec D (K + 5) A) (k : ℤ) {v : ℂ} (h1 : -2 < v.re) (h2 : v.re < 1 / 2)
    {x : ℂ} (hx : x ≠ 0) :
    ‖∫ y, D (x / y, y) * chC k v y‖ ≤ A * ((1 + ‖x‖) ^ K)⁻¹ * (‖x‖ ^ 2)⁻¹ * Wt v := by
  have w := wint (a := 2 * v.re + 2) (b := ((5 : ℕ) : ℝ)) (by linarith) (by push_cast; linarith)
  rw [Wt, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (w.const_mul _) ?_
  filter_upwards [ae_ne0] with y hy
  rw [norm_mul, LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ hy]
  have y0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have := ker_le hD hx hy
  rw [Real.rpow_add y0, Real.rpow_neg (by positivity), Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  calc _ ≤ (A * ((1 + ‖x‖) ^ K)⁻¹ * (‖x‖ ^ 2)⁻¹ * (‖y‖ ^ 2 * ((1 + ‖y‖) ^ 5)⁻¹)) * ‖y‖ ^ (((2 : ℕ) : ℝ) * v.re) := by gcongr
    _ = _ := by push_cast; ring
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set SchwartzMap Topology Matrix
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction.Pc
theorem act_smul (g : G2) (c : ℂ) (Ψ : 𝓢(C2, ℂ)) : act g (c • Ψ) = c • act g Ψ := by
  ext p; simp [act_ap]
theorem Bf_smul_right₂ (c : ℂ) (Ψ : 𝓢(C2, ℂ)) (x y : ℂ) : Bf (c • Ψ) x y = c * Bf Ψ x y := by
  simp only [secondFactorIntegratedOperator_apply, ← integral_const_mul, SchwartzMap.smul_apply, smul_eq_mul, mul_assoc]
section
variable (l₁ l₂ : ℤ) (u₁ u₂ : ℂ)
def cg (g : G2) : ℂ := chC l₁ (u₁ + 1 / 2) g.val.det
def Wf (Φ : 𝓢(C2, ℂ)) (g : G2) : ℂ := cg l₁ u₁ g * ∫ y, Bf (act g Φ) y⁻¹ y * chC (l₂ - l₁) (u₂ - u₁ - 1) y
theorem cg_mul (h g : G2) : cg l₁ u₁ (h * g) = cg l₁ u₁ h * cg l₁ u₁ g := by
  simp [cg, Matrix.det_mul, ch_mul]
theorem Wf_smul (c : ℂ) (Φ : 𝓢(C2, ℂ)) (g : G2) : Wf l₁ l₂ u₁ u₂ (c • Φ) g = c * Wf l₁ l₂ u₁ u₂ Φ g := by
  simp only [Wf, act_smul, Bf_smul_right₂, mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only; ring
theorem Wf_rt (Φ : 𝓢(C2, ℂ)) (g : G2) : SymplecticTransfer.rt g (Wf l₁ l₂ u₁ u₂ Φ) = Wf l₁ l₂ u₁ u₂ (cg l₁ u₁ g • act g Φ) := by
  funext h
  rw [Wf_smul]
  show Wf l₁ l₂ u₁ u₂ Φ (h * g) = _
  simp only [Wf, act_mul, cg_mul]
  ring
end
theorem d1_val {a : ℂ} (ha : a ≠ 0) : (BaseChangeAndInduction.d1 a : G2).val = !![a, 0; 0, 1] := by
  unfold BaseChangeAndInduction.d1
  exact AutomorphicRepresentationsGL.toGL_val ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [Matrix.det_fin_two_of, ha]))
theorem n_val (b : ℂ) : (toGL !![1, b; 0, 1] : G2).val = !![1, b; 0, 1] :=
  AutomorphicRepresentationsGL.toGL_val ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [Matrix.det_fin_two_of]))
theorem J_val : (SymplecticTransfer.Jn 2 ℂ : G2).val = !![0, 1; 1, 0] := by
  ext i j
  rw [SymplecticTransfer.Jn_val]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev]
theorem Bf_d1 {a : ℂ} (ha : a ≠ 0) (Ψ : 𝓢(C2, ℂ)) (x y : ℂ) : Bf (act (BaseChangeAndInduction.d1 a) Ψ) x y = Bf Ψ (x * a) y := by
  simp only [secondFactorIntegratedOperator_apply, act_ap, d1_val ha, Rf]
  simp
theorem Bf_n (b : ℂ) (Ψ : 𝓢(C2, ℂ)) (x y : ℂ) :
    Bf (act (toGL !![1, b; 0, 1]) Ψ) x y = psi (x * b * y) * Bf Ψ x y := by
  have e : ∀ z, Rf !![1, b; 0, 1] (x, z) = (x, x * b + z) := fun z => by simp [Rf]
  simp only [secondFactorIntegratedOperator_apply, act_ap, n_val, e, ← integral_const_mul]
  rw [← integral_add_left_eq_self (μ := volume) (fun z : ℂ => psi (x * b * y) * (Ψ (x, z) * psi (z * -y))) (x * b)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  have : (x * b + z) * -y = -(x * b * y) + z * -y := by ring
  have p : psi (x * b * y) ≠ 0 := by intro h; simpa [h] using norm_psi (x * b * y)
  rw [this, psi_add, psi_neg]
  field_simp
theorem s_val (z : ℂˣ) : (Matrix.GeneralLinearGroup.scalar _ z : G2).val = !![(z : ℂ), 0; 0, z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar]
theorem Bf_s (z : ℂˣ) (Ψ : 𝓢(C2, ℂ)) (x y : ℂ) :
    Bf (act (Matrix.GeneralLinearGroup.scalar _ z) Ψ) x y = ((‖(z : ℂ)‖ ^ 2)⁻¹ : ℝ) * Bf Ψ (z * x) (y / z) := by
  have e : ∀ w, Rf !![(z : ℂ), 0; 0, z] (x, w) = (z * x, z * w) := fun w => by simp [Rf, mul_comm]
  have z0 : (z : ℂ) ≠ 0 := z.ne_zero
  have := int_scale z0 fun w => Ψ (z * x, w) * psi (w * -(y / z))
  simp only [secondFactorIntegratedOperator_apply, act_ap, s_val, e]
  rw [← this]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only
  congr 2
  field_simp
section
variable (l₁ l₂ : ℤ) (u₁ u₂ : ℂ)
theorem det_n (b : ℂ) : (toGL !![1, b; 0, 1] : G2).val.det = 1 := by
  rw [n_val]; simp [Matrix.det_fin_two_of]
theorem Wf_n (Φ : 𝓢(C2, ℂ)) (b : ℂ) (g : G2) :
    Wf l₁ l₂ u₁ u₂ Φ (toGL !![1, b; 0, 1] * g) = psi b * Wf l₁ l₂ u₁ u₂ Φ g := by
  have c1 : cg l₁ u₁ (toGL !![1, b; 0, 1]) = 1 := by
    simp [cg, det_n, chC]
  have e : ∫ y, psi (y⁻¹ * b * y) * Bf (act g Φ) y⁻¹ y * chC (l₂ - l₁) (u₂ - u₁ - 1) y =
      psi b * ∫ y, Bf (act g Φ) y⁻¹ y * chC (l₂ - l₁) (u₂ - u₁ - 1) y := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne0] with y hy
    have : y⁻¹ * b * y = b := by field_simp
    simp only [this]; ring
  simp only [Wf, act_mul, Bf_n, cg_mul, c1, one_mul, e]
  ring
theorem Wf_s (Φ : 𝓢(C2, ℂ)) (z : ℂˣ) (g : G2) :
    Wf l₁ l₂ u₁ u₂ Φ (Matrix.GeneralLinearGroup.scalar _ z * g) = chC (l₁ + l₂) (u₁ + u₂) z * Wf l₁ l₂ u₁ u₂ Φ g := by
  have z0 : (z : ℂ) ≠ 0 := z.ne_zero
  have c1 : cg l₁ u₁ (Matrix.GeneralLinearGroup.scalar _ z) = chC l₁ (u₁ + 1 / 2) z * chC l₁ (u₁ + 1 / 2) z := by
    simp only [cg, s_val, Matrix.det_fin_two_of]
    rw [← ch_mul]; simp
  set k := chC (l₂ - l₁) (u₂ - u₁ - 1)
  have c2 : chC l₁ (u₁ + 1 / 2) z * chC l₁ (u₁ + 1 / 2) z * k z = chC (l₁ + l₂) (u₁ + u₂) z := by
    simp only [k]
    rw [chC_mul _ _ _ _ z0, chC_mul _ _ _ _ z0]
    congr 1
    · ring
    · ring
  have hk : ∀ t, k (z * t) = k z * k t := ch_mul _ _ _
  set Ψ := act g Φ
  have e := int_scale z0 fun y => Bf Ψ (z * y⁻¹) (y / z) * k y
  have e1 : ∫ y, Bf (act (Matrix.GeneralLinearGroup.scalar _ z) Ψ) y⁻¹ y * k y =
      ((‖(z : ℂ)‖ ^ 2)⁻¹ : ℝ) * ∫ y, Bf Ψ (z * y⁻¹) (y / z) * k y := by
    simp only [Bf_s, mul_assoc, integral_const_mul]
  have e2 : ∫ t : ℂ, Bf Ψ ((z : ℂ) * ((z : ℂ) * t)⁻¹) ((z : ℂ) * t / z) * k ((z : ℂ) * t) = k z * ∫ t, Bf Ψ t⁻¹ t * k t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have a1 : (z : ℂ) * (z * t)⁻¹ = t⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ z0, one_mul]
    have a2 : (z : ℂ) * t / z = t := by field_simp
    simp only [a1, a2, hk]; ring
  rw [e2] at e
  rw [Wf, act_mul, cg_mul, c1, e1, ← e, Wf, ← c2]
  ring
theorem Wf_d1 (Φ : 𝓢(C2, ℂ)) {x : ℂ} (hx : x ≠ 0) (g : G2) : Wf l₁ l₂ u₁ u₂ Φ (BaseChangeAndInduction.d1 x * g) =
    chC l₁ (u₁ + 1 / 2) x * cg l₁ u₁ g * ∫ y, Bf (act g Φ) (x / y) y * chC (l₂ - l₁) (u₂ - u₁ - 1) y := by
  have c1 : cg l₁ u₁ (BaseChangeAndInduction.d1 x) = chC l₁ (u₁ + 1 / 2) x := by
    simp [cg, d1_val hx, Matrix.det_fin_two_of]
  simp only [Wf, act_mul, cg_mul, c1, Bf_d1 hx]
  congr 2
  ext y
  rw [show y⁻¹ * x = x / y by field_simp]
end
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set SchwartzMap Topology Matrix
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction.Pc
theorem act_one (Ψ : 𝓢(C2, ℂ)) : act 1 Ψ = Ψ := by
  ext p; simp [act_ap, Rf_one]
theorem Bf_cont1 (Ψ : 𝓢(C2, ℂ)) : Continuous fun p : C2 => Bf Ψ p.1 p.2 := by
  have := (continuous_sum_conj_mul Ψ).comp (continuous_const.prodMk continuous_id : Continuous fun p : C2 => ((1 : G2), p))
  simpa [Function.comp_def, act_one] using this
theorem Bf_ms (Ψ : 𝓢(C2, ℂ)) : Measurable fun p : C2 => Bf Ψ p.1 p.2 := (Bf_cont1 Ψ).measurable
theorem Bf_dec (Φ : 𝓢(C2, ℂ)) (M : ℕ) : ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ g : G2, Dec (fun p => Bf (act g Φ) p.1 p.2) M (C * hG g ^ b) := by
  obtain ⟨C, b, C0, h⟩ := BB Φ M
  exact ⟨C, b, C0, fun g u v => h g u v⟩
theorem det_ne (g : G2) : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
theorem det_le (g : G2) : ‖g.val.det‖ ≤ hG g ^ 2 := by
  have nn := fun i j => norm_nonneg (g.val i j)
  have nn' := fun i j => norm_nonneg ((g⁻¹).val i j)
  have e : ‖g.val 0 0‖ + ‖g.val 0 1‖ + ‖g.val 1 0‖ + ‖g.val 1 1‖ ≤ hG g := by
    simp only [hG, Fin.sum_univ_two]
    linarith [nn' 0 0, nn' 0 1, nn' 1 0, nn' 1 1]
  rw [Matrix.det_fin_two]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have s0 : 0 ≤ ‖g.val 0 0‖ + ‖g.val 0 1‖ + ‖g.val 1 0‖ + ‖g.val 1 1‖ := by
    linarith [nn 0 0, nn 0 1, nn 1 0, nn 1 1]
  have s1 := pow_le_pow_left₀ s0 e 2
  refine le_trans ?_ s1
  nlinarith [mul_nonneg (nn 0 0) (nn 0 1), mul_nonneg (nn 0 0) (nn 1 0), mul_nonneg (nn 0 0) (nn 1 1),
    mul_nonneg (nn 0 1) (nn 1 0), mul_nonneg (nn 0 1) (nn 1 1), mul_nonneg (nn 1 0) (nn 1 1),
    sq_nonneg ‖g.val 0 0‖, sq_nonneg ‖g.val 0 1‖, sq_nonneg ‖g.val 1 0‖, sq_nonneg ‖g.val 1 1‖]
theorem dom_gen2 {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {F : X → ℂ → ℂ} {h : X → ℝ} {bd : ℂ → ℝ}
    (hc : Continuous h) (h1 : ∀ q, 0 ≤ h q) (hm : ∀ q, Measurable (F q)) (hcont : ∀ y, y ≠ 0 → Continuous fun q => F q y)
    (hi : Integrable bd) (b0 : ∀ y, 0 ≤ bd y) {C : ℝ} (C0 : 0 ≤ C) {b : ℕ} (hb : ∀ q y, y ≠ 0 → ‖F q y‖ ≤ C * h q ^ b * bd y) :
    Continuous fun q => ∫ y, F q y := by
  rw [continuous_iff_continuousAt]
  intro q0
  have hnb : ∀ᶠ q : X in 𝓝 q0, h q < h q0 + 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp)
  have h0 := h1 q0
  refine continuousAt_of_dominated (F := F) (bound := fun y => (C * (h q0 + 1) ^ b) * bd y) ?_ ?_ (hi.const_mul _) ?_
  · exact .of_forall fun q => (hm q).aestronglyMeasurable
  · filter_upwards [hnb] with q hq
    filter_upwards [ae_ne0] with y hy
    refine (hb q y hy).trans ?_
    have := h1 q
    have := b0 y
    gcongr
  · filter_upwards [ae_ne0] with y hy
    exact (hcont y hy).continuousAt
section
variable (l₁ l₂ : ℤ) (u₁ u₂ : ℂ)
theorem cg_cont : Continuous (cg l₁ u₁) := by
  have c : ContinuousOn (chC l₁ (u₁ + 1 / 2)) {x | x ≠ 0} := (contDiffOn_complexCharHom l₁ (u₁ + 1 / 2)).continuousOn
  have d : Continuous fun g : G2 => g.val.det := (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℂ)).matrix_det
  exact c.comp_continuous d det_ne
theorem Wf_cont (hη : |(u₂ - u₁).re| < 1) (Φ : 𝓢(C2, ℂ)) : Continuous (Wf l₁ l₂ u₁ u₂ Φ) := by
  obtain ⟨C, b, C0, hC⟩ := Bf_dec Φ 5
  refine (cg_cont l₁ u₁).mul ?_
  set k := chC (l₂ - l₁) (u₂ - u₁ - 1)
  have km : Measurable k := LocalHarmonicAnalysis.Lr.Z.measurable_chC₂ _ _
  obtain ⟨h1, h2⟩ := abs_lt.1 hη
  have w := wint (a := 2 * (u₂ - u₁).re) (b := ((5 : ℕ) : ℝ)) (by linarith) (by push_cast; linarith)
  have hp : Measurable fun y : ℂ => ((y⁻¹, y) : C2) := by fun_prop
  refine dom_gen2 (F := fun g y => Bf (act g Φ) y⁻¹ y * k y) (bd := fun y => ‖y‖ ^ (2 * (u₂ - u₁).re) * (1 + ‖y‖) ^ (-((5 : ℕ) : ℝ)))
    hG_cont (fun g => by have := one_le_hG g; linarith) (fun g => ((Bf_ms (act g Φ)).comp hp).mul km) (fun y _ => ?_) w (fun y => by positivity)
    C0 (b := b) (fun g y hy => ?_)
  · exact ((continuous_sum_conj_mul Φ).comp (continuous_id.prodMk continuous_const : Continuous fun g : G2 => (g, y⁻¹, y))).mul continuous_const
  · have y0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have a := ker_le (K := 0) (hC g) (x := 1) one_ne_zero hy
    simp only [norm_one, one_pow, pow_zero, inv_one, mul_one, one_div] at a
    rw [norm_mul, LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ hy]
    have e : ‖y‖ ^ (2 * (u₂ - u₁ - 1).re) = ‖y‖ ^ (2 * (u₂ - u₁).re) * (‖y‖ ^ 2)⁻¹ := by
      rw [show 2 * (u₂ - u₁ - 1).re = 2 * (u₂ - u₁).re + ((-2 : ℤ) : ℝ) by simp; ring, Real.rpow_add y0, Real.rpow_intCast]
      simp [_root_.zpow_neg]
    have n1 := one_le_hG g
    rw [e, Real.rpow_neg (by positivity), Real.rpow_natCast]
    calc _ ≤ (C * hG g ^ b * (‖y‖ ^ 2 * ((1 + ‖y‖) ^ 5)⁻¹)) * (‖y‖ ^ (2 * (u₂ - u₁).re) * (‖y‖ ^ 2)⁻¹) := by gcongr
      _ = _ := by field_simp
theorem Wf_bd (hu : |u₁.re| < 1 / 2) (hη : |(u₂ - u₁).re| < 1) (Φ : 𝓢(C2, ℂ)) (N : ℕ) : ∃ (C : ℝ) (B : ℕ), ∀ (x : ℂ) (g : G2), x ≠ 0 →
    ‖Wf l₁ l₂ u₁ u₂ Φ (BaseChangeAndInduction.d1 x * g)‖ * ‖x‖ ^ 2 * (1 + ‖x‖) ^ N ≤ C * hG g ^ B := by
  obtain ⟨C, b, C0, hC⟩ := Bf_dec Φ (N + 2 + 5)
  obtain ⟨h1, h2⟩ := abs_lt.1 hη
  obtain ⟨h3, h4⟩ := abs_lt.1 hu
  set v := u₂ - u₁ - 1 with hv
  have vr : v.re = (u₂ - u₁).re - 1 := by simp [hv]
  have W0 : 0 ≤ Wt v := integral_nonneg fun y => by positivity
  refine ⟨C * Wt v, b + 4, fun x g hx => ?_⟩
  rw [Wf_d1 _ _ _ _ Φ hx g, norm_mul, norm_mul]
  have k := ker_int (hC g) (l₂ - l₁) (v := v) (by linarith) (by linarith) hx
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have g1 := one_le_hG g
  have d0 : 0 < ‖g.val.det‖ := norm_pos_iff.2 (det_ne g)
  have e1 : 0 < 2 * (u₁ + 1 / 2).re := by simp; linarith
  have e2 : 2 * (u₁ + 1 / 2).re < 2 := by simp; linarith
  set e := 2 * (u₁ + 1 / 2).re
  have p1 : ‖chC l₁ (u₁ + 1 / 2) x‖ ≤ (1 + ‖x‖) ^ 2 := by
    rw [LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ hx]
    calc ‖x‖ ^ e ≤ (1 + ‖x‖) ^ e := by gcongr; linarith
      _ ≤ (1 + ‖x‖) ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      _ = _ := Real.rpow_natCast _ _
  have p2 : ‖cg l₁ u₁ g‖ ≤ hG g ^ 4 := by
    rw [cg, LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ (det_ne g)]
    have g2 : 1 ≤ hG g ^ 2 := one_le_pow₀ g1
    calc ‖g.val.det‖ ^ e ≤ (hG g ^ 2) ^ e := by
          have := det_le g
          gcongr
      _ ≤ (hG g ^ 2) ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le g2 (by push_cast; linarith)
      _ = _ := by rw [Real.rpow_natCast]; ring
  calc _ ≤ ((1 + ‖x‖) ^ 2 * hG g ^ 4 * (C * hG g ^ b * ((1 + ‖x‖) ^ (N + 2))⁻¹ * (‖x‖ ^ 2)⁻¹ * Wt v)) * ‖x‖ ^ 2 * (1 + ‖x‖) ^ N := by
        gcongr
    _ = _ := by field_simp; ring
theorem dk2 : dk ℂ = 2 := by simp [dk]
theorem Wf_int {α σ : ℝ} (hσ : α < σ) (h1 : |u₁.re| ≤ α) (h2 : |u₂.re| ≤ α) (Φ : 𝓢(C2, ℂ)) :
    Integrable fun x : ℂ => ‖Wf l₁ l₂ u₁ u₂ Φ (BaseChangeAndInduction.d1 x)‖ * ‖x‖ ^ (dk ℂ * (σ - 1 / 2) - dk ℂ) := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  set M := ⌈4 * σ + 1⌉₊
  have hM : 4 * σ + 1 ≤ M := Nat.le_ceil _
  obtain ⟨C, b, C0, hC⟩ := Bf_dec Φ M
  have hD := hC 1
  rw [act_one] at hD
  set v₁ := u₁ + (σ : ℂ) - 1 with h₁
  set v₂ := u₂ + (σ : ℂ) - 1 with h₂
  have r1 : v₁.re = u₁.re + σ - 1 := by simp [h₁]
  have r2 : v₂.re = u₂.re + σ - 1 := by simp [h₂]
  have σ0 : 0 ≤ α := le_trans (abs_nonneg _) h1
  have U := (unf (Bf_ms Φ) hD l₁ l₂ (v₁ := v₁) (v₂ := v₂) (by rw [r1]; linarith) (by rw [r2]; linarith)
    (by rw [r1]; linarith) (by rw [r2]; linarith)).1
  refine U.norm.congr ?_
  filter_upwards [ae_ne0] with x hx
  have c1 : cg l₁ u₁ 1 = 1 := by simp [cg, chC]
  have e := Wf_d1 l₁ l₂ u₁ u₂ Φ hx 1
  rw [mul_one, act_one, c1, mul_one] at e
  rw [e, show v₂ - v₁ - 1 = u₂ - u₁ - 1 by rw [h₁, h₂]; ring, norm_mul, norm_mul, LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ hx, LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ hx, dk2]
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [mul_right_comm, ← Real.rpow_add x0, r1]
  congr 2
  simp; ring
end
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set MvPolynomial
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z RankinSelbergTheory.E1
open scoped Real
noncomputable section
namespace BaseChangeAndInduction.Pc
theorem tateR' (e : ℕ) {v : ℂ} (hv : -1 < v.re) :
    ∫ t : ℝ, cexp (-π * (‖t‖ : ℂ) ^ 2) * chR e v t = if Even e then Gammaℝ (v + 1) else 0 := by
  let f : ℝ → ℂ := fun t => cexp (-π * (‖t‖ : ℂ) ^ 2) * chR e v t
  have p : EqOn f (fun r : ℝ => (r : ℂ) ^ (v + 1 - 1) * cexp (-π * (r : ℂ) ^ 2)) (Ioi 0) := fun r hr => by
    have hr : 0 < r := hr
    simp [f, chR, hr, abs_of_pos hr, mul_comm]
  have q (t) : f (-t) = (-1) ^ e * f t := by
    simp only [f, chR, norm_neg, abs_neg, Left.sign_neg, SignType.coe_neg, ofReal_neg]; rw [neg_pow]; ring
  have i : IntegrableOn f (Ioi 0) := by
    rw [integrableOn_congr_fun p measurableSet_Ioi]
    by_contra k
    have := rad (a := v + 1) (by simp; linarith)
    rw [integral_undef k] at this
    exact Gammaℝ_ne_zero_of_re_pos (s := v + 1) (by simp; linarith) (by linear_combination -2 * this)
  have i' : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self volume]
    refine (MeasurableEmbedding.integrableOn_map_iff (Homeomorph.neg ℝ).measurableEmbedding).2 ?_
    show IntegrableOn (fun x => f (-x)) (Neg.neg ⁻¹' Iic 0)
    simp only [Function.comp_def, q, neg_preimage, neg_Iic, neg_zero]
    exact ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 i).const_mul _
  show ∫ t, f t = _
  rw [← intervalIntegral.integral_Iic_add_Ioi i' i, ← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
  simp only [q, integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi p, rad (by simp; linarith)]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; ring
def psiR (x : ℝ) : ℂ := cexp (2 * π * I * (x : ℂ))
theorem psiR_cont : Continuous psiR := by unfold psiR; fun_prop
@[simp] theorem norm_psiR (x : ℝ) : ‖psiR x‖ = 1 := by
  have : (2 * π * I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [psiR, this, Complex.norm_exp_ofReal_mul_I]
def FTR (f : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x, f x * psiR (x * y)
def TTR (e : ℕ) (w : ℂ) (f : ℝ → ℂ) : ℂ := ∫ x, f x * chR e (w - 1) x
structure TCR (f : ℝ → ℂ) : Prop where
  ms : Measurable f
  dec : ∃ C : ℝ, ∀ x, ‖f x‖ * (1 + |x|) ^ 2 ≤ C
theorem ae_ne0R : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff, measure_singleton]
theorem measurable_chR (e v) : Measurable (chR e v) := by
  have : chR e v = fun x : ℝ => chC e (v / 2) x := funext (realChar_eq_complexChar e v)
  rw [this]
  exact (LocalHarmonicAnalysis.Lr.Z.measurable_chC₂ _ _).comp Complex.measurable_ofReal
theorem chR_norm (e v) {t : ℝ} (h : t ≠ 0) : ‖chR e v t‖ = |t| ^ v.re := by
  have p : 0 < |t| := abs_pos.2 h
  have s : ‖((SignType.sign t : ℝ) : ℂ)‖ = 1 := by
    rcases lt_or_gt_of_ne h with h | h <;> simp [h]
  simp only [chR, norm_mul, norm_pow, s, one_pow, one_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos p]
theorem chR_mul' (e v a b) : chR e v (a * b) = chR e v a * chR e v b := by
  rw [← realCharHom_apply, ← realCharHom_apply, ← realCharHom_apply, map_mul]
theorem wintR {a b : ℝ} (ha : -1 < a) (hb : a - b < -1) : Integrable fun y : ℝ => |y| ^ a * (1 + |y|) ^ (-b) := by
  refine (integrable_fun_norm_addHaar (E := ℝ) volume (f := fun r : ℝ => r ^ a * (1 + r) ^ (-b))).2 ?_
  simp only [Module.finrank_self, smul_eq_mul, Nat.sub_self, pow_zero, one_mul]
  have hb0 : 0 < b := by linarith
  have hm : Measurable fun r : ℝ => r ^ a * (1 + r) ^ (-b) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun r : ℝ => r ^ a) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' ha)
    refine Integrable.mono' h1 hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_))
    have r0 : 0 < r := hr.1
    rw [Real.norm_of_nonneg (by positivity)]
    have : (1 + r) ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have p : 0 ≤ r ^ a := by positivity
    simpa using mul_le_mul_of_nonneg_left this p
  · have h1 : IntegrableOn (fun r : ℝ => r ^ (a - b)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt hb one_pos
    refine Integrable.mono' h1 hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_))
    have r0 : 0 < r := lt_trans one_pos hr
    rw [Real.norm_of_nonneg (by positivity), sub_eq_add_neg, Real.rpow_add r0]
    have : (1 + r) ^ (-b) ≤ r ^ (-b) := Real.rpow_le_rpow_of_nonpos r0 (by linarith) (by linarith)
    have p : 0 ≤ r ^ a := by positivity
    exact mul_le_mul_of_nonneg_left this p
theorem int_decR {f : ℝ → ℂ} (hf : TCR f) (e : ℕ) {v : ℂ} (h1 : -1 < v.re) (h2 : v.re < 1) : Integrable fun z => f z * chR e v z := by
  obtain ⟨C, hC⟩ := hf.dec
  have w := (wintR (a := v.re) (b := ((2 : ℕ) : ℝ)) h1 (by push_cast; linarith)).const_mul C
  refine Integrable.mono' w (hf.ms.aestronglyMeasurable.mul (measurable_chR e v).aestronglyMeasurable) ?_
  filter_upwards [ae_ne0R] with z hz
  rw [norm_mul, chR_norm _ _ hz]
  have := mul_le_mul_of_nonneg_right (dec_le (abs_nonneg z) (hC z)) (by positivity : 0 ≤ |z| ^ v.re)
  linarith
theorem TCR.int {f} (h : TCR f) : Integrable f := by
  have := int_decR h 0 (v := 0) (by simp) (by simp)
  refine this.congr ?_
  filter_upwards [ae_ne0R] with z hz
  simp [chR, abs_pos.2 hz, ne_of_gt (abs_pos.2 hz)]
theorem int_scaleR {t : ℝ} (ht : t ≠ 0) (F : ℝ → ℂ) : ∫ b, F (t * b) = ((|t|)⁻¹ : ℝ) * ∫ b, F b := by
  rw [Measure.integral_comp_mul_left, abs_inv, Complex.real_smul]
theorem int_scaleR' {t : ℝ} (ht : t ≠ 0) (F : ℝ → ℝ) : ∫ b, F (t * b) = (|t|)⁻¹ * ∫ b, F b := by
  rw [Measure.integral_comp_mul_left, abs_inv, smul_eq_mul]
theorem shearR {K : ℝ × ℝ → ℂ} (hm : Measurable K) (hK : Integrable K (volume.prod volume)) :
    Integrable (fun p : ℝ × ℝ => K (p.1, p.2 * p.1) * ((|p.1| : ℝ) : ℂ)) (volume.prod volume) ∧
      ∫ p : ℝ × ℝ, K (p.1, p.2 * p.1) * ((|p.1| : ℝ) : ℂ) ∂(volume.prod volume) = ∫ p, K p ∂(volume.prod volume) := by
  have m2 : Measurable fun p : ℝ × ℝ => K (p.1, p.2 * p.1) * ((|p.1| : ℝ) : ℂ) := by
    refine (hm.comp ?_).mul ?_ <;> fun_prop
  have sc : ∀ b : ℝ, b ≠ 0 → ∀ F : ℝ → ℂ, ∫ t, F (t * b) * ((|b| : ℝ) : ℂ) = ∫ a, F a := by
    intro b hb F
    simp only [mul_comm _ b]
    rw [integral_mul_const, int_scaleR hb]
    have : ((|b| : ℝ) : ℂ) ≠ 0 := by simpa using hb
    push_cast; field_simp
  have i2 : Integrable (fun p : ℝ × ℝ => K (p.1, p.2 * p.1) * ((|p.1| : ℝ) : ℂ)) (volume.prod volume) := by
    refine (integrable_prod_iff m2.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hK.prod_right_ae, ae_ne0R] with b h hb
      simp only [mul_comm _ b]
      exact (h.comp_mul_left' hb).mul_const _
    · refine (hK.norm.integral_prod_left).congr ?_
      filter_upwards [ae_ne0R] with b hb
      have := sc b hb fun a => ((‖K (b, a)‖ : ℝ) : ℂ)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← this]
      congr 1; ext t; push_cast; ring
  refine ⟨i2, ?_⟩
  rw [integral_prod _ i2, integral_prod _ hK]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0R] with b hb
  exact sc b hb fun a => K (b, a)
theorem sgn2 {b : ℝ} (hb : b ≠ 0) (e : ℕ) : ((SignType.sign b : ℝ) : ℂ) ^ (e + e) = 1 := by
  rcases lt_or_gt_of_ne hb with h | h
  · simp [h, ← two_mul]
  · simp [h]
theorem realCharacter_mul_norm_cpow {b : ℝ} (hb : b ≠ 0) (e : ℕ) (w : ℂ) : chR e (-w) b * chR e (w - 1) b * ((|b| : ℝ) : ℂ) = 1 := by
  rw [chR_mul _ _ _ _ hb, chR, sgn2 hb, one_mul, show -w + (w - 1) = -1 by ring, cpow_neg_one]
  have : ((|b| : ℝ) : ℂ) ≠ 0 := by simpa using hb
  field_simp
theorem tt_mulR {f G : ℝ → ℂ} (hf : TCR f) (hG : TCR G) (e : ℕ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    TTR e w f * TTR e (1 - w) G = ∫ t, chR e (w - 1) t * ∫ b, f (t * b) * G b := by
  set χ := chR e (w - 1)
  set χ' := chR e (-w)
  have e1 : TTR e (1 - w) G = ∫ z, G z * χ' z := by simp [TTR, χ']
  have K := (int_decR hG e (v := -w) (by simpa using h1) (by simp; linarith)).mul_prod
    (int_decR hf e (v := w - 1) (by simpa using h0) (by simp; linarith))
  have mχ := measurable_chR e (w - 1)
  have mχ' := measurable_chR e (-w)
  have mK : Measurable fun p : ℝ × ℝ => (G p.1 * χ' p.1) * (f p.2 * χ p.2) :=
    ((hG.ms.comp measurable_fst).mul (mχ'.comp measurable_fst)).mul
      ((hf.ms.comp measurable_snd).mul (mχ.comp measurable_snd))
  obtain ⟨i2, e2⟩ := shearR mK K
  have sw := integral_integral_swap (f := fun b t : ℝ => (G b * χ' b) * (f (t * b) * χ (t * b)) * ((|b| : ℝ) : ℂ)) i2
  rw [integral_prod _ i2] at e2
  rw [e1, TTR, mul_comm, ← integral_prod_mul (f := fun z => G z * χ' z) (g := fun z => f z * χ z), ← e2]
  simp only at sw ⊢
  rw [sw]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0R] with b hb
  simp only [χ, chR_mul']
  have := realCharacter_mul_norm_cpow hb e w
  simp only [χ']
  linear_combination (G b * f (t * b) * chR e (w - 1) t) * this
theorem mult_formulaR {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) {t : ℝ} (ht : t ≠ 0) :
    ∫ b, f (t * b) * FTR g b = ∫ b, g (t * b) * FTR f b := by
  have f1 : Integrable fun b => f (t * b) := hf.comp_mul_left' ht
  have I0 := f1.mul_prod hg
  have pc : Continuous fun p : ℝ × ℝ => psiR (p.2 * p.1) := psiR_cont.comp (by fun_prop)
  have I1 : Integrable (fun p : ℝ × ℝ => f (t * p.1) * g p.2 * psiR (p.2 * p.1)) (volume.prod volume) :=
    I0.mul_bdd (c := 1) pc.aestronglyMeasurable (.of_forall fun p => by simp)
  calc ∫ b, f (t * b) * FTR g b = ∫ b, ∫ c, f (t * b) * g c * psiR (c * b) := by
        refine integral_congr_ae (.of_forall fun b => ?_)
        simp only [FTR, ← integral_const_mul, mul_assoc]
    _ = ∫ c, ∫ b, f (t * b) * g c * psiR (c * b) := integral_integral_swap I1
    _ = ∫ c, g c * (((|t|)⁻¹ : ℝ) * FTR f (c / t)) := by
        refine integral_congr_ae (.of_forall fun c => ?_)
        have := int_scaleR ht fun b => f b * psiR (b * (c / t))
        have e : ∀ b, t * b * (c / t) = c * b := fun b => by field_simp
        simp only [e] at this
        have e3 : FTR f (c / t) = ∫ b, f b * psiR (b * (c / t)) := rfl
        beta_reduce
        rw [e3, ← this, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun b => ?_)
        simp only; ring
    _ = ∫ b, g (t * b) * FTR f b := by
        have := int_scaleR ht fun c => g c * FTR f (c / t)
        have e : ∀ b, t * b / t = b := fun b => by field_simp
        simp only [e] at this
        rw [this, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun c => ?_)
        simp only; ring
theorem tate_swapR {f g : ℝ → ℂ} (hf : TCR f) (hg : TCR g) (hf' : TCR (FTR f)) (hg' : TCR (FTR g)) (e : ℕ) {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re < 1) : TTR e w f * TTR e (1 - w) (FTR g) = TTR e w g * TTR e (1 - w) (FTR f) := by
  rw [tt_mulR hf hg' e h0 h1, tt_mulR hg hf' e h0 h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0R] with t ht
  rw [mult_formulaR hf.int hg.int ht]
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set MvPolynomial
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z RankinSelbergTheory.E1
open scoped Real
noncomputable section
namespace BaseChangeAndInduction.Pc
abbrev M1R := Mt ℝ 1
def eMR : ℝ ≃L[ℝ] M1R :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ (Fin 1 → ℝ)).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm
theorem eMR_ap (z : ℝ) (i j) : eMR z i j = z := rfl
def μ1R : Measure M1R := Measure.map eMR volume
instance : μ1R.IsAddHaarMeasure := eMR.isAddHaarMeasure_map volume
theorem int_M1R (F : M1R → ℂ) : ∫ x, F x ∂μ1R = ∫ z, F (eMR z) :=
  eMR.toHomeomorph.measurableEmbedding.integral_map F
theorem FF_powR (m : ℕ) (hm : m < 2) : RankinSelbergTheory.E1.FF (n := 1) (dR (-I)) ((X ((), p0) : PP Unit 1) ^ m) = I ^ m • (X ((), p0) : PP Unit 1) ^ m := by
  have h0 := RankinSelbergTheory.E1.FF_map_C (n := 1) (dR (-I)) 1
  simp only [map_one] at h0
  interval_cases m
  · simpa using h0
  · have := RankinSelbergTheory.E1.FF_mul_X (n := 1) (dR (-I)) 1 ((), p0)
    rw [one_mul, h0] at this
    simp only [pow_one]
    rw [this]
    have p : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp [DF, DD_apply, dR, rv2, p0, smul_smul]
def tuR (m : ℕ) (x : ℝ) : ℂ := (x : ℂ) ^ m * cexp (-π * (‖x‖ : ℂ) ^ 2)
theorem gs_eMR (x : ℝ) : gs π (eMR x) = cexp (-π * (‖x‖ : ℂ) ^ 2) := by
  simp [gs, qq, eMR_ap]
  rw [show ((|x| : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 by rw [← ofReal_pow, sq_abs, ofReal_pow]]
theorem ep_eMR (x y : ℝ) : ep (eMR x) (eMR y) = psiR (x * y) := by
  simp [ep, br, psiR, eMR_ap]
theorem ev_eMR (m : ℕ) (x : ℝ) : LocalHarmonicAnalysis.Lr.Z.ev τR (eMR x) ((X ((), p0) : PP Unit 1) ^ m) = (x : ℂ) ^ m := by
  simp [LocalHarmonicAnalysis.Lr.Z.ev, τR, eMR_ap]
theorem gs_oneR : ∫ x, gs π x ∂μ1R = 1 := by
  rw [int_M1R]
  simp only [gs_eMR]
  have := tateR' 0 (v := 0) (by simp)
  simp [chR] at this
  simp only [neg_mul, Real.norm_eq_abs]
  rw [this]
theorem ft_tuR (m : ℕ) (hm : m < 2) (y : ℝ) : FTR (tuR m) y = I ^ m * (y : ℂ) ^ m * cexp (-π * (‖y‖ : ℂ) ^ 2) := by
  have := ft RankinSelbergTheory.E1.tauR μ1R ((X ((), p0) : PP Unit 1) ^ m) (eMR y)
  rw [gs_oneR, int_M1R, FF_powR m hm] at this
  simp only [ev_eMR, ep_eMR, gs_eMR] at this
  have e : FTR (tuR m) y = ∫ x : ℝ, (x : ℂ) ^ m * cexp (-π * (‖x‖ : ℂ) ^ 2) * psiR (x * y) := rfl
  rw [e, this]
  simp [LocalHarmonicAnalysis.Lr.Z.ev, τR, eMR_ap]
theorem tc_tuR (m : ℕ) : TCR (tuR m) := by
  refine ⟨by unfold tuR; fun_prop, (m + 2).factorial * Real.exp 2, fun x => ?_⟩
  have := gdec (m + 2) ‖x‖ (norm_nonneg x)
  refine le_trans ?_ this
  simp only [tuR, norm_mul, norm_pow, Complex.norm_real, gnorm, Real.norm_eq_abs]
  have e : |x| ^ m ≤ (1 + |x|) ^ m := by gcongr; linarith
  calc _ = |x| ^ m * (1 + |x|) ^ 2 * Real.exp (-π * |x| ^ 2) := by ring
    _ ≤ (1 + |x|) ^ m * (1 + |x|) ^ 2 * Real.exp (-π * |x| ^ 2) := by gcongr
    _ = _ := by ring
theorem TC_fourier_of_schwartz_tuR (m : ℕ) (hm : m < 2) : TCR (FTR (tuR m)) := by
  have e : FTR (tuR m) = fun y : ℝ => I ^ m * tuR m y := by
    ext y; rw [ft_tuR m hm, tuR]; ring
  rw [e]
  obtain ⟨ms, C, hC⟩ := tc_tuR m
  exact ⟨ms.const_mul _, C, fun x => by simpa using hC x⟩
theorem pow_eq_chR (m : ℕ) {x : ℝ} (hx : x ≠ 0) : (x : ℂ) ^ m = chR m m x := by
  rw [chR, cpow_natCast]
  rcases lt_or_gt_of_ne hx with h | h
  · have : (x : ℂ) = (-1) * ((|x| : ℝ) : ℂ) := by rw [abs_of_neg h]; push_cast; ring
    rw [this, mul_pow]
    simp [h]
  · simp [h, abs_of_pos h]
theorem tt_tuR (e : ℕ) {w : ℂ} (h : 0 < w.re) : TTR e w (tuR (e % 2)) = Gammaℝ (w + (e % 2 : ℕ)) := by
  have m0 : (0 : ℝ) ≤ ((e % 2 : ℕ) : ℝ) := by positivity
  have t := tateR' 0 (v := w - 1 + (e % 2 : ℕ)) (by simp; push_cast at m0; linarith)
  rw [if_pos (by simp)] at t
  rw [show w - 1 + ((e % 2 : ℕ) : ℂ) + 1 = w + (e % 2 : ℕ) by ring] at t
  rw [← t, TTR]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0R] with x hx
  rw [tuR, pow_eq_chR _ hx, mul_right_comm, chR_mul _ _ _ _ hx, realChar_congr_mod_two (e' := 0) (by omega) (add_comm _ _) hx]
  ring
theorem tt_ft_tuR (e : ℕ) {w : ℂ} (h : w.re < 1) :
    TTR e (1 - w) (FTR (tuR (e % 2))) = I ^ (e % 2) * Gammaℝ (1 - w + (e % 2 : ℕ)) := by
  have m0 : (0 : ℝ) ≤ ((e % 2 : ℕ) : ℝ) := by positivity
  have t := tateR' 0 (v := ((e % 2 : ℕ) : ℂ) - w) (by simp; push_cast at m0; linarith)
  rw [if_pos (by simp)] at t
  rw [show ((e % 2 : ℕ) : ℂ) - w + 1 = 1 - w + (e % 2 : ℕ) by ring] at t
  rw [← t, TTR, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0R] with x hx
  rw [ft_tuR _ (Nat.mod_lt _ two_pos), pow_eq_chR _ hx]
  rw [show 1 - w - 1 = -w by ring]
  have c := chR_mul (e % 2) ((e % 2 : ℕ) : ℂ) e (-w) hx
  rw [realChar_congr_mod_two (e' := 0) (by omega) (sub_eq_add_neg _ _).symm hx] at c
  rw [← c]; ring
theorem tate_integral_gaussian_real_fe {f : ℝ → ℂ} (hf : TCR f) (hf' : TCR (FTR f)) (e : ℕ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    TTR e (1 - w) (FTR f) = gR e 0 w * TTR e w f := by
  have hm := Nat.mod_lt e two_pos
  have key := tate_swapR hf (tc_tuR (e % 2)) hf' (TC_fourier_of_schwartz_tuR _ hm) e h0 h1
  rw [tt_tuR e h0, tt_ft_tuR e h1] at key
  have m0 : (0 : ℝ) ≤ ((e % 2 : ℕ) : ℝ) := by positivity
  have g0 : Gammaℝ (w + (e % 2 : ℕ)) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; push_cast at m0; linarith)
  have g1 : Gammaℝ (1 - w + (e % 2 : ℕ)) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; push_cast at m0; linarith)
  simp only [gR, RankinSelbergTheory.iR, add_zero, sub_zero]
  field_simp
  linear_combination -key
end BaseChangeAndInduction.Pc
end
end
