import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.TwistedUnfolding
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.ArchimedeanCharacter
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.MinimalPolynomialFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
section
open Matrix Polynomial NumberField MeasureTheory UnitaryBaseChange.UnitaryGeometricSide
open scoped UnitaryBaseChange
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedGeometricSide
section sym
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : UnitaryBaseChange.Sym G A ι κ}
theorem twistedOrbitalIntegral_eq_of_twistedConj (μ : Measure G) [μ.IsMulLeftInvariant] (a : G → ℂ) (X y k : G) (hk : (S.θ y)⁻¹ * X * y = k) :
    ∫ x, a ((S.θ x)⁻¹ * X * x) ∂μ = ∫ x, a ((S.θ x)⁻¹ * k * x) ∂μ := by
  have hX : X = S.θ y * k * y⁻¹ := by rw [← hk]; group
  have e : ∀ x, a ((S.θ x)⁻¹ * X * x) = (fun u => a ((S.θ u)⁻¹ * k * u)) (y⁻¹ * x) := fun x => by
    have : (S.θ x)⁻¹ * X * x = (S.θ (y⁻¹ * x))⁻¹ * k * (y⁻¹ * x) := by rw [hX, map_mul, map_inv]; group
    simp only [this]
  simp_rw [e]
  exact integral_mul_left_eq_self (fun u => a ((S.θ u)⁻¹ * k * u)) y⁻¹
theorem integrable_twistedOrbital_of_elliptic {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {a : G → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (X y k : G) (hk : (S.θ y)⁻¹ * X * y = k) (hE : S.Ell k) : Integrable (fun x => a ((S.θ x)⁻¹ * X * x)) μ := by
  have hc : Continuous fun x => a ((S.θ x)⁻¹ * X * x) :=
    ha.comp (((S.θ_cont.inv).mul continuous_const).mul continuous_id)
  refine hc.integrable_of_hasCompactSupport ?_
  have hK := arch_cpt X y k hk hE hac
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun x hx => subset_tsupport _ hx) ?_
  exact (isClosed_tsupport _).preimage (((S.θ_cont.inv).mul continuous_const).mul continuous_id)
end sym
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanGLProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
theorem archK (A : UnitaryBaseChange.Arc (E := E) 𝔅 N) {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
    {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ} (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t)
    (hN : 0 < N) (X : A.ArchimedeanGLProduct) (γ : 𝔅ˣ) (hR : UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N γ) (hE : A.EllI γ)
    (hX : ∀ i, ((X i).valᴴ)⁻¹ * (X i).val = A.ψ i γ.val) :
    ∃ y k, (S.θ y)⁻¹ * X * y = k ∧ S.Ell k ∧ (∀ i, (k i * k i).val.charpoly.Separable) ∧
      ∏ i, t i (k i * k i) = ∏ i, t i (A.gl i γ) := by
  have hcp : ∀ i, (A.ψ i γ.val).charpoly = (minpoly E γ.val).map (A.φ i) := fun i =>
    charpoly_psi A hN i _ hR.2
  have hsep : ∀ i, (A.ψ i γ.val).charpoly.Separable := fun i => by rw [hcp]; exact hR.1.map
  have hc : ∀ i, ∃ y : Matrix (Fin N) (Fin N) ℂ, IsUnit y.det ∧ (yᴴ * (X i).val * y)ᴴ * (yᴴ * (X i).val * y) = 1 :=
    fun i => cong (X i).val ((Matrix.isUnit_iff_isUnit_det _).mp (X i).isUnit) (by rw [hX]; exact hsep i)
        (fun z hz => hE i z (by rw [hX] at hz; exact hz))
  choose ym hym hyu using hc
  let y : A.ArchimedeanGLProduct := fun i => Matrix.GeneralLinearGroup.mk'' (ym i) (hym i)
  have hyv : ∀ i, (y i).val = ym i := fun i => rfl
  have hth : ∀ i, ((S.θ y)⁻¹ i).val = (ym i)ᴴ := fun i => by
    rw [Pi.inv_apply, Matrix.coe_units_inv, hS.θ, Matrix.coe_units_inv, hyv, conjTranspose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ (by rw [det_conjTranspose]; exact (hym i).star)]
  refine ⟨y, (S.θ y)⁻¹ * X * y, rfl, ?_⟩
  set k := (S.θ y)⁻¹ * X * y with hk
  have hkv : ∀ i, (k i).val = (ym i)ᴴ * (X i).val * ym i := fun i => by
    rw [hk]; simp only [Pi.mul_apply, Units.val_mul, hth, hyv]
  have hkU : ∀ i, (k i).valᴴ * (k i).val = 1 := fun i => by rw [hkv]; exact hyu i
  have hkK : k ∈ S.K := (hS.K k).2 hkU
  have hsq : ∀ i, ym i * ((k i).val * (k i).val) = A.ψ i γ.val * ym i := fun i => by
    have hXH : IsUnit (X i).valᴴ.det := by
      rw [det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp (X i).isUnit).star
    have hym' : IsUnit (ym i)ᴴ.det := by rw [det_conjTranspose]; exact (hym i).star
    rw [← hX]
    have e1 : (X i).val * ym i = ((ym i)ᴴ)⁻¹ * (k i).val := by
      rw [hkv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hym', Matrix.one_mul]
    have e2 : (X i).valᴴ * ym i = ((ym i)ᴴ)⁻¹ * (k i).valᴴ := by
      rw [hkv, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, nonsing_inv_mul _ hym', Matrix.one_mul]
    calc ym i * ((k i).val * (k i).val)
        = ((X i).valᴴ)⁻¹ * ((X i).valᴴ * ym i) * ((k i).val * (k i).val) := by
          rw [← Matrix.mul_assoc ((X i).valᴴ)⁻¹, nonsing_inv_mul _ hXH, Matrix.one_mul]
      _ = ((X i).valᴴ)⁻¹ * (((ym i)ᴴ)⁻¹ * (((k i).valᴴ * (k i).val) * (k i).val)) := by
          rw [e2]; simp only [Matrix.mul_assoc]
      _ = ((X i).valᴴ)⁻¹ * ((X i).val * ym i) := by rw [hkU, Matrix.one_mul, e1]
      _ = _ := by rw [Matrix.mul_assoc]
  have hcpk : ∀ i, ((k i).val * (k i).val).charpoly = (A.ψ i γ.val).charpoly := fun i => by
    have : (k i).val * (k i).val = (ym i)⁻¹ * A.ψ i γ.val * ym i := by
      rw [Matrix.mul_assoc, ← hsq, ← Matrix.mul_assoc, nonsing_inv_mul _ (hym i), Matrix.one_mul]
    rw [this]
    exact charpoly_units_conj' (y i) _
  have hsk : ∀ i, (k i * k i).val.charpoly.Separable := fun i => by rw [Units.val_mul, hcpk]; exact hsep i
  refine ⟨hS.ell k hkK hsk, hsk, Finset.prod_congr rfl fun i _ => ?_⟩
  exact cls_charpoly (t i) (hS.cls i) _ _ (hsk i) (by rw [Units.val_mul, hcpk]; rfl)
end UnitaryTraceFormula.TwistedGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory UnitaryBaseChange.UnitaryGeometricSide
open scoped UnitaryBaseChange
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanGLProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
theorem tensorTestFunction_twistedConj (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (a : A.ArchimedeanGLProduct → ℂ) (φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ)
    (x γ : g.H) : g.tensorTestFunction₂ (fun y => a (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * γ * x) =
      a ((S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * (g.e γ).1) * (g.e x).1) * φ (star (g.e x).2 * (g.e γ).2 * (g.e x).2) := by
  rw [UnitaryBaseChange.Glob.tensorTestFunction₂, map_mul, map_mul, map_inv, hS.th.1 x]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, inv_inv]
  congr 2
  group
theorem stab_inv (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (b : 𝔅ˣ) (j : ℤ) (a : A.ArchimedeanGLProduct → ℂ)
    {x : g.H} (hx : x ∈ stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b))) (y : A.ArchimedeanGLProduct) :
    a ((S.θ ((g.e x).1 * y))⁻¹ * (s₀⁻¹ * gk A b j) * ((g.e x).1 * y)) =
      a ((S.θ y)⁻¹ * (s₀⁻¹ * gk A b j) * y) := by
  have := stab_arch hS hx
  rw [ContinuousMulEquiv.apply_symm_apply] at this
  rw [map_mul, _root_.mul_inv_rev]
  congr 1
  calc (S.θ y)⁻¹ * (S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * gk A b j) * ((g.e x).1 * y)
      = (S.θ y)⁻¹ * ((S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * gk A b j) * (g.e x).1) * y := by group
    _ = _ := by rw [this]
theorem star_inv (b : 𝔅ˣ) (φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ) : ∀ s ∈ (UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E)), ∀ z,
    φ (star (s * z) * UnitaryBaseChange.rat b * (s * z)) = φ (star z * UnitaryBaseChange.rat b * z) := by
  rintro _ ⟨c, hc, rfl⟩ z
  have hc' : star c * b * c = b := hc
  rw [star_mul, ← UnitaryBaseChange.Ct.rat_star]
  congr 1
  calc star z * UnitaryBaseChange.rat (star c) * UnitaryBaseChange.rat b * (UnitaryBaseChange.rat c * z) = star z * UnitaryBaseChange.rat (star c * b * c) * z := by
        simp only [map_mul]; group
    _ = _ := by rw [hc']
theorem oiC (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    (hst : Continuous (star : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (b : 𝔅ˣ) (j : ℤ)
    (hTf : UnitaryBaseChange.Ct.MeetsCompactsFinitely ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E)))) {a : A.ArchimedeanGLProduct → ℂ} (ha : Continuous a)
    {φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ} (hφ : Continuous φ) (y k : A.ArchimedeanGLProduct)
    (hk : (S.θ y)⁻¹ * (s₀⁻¹ * gk A b j) * y = k) :
    UnitaryBaseChange.discreteQuotientIntegral (stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b))) g.μ
      (fun x => g.tensorTestFunction₂ (fun y => a (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) * x)) =
      (∫ x, a ((S.θ x)⁻¹ * k * x) ∂g.μG) * UnitaryBaseChange.discreteQuotientIntegral ((UnitaryBaseChange.twC b).map UnitaryBaseChange.rat) g.μf (fun z => φ (star z * UnitaryBaseChange.rat b * z)) := by
  have := g.hG
  have := g.hf
  have e : (fun x => g.tensorTestFunction₂ (fun y => a (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) * x)) =
      fun x => a ((S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * gk A b j) * (g.e x).1) * φ (star (g.e x).2 * UnitaryBaseChange.rat b * (g.e x).2) := by
    funext x
    rw [tensorTestFunction_twistedConj hS, ContinuousMulEquiv.apply_symm_apply]
  rw [e]
  have cA : Continuous fun y => a ((S.θ y)⁻¹ * (s₀⁻¹ * gk A b j) * y) :=
    ha.comp (((S.θ_cont.inv).mul continuous_const).mul continuous_id)
  have cB : Continuous fun z : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 => φ (star z * UnitaryBaseChange.rat b * z) :=
    hφ.comp ((hst.mul continuous_const).mul continuous_id)
  have pj := proj hS hN hinj b j
  rw [split g.e g.μ g.μG g.μf g.prod (twisted_stabilizer_discrete _) hTf pj.1 pj.2.1 pj.2.2 cA.measurable cB.measurable
    (fun x hx y => stab_inv hS b j a hx y) (star_inv b φ), twistedOrbitalIntegral_eq_of_twistedConj g.μG a _ y k hk]
theorem oiI (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    (hst : Continuous (star : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (b : 𝔅ˣ) (j : ℤ)
    (hTf : UnitaryBaseChange.Ct.MeetsCompactsFinitely ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E))))
    (hP : SimpleTraceFormula.IsTwistedConjProperMod ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E))).subtype (fun x => (star x)⁻¹) (UnitaryBaseChange.rat b))
    {a : A.ArchimedeanGLProduct → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    {φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (y k : A.ArchimedeanGLProduct)
    (hk : (S.θ y)⁻¹ * (s₀⁻¹ * gk A b j) * y = k) (hE : S.Ell k) :
    Integrable (fun x => g.tensorTestFunction₂ (fun y => a (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) * x))
      (SimpleTraceFormula.qm (stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b))).subtype Measure.count g.μ) := by
  have := g.hG
  have := g.hf
  have e : (fun x => g.tensorTestFunction₂ (fun y => a (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * g.e.symm (gk A b j, UnitaryBaseChange.rat b) * x)) =
      fun x => a ((S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * gk A b j) * (g.e x).1) * φ (star (g.e x).2 * UnitaryBaseChange.rat b * (g.e x).2) := by
    funext x
    rw [tensorTestFunction_twistedConj hS, ContinuousMulEquiv.apply_symm_apply]
  rw [e]
  have cA : Continuous fun y => a ((S.θ y)⁻¹ * (s₀⁻¹ * gk A b j) * y) :=
    ha.comp (((S.θ_cont.inv).mul continuous_const).mul continuous_id)
  have cB : Continuous fun z : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 => φ (star z * UnitaryBaseChange.rat b * z) :=
    hφ.comp ((hst.mul continuous_const).mul continuous_id)
  have iB := star_inv b φ
  have hB : Integrable (fun z : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 => φ (star z * UnitaryBaseChange.rat b * z))
      (SimpleTraceFormula.qm ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E))).subtype Measure.count g.μf) := by
    have := int_fin g.μf hTf hP hφ hφc hst.inv (fun s hs z => by simpa only [inv_inv] using iB s hs z)
    simpa only [inv_inv] using this
  have pj := proj hS hN hinj b j
  exact split_int (A := fun y => a ((S.θ y)⁻¹ * (s₀⁻¹ * gk A b j) * y)) (B := fun z => φ (star z * UnitaryBaseChange.rat b * z))
    (T := stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b))) (Tf := (UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E)))
    g.e g.μ g.μG g.μf g.prod (twisted_stabilizer_discrete _) hTf pj.1 pj.2.1 pj.2.2 cA.measurable cB.measurable
    (fun x hx y => stab_inv hS b j a hx y) iB (integrable_twistedOrbital_of_elliptic ha hac _ y k hk hE) hB
theorem orbital_support_compact_mod_stabilizer (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hN : 0 < N) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    (b : 𝔅ˣ) (j : ℤ) (hP : SimpleTraceFormula.IsTwistedConjProperMod ((UnitaryBaseChange.twC b).map (UnitaryBaseChange.rat (E := E))).subtype (fun x => (star x)⁻¹) (UnitaryBaseChange.rat b))
    {a : A.ArchimedeanGLProduct → ℂ} (hac : HasCompactSupport a) {φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ} (hφc : HasCompactSupport φ) (y k : A.ArchimedeanGLProduct)
    (hk : (S.θ y)⁻¹ * (s₀⁻¹ * gk A b j) * y = k) (hE : S.Ell k) :
    ∃ Q, IsCompact Q ∧ ∀ x, a ((S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * gk A b j) * (g.e x).1) ≠ 0 →
      φ (star (g.e x).2 * UnitaryBaseChange.rat b * (g.e x).2) ≠ 0 →
      ∃ s ∈ stab g.Γ g.θ.toMonoidHom (g.e.symm (gk A b j, UnitaryBaseChange.rat b)), ∃ q ∈ Q, x = s * q := by
  obtain ⟨Qf, hQf, hf⟩ := hP _ hφc
  have hC := arch_cpt _ y k hk hE hac
  refine ⟨g.e.symm '' ({x | (S.θ x)⁻¹ * (s₀⁻¹ * gk A b j) * x ∈ tsupport a} ×ˢ Qf),
    (hC.prod hQf).image g.e.symm.continuous, fun x h1 h2 => ?_⟩
  obtain ⟨s, q, hq, hx⟩ := hf (g.e x).2 (by
    show ((star (g.e x).2)⁻¹)⁻¹ * UnitaryBaseChange.rat b * (g.e x).2 ∈ tsupport φ
    rw [inv_inv]; exact subset_tsupport _ h2)
  obtain ⟨u, hu, hus⟩ := (proj hS hN hinj b j).2.2 s s.2
  refine ⟨u, hu, g.e.symm ((g.e u).1⁻¹ * (g.e x).1, q), ⟨_, ⟨?_, hq⟩, rfl⟩, ?_⟩
  · show (S.θ ((g.e u).1⁻¹ * (g.e x).1))⁻¹ * (s₀⁻¹ * gk A b j) * ((g.e u).1⁻¹ * (g.e x).1) ∈ tsupport a
    have h3 := stab_arch hS hu
    rw [ContinuousMulEquiv.apply_symm_apply] at h3
    have h3' : S.θ (g.e u).1 * (s₀⁻¹ * gk A b j) * (g.e u).1⁻¹ = s₀⁻¹ * gk A b j := by
      calc _ = S.θ (g.e u).1 * ((S.θ (g.e u).1)⁻¹ * (s₀⁻¹ * gk A b j) * (g.e u).1) * (g.e u).1⁻¹ := by
            rw [h3]
        _ = _ := by group
    have e : (S.θ ((g.e u).1⁻¹ * (g.e x).1))⁻¹ * (s₀⁻¹ * gk A b j) * ((g.e u).1⁻¹ * (g.e x).1) =
        (S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * gk A b j) * (g.e x).1 := by
      calc _ = (S.θ (g.e x).1)⁻¹ * (S.θ (g.e u).1 * (s₀⁻¹ * gk A b j) * (g.e u).1⁻¹) * (g.e x).1 := by
            rw [map_mul, map_inv]; group
        _ = _ := by rw [h3']
    rw [e]
    exact subset_tsupport _ h1
  · apply g.e.injective
    rw [map_mul, ContinuousMulEquiv.apply_symm_apply]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_mul, hus]
    exact hx
end UnitaryTraceFormula.TwistedGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory UnitaryBaseChange.UnitaryGeometricSide
open scoped UnitaryBaseChange
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
section s1
variable {A} [SimpleTraceFormula.LG A.ArchimedeanUnitaryProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
theorem unitary_orbital_sum_scalar (hN : 0 < N) {t : A.I → GL (Fin N) ℂ → ℂ} (hcls : ∀ i x y, t i (x * y) = t i (y * x))
    (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (f : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ) [Fintype (EllipticClassesMeetingSupport A fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1)] :
    UnitaryTraceFormula.UnitaryEllipticSum A μ (A.chi t) f = ∑ q : EllipticClassesMeetingSupport A (fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1), (∏ i, t i (A.gl i q.1.out.1)) *
      UnitaryBaseChange.discreteQuotientIntegral (RationalTorusImage (E := E) q.1.out) μ (fun z => f (z⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion q.1.out * z).1) := by
  unfold UnitaryTraceFormula.UnitaryEllipticSum
  rw [finsum_eq_sum_of_support_subset (s := (EllipticClassesMeetingSupport A fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1).toFinset), ← Finset.sum_set_coe]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hq' := q.2
    rw [if_pos ⟨hq'.1, hq'.2.1⟩, chi_eq A hN t hcls _ hq'.1.1 hq'.1.2]
  · intro q hq
    rw [Function.mem_support] at hq
    by_cases hg : UnitaryTraceFormula.RE A q.out.1
    · rw [if_pos hg] at hq
      have hD := right_ne_zero_of_mul hq
      have : ∃ z : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅, f (z⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion q.out * z).1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hD
        simp only [h, UnitaryBaseChange.discreteQuotientIntegral, integral_zero]
      obtain ⟨z, hz⟩ := this
      rw [Set.coe_toFinset]
      exact ⟨hg.1, hg.2, z, subset_tsupport _ hz⟩
    · rw [if_neg hg] at hq
      exact absurd rfl hq
end s1
theorem unitary_geometric_side_scalar (hN : 0 < N) (hlef : UnitaryBaseChange.EulerPoincareLefschetz) (hs : UnitaryBaseChange.SoftAt A) (hP : UnitaryBaseChange.EllipticOrbitsProperAt A) (hF : UnitaryBaseChange.FinAt A)
    [SimpleTraceFormula.LG A.ArchimedeanUnitaryProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)] (A' ι κ δ : Type) [NormedRing A'] [NormedAlgebra ℝ A']
    [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] :
    ∀ g (S : UnitaryBaseChange.Sym A.ArchimedeanUnitaryProduct A' ι κ) (w : S.CoefficientSystem δ) t, UnitaryBaseChange.UnitarySetting A g S w t → ∀ f : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ,
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1) →
    (∀ (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), f (x⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * x).1 ≠ 0 → UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N b.1) →
    ∃ V, IsOpen V ∧ (S.K : Set A.ArchimedeanUnitaryProduct) ⊆ V ∧ ∀ Φ, UnitaryBaseChange.EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) →
      ∫ x in g.D, SimpleTraceFormula.AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ (1⁻¹ * x)) fun x => f x.1) (g.θ x) x ∂g.μ =
        UnitaryTraceFormula.UnitaryEllipticSum A g.μf (A.chi t) f := by
  intro g S w t hS f hfl hR
  haveI := g.hG
  haveI := g.hf
  have hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)) := hs.2.2.2.2.2.2.1
  set f' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ := fun x => f x.1 with hf'
  have hfc : HasCompactSupport f' := hfl.2
  have hcont : Continuous f' := hfl.1.continuous
  have hI : (EllipticClassesMeetingSupport A f').Finite := hF.2 _ hfc
  letI : Fintype (EllipticClassesMeetingSupport A f') := hI.fintype
  have hq : ∀ q : EllipticClassesMeetingSupport A f', ∃ y k, (S.θ y)⁻¹ * ga A q.1.out * y = k ∧ S.Ell k ∧
      (w.I * w.W k).trace = ∏ i, t i (A.gl i q.1.out.1) := fun q =>
    archU A hS hN _ q.1.out.1 q.2.1 q.2.2.1 fun i => rfl
  choose y k hk hE htr using hq
  have hlq := fun q => hlef A.ArchimedeanUnitaryProduct A' ι κ S g.μG inferInstance inferInstance (k q) (hE q)
  choose Vq hVo hVK hV1 using hlq
  obtain ⟨W, hWo, hWK, hW⟩ := exW (A := A) (g := g) (w := w) (t := t) hN hs hS hfc
  refine ⟨W ∩ ⋂ q, Vq q, hWo.inter (isOpen_iInter_of_finite hVo), fun x hx =>
    ⟨hWK hx, Set.mem_iInter.2 fun q => hVK q hx⟩, fun Φ hΦ hsupp => ?_⟩
  set F := g.tensorTestFunction₂ (fun x => w.φ Φ (1⁻¹ * x)) f' with hF'
  have hFv : ∀ (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (x : g.H), F (x⁻¹ * gm g b * x) = w.φ Φ ((g.e x).1⁻¹ * ga A b * (g.e x).1) *
      f' ((g.e x).2⁻¹ * UnitaryBaseChange.rationalUnitaryInclusion b * (g.e x).2) := fun b x => by
    simp only [hF', UnitaryBaseChange.Glob.tensorTestFunction₂, map_mul, map_inv, e_gm, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
      inv_one, one_mul]
  have hcls : ∀ (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (x : g.H), F (x⁻¹ * gm g b * x) ≠ 0 → ConjClasses.mk b ∈ EllipticClassesMeetingSupport A f' := fun b x h => by
    rw [hFv] at h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have hreg := hR b _ h2
    have hv : (g.e x).1⁻¹ * ga A b * (g.e x).1 ∈ W ∩ ⋂ q, Vq q := by
      by_contra hn
      apply h1
      simp [UnitaryBaseChange.Sym.CoefficientSystem.φ, UnitaryBaseChange.Sym.sc, hsupp _ hn]
    exact mk_mem_classes_of_regularSemisimple hN b hreg (hW b _ _ _ hv.1 rfl (subset_tsupport _ h2) hreg) _ (subset_tsupport _ h2)
  have hFc : Continuous F := by
    refine Continuous.mul ?_ (hcont.comp (continuous_snd.comp g.e.continuous))
    exact (cont_phi w hΦ).comp (continuous_const.mul (continuous_fst.comp g.e.continuous))
  have hoi := fun q : EllipticClassesMeetingSupport A f' => oiU hS hinj q.1.out (hP.2 q.1.out q.2.1 q.2.2.1) hΦ hcont hfc (y q) (k q) (hk q) (hE q)
    (hV1 q Φ hΦ fun x hx => hsupp x fun h => hx (Set.mem_iInter.1 h.2 q))
  have hd : ∀ q : EllipticClassesMeetingSupport A f', DiscreteTopology (RationalStabiliser₂ (A := A) g q.1.out) := fun q => (dsc_Tb_unitary _).disc
  have hcl : ∀ q : EllipticClassesMeetingSupport A f', IsClosed (RationalStabiliser₂ (A := A) g q.1.out : Set g.H) := fun q => Subgroup.isClosed_of_discrete
  have hlg : ∀ q : EllipticClassesMeetingSupport A f', SimpleTraceFormula.LG (RationalStabiliser₂ (A := A) g q.1.out) := fun q => SimpleTraceFormula.LG.sub _ (hcl q)
  have huh : ∀ q : EllipticClassesMeetingSupport A f', SimpleTraceFormula.IsTwoSidedHaarMeasure (Measure.count : Measure (RationalStabiliser₂ (A := A) g q.1.out)) := fun q => UnitaryBaseChange.Ct.uh_count_of_discreteTopology _
  have hcnt : ∀ q : EllipticClassesMeetingSupport A f', Countable (RationalStabiliser₂ (A := A) g q.1.out) := fun q =>
    Function.Injective.countable (f := fun s : RationalStabiliser₂ (A := A) g q.1.out => (⟨s.1, s.2.1⟩ : g.Γ))
      fun a b h => Subtype.ext (congrArg (fun x : g.Γ => x.1) h)
  have key := SimpleTraceFormula.geo g.H g.μ g.Γ g.D g.hD (MonoidHom.id _) continuous_id (fun γ h => h) F hFc.measurable (EllipticClassesMeetingSupport A f')
    (fun q => RationalStabiliser₂ (A := A) g q.1.out) (fun q => Measure.count) (fun q => (RationalStabiliser₂ (A := A) g q.1.out).subtype)
    (fun q => ⊤) (fun q => {1}) (fun q => gm g q.1.out)
    (fun q => ⟨(hcl q).isClosedEmbedding_subtypeVal, fd_one _, by simp, gm_mem hS _, fun s => s.2.2,
      fun b => by rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]; exact Iff.rfl, (hoi q).1⟩)
    (fun q q' b hb h => by
      obtain ⟨c, rfl⟩ := gm_form hS hb
      have h' : (gm g c)⁻¹ * gm g q.1.out * gm g c = gm (A := A) g q'.1.out := h
      rw [← map_inv, ← map_mul, ← map_mul] at h'
      have h2 := gm_inj hinj h'
      refine Subtype.ext (Quotient.out_equiv_out.1 (?_ : IsConj q.1.out q'.1.out))
      exact isConj_iff.2 ⟨c⁻¹, by rw [← h2]; group⟩)
    (fun γ hγ x h => by
      obtain ⟨b, rfl⟩ := gm_form hS hγ
      have hm := hcls b x h
      obtain ⟨c, hc⟩ := out_conj b
      refine ⟨⟨_, hm⟩, gm g c⁻¹, gm_mem hS _, ?_⟩
      show gm g b = (gm g c⁻¹)⁻¹ * gm g (ConjClasses.mk b).out * gm g c⁻¹
      rw [hc, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group)
  have e : (fun x => SimpleTraceFormula.AutomorphicKernel g.Γ F (g.θ x) x) = fun x => ∑' γ : g.Γ, F (((MonoidHom.id g.H) x)⁻¹ * γ * x) := by
    funext x
    rw [th_id hS]
    rfl
  rw [e, key, unitary_orbital_sum_scalar hN hS.cls g.μf f]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : (Measure.count : Measure (RationalStabiliser₂ (A := A) g q.1.out)).real {1} = 1 := by simp [Measure.real]
  rw [h1, Complex.ofReal_one, one_mul, ← htr q]
  exact (hoi q).2
end UnitaryTraceFormula.TwistedGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory UnitaryBaseChange.UnitaryGeometricSide
open scoped UnitaryBaseChange Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedGeometricSide
open UnitaryBaseChange (FiniteAdelicUnits₃ IsRegularSemisimpleUnit twistedNorm₂ rat twC twS discreteQuotientIntegral)
section s1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N}
theorem twisted_orbital_sum_scalar (μ : Measure (FiniteAdelicUnits₃ E 𝔅)) (χ : E[X] → ℂ) (φ : FiniteAdelicUnits₃ E 𝔅 → ℂ)
    (hreg : ∀ (b : 𝔅ˣ) x, φ (star x * rat b * x) ≠ 0 → IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b))
    (CF : Finset (Quotient (twS 𝔅)))
    (hCF : ∀ q, q ∈ CF ↔ IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ q.out) ∧ A.EllI (twistedNorm₂ q.out) ∧
      ∃ x, star x * rat q.out * x ∈ tsupport φ) :
    UnitaryTraceFormula.TwistedEllipticSum A μ χ φ = ∑ q ∈ CF, χ (minpoly E (twistedNorm₂ q.out).val) *
      discreteQuotientIntegral ((twC q.out).map rat) μ fun x => φ (star x * rat q.out * x) := by
  rw [UnitaryTraceFormula.TwistedEllipticSum, finsum_eq_sum_of_support_subset (s := CF)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    split_ifs with h
    · rfl
    · exact absurd ⟨((hCF q).1 hq).1, ((hCF q).1 hq).2.1⟩ h
  · intro q hq
    rw [Function.mem_support] at hq
    split_ifs at hq with h
    · have hx : ∃ x, φ (star x * rat q.out * x) ≠ 0 := by
        by_contra H
        push Not at H
        apply hq
        simp only [discreteQuotientIntegral, H, integral_zero, mul_zero]
      obtain ⟨x, hx⟩ := hx
      exact (hCF q).2 ⟨hreg _ x hx, h.2, x, subset_tsupport _ hx⟩
    · exact absurd rfl hq
end s1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanGLProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
  {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ}
theorem coverA (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (hinj : Function.Injective (UnitaryBaseChange.rat (E := E) (𝔅 := 𝔅)))
    {φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ} {a : A.ArchimedeanGLProduct → ℂ} {V : Set A.ArchimedeanGLProduct}
    (hV : ∀ (b : 𝔅ˣ) (m : ℤ) (x1 : A.ArchimedeanGLProduct) (x2 : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅), UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (UnitaryBaseChange.twistedNorm₂ b) →
        star x2 * UnitaryBaseChange.rat b * x2 ∈ tsupport φ → (S.θ x1)⁻¹ * (s₀⁻¹ * gk A b m) * x1 ∈ V → A.EllI (UnitaryBaseChange.twistedNorm₂ b))
    (haV : ∀ x ∉ V, a x = 0) (hreg : ∀ (b : 𝔅ˣ) x, φ (star x * UnitaryBaseChange.rat b * x) ≠ 0 → UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (UnitaryBaseChange.twistedNorm₂ b))
    (CF : Finset (Quotient (UnitaryBaseChange.twS 𝔅)))
    (hCF : ∀ q : Quotient (UnitaryBaseChange.twS 𝔅), UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (UnitaryBaseChange.twistedNorm₂ q.out) → A.EllI (UnitaryBaseChange.twistedNorm₂ q.out) →
      (∃ x, star x * UnitaryBaseChange.rat q.out * x ∈ tsupport φ) → q ∈ CF)
    (γ : g.H) (hγ : γ ∈ g.Γ) (x : g.H)
    (hF : g.tensorTestFunction₂ (fun y => a (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * γ * x) ≠ 0) :
    ∃ p : CF × Fin 2, ∃ β ∈ g.Γ, γ = (g.θ β)⁻¹ * rep g p.1.1 p.2 * β := by
  obtain ⟨b, m, rfl⟩ := gam_form hS hγ
  rw [tensorTestFunction_twistedConj hS, ContinuousMulEquiv.apply_symm_apply] at hF
  have hA := left_ne_zero_of_mul hF
  have hB := right_ne_zero_of_mul hF
  simp only at hA hB
  have hR := hreg b _ hB
  have hzV : (S.θ (g.e x).1)⁻¹ * (s₀⁻¹ * gk A b m) * (g.e x).1 ∈ V := by
    by_contra hz
    apply hA
    exact haV _ hz
  have hE := hV b m _ _ hR (subset_tsupport _ hB) hzV
  obtain ⟨c, hc⟩ := cls_out b
  set q := Quotient.mk (UnitaryBaseChange.twS 𝔅) b
  have hn : UnitaryBaseChange.twistedNorm₂ b = c⁻¹ * UnitaryBaseChange.twistedNorm₂ q.out * c := by rw [hc]; exact nrmT_twisted_conj c _
  have hq : q ∈ CF := hCF q (by rw [hn, regS_conj] at hR; exact hR) (by rw [hn, ellI_conj_iff] at hE; exact hE)
    ⟨UnitaryBaseChange.rat c * (g.e x).2, by
      have : star (UnitaryBaseChange.rat c * (g.e x).2) * UnitaryBaseChange.rat q.out * (UnitaryBaseChange.rat c * (g.e x).2) =
          star (g.e x).2 * UnitaryBaseChange.rat (star c * q.out * c) * (g.e x).2 := by
        rw [star_mul, ← UnitaryBaseChange.Ct.rat_star]; simp only [map_mul]; group
      rw [this, ← hc]; exact subset_tsupport _ hB⟩
  have h0 := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2)
  refine ⟨(⟨q, hq⟩, ⟨(m % 2).toNat, by omega⟩), g.e.symm (gk A c (m / 2), UnitaryBaseChange.rat c), mem_gam hS c _, ?_⟩
  apply g.e.injective
  unfold rep
  rw [tw_gam hS, ContinuousMulEquiv.apply_symm_apply, ← hc]
  congr 2
  simp only [Fin.val_mk]
  omega
end UnitaryTraceFormula.TwistedGeometricSide
end
end
section
open Matrix Polynomial NumberField MeasureTheory UnitaryBaseChange.UnitaryGeometricSide
open scoped UnitaryBaseChange Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N} [SimpleTraceFormula.LG A.ArchimedeanGLProduct] [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem twisted_geometric_side_scalar (hN : 0 < N) (hlef : UnitaryBaseChange.EulerPoincareLefschetz) (hs : UnitaryBaseChange.SoftAt A) (hP : UnitaryBaseChange.EllipticOrbitsProperAt A) (hF : UnitaryBaseChange.FinAt A)
    (g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) (s₀ : A.ArchimedeanGLProduct) (t : A.I → GL (Fin N) ℂ → ℂ)
    (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t) (φ : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 → ℂ) (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ)
    (hreg : ∀ (b : 𝔅ˣ) x, φ (star x * UnitaryBaseChange.rat b * x) ≠ 0 → UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (UnitaryBaseChange.twistedNorm₂ b)) :
    ∃ (F : Finset A.ArchimedeanGLProduct) (V : Set A.ArchimedeanGLProduct), (∀ k ∈ F, k ∈ S.K ∧ ∀ i, (k i * k i).val.charpoly.Separable) ∧ IsOpen V ∧
      (S.K : Set A.ArchimedeanGLProduct) ⊆ V ∧ ∀ a : A.ArchimedeanGLProduct → ℂ, Continuous a → HasCompactSupport a → (∀ x ∉ V, a x = 0) →
      (∀ k ∈ F, ∫ x, a ((S.θ x)⁻¹ * k * x) ∂g.μG = ∏ i, t i (k i * k i)) →
      (∃ Q, IsCompact Q ∧ ∀ x, SimpleTraceFormula.AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => a (s₀⁻¹ * x)) φ) (g.θ x) x ≠ 0 →
        ∃ γ ∈ g.Γ, ∃ y ∈ Q, x = γ * y) ∧
      ∫ x in g.D, SimpleTraceFormula.AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => a (s₀⁻¹ * x)) φ) (g.θ x) x ∂g.μ = 2 * UnitaryTraceFormula.TwistedEllipticSum A g.μf (A.chi t) φ := by
  have := hs.1
  have := g.hG
  have hst := cont_star_units (R := UnitaryBaseChange.FiniteAdelicAlgebra E 𝔅) hs.2.1
  have hinj := hs.2.2.2.2.2.2.1
  have hc : Continuous φ := hφ.1.continuous
  let CF := (hF.1 _ hφ.2).toFinset
  have hCF : ∀ q, q ∈ CF ↔ UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N (UnitaryBaseChange.twistedNorm₂ q.out) ∧ A.EllI (UnitaryBaseChange.twistedNorm₂ q.out) ∧
      ∃ x, star x * UnitaryBaseChange.rat q.out * x ∈ tsupport φ := fun q => Set.Finite.mem_toFinset _
  have ar : ∀ (q : CF) (j : ℤ), ∃ y k, (S.θ y)⁻¹ * (s₀⁻¹ * gk A q.1.out j) * y = k ∧ S.Ell k ∧
      (∀ i, (k i * k i).val.charpoly.Separable) ∧ ∏ i, t i (k i * k i) = ∏ i, t i (A.gl i (UnitaryBaseChange.twistedNorm₂ q.1.out)) :=
    fun q j => archK A hS hN _ _ ((hCF q).1 q.2).1 ((hCF q).1 q.2).2.1 (conjTranspose_inv_mul_eq_nrmT hS _ j)
  choose yy kk hk hE hsep htr using ar
  have hTf : ∀ q : CF, UnitaryBaseChange.Ct.MeetsCompactsFinitely ((UnitaryBaseChange.twC q.1.out).map (UnitaryBaseChange.rat (E := E))) := fun q =>
    dsc_Tf_of_injective hS hN hinj _ (arch_cpt _ _ _ (hk q 0) (hE q 0) isCompact_singleton)
  have hPq : ∀ q : CF, SimpleTraceFormula.IsTwistedConjProperMod ((UnitaryBaseChange.twC q.1.out).map (UnitaryBaseChange.rat (E := E))).subtype (fun x => (star x)⁻¹)
      (UnitaryBaseChange.rat q.1.out) := fun q => hP.1 _ ((hCF q).1 q.2).1 ((hCF q).1 q.2).2.1
  obtain ⟨V, hVo, hKV, hV, -⟩ := exV hS hN hs (hlef _ _ _ _ S g.μG inferInstance inferInstance) hφ.2 ∅
    (fun k hk' => absurd hk' (Finset.notMem_empty k))
  refine ⟨Finset.univ.image fun p : CF × Fin 2 => kk p.1 (p.2 : ℕ), V, fun k hk' => ?_, hVo, hKV,
    fun a ha hac haV hF1 => ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hk'
    exact ⟨(hE _ _).mem, hsep _ _⟩
  have ha' : ∀ (q : CF) (j : Fin 2), ∫ x, a ((S.θ x)⁻¹ * kk q (j : ℕ) * x) ∂g.μG =
      ∏ i, t i (A.gl i (UnitaryBaseChange.twistedNorm₂ q.1.out)) := fun q j =>
    (hF1 _ (Finset.mem_image.2 ⟨(q, j), Finset.mem_univ _, rfl⟩)).trans (htr q _)
  have mF : Measurable (g.tensorTestFunction₂ (fun x => a (s₀⁻¹ * x)) φ) :=
    ((ha.comp (continuous_const.mul (continuous_fst.comp g.e.continuous))).mul
      (hc.comp (continuous_snd.comp g.e.continuous))).measurable
  have hcov := fun γ hγ x (h : g.tensorTestFunction₂ (fun y => a (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * γ * x) ≠ 0) =>
    coverA hS hinj hV haV hreg CF (fun q a b c => (hCF q).2 ⟨a, b, c⟩) γ hγ x h
  refine ⟨?_, ?_⟩
  · have hs' := fun p : CF × Fin 2 => orbital_support_compact_mod_stabilizer hS hN hinj p.1.1.out (p.2 : ℕ) (hPq p.1) hac hφ.2 _ _ (hk p.1 _) (hE p.1 _)
    choose QQ hQQ hQ using hs'
    refine ⟨⋃ p, QQ p, isCompact_iUnion hQQ, fun x hx => ?_⟩
    obtain ⟨γ, hγ⟩ : ∃ γ : g.Γ, g.tensorTestFunction₂ (fun y => a (s₀⁻¹ * y)) φ ((g.θ x)⁻¹ * γ * x) ≠ 0 := by
      by_contra H
      push Not at H
      apply hx
      simp only [SimpleTraceFormula.AutomorphicKernel, H, tsum_zero]
    obtain ⟨p, β, hβ, hγe⟩ := hcov γ γ.2 x hγ
    have h2 : g.tensorTestFunction₂ (fun y => a (s₀⁻¹ * y)) φ ((g.θ (β * x))⁻¹ * rep g p.1.1 p.2 * (β * x)) ≠ 0 := by
      rw [hγe] at hγ
      convert hγ using 2
      rw [map_mul]; group
    rw [tensorTestFunction_twistedConj hS] at h2
    simp only [rep, ContinuousMulEquiv.apply_symm_apply] at h2
    obtain ⟨s, hs, q, hq, hxe⟩ := hQ p (β * x) (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)
    refine ⟨β⁻¹ * s, g.Γ.mul_mem (g.Γ.inv_mem hβ) hs.1, q, Set.mem_iUnion.2 ⟨p, hq⟩, ?_⟩
    rw [mul_assoc, ← hxe]; group
  have key := unfold g.μ g.Γ g.D g.hD g.disc g.θ.toMonoidHom g.θ.continuous (fun γ h => (g.aut.lat γ).2 h) _ mF
    (fun p : CF × Fin 2 => rep g p.1.1 p.2) (fun p => mem_gam hS _ _)
    (fun p => oiI hS hN hinj hst _ _ (hTf p.1) (hPq p.1) ha hac hc hφ.2 _ _ (hk p.1 _) (hE p.1 _))
    (fun p p' b hb h => Prod.ext (Subtype.ext (disj hS hN hinj _ _ _ _ b hb h).1) (disj hS hN hinj _ _ _ _ b hb h).2)
    hcov
  refine key.trans ?_
  rw [twisted_orbital_sum_scalar g.μf _ φ hreg CF hCF, ← Finset.sum_coe_sort CF, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : ∀ j : Fin 2, (UnitaryBaseChange.discreteQuotientIntegral (stab g.Γ g.θ.toMonoidHom (rep g q.1 j)) g.μ fun x =>
      g.tensorTestFunction₂ (fun x => a (s₀⁻¹ * x)) φ ((g.θ.toMonoidHom x)⁻¹ * rep g q.1 j * x)) =
      A.chi t (minpoly E (UnitaryBaseChange.twistedNorm₂ q.1.out).val) *
        UnitaryBaseChange.discreteQuotientIntegral ((UnitaryBaseChange.twC q.1.out).map UnitaryBaseChange.rat) g.μf fun x => φ (star x * UnitaryBaseChange.rat q.1.out * x) := fun j => by
    rw [chi_eq A hN t hS.cls _ ((hCF q).1 q.2).1.1 ((hCF q).1 q.2).1.2, ← ha' q j]
    exact oiC hS hN hinj hst _ _ (hTf q) ha hc _ _ (hk q _)
  rw [Fin.sum_univ_two, e 0, e 1, two_mul]
end UnitaryTraceFormula.TwistedGeometricSide
end
end
section
namespace UnitaryTraceFormula
theorem geo : Geo := by
  intro hlef hs E _ _ _ 𝔅 _ _ _ _ _ N A hN hP hF _ _ _ _ A' ι κ δ _ _ _ _ _ _ _ _ _
  exact ⟨fun g S w s₀ t hS φ hφ hreg => TwistedGeometricSide.twisted_geometric_side_scalar hN hlef (hs E 𝔅 N A hN) hP hF g S w s₀ t hS φ hφ hreg,
    TwistedGeometricSide.unitary_geometric_side_scalar A hN hlef (hs E 𝔅 N A hN) hP hF A' ι κ δ⟩
end UnitaryTraceFormula
end
