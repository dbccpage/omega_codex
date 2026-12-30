import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ThetaFunctions
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ActionOnTriples
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.HeckeFunctionLevel
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.GenericPurity
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.MinimalPolynomial
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.IntegralElements
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.UltrametricLinearAlgebra
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.DominantRoot
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.ParahoricMatrices
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.UnipotentMatrices
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.UnipotentRadical
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.LocalStatement
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.TorsionPointCount
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.ModelsAtPlaces
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
namespace ActionOnTriples
open _root_.UnitaryShimuraModels.LevelGroupFixedPoints
export _root_.UnitaryShimuraModels.LevelGroupFixedPoints (ring_core v_rel)
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura hiding AtW UnitarySimilitudeGroupType GUs GoodAt ActsTriviallyOnIgusa InP IsOppositeCentral Model ShVar Sim Slope Tower Tri cw

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : UnitarySimilitudeShimura.Inf k B N}

theorem ring_core_b {R : Type} [Ring R] {dX dY dG X Y G Bt W N₀ N₁ : R} (h1 : dY * dX = 1) (h2 : X * Y = 1)
    (hN : N₁ * N₀ = 1) (hc1 : ∀ z, N₁ * z = z * N₁) (hx : dX * Bt * X = N₀ * W)
    (hg : dG * Bt * G = Bt) : dX * dG * dY * W * (Y * G * X) = W := by
  have hB : Bt = dY * (N₀ * W) * Y := by
    rw [← hx]
    calc Bt = (dY * dX) * Bt * (X * Y) := by rw [h1, h2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hYY : dY * W * Y = N₁ * Bt := by
    calc dY * W * Y = dY * ((N₁ * N₀) * W) * Y := by rw [hN, one_mul]
      _ = (dY * N₁) * (N₀ * W) * Y := by simp only [mul_assoc]
      _ = (N₁ * dY) * (N₀ * W) * Y := by rw [hc1 dY]
      _ = N₁ * (dY * (N₀ * W) * Y) := by simp only [mul_assoc]
      _ = N₁ * Bt := by rw [← hB]
  calc dX * dG * dY * W * (Y * G * X) = dX * dG * (dY * W * Y) * G * X := by simp only [mul_assoc]
    _ = (dX * dG) * N₁ * Bt * G * X := by rw [hYY]; simp only [mul_assoc]
    _ = N₁ * (dX * dG) * Bt * G * X := by rw [hc1 (dX * dG)]
    _ = N₁ * (dX * (dG * Bt * G) * X) := by simp only [mul_assoc]
    _ = W := by rw [hg, hx, ← mul_assoc, hN, one_mul]

theorem similitude_one_conj_rational {β γ : Bˣ} (h : star (γ : B) * β * γ = β) (x : UnitaryTraceComparison.FiniteAdelicUnits k B) {ν : (RationalFiniteAdeles k)ˣ}
    (hx : Sim C (β : B) x ν) : Sim C (C.b0 : B) (x⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x) 1 := by
  have hG : (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (1 : Ad k) ⊗ₜ[k] (γ : B) := rfl
  have h1 : dag B (adc C) (x⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * dag B (adc C) x.val = 1 := by
    rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have hN : ((((ν⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) * ((((ν : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul, Units.inv_mul]
    simp [Algebra.TensorProduct.one_def]
  have hg : dag B (adc C) (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * ((1 : Ad k) ⊗ₜ[k] (β : B)) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits k B).val =
      (1 : Ad k) ⊗ₜ[k] (β : B) := by
    rw [hG, dagger_tmul₂, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h]
    simp [adc]
  have hx' : dag B (adc C) x.val * ((1 : Ad k) ⊗ₜ[k] (β : B)) * x.val =
      ((((ν : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) * ((1 : Ad k) ⊗ₜ[k] (C.b0 : B)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact hx
  have c := ring_core_b h1 (Units.mul_inv x) hN (fun z => cen _ z) hx' hg
  unfold Sim
  simp only [Units.val_mul, adjointInvolution_mul, Units.val_one, Subring.coe_one]
  refine Eq.trans ?_ c
  simp only [mul_assoc]

theorem tri_hom {τ τ' : Tri C I} {γ : Bˣ} (h : star (γ : B) * τ.β * γ = τ.β) (hβ : τ'.β = τ.β)
    (hx : τ'.x = τ.x) (hv : star τ'.v ᵥ* I.ψ (τ.β : B) = (I.ψ (γ : B))ᵀ *ᵥ (star τ.v ᵥ* I.ψ (τ.β : B)))
    {δ : UnitaryTraceComparison.FiniteAdelicUnits k B} (hδ : δ = τ.x⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x) : τ'.Hom τ γ 1 δ := by
  refine ⟨⟨1, one_pos, ?_⟩, ?_, ?_⟩
  · simp [h, hβ]
  · rw [one_smul]
    have hv' : star τ'.v ᵥ* I.ψ (τ.β : B) = _ := hv
    exact v_rel h hv'
  · rw [hδ, hx]
    group

end ActionOnTriples
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Classical
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (Inf Over LocalizedIntegers Pts spectrumMap₂)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (red_uniq)









section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} [NeZero N] {T : Tower C I} {E₀ : Fld}
  {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ : Spl B N w}

theorem pt_red (M : Model T E₀ K ψ) (p : T.Pt) :
    (T.pt K p).1 ≫ M.j ≫ M.f = spectrumMap₂ (LocalizedIntegers.toQ w) := by
  rw [M.pb.w, ← Category.assoc, (T.pt K p).2, spectrumMap₂, spectrumMap₂, spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem red_K (M : Model T E₀ K ψ) (v : Over k w) (hK : T.sm K) (p : T.Pt) {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ K) :
    M.red v (T.act p a) = M.red v p := by
  let x : Pts M.f (LocalizedIntegers.toQ w) := ⟨(T.pt K p).1 ≫ M.j, by rw [Category.assoc]; exact pt_red M p⟩
  have e : T.pt K (T.act p a) = T.pt K p := ((T.pt_eq K p (T.act p a) hK).2 ⟨a, ha, rfl⟩).symm
  exact red_uniq v M.sp x (M.red_spec v _ x (by rw [e])) (M.red_spec v p x rfl)
end
end PointReduction₂
end TwistedShimuraCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (GLw IntegralGLSet)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (IsBlockDiagonal₂ bd_inv bd_mul bd_one)
section mat
variable {F : Type} [Field F] {N : ℕ} [NeZero N]






end mat

section int
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {m n : Type} [Fintype m] [Fintype n]



variable (w) (N : ℕ)


end int

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} (ψ : Spl B N w)

theorem localComponentGL_val (δ : TwistedUnitarySimilitudeGroup B C) : (cwG ψ δ).val = cw ψ δ := rfl
theorem localComponent_mul₃ (a b : TwistedUnitarySimilitudeGroup B C) : cw ψ (a * b) = cw ψ a * cw ψ b := by
  rw [← localComponentGL_val, ← localComponentGL_val, ← localComponentGL_val, map_mul, Units.val_mul]
theorem localComponent_inv_mul₂ (a : TwistedUnitarySimilitudeGroup B C) : cw ψ a⁻¹ * cw ψ a = 1 := by
  rw [← localComponent_mul₃, inv_mul_cancel, ← localComponentGL_val, map_one, Units.val_one]
theorem localComponent_mul_inv₂ (a : TwistedUnitarySimilitudeGroup B C) : cw ψ a * cw ψ a⁻¹ = 1 := by
  rw [← localComponent_mul₃, mul_inv_cancel, ← localComponentGL_val, map_one, Units.val_one]
theorem localComponent_one₂ : cw ψ (1 : TwistedUnitarySimilitudeGroup B C) = 1 := by rw [← localComponentGL_val, map_one, Units.val_one]

structure Inc where
  ι : GLw w N →* TwistedUnitarySimilitudeGroup B C
  inc : IsInc ψ ι
  comm : ∀ g δ, cwG ψ δ = 1 → Commute (ι g) δ
  hw : conjPlace k w ≠ w

variable {ψ} (J : Inc (C := C) ψ)
include J
theorem Inc.localComponentGL_inclusion (g : GLw w N) : cwG ψ (J.ι g) = g := (J.inc g).2
theorem Inc.localComponent_inclusion (g : GLw w N) : cw ψ (J.ι g) = g.val := by rw [← localComponentGL_val, J.localComponentGL_inclusion]
theorem Inc.atW (g : GLw w N) : IsTwistedLocalAtPlace w (J.ι g) := (J.inc g).1

theorem Inc.isTwistedLocalAtPlace_iff {δ : TwistedUnitarySimilitudeGroup B C} : IsTwistedLocalAtPlace w δ ↔ δ = J.ι (cwG ψ δ) := by
  refine ⟨fun h => ?_, fun h => h ▸ J.atW _⟩
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨g', hg', e'⟩ := J.atW (cwG ψ δ)
  have hpr : ∀ x y : TwistedUnitarySimilitudeGroup B C, cw ψ x = cw ψ y → pr B w x.1.1 = pr B w y.1.1 :=
    fun x y h => ψ.injective h
  have h2 : g = g' := localGroup_ext_twisted C J.hw hg hg' (by
    rw [e, e']; exact hpr _ _ (by rw [J.localComponent_inclusion, localComponentGL_val]))
  subst h2
  exact Subtype.ext (e.symm.trans e')


def Inc.rest (δ : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C := (J.ι (cwG ψ δ))⁻¹ * δ
theorem Inc.rest_w (δ : TwistedUnitarySimilitudeGroup B C) : cwG ψ (J.rest δ) = 1 := by
  rw [Inc.rest, map_mul, map_inv, J.localComponentGL_inclusion, inv_mul_cancel]
theorem Inc.dec (δ : TwistedUnitarySimilitudeGroup B C) : δ = J.ι (cwG ψ δ) * J.rest δ := by rw [Inc.rest, mul_inv_cancel_left]
theorem Inc.comm' (g : GLw w N) (δ : TwistedUnitarySimilitudeGroup B C) : J.ι g * J.rest δ = J.rest δ * J.ι g :=
  J.comm g _ (J.rest_w δ)
theorem Inc.conj (δ : TwistedUnitarySimilitudeGroup B C) (g : GLw w N) : δ * J.ι g * δ⁻¹ = J.ι (cwG ψ δ * g * (cwG ψ δ)⁻¹) := by
  conv_lhs => rw [J.dec δ]
  rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (J.rest δ), ← J.comm', mul_assoc,
    mul_inv_cancel_left, map_mul, map_mul, map_inv, mul_assoc]


section K
variable {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hK : GoodAt E₀ K ψ)
include hK
theorem Inc.ι_K {g : GLw w N} (hg : g ∈ IntegralGLSet w N) : J.ι g ∈ K :=
  hK.2.1 _ (J.atW g) (by rw [J.localComponent_inclusion]; exact hg.1) (by rw [← map_inv, J.localComponent_inclusion]; exact hg.2)
theorem Inc.w_K {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ K) : cwG ψ a ∈ IntegralGLSet w N :=
  ⟨by rw [localComponentGL_val]; exact hK.1 a ha, by rw [← map_inv, localComponentGL_val]; exact hK.1 _ (inv_mem ha)⟩
theorem Inc.rest_K {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ K) : J.rest a ∈ K :=
  mul_mem (inv_mem (J.ι_K hK (J.w_K hK ha))) ha
theorem Inc.ι_K_iff {g : GLw w N} : J.ι g ∈ K ↔ g ∈ IntegralGLSet w N :=
  ⟨fun h => by simpa [J.localComponentGL_inclusion] using J.w_K hK h, J.ι_K hK⟩
end K

variable [NeZero N]
theorem Inc.mem_levi_iff₂ {δ : TwistedUnitarySimilitudeGroup B C} : δ ∈ MM (C := C) ψ ↔ IsBlockDiagonal₂ (cw ψ δ) := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact ⟨hx.1, hx.2⟩
    | one => rw [localComponent_one₂]; exact bd_one
    | mul x y _ _ hx hy => rw [localComponent_mul₃]; exact bd_mul hx hy
    | inv x _ hx => exact bd_inv hx (localComponent_inv_mul₂ ψ x) (localComponent_mul_inv₂ ψ x)
  · intro h
    rw [J.dec δ]
    refine mul_mem (Subgroup.subset_closure ⟨?_, ?_⟩) (Subgroup.subset_closure ⟨?_, ?_⟩)
    · intro i hi; rw [J.localComponent_inclusion, localComponentGL_val]; exact h.1 i hi
    · intro j hj; rw [J.localComponent_inclusion, localComponentGL_val]; exact h.2 j hj
    · intro i hi; rw [← localComponentGL_val, J.rest_w]; exact Matrix.one_apply_ne hi
    · intro j hj; rw [← localComponentGL_val, J.rest_w]; exact Matrix.one_apply_ne (Ne.symm hj)
theorem Inc.rest_mem_levi (δ : TwistedUnitarySimilitudeGroup B C) : J.rest δ ∈ MM (C := C) ψ := by
  rw [J.mem_levi_iff₂, ← localComponentGL_val, J.rest_w]; exact bd_one
theorem Inc.inclusion_mem_levi_iff {g : GLw w N} : J.ι g ∈ MM (C := C) ψ ↔ IsBlockDiagonal₂ g.val := by rw [J.mem_levi_iff₂, J.localComponent_inclusion]

end glob
end PointReduction₂
end TwistedShimuraCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (GLw HFn IntegralGLSet KOs VanishesOnLatticeClassesMod)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (IsRightInvariantUnder₂ fs_inj hl hr mem_integralGL₂ mk_out_mul isRightInvariantUnder_out)


variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  (J : Inc (C := C) ψ)
include J

theorem Inc.rest_ι_mul (x : GLw w N) {y : TwistedUnitarySimilitudeGroup B C} (hy : cwG ψ y = 1) : J.rest (J.ι x * y) = y := by
  rw [Inc.rest, map_mul, J.localComponentGL_inclusion, hy, mul_one, inv_mul_cancel_left]
theorem Inc.rest_mul (a b : TwistedUnitarySimilitudeGroup B C) : J.rest (a * b) = J.rest a * J.rest b := by
  conv_lhs => rw [J.dec a, J.dec b]
  rw [mul_assoc, ← mul_assoc (J.rest a), ← J.comm', mul_assoc, ← mul_assoc, ← map_mul]
  exact J.rest_ι_mul _ (by rw [map_mul, J.rest_w, J.rest_w, one_mul])
theorem Inc.rest_ι (x : GLw w N) : J.rest (J.ι x) = 1 := by
  have := J.rest_ι_mul x (y := 1) (map_one _); rwa [mul_one] at this

variable {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hK : GoodAt E₀ K ψ)
include hK

theorem Inc.exists_isTwistedLocalAtPlace_iff_rest_mem (δ : TwistedUnitarySimilitudeGroup B C) : (∃ a, IsTwistedLocalAtPlace w a ∧ a⁻¹ * δ ∈ K) ↔ J.rest δ ∈ K := by
  constructor
  · rintro ⟨a, ha, h⟩
    rw [J.isTwistedLocalAtPlace_iff] at ha
    have := J.rest_K hK h
    rwa [ha, ← map_inv, J.rest_mul, J.rest_ι, one_mul] at this
  · intro h; exact ⟨_, J.atW (cwG ψ δ), h⟩

theorem Inc.localExtension_eq_ite (D : GLw w N → ℤ) (δ : TwistedUnitarySimilitudeGroup B C) :
    upW K ψ D δ = if J.rest δ ∈ K then D (cwG ψ δ) else 0 := by
  unfold upW; rw [if_congr (J.exists_isTwistedLocalAtPlace_iff_rest_mem hK δ) rfl rfl]

theorem Inc.localExtension_inclusion (D : GLw w N → ℤ) (g : GLw w N) : upW K ψ D (J.ι g) = D g := by
  rw [J.localExtension_eq_ite hK, J.rest_ι, if_pos (one_mem _), J.localComponentGL_inclusion]

theorem Inc.inclusion_mem_of_mem_maximalCompact {g : GLw w N} (hg : g ∈ KOs w N) : J.ι g ∈ K := J.ι_K hK ((mem_integralGL₂ w N).1 hg)

def Inc.Φ (y : GLw w N ⧸ KOs w N) : TwistedUnitarySimilitudeGroup B C ⧸ K := ((J.ι y.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K)

theorem Inc.Φ_inj : Function.Injective (J.Φ (K := K)) := by
  intro y y' e
  rw [Inc.Φ, Inc.Φ, QuotientGroup.eq, ← map_inv, ← map_mul, J.ι_K_iff hK] at e
  rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y', QuotientGroup.eq]
  exact (mem_integralGL₂ w N).2 e

theorem Inc.Φ_mk (g : GLw w N) : J.Φ (K := K) (g : GLw w N ⧸ KOs w N) = ((J.ι g : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) := by
  obtain ⟨a, ha, e⟩ := mk_out_mul (KOs w N) g
  rw [Inc.Φ, e, map_mul, QuotientGroup.mk_mul_of_mem _ (J.inclusion_mem_of_mem_maximalCompact hK ha)]

theorem Inc.transfer (G : TwistedUnitarySimilitudeGroup B C → ℤ) (hG : IsRightInvariantUnder₂ K G) (hs : ∀ δ, J.rest δ ∉ K → G δ = 0)
    (hf : {x : TwistedUnitarySimilitudeGroup B C ⧸ K | G x.out ≠ 0}.Finite) :
    ∑ᶠ x : TwistedUnitarySimilitudeGroup B C ⧸ K, G x.out = ∑ᶠ y : GLw w N ⧸ KOs w N, G (J.ι y.out) := by
  rw [fs_inj (J.Φ (K := K)) (J.Φ_inj hK) (fun x => G x.out) hf]
  · exact finsum_congr fun y => isRightInvariantUnder_out K hG _
  · intro x hx
    have hr : J.rest x.out ∈ K := by by_contra h; exact hx (hs _ h)
    refine ⟨(cwG ψ x.out : GLw w N ⧸ KOs w N), ?_⟩
    rw [J.Φ_mk hK]
    conv_rhs => rw [← QuotientGroup.out_eq' x, J.dec x.out]
    rw [QuotientGroup.mk_mul_of_mem _ hr]

theorem Inc.heckeFunction_localExtension {D : GLw w N → ℤ} (hD : HFn (KOs w N) D) : HFn K (upW K ψ D) := by
  have hw : ∀ a ∈ K, cwG ψ a ∈ KOs w N := fun a ha => (mem_integralGL₂ w N).2 (J.w_K hK ha)
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · rw [J.localExtension_eq_ite hK, J.localExtension_eq_ite hK, J.rest_mul, map_mul, hl _ hD _ (hw a ha)]
    exact if_congr ⟨fun h => by simpa using mul_mem (inv_mem (J.rest_K hK ha)) h,
      fun h => mul_mem (J.rest_K hK ha) h⟩ rfl rfl
  · rw [J.localExtension_eq_ite hK, J.localExtension_eq_ite hK, J.rest_mul, map_mul, hr _ hD _ _ (hw a ha)]
    exact if_congr ⟨fun h => by simpa using mul_mem h (inv_mem (J.rest_K hK ha)),
      fun h => mul_mem h (J.rest_K hK ha)⟩ rfl rfl
  · refine ((hD.2.image (J.Φ (K := K)))).subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [J.localExtension_eq_ite hK] at hx
    by_cases hrK : J.rest x.out ∈ K
    · rw [if_pos hrK] at hx
      refine ⟨(cwG ψ x.out : GLw w N ⧸ KOs w N), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]; rwa [isRightInvariantUnder_out _ (hr _ hD)]
      · rw [J.Φ_mk hK]
        conv_rhs => rw [← QuotientGroup.out_eq' x, J.dec x.out]
        rw [QuotientGroup.mk_mul_of_mem _ hrK]
    · rw [if_neg hrK] at hx; exact absurd rfl hx
end PointReduction₂
end TwistedShimuraCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Entry HeckeMap Lev IsImageAtLevel₂ LevelStructureCalculus NaiveModuliObject₂ Pure Rel RelCalc Sh ShEx ShField IsSmoothOfDimAt Sp sC)
namespace ActionOnTriples
open _root_.UnitaryShimuraModels.LevelGroupFixedPoints
export _root_.UnitaryShimuraModels.LevelGroupFixedPoints (conj_lvl isPullback_id_specMap_id neg_pres proj_proper isSmoothOfDimAt_transfer)


theorem sC_inj (c : TwistedCommonSetting) : Function.Injective (sC c.k c.I.φ) := by
  refine (c.I.φ.injective).comp ((algebraMap c.k Qb).injective.comp ?_)
  exact RingOfIntegers.coe_injective


theorem step (se : ShEx) (hm : HeckeMap) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) (c : TwistedCommonSetting) {i : Lev c.D}
    (S : Sh i (sC c.k c.I.φ)) (hP : ∀ (i : Lev c.D) (S : Sh i (sC c.k c.I.φ)), IsProper S.f) {p p' : c.ComplexTowerPoint}
    {o o' : NaiveModuliObject₂ i ℂ} {δ : c.D.G} (hr : Rel δ p p') (hL : IsImageAtLevel₂ i p o) (hL' : IsImageAtLevel₂ i p' o') {x x' : Sp ℂ ⟶ S.X}
    (hx : x ≫ S.c = S.pt (RingHom.id ℂ) o) (hx' : x' ≫ S.c = S.pt (RingHom.id ℂ) o') (d : ℕ)
    (hd : IsSmoothOfDimAt S.f d x) : IsSmoothOfDimAt S.f d x' := by
  have hs := sC_inj c
  obtain ⟨M, hM, hK⟩ := conj_lvl i δ
  obtain ⟨S₂⟩ := HeckeMaps.nonempty_shimuraModel se hs (i.full M hM)
  obtain ⟨a₁, ha₁, -, ea₁, -⟩ := hm c.k c.D ℂ _ hs hP (i.full M hM) i 1 S₂ S
    (fun a ha => by simpa using (hK a ha).1)
  obtain ⟨a₂, ha₂, -, ea₂, -⟩ := hm c.k c.D ℂ _ hs hP (i.full M hM) i δ S₂ S (fun a ha => (hK a ha).2)
  obtain ⟨o₂, hL₂⟩ := en c.k c.D ℂ _ (i.full M hM) p
  have hdis : IsUnit (sC c.k c.I.φ c.D.dis) := (HeckeMaps.ok hs i).2.2
  have hadm : o₂.Adm (sC c.k c.I.φ) := ((lc c.k c.D ℂ _ (i.full M hM) hdis).1 o₂).2 ⟨p, hL₂⟩
  obtain ⟨y, hy⟩ := (S₂.adm (RingHom.id ℂ) o₂ Function.injective_id).2 hadm
  have c1 : y ≫ a₁ ≫ S.c = S.pt (RingHom.id ℂ) o :=
    ha₁.2 ℂ (RingHom.id ℂ) p p o₂ o y ((rc c.k c.D ℂ _).1 p) hL₂ hL hy
  have c2 : y ≫ a₂ ≫ S.c = S.pt (RingHom.id ℂ) o' :=
    ha₂.2 ℂ (RingHom.id ℂ) p p' o₂ o' y hr hL₂ hL' hy
  have := S.cl
  have e1 : x = y ≫ a₁ := (cancel_mono S.c).1 (by rw [hx, Category.assoc, c1])
  have e2 : x' = y ≫ a₂ := (cancel_mono S.c).1 (by rw [hx', Category.assoc, c2])
  have := (HeckeMaps.shimuraModel_locallyOfFiniteType_isSeparated₂ S).2
  rw [e1] at hd
  rw [e2]
  exact isSmoothOfDimAt_transfer a₁ a₂ ha₁.1 ha₂.1 y d hd

theorem core (se : ShEx) (hm : HeckeMap) (gf : GenFib) (pe : PerEx) (ra : RealApp) (pu : Pure) (ui : UniformisationRelIffHom)
    (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) (c : TwistedCommonSetting) (i : Lev c.D) (S : Sh i (sC c.k c.I.φ)) :
    ∀ Z ∈ irreducibleComponents S.X, ((c.D.N - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
  have hs := sC_inj c
  have hP : ∀ (i : Lev c.D) (S : Sh i (sC c.k c.I.φ)), IsProper S.f :=
    fun i S => proj_proper (gf c ℂ _ hs i S)
  obtain ⟨P, β, x, h1, h2, -⟩ := pe c i ℂ _ S (RingHom.id ℂ) S.X S.f (𝟙 _) Function.injective_id
    (RingHom.id_comp _) (HeckeMaps.ok hs i) (isPullback_id_specMap_id S.f)
  have := (HeckeMaps.shimuraModel_locallyOfFiniteType_isSeparated₂ S).1
  have := hP i S
  have := S.red
  refine pu S.X S.f c.D.N P
    (fun j => {g | ∃ γ : c.Bˣ, star (γ : c.B) * β j * γ = β j ∧ g = (c.I.ψ (γ : c.B))ᵀ}) ?_ ?_
  · rintro j _ ⟨γ, hγ, rfl⟩ v hv
    have hv' : (c.I.ψ (γ : c.B))ᵀ *ᵥ v ∈ UnitarySimilitudeShimura.Neg (P.Q j) := by
      rw [(h1 j).1] at hv ⊢
      exact neg_pres hγ hv
    refine ⟨hv', fun d hd => ?_⟩
    obtain ⟨τ, p, o, hβ, hx, hu, hU, hL, hpt⟩ := h2 j v hv
    obtain ⟨τ', p', o', hβ', hx', hu', hU', hL', hpt'⟩ := h2 j _ hv'
    obtain ⟨ν, hν⟩ := τ.sim
    have hγ' : star (γ : c.B) * τ.β * γ = τ.β := by rw [hβ]; exact hγ
    let δ₁ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup c.B c.C := ⟨τ.x⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x, ⟨1, similitude_one_conj_rational hγ' τ.x hν⟩⟩
    have hH : τ'.Hom τ γ 1 ((c.b.eG (c.b.eG.symm δ₁)).1) := by
      rw [MulEquiv.apply_symm_apply]
      refine tri_hom hγ' (hβ'.trans hβ.symm) (hx'.trans hx.symm) ?_ rfl
      rw [hu, ← hu', hβ', hβ]
    have hr : Rel (c.b.eG.symm δ₁) p p' := ((ui c).1 p' p τ' τ _ hU' hU).2 ⟨γ, 1, hH⟩
    simp only [Category.id_comp] at hpt hpt'
    exact step se hm lc en rc c S hP hr hL hL' hpt hpt' d hd
  · intro j v hv
    obtain ⟨τ, -, -, hβ, -⟩ := h2 j v hv
    have hQ : UnitarySimilitudeShimura.Neg (P.Q j) = UnitarySimilitudeShimura.Neg (-(c.I.ψ ((τ.β⁻¹ : c.Bˣ) : c.B))ᵀ) := by rw [(h1 j).1, hβ]
    rw [hQ] at hv ⊢
    refine (ra c τ v hv).trans (closure_mono ?_)
    rintro _ ⟨γ, hγ, z, hz, rfl⟩
    exact ⟨_, ⟨γ, by rw [← hβ]; exact hγ, rfl⟩, z, hz, rfl⟩

end ActionOnTriples

theorem generic_purity (se : ShEx) (sf : ShField) (hm : HeckeMap) (gf : GenFib) (pe : PerEx) (ra : RealApp)
    (pu : Pure) (ui : UniformisationRelIffHom) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) : GenPure := by
  intro c i S
  obtain ⟨S', -, -, -, -, -, hdim⟩ := sf c.k c.D i c.k ℂ (c.I.φ.comp (algebraMap c.k Qb)) _ S
    RingOfIntegers.coe_injective
  exact hdim _ (ActionOnTriples.core se hm gf pe ra pu ui lc en rc c i S')

end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open scoped TensorProduct
noncomputable section
namespace TwistedShimuraCohomology.LocalRootEigenvalues
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup

theorem root : Root := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S hH w ψ v γ y d hy he h0 hs
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hH.one; omega⟩
  have hn : 1 ≤ n := by have := hH.one; omega
  have hdeg := SlopeMinimalPolynomial.deg (E := k) (L := Ew k w) (Valued.v : Valuation (Ew k w) _) ψ γ y d hy he h0 hs
  refine ⟨hdeg.1, ?_⟩
  have h10 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := fun e => by simp [Fin.ext_iff] at e
  have hd0 : Valued.v (d 0 0) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hs _ _ h10 h10))
  obtain ⟨a, ha⟩ := w.valuation_surjective k (Valued.v (d 0 0))
  have hva : Valued.v (algebraMap k (Ew k w) a) = Valued.v (d 0 0) := by
    rw [← ha]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w a
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact hd0 ha.symm
  set c : Ew k w := algebraMap k (Ew k w) a⁻¹ with hc
  have hvc : Valued.v c * Valued.v (d 0 0) = 1 := by
    rw [hc, map_inv₀, map_inv₀, hva, inv_mul_cancel₀ hd0]
  have hvc0 : Valued.v c ≠ 0 := left_ne_zero_of_mul_eq_one hvc
  set γ' : B := algebraMap k B a⁻¹ * γ
  set d' := c • d
  have he' : ψ (1 ⊗ₜ γ') * y = y * d' := by
    have : (1 : Ew k w) ⊗ₜ[k] γ' = c • ((1 : Ew k w) ⊗ₜ[k] γ) := by
      show (1 : Ew k w) ⊗ₜ[k] (algebraMap k B a⁻¹ * γ) = _
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, hc, algebraMap_smul]
    rw [this, map_smul, Matrix.smul_mul, he, Matrix.mul_smul]
  have h0' : ∀ i, i ≠ 0 → d' i 0 = 0 := fun i hi => by simp [d', h0 i hi]
  have h1' : Valued.v (d' 0 0) = 1 := by simp only [d', Matrix.smul_apply, smul_eq_mul, map_mul]; exact hvc
  have hs' : ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (d' i j) < 1 := fun i j hi hj => by
    rw [← h1']; simp only [d', Matrix.smul_apply, smul_eq_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hs i j hi hj) (zero_lt_iff.2 hvc0)
  have hs'' : ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (d' i j) < Valued.v (d' 0 0) := fun i j hi hj => by
    rw [h1']; exact hs' i j hi hj
  have hdeg' := SlopeMinimalPolynomial.deg (E := k) (L := Ew k w) (Valued.v : Valuation (Ew k w) _) ψ γ' y d' hy he' h0' hs''
  have hcf := UltrametricSlopeMatrices.coeffs (Valued.v : Valuation (Ew k w) _) d' h0' h1' hs'
  set m := minpoly k γ
  set m' := minpoly k γ'
  have hint : IsIntegral k γ := Algebra.IsIntegral.isIntegral γ
  have hint' : IsIntegral k γ' := Algebra.IsIntegral.isIntegral γ'
  have hvk : ∀ i, w.valuation k (m'.coeff i) = Valued.v (d'.charpoly.coeff i) := fun i => by
    rw [← hdeg'.2, coeff_map, ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w]; rfl
  have hmm' : m' = m.scaleRoots a⁻¹ := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint') ((monic_scaleRoots_iff _).2
      (minpoly.monic hint)) (minpoly.dvd k γ' (scaleRoots_aeval_eq_zero (minpoly.aeval k γ))) ?_).symm
    rw [natDegree_scaleRoots, hdeg.1, hdeg'.1]
  have hroot : ∀ lam : Qb, aeval lam m = 0 ↔ aeval ((a⁻¹ : k) * lam) m' = 0 := by
    intro lam
    constructor
    · intro h; rw [hmm']; exact scaleRoots_aeval_eq_zero (r := a⁻¹) h
    · intro h
      rw [hmm'] at h
      have := scaleRoots_aeval_eq_zero (r := a) h
      rw [← scaleRoots_mul, inv_mul_cancel₀ ha0, scaleRoots_one] at this
      have key : algebraMap k Qb a * (algebraMap k Qb a⁻¹ * lam) = lam := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
      rw [← key]; exact this
  obtain ⟨μ₀, ⟨hμ₀, u₀, hu₀⟩, huniq⟩ := IntegralAtPlaceElements.unit_root v n m' (minpoly.monic hint') hdeg'.1
    ((hvk n).trans hcf.1) (fun i hi => (hvk i).trans_lt (hcf.2 i hi))
  have hinv : ∀ t : Qb, algebraMap k Qb a⁻¹ * (algebraMap k Qb a * t) = t := fun t => by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul]
  have hr0 : aeval (algebraMap k Qb a * μ₀) m = 0 := by
    rw [hroot]; show aeval (algebraMap k Qb a⁻¹ * _) m' = 0; rw [hinv]; exact hμ₀
  refine ⟨algebraMap k Qb a * μ₀, ⟨hr0, fun a' ha' => ?_⟩, ?_⟩
  · have hwa' : w.valuation k a' = Valued.v (d 0 0) := by
      rw [← ha']; exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w a').symm
    have ha'0 : a' ≠ 0 := by rintro rfl; rw [map_zero] at hwa'; exact hd0 hwa'.symm
    have hr : w.valuation k (a / a') = 1 := by
      rw [map_div₀, ha, hwa', div_self hd0]
    obtain ⟨x, hx, -, hxu⟩ := IntegralAtPlaceElements.exists_closureValuationRing_of_valuation_le_one v (a / a') hr.le
    refine ⟨(hxu hr).unit * u₀, ?_⟩
    rw [Units.val_mul, map_mul, IsUnit.unit_spec, hx, ← hu₀, ← mul_assoc]
    congr 1
    show algebraMap k Qb a = algebraMap k Qb a' * algebraMap k Qb (a / a')
    rw [← map_mul, mul_div_cancel₀ _ ha'0]
  · rintro lam ⟨hl, hp⟩
    obtain ⟨u', hu'⟩ := hp a hva
    have hμ' : aeval (ClosureValuationRing.toQ v.P u') m' = 0 := by
      have := (hroot lam).1 hl
      rwa [hu', show ((a⁻¹ : k) : Qb) = algebraMap k Qb a⁻¹ from rfl,
        show ((a : k) : Qb) = algebraMap k Qb a from rfl, hinv] at this
    have := huniq (ClosureValuationRing.toQ v.P u') ⟨hμ', u', rfl⟩
    rw [hu', this]; rfl
end TwistedShimuraCohomology.LocalRootEigenvalues

end
end
section
open scoped NumberField TensorProduct Matrix
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂
open _root_.UnitarySimilitudeShimura.B1 hiding Inc splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL pt_red red_K
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
noncomputable section
namespace TwistedShimuraCohomology.SimilitudeFactorLemmas
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices
export _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices (HasIdentityLowerRows hasIdentityLowerRows_of_mul_eq_one hasIdentityLowerRows_mul hasIdentityLowerRows_one UT_of_NS v_inv v_mul)
section mat
variable {F : Type} [Field F] {n : ℕ}






end mat

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld}


theorem sim_mul {a b : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν μ : (RationalFiniteAdeles k)ˣ} (ha : Sim C (C.b0 : B) a ν) (hb : Sim C (C.b0 : B) b μ) :
    Sim C (C.b0 : B) (a * b) (ν * μ) := HilbertGaloisRepresentation.TwistedShimuraCohomology.Sim.mul ha hb



theorem sim_inv {a : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν : (RationalFiniteAdeles k)ˣ} (ha : Sim C (C.b0 : B) a ν) : Sim C (C.b0 : B) a⁻¹ ν⁻¹ :=
  HilbertGaloisRepresentation.TwistedShimuraCohomology.Sim.inv ha













theorem actsTriviallyOnIgusa_iff (δ : TwistedUnitarySimilitudeGroup B C) : TwistedActsTriviallyOnIgusa ψ E₀ δ ↔ HasIdentityLowerRows (cw ψ δ) ∧ Valued.v (cw ψ δ 0 0) = 1 ∧
    (∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) ∧
    ∃ ν, Sim C (C.b0 : B) δ.1 ν ∧ Valued.v (((ν : RationalFiniteAdeles k) : Ad k) w) = 1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi j => ?_, h2, h4⟩
    by_cases hj : j = 0
    · subst hj; rw [h1 i hi, one_apply_ne hi]
    · rw [h3 i j hi hj, one_apply]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨UT_of_NS h1, h2, fun i j hi _ => by rw [h1 i hi, one_apply], h3⟩

theorem localProjection_mul (a b : TwistedUnitarySimilitudeGroup B C) (u : Pl k) : pr B u ((a * b).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val =
    pr B u (a.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * pr B u (b.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by
  rw [← map_mul]; rfl

theorem localProjection_one (u : Pl k) : pr B u ((1 : TwistedUnitarySimilitudeGroup B C).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := map_one _

theorem pr_inv (a : TwistedUnitarySimilitudeGroup B C) (u : Pl k) (h : pr B u (a.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) :
    pr B u ((a⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
  have := localProjection_mul a a⁻¹ u
  rwa [mul_inv_cancel, localProjection_one, h, one_mul, eq_comm] at this

theorem actsTriviallyOnIgusa_one : TwistedActsTriviallyOnIgusa ψ E₀ (1 : TwistedUnitarySimilitudeGroup B C) := by
  rw [actsTriviallyOnIgusa_iff, localComponent_one₂]
  refine ⟨hasIdentityLowerRows_one, by simp, fun u _ _ => localProjection_one u, 1, HilbertGaloisRepresentation.TwistedShimuraCohomology.Sim.one C, ?_⟩
  simp only [Units.val_one, Subring.coe_one]; exact map_one _




theorem actsTriviallyOnIgusa_mul {a b : TwistedUnitarySimilitudeGroup B C} (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) (hb : TwistedActsTriviallyOnIgusa ψ E₀ b) : TwistedActsTriviallyOnIgusa ψ E₀ (a * b) := by
  rw [actsTriviallyOnIgusa_iff] at *
  obtain ⟨a1, a2, a3, ν, a4, a5⟩ := ha
  obtain ⟨b1, b2, b3, μ, b4, b5⟩ := hb
  refine ⟨by rw [localComponent_mul₃]; exact hasIdentityLowerRows_mul a1 b1, ?_, fun u hu ho => ?_, ν * μ, sim_mul a4 b4, ?_⟩
  · rw [localComponent_mul₃, mul_zero_zero_of_isBlockUpperTriangular (UT_of_NS b1), map_mul, a2, b2, one_mul]
  · rw [localProjection_mul, a3 u hu ho, b3 u hu ho, one_mul]
  · rw [v_mul, a5, b5, one_mul]

theorem actsTriviallyOnIgusa_inv {a : TwistedUnitarySimilitudeGroup B C} (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) : TwistedActsTriviallyOnIgusa ψ E₀ a⁻¹ := by
  rw [actsTriviallyOnIgusa_iff] at *
  obtain ⟨a1, a2, a3, ν, a4, a5⟩ := ha
  refine ⟨hasIdentityLowerRows_of_mul_eq_one a1 (localComponent_mul_inv₂ ψ a), ?_, fun u hu ho => pr_inv a u (a3 u hu ho), ν⁻¹, sim_inv a4, v_inv ν a5⟩
  have h00 : cw ψ a⁻¹ 0 0 * cw ψ a 0 0 = 1 := by
    rw [← mul_zero_zero_of_isBlockUpperTriangular (UT_of_NS a1), localComponent_inv_mul₂, one_apply_eq]
  have := congrArg Valued.v h00
  rwa [map_mul, a2, mul_one, map_one] at this
end glob
end TwistedShimuraCohomology.SimilitudeFactorLemmas

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂
open _root_.UnitarySimilitudeShimura.B1 hiding Inc splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL pt_red red_K
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
noncomputable section
namespace TwistedShimuraCohomology.SimilitudeFactorLemmas
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices
export _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices (HasIdentityLowerRows FirstRowUnipotentMatrix Un_zero_zero_eq_one Un_mul_Un_eq_Un_add intM_Un_of_valuation_le_one Un_mul_apply col_mul cut cut_ne cut_zero mul_firstRowUnipotent_apply NS_Un hasIdentityLowerRows_conj UT_of_NS opp_c solve uG firstRowUnipotentUnit_inv_val firstRowUnipotentUnit_val v_mul)
section unip
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}
end unip

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld} (J : Inc (C := C) ψ) (hs : SplitE E₀ w)
include J hs

theorem ι_comp (g : GLw w (n + 1)) (u : Pl k) (hu : u ≠ w) (ho : ¬ Opp E₀ w u) :
    pr B u ((J.ι g).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
  obtain ⟨g', hg', e⟩ := J.atW g
  rw [← e]
  exact (mem_localGroup_twisted C).1 hg' u hu fun h => ho (h ▸ opp_c hs)

theorem actsTriviallyOnIgusa_inclusion {g : GLw w (n + 1)} (h1 : HasIdentityLowerRows g.val) (h2 : Valued.v (g.val 0 0) = 1) :
    TwistedActsTriviallyOnIgusa ψ E₀ (J.ι g) := by
  rw [actsTriviallyOnIgusa_iff, J.localComponent_inclusion]
  refine ⟨h1, h2, ι_comp J hs g, 1, ?_, ?_⟩
  · obtain ⟨g', hg', e⟩ := J.atW g
    rw [auxiliary_characterisation, ← e, (mem_U_t C).1 g'.2]
    simp [Algebra.TensorProduct.one_def]
  · simp only [Units.val_one, Subring.coe_one]; exact map_one _

theorem actsTriviallyOnIgusa_unipotent (y : Fin (n + 1) → Ew k w) (h : y 0 = 0) : TwistedActsTriviallyOnIgusa ψ E₀ (J.ι (uG y h)) :=
  actsTriviallyOnIgusa_inclusion J hs (NS_Un y) (by rw [firstRowUnipotentUnit_val, Un_zero_zero_eq_one y h]; exact map_one _)

theorem actsTriviallyOnIgusa_conj {a m : TwistedUnitarySimilitudeGroup B C} (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) (hm : m ∈ MM (C := C) ψ) : TwistedActsTriviallyOnIgusa ψ E₀ (m⁻¹ * a * m) := by
  have hm' : m⁻¹ ∈ MM (C := C) ψ := inv_mem hm
  rw [J.mem_levi_iff₂] at hm hm'
  rw [actsTriviallyOnIgusa_iff] at *
  obtain ⟨a1, a2, a3, ν, a4, a5⟩ := ha
  obtain ⟨μ, hμ⟩ := m.1.2 |> fun h => (show ∃ μ, Sim C (C.b0 : B) (m.1 : UnitaryTraceComparison.FiniteAdelicUnits k B) μ from m.2)
  have hi : cw ψ m⁻¹ 0 0 * cw ψ m 0 0 = 1 := by
    rw [← col_mul _ _ hm.1, localComponent_inv_mul₂, one_apply_eq]
  refine ⟨by rw [localComponent_mul₃, localComponent_mul₃]; exact hasIdentityLowerRows_conj a1 hm'.1 (localComponent_inv_mul₂ ψ m), ?_, fun u hu ho => ?_,
    μ⁻¹ * ν * μ, ?_, ?_⟩
  · rw [localComponent_mul₃, localComponent_mul₃, col_mul _ _ hm.1, col_mul _ _ (UT_of_NS a1), map_mul, map_mul, a2, mul_one, ← map_mul, hi,
      map_one]
  · rw [localProjection_mul, localProjection_mul, a3 u hu ho, mul_one, ← localProjection_mul, inv_mul_cancel, localProjection_one]
  · exact sim_mul (sim_mul (sim_inv hμ) a4) hμ
  · rw [v_mul, v_mul, a5, mul_one, ← v_mul, inv_mul_cancel]
    simp only [Units.val_one, Subring.coe_one]; exact map_one _

theorem actsTriviallyOnIgusa_rest {a : TwistedUnitarySimilitudeGroup B C} (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) : TwistedActsTriviallyOnIgusa ψ E₀ (J.rest a) := by
  have h := (actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) a).1 ha
  have hι : TwistedActsTriviallyOnIgusa ψ E₀ (J.ι (cwG ψ a)) := actsTriviallyOnIgusa_inclusion J hs (by rw [localComponentGL_val]; exact h.1) (by rw [localComponentGL_val]; exact h.2.1)
  exact actsTriviallyOnIgusa_mul (actsTriviallyOnIgusa_inv hι) ha

theorem cl6 {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hK : GoodAt E₀ K ψ) {b : TwistedUnitarySimilitudeGroup B C} (hb : b ∈ K) (hP : InP ψ b) :
    ∃ u : TwistedUnitarySimilitudeGroup B C, TwistedActsTriviallyOnIgusa ψ E₀ u ∧ u ∈ K ∧ b * u⁻¹ ∈ MM (C := C) ψ := by
  have hut : IsBlockUpperTriangular₅ (cw ψ b) := hP
  obtain ⟨-, ht0⟩ := isBlockUpperTriangular_of_mul_eq_one hut (localComponent_inv_mul₂ ψ b)
  have hi : cw ψ b⁻¹ 0 0 * cw ψ b 0 0 = 1 := by rw [← col_mul _ _ hut, localComponent_inv_mul₂, one_apply_eq]
  set t := cw ψ b 0 0
  have hti : t⁻¹ = cw ψ b⁻¹ 0 0 := (eq_inv_of_mul_eq_one_left hi).symm
  set y : Fin (n + 1) → Ew k w := cut (fun j => t⁻¹ * cw ψ b 0 j)
  have hy0 : y 0 = 0 := cut_zero _
  have hyj : ∀ j, j ≠ 0 → y j = t⁻¹ * cw ψ b 0 j := fun j hj => cut_ne _ hj
  have hyi : ∀ j, Valued.v (y j) ≤ 1 := fun j => by
    by_cases hj : j = 0
    · subst hj; rw [hy0, map_zero]; exact zero_le
    · rw [hyj j hj, map_mul, hti]
      exact mul_le_one' (hK.1 _ (inv_mem hb) 0 0) (hK.1 _ hb 0 j)
  have hyi' : ∀ j, Valued.v ((-y) j) ≤ 1 := fun j => by
    rw [Pi.neg_apply, Valuation.map_neg]; exact hyi j
  refine ⟨J.ι (uG y hy0), actsTriviallyOnIgusa_unipotent J hs y hy0, J.ι_K hK ⟨?_, ?_⟩, ?_⟩
  · rw [firstRowUnipotentUnit_val]; exact intM_Un_of_valuation_le_one y hyi
  · rw [firstRowUnipotentUnit_inv_val]; exact intM_Un_of_valuation_le_one _ hyi'
  · rw [J.mem_levi_iff₂, localComponent_mul₃, ← map_inv, J.localComponent_inclusion, firstRowUnipotentUnit_inv_val]
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [mul_firstRowUnipotent_apply, hut i hi, zero_mul, add_zero]
    · rw [mul_firstRowUnipotent_apply, Pi.neg_apply, hyj j hj, mul_neg, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
      exact add_neg_cancel _

theorem cl8 {δ a : TwistedUnitarySimilitudeGroup B C} (hδ : δ ∈ MM (C := C) ψ) (hsl : Slope ψ δ) (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) :
    ∃ u n₀ : TwistedUnitarySimilitudeGroup B C, TwistedActsTriviallyOnIgusa ψ E₀ u ∧ TwistedActsTriviallyOnIgusa ψ E₀ n₀ ∧ n₀ ∈ MM (C := C) ψ ∧ δ * a = u * (δ * n₀) * u⁻¹ := by
  have hδ' := (J.mem_levi_iff₂).1 hδ
  have hN := (actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) a).1 ha
  obtain ⟨a1, a2, -, -⟩ := hN
  set s := cw ψ a 0 0
  have hs0 : s ≠ 0 := fun e => by rw [e, map_zero] at a2; exact zero_ne_one a2
  set r : Fin (n + 1) → Ew k w := cut (fun j => s⁻¹ * cw ψ a 0 j)
  have hr0 : r 0 = 0 := cut_zero _
  have hrj : ∀ j, j ≠ 0 → r j = s⁻¹ * cw ψ a 0 j := fun j hj => cut_ne _ hj
  set h := uG r hr0
  set n₀ := a * (J.ι h)⁻¹ with hn₀
  have hIN : TwistedActsTriviallyOnIgusa ψ E₀ n₀ := actsTriviallyOnIgusa_mul ha (actsTriviallyOnIgusa_inv (actsTriviallyOnIgusa_unipotent J hs r hr0))
  have hcn : cw ψ n₀ = cw ψ a * FirstRowUnipotentMatrix (-r) := by rw [hn₀, localComponent_mul₃, ← map_inv, J.localComponent_inclusion, firstRowUnipotentUnit_inv_val]
  have hBD : IsBlockDiagonal₂ (cw ψ n₀) := by
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [hcn, mul_firstRowUnipotent_apply, UT_of_NS a1 i hi, zero_mul, add_zero]
    · rw [hcn, mul_firstRowUnipotent_apply, Pi.neg_apply, hrj j hj, mul_neg, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
      exact add_neg_cancel _
  have hNS : HasIdentityLowerRows (cw ψ n₀) := ((actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) n₀).1 hIN).1
  have hv00 : Valued.v (cw ψ n₀ 0 0) = 1 := ((actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) n₀).1 hIN).2.1
  have hnM : n₀ ∈ MM (C := C) ψ := (J.mem_levi_iff₂).2 hBD
  set D := δ * n₀ with hD
  have hDM : D ∈ MM (C := C) ψ := mul_mem hδ hnM
  have hDB := (J.mem_levi_iff₂).1 hDM
  have hD00 : cw ψ D 0 0 = cw ψ δ 0 0 * cw ψ n₀ 0 0 := by rw [hD, localComponent_mul₃, col_mul _ _ hBD.1]
  have hDij : ∀ i j, i ≠ 0 → j ≠ 0 → cw ψ D i j = cw ψ δ i j := fun i j hi hj => by
    rw [hD, localComponent_mul₃, mul_apply, Finset.sum_eq_single j (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · rw [hNS j hj, one_apply_eq, mul_one]
    · by_cases hb0 : b = 0
      · subst hb0; rw [hBD.2 j hj, mul_zero]
      · rw [hNS b hb0, one_apply_ne hb, mul_zero]
  have hDs : ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (cw ψ D i j) < Valued.v (cw ψ D 0 0) := fun i j hi hj => by
    rw [hDij i j hi hj, hD00, map_mul, hv00, mul_one]; exact hsl.2 i j hi hj
  obtain ⟨y, hy0, hy⟩ := solve Valued.v (cw ψ D) hDs (fun j => cw ψ D 0 0 * r j)
  set g := uG y hy0
  refine ⟨J.ι g, n₀, actsTriviallyOnIgusa_unipotent J hs y hy0, hIN, hnM, ?_⟩
  have hmat : cwG ψ D * (h * g) * (cwG ψ D)⁻¹ = g := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, localComponentGL_val, firstRowUnipotentUnit_val, firstRowUnipotentUnit_val, Un_mul_Un_eq_Un_add _ _ hr0]
    ext i j
    rw [mul_firstRowUnipotent_apply, Un_mul_apply]
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl]
      congr 1
      by_cases hj : j = 0
      · subst hj
        rw [Pi.add_apply, hr0, hy0, add_zero, mul_zero, vecMul, dotProduct,
          Finset.sum_eq_zero fun c _ => ?_]
        by_cases hc : c = 0
        · subst hc; rw [hy0, zero_mul]
        · rw [hDB.1 c hc, mul_zero]
      · have := hy j hj
        rw [Pi.add_apply, mul_add, ← this]; ring
    · rw [if_neg hi, hDB.1 i hi, zero_mul]
  have hc := J.conj D (h * g)
  rw [hmat, map_mul] at hc
  have e1 : δ * a = D * J.ι h := by rw [hD, hn₀]; group
  have hfin : D * J.ι h * J.ι g = J.ι g * D := by
    calc D * J.ι h * J.ι g = D * (J.ι h * J.ι g) * D⁻¹ * D := by group
      _ = J.ι g * D := by rw [hc]
  rw [e1, eq_mul_inv_iff_mul_eq]; exact hfin
end glob
end TwistedShimuraCohomology.SimilitudeFactorLemmas

end
end
section
open scoped NumberField TensorProduct Matrix
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂
open _root_.UnitarySimilitudeShimura.B1 hiding Inc splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL pt_red red_K
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
noncomputable section
namespace TwistedShimuraCohomology.SimilitudeFactorLemmas
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices
export _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices (HasIdentityLowerRows blockDiagonal_commute_of_hasIdentityLowerRows corner_eq_one_and_blockDiagonal_of_mul_eq UT_of_NS)
section mat
variable {F : Type} [Field F] {n : ℕ}

end mat

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld}

theorem scal (hb : Base k E₀) (hs : SplitE E₀ w) {ζ : TwistedUnitarySimilitudeGroup B C} (h1 : pr B w (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1)
    (h2 : ∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) (u : Pl k) :
    ∃ a : Ew k u, pr B u (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = a ⊗ₜ[k] (1 : B) := by
  by_cases hu : u = w
  · subst hu; exact ⟨1, h1.trans Algebra.TensorProduct.one_def⟩
  by_cases ho : Opp E₀ w u
  · obtain ⟨⟨p, hp, hpw, hpu⟩, -⟩ := id ho
    have hc := (AdelicSimilitudeGroup.opp_one hb hs hp hpw hpu).2
    have hno : ¬ Opp E₀ w (conjPlace k u) := fun h => hc ⟨ho, h⟩
    have h3 : pr B (conjPlace k u) (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
      by_cases e : conjPlace k u = w
      · rw [e]; exact h1
      · exact h2 _ e hno
    have := TwistedSimilitudeGroup.comp_c h3
    rwa [cPl_cPl] at this
  · exact ⟨1, (h2 u hu ho).trans Algebra.TensorProduct.one_def⟩

theorem central (hb : Base k E₀) (hs : SplitE E₀ w) {ζ : TwistedUnitarySimilitudeGroup B C} (h1 : pr B w (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1)
    (h2 : ∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) (y : TwistedUnitarySimilitudeGroup B C) :
    ζ * y = y * ζ := by
  apply Subtype.ext; apply Units.ext
  refine ext_localComponent₂ fun u => ?_
  obtain ⟨a, ha⟩ := scal hb hs h1 h2 u
  have e1 := localProjection_mul ζ y u
  have e2 := localProjection_mul y ζ u
  rw [ha] at e1 e2
  rw [show ((ζ * y).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = ((ζ * y).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val from rfl]
  exact e1.trans ((AdelicSimilitudeGroup.central_comm u a _).trans e2.symm)

variable (J : Inc (C := C) ψ) (hb : Base k E₀) (hs : SplitE E₀ w)
include J

theorem localProjection_rest (a : TwistedUnitarySimilitudeGroup B C) : pr B w ((J.rest a).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 :=
  TwistedSimilitudeGroup.pr_eq_one_of_localComponent_eq_one ψ (J.rest_w a)

theorem inclusion_commute_levi {A : GLw w (n + 1)} (h1 : IsBlockDiagonal₂ A.val) (h2 : HasIdentityLowerRows A.val) {m : TwistedUnitarySimilitudeGroup B C}
    (hm : m ∈ MM (C := C) ψ) : J.ι A * m = m * J.ι A := by
  have hB := (J.mem_levi_iff₂).1 hm
  have hAM : A * cwG ψ m = cwG ψ m * A := Units.ext (by
    rw [Units.val_mul, Units.val_mul, localComponentGL_val]; exact blockDiagonal_commute_of_hasIdentityLowerRows h1 h2 hB)
  conv_lhs => rw [J.dec m, ← mul_assoc, ← map_mul, hAM, map_mul, mul_assoc, J.comm' A m, ← mul_assoc,
    ← J.dec m]

include hb hs
theorem rest_central {a : TwistedUnitarySimilitudeGroup B C} (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) (y : TwistedUnitarySimilitudeGroup B C) : J.rest a * y = y * J.rest a := by
  have hr := actsTriviallyOnIgusa_rest J hs ha
  exact central hb hs (localProjection_rest J a) ((actsTriviallyOnIgusa_iff (J.rest a)).1 hr).2.2.1 y

theorem commute_of_actsTriviallyOnIgusa {a m : TwistedUnitarySimilitudeGroup B C} (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) (haM : a ∈ MM (C := C) ψ) (hm : m ∈ MM (C := C) ψ) :
    a * m = m * a := by
  have hB := (J.mem_levi_iff₂).1 haM
  have hN := ((actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) a).1 ha).1
  have hc := inclusion_commute_levi J (A := cwG ψ a) (by rw [localComponentGL_val]; exact hB) (by rw [localComponentGL_val]; exact hN) hm
  rw [J.dec a, mul_assoc, rest_central J hb hs ha m, ← mul_assoc, hc, mul_assoc]

theorem clause_ten {δ m a : TwistedUnitarySimilitudeGroup B C} (hδ : δ ∈ MM (C := C) ψ) (hsl : Slope ψ δ) (hm : TwistedActsTriviallyOnIgusa ψ E₀ m)
    (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) (haM : a ∈ MM (C := C) ψ) (e : m * δ * a = δ * m) : a = 1 ∧ m ∈ MM (C := C) ψ := by
  have hδB := (J.mem_levi_iff₂).1 hδ
  have haB := (J.mem_levi_iff₂).1 haM
  obtain ⟨m1, m2, -, -⟩ := (actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) m).1 hm
  have a1 := ((actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) a).1 ha).1
  have hm0 : cw ψ m 0 0 ≠ 0 := fun h => by rw [h, map_zero] at m2; exact zero_ne_one m2
  have hδ0 : cw ψ δ 0 0 ≠ 0 := (isBlockUpperTriangular_of_mul_eq_one hδB.1 (localComponent_inv_mul₂ ψ δ)).2
  have em : cw ψ m * cw ψ δ * cw ψ a = cw ψ δ * cw ψ m := by
    rw [← localComponent_mul₃, ← localComponent_mul₃, ← localComponent_mul₃, e]
  obtain ⟨-, hmB⟩ := corner_eq_one_and_blockDiagonal_of_mul_eq Valued.v _ _ _ (UT_of_NS m1) hδB haB hsl.2
    (fun i j hi _ => by rw [a1 i hi, one_apply]) hm0 hδ0 em
  have hmM : m ∈ MM (C := C) ψ := (J.mem_levi_iff₂).2 hmB
  refine ⟨?_, hmM⟩
  have hc := commute_of_actsTriviallyOnIgusa J hb hs hm hmM hδ
  rw [hc, mul_assoc] at e
  exact mul_left_cancel (mul_left_cancel e |>.trans (mul_one m).symm |> fun h => h)
end glob
end TwistedShimuraCohomology.SimilitudeFactorLemmas

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Topology
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂
open _root_.UnitarySimilitudeShimura.B1 hiding Inc splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL pt_red red_K
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix Filter
noncomputable section
namespace TwistedShimuraCohomology.SimilitudeFactorLemmas
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices
export _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices (tmul_mul_one zA zA_apply_eq_ite zA_mul_zA_eq_one)
section ad
variable {k : Fld} [NumberField k] [IsCMField k]





end ad

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {w : Pl k} {E₀ : Fld}


theorem rest_val (hb : Base k E₀) (hs : SplitE E₀ w) {ζ : TwistedUnitarySimilitudeGroup B C} {ν : (RationalFiniteAdeles k)ˣ}
    (hν : Sim C (C.b0 : B) (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B) ν) (h1 : pr B w (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1)
    (h2 : ∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) :
    (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w (fun u => ((ν : RationalFiniteAdeles k) : Ad k) u) ⊗ₜ[k] (1 : B) := by
  refine ext_localComponent₂ fun u => ?_
  rw [localComponent_tmul, zA_apply_eq_ite]
  by_cases ho : Opp E₀ w u
  · rw [if_pos (show _root_.UnitarySimilitudeShimura.Opp E₀ w u from ho)]
    obtain ⟨⟨p, hp, hpw, hpu⟩, -⟩ := id ho
    have hno : ¬ Opp E₀ w (conjPlace k u) := fun h => (AdelicSimilitudeGroup.opp_one hb hs hp hpw hpu).2 ⟨ho, h⟩
    have h3 : pr B (conjPlace k u) (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
      by_cases e : conjPlace k u = w
      · rw [e]; exact h1
      · exact h2 _ e hno
    have h4 := congrArg (pr B u) (auxiliary_characterisation.1 hν)
    rw [map_mul, pr_dag_twisted C (cPl_cPl u), h3, localDagger_one_t, one_mul, localComponent_tmul] at h4
    exact h4
  · rw [if_neg (show ¬ _root_.UnitarySimilitudeShimura.Opp E₀ w u from ho), ← Algebra.TensorProduct.one_def]
    by_cases e : u = w
    · rw [e]; exact h1
    · exact h2 u e ho

theorem val_of_isTwistedOppositeCentral {c : TwistedUnitarySimilitudeGroup B C} {a : ℚ} (h : IsTwistedOppositeCentral E₀ w a c) :
    (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w (fun u => (a : Ew k u)) ⊗ₜ[k] (1 : B) := by
  obtain ⟨z, hz, hu⟩ := h
  rw [hz]
  congr 1
  refine DFunLike.ext _ _ fun u => ?_
  rw [hu u, zA_apply_eq_ite]
  by_cases ho : Opp E₀ w u
  · rw [if_pos ho, if_pos (show _root_.UnitarySimilitudeShimura.Opp E₀ w u from ho)]
  · rw [if_neg ho, if_neg (show ¬ _root_.UnitarySimilitudeShimura.Opp E₀ w u from ho)]

theorem inv_val {x : TwistedUnitarySimilitudeGroup B C} {d d' : ∀ u : Pl k, Ew k u} (hx : (x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w d ⊗ₜ[k] (1 : B))
    (hd : ∀ u, Opp E₀ w u → d u * d' u = 1) :
    ((x⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w d' ⊗ₜ[k] (1 : B) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hx, tmul_mul_one, zA_mul_zA_eq_one hd, ← Algebra.TensorProduct.one_def]
end glob
end TwistedShimuraCohomology.SimilitudeFactorLemmas

end
end
section
open scoped NumberField TensorProduct Matrix Topology
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂
open _root_.UnitarySimilitudeShimura.B1 hiding Inc splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL pt_red red_K
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix Filter
noncomputable section
namespace TwistedShimuraCohomology.SimilitudeFactorLemmas
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices
export _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices (ev_val tendsto_zA_nhds_one tmul_mul_one zA auxiliaryElement_mul)
section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld}

theorem zeta_K (hb : Base k E₀) (hs : SplitE E₀ w) {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}
    (hKo : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C))) (hG : GoodAt E₀ K ψ)
    (hCz : ∀ a : ℚ, a ≠ 0 → ∃ c : TwistedUnitarySimilitudeGroup B C, IsTwistedOppositeCentral E₀ w a c) {ζ : TwistedUnitarySimilitudeGroup B C} (hN : TwistedActsTriviallyOnIgusa ψ E₀ ζ)
    (h1 : pr B w (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) : ζ ∈ K := by
  obtain ⟨-, -, h2, ν, hν, hv⟩ := (actsTriviallyOnIgusa_iff ζ).1 hN
  set νA : Ad k := ((ν : RationalFiniteAdeles k) : Ad k) with hνA
  set νI : Ad k := (((ν⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) with hνI
  have hνν : ∀ u, νA u * νI u = 1 := fun u => by
    rw [← ad_mul, hνA, hνI, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  have hν0 : ∀ u, νA u ≠ 0 := fun u h => by
    have := hνν u; rw [h, zero_mul] at this; exact zero_ne_one this
  let f : ℚ → Ad k := fun q => algebraMap k (Ad k) (q : k)
  let l : Filter ℚ := comap f (𝓝 νA)
  have hl : l.NeBot := by
    rw [comap_neBot_iff]
    intro t ht
    obtain ⟨x, hxt, q, rfl⟩ := mem_closure_iff_nhds.1 (ν : RationalFiniteAdeles k).2 t ht
    exact ⟨q, by simpa [f] using hxt⟩
  have hf : Tendsto f l (𝓝 νA) := tendsto_comap
  have hq : ∀ u, Tendsto (fun q : ℚ => (q : Ew k u)) l (𝓝 (νA u)) := fun u =>
    (((cont_eval u).tendsto νA).comp hf).congr fun q => AdelicSimilitudeGroup.rat_apply q u
  have hw : ∀ᶠ q : ℚ in l, Valued.v (q : Ew k w) = 1 := by
    have := ev_val (hν0 w) (hq w)
    simpa [hv] using this
  have hne : ∀ᶠ q : ℚ in l, q ≠ 0 := hw.mono fun q hq h => by
    subst h; simp at hq
  let c : ℚ → TwistedUnitarySimilitudeGroup B C := fun q => if h : q ≠ 0 then (hCz q h).choose else 1
  have hc : ∀ q, q ≠ 0 → IsTwistedOppositeCentral E₀ w q (c q) := fun q h => by
    simp only [c, dif_pos h]; exact (hCz q h).choose_spec
  have hζv := rest_val hb hs hν h1 h2
  have hζi : ((ζ⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w (fun u => νI u) ⊗ₜ[k] (1 : B) :=
    inv_val hζv fun u _ => hνν u
  have hq0 : ∀ u (q : ℚ), q ≠ 0 → (q : Ew k u) * (q : Ew k u)⁻¹ = 1 := fun u q h =>
    mul_inv_cancel₀ (by exact_mod_cast h)
  let x : ℚ → TwistedUnitarySimilitudeGroup B C := fun q => ζ * (c q)⁻¹
  have hval : ∀ q : ℚ, q ≠ 0 → ((x q).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val =
      zA E₀ w (fun u => νA u * (q : Ew k u)⁻¹) ⊗ₜ[k] (1 : B) := fun q h => by
    have e1 : (((c q)⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = zA E₀ w (fun u => (q : Ew k u)⁻¹) ⊗ₜ[k] (1 : B) :=
      inv_val (val_of_isTwistedOppositeCentral (hc q h)) fun u _ => hq0 u q h
    show (ζ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (((c q)⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = _
    rw [hζv, e1, tmul_mul_one, auxiliaryElement_mul]
  have hval' : ∀ q : ℚ, q ≠ 0 → (((x q).1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val =
      zA E₀ w (fun u => (q : Ew k u) * νI u) ⊗ₜ[k] (1 : B) := fun q h => by
    have e0 : ((x q).1)⁻¹ = (c q).1 * (ζ⁻¹).1 := by
      show (ζ.1 * ((c q).1)⁻¹)⁻¹ = _
      rw [_root_.mul_inv_rev, inv_inv]; rfl
    rw [e0, Units.val_mul, val_of_isTwistedOppositeCentral (hc q h), hζi, tmul_mul_one, auxiliaryElement_mul]
  have ht1 : Tendsto (fun q : ℚ => zA E₀ w (fun u => νA u * (q : Ew k u)⁻¹)) l (𝓝 1) :=
    tendsto_zA_nhds_one _ fun u _ => by
      have := ((hq u).inv₀ (hν0 u)).const_mul (νA u)
      rwa [mul_inv_cancel₀ (hν0 u)] at this
  have ht2 : Tendsto (fun q : ℚ => zA E₀ w (fun u => (q : Ew k u) * νI u)) l (𝓝 1) :=
    tendsto_zA_nhds_one _ fun u _ => by
      have := (hq u).mul_const (νI u)
      rwa [hνν u] at this
  have hone : ((1 : Ad k) ⊗ₜ[k] (1 : B)) = 1 := rfl
  have hx : Tendsto x l (𝓝 1) := by
    rw [TwistedSimilitudeGroup.isInd.tendsto_nhds_iff]
    refine Filter.Tendsto.prodMk_nhds ?_ ?_
    · have := ((cont_tmul (E := k) (A := Ad k) (1 : B)).tendsto 1).comp ht1
      rw [hone] at this
      exact this.congr' (hne.mono fun q h => (hval q h).symm)
    · have := ((cont_tmul (E := k) (A := Ad k) (1 : B)).tendsto 1).comp ht2
      rw [hone] at this
      exact this.congr' (hne.mono fun q h => (hval' q h).symm)
  obtain ⟨q, hqx, hqw, hq0'⟩ := ((hx.eventually (hKo.mem_nhds K.one_mem)).and (hw.and hne)).exists
  have hcK : c q ∈ K := hG.2.2 q (c q) hqw (hc q hq0')
  have : ζ = x q * c q := by simp [x]
  rw [this]; exact mul_mem hqx hcK
end glob
end TwistedShimuraCohomology.SimilitudeFactorLemmas

end
end
section
open scoped NumberField TensorProduct Matrix Topology
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂
open _root_.UnitarySimilitudeShimura.B1 hiding Inc splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL pt_red red_K
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix Filter
noncomputable section
namespace TwistedShimuraCohomology.SimilitudeFactorLemmas
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices
export _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices (Par conj_int dG ex_small intM_of_blockDiagonal_of_hasIdentityLowerRows blockDiagonal_of_intertwines_dominant_corner open_lt par_00 par_inv par_mul par_one)
section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}

theorem parabolicLevel_le : TwistedLineStabiliser K ψ ≤ K := (Subgroup.closure_le _).2 fun _ ha => ha.1

theorem isOpen_parabolicLevel (hKo : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C))) (hct : Continuous (cwG (C := C) ψ)) :
    IsOpen (TwistedLineStabiliser K ψ : Set (TwistedUnitarySimilitudeGroup B C)) := by
  have hU : IsOpen {δ : TwistedUnitarySimilitudeGroup B C | ∀ i, i ≠ 0 → Valued.v (cw ψ δ i 0) < 1} := by
    have e : {δ : TwistedUnitarySimilitudeGroup B C | ∀ i, i ≠ 0 → Valued.v (cw ψ δ i 0) < 1} =
        ⋂ i : Fin (n + 1), {δ : TwistedUnitarySimilitudeGroup B C | i ≠ 0 → Valued.v (cw ψ δ i 0) < 1} := by
      ext δ; simp
    rw [e]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : i = 0
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, forall_const]
      exact (open_lt w).preimage ((Units.continuous_val.comp hct).matrix_elem i 0)
  have hmem : (1 : TwistedUnitarySimilitudeGroup B C) ∈ (K : Set (TwistedUnitarySimilitudeGroup B C)) ∩ {δ : TwistedUnitarySimilitudeGroup B C | ∀ i, i ≠ 0 → Valued.v (cw ψ δ i 0) < 1} :=
    ⟨K.one_mem, fun i hi => by rw [localComponent_one₂, one_apply_ne hi, map_zero]; exact zero_lt_one⟩
  refine Subgroup.isOpen_of_mem_nhds (TwistedLineStabiliser K ψ) (g := 1)
    (Filter.mem_of_superset ((hKo.inter hU).mem_nhds hmem) fun a ha => Subgroup.subset_closure ha)

theorem isCompact_parabolicLevel (hKo : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C))) (hKc : IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C)))
    (hct : Continuous (cwG (C := C) ψ)) : IsCompact (TwistedLineStabiliser K ψ : Set (TwistedUnitarySimilitudeGroup B C)) :=
  hKc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_parabolicLevel hKo hct)) parabolicLevel_le

variable (J : Inc (C := C) ψ) (hG : GoodAt E₀ K ψ)
include J hG

theorem localComponentGL_parabolic_of_mem {c : TwistedUnitarySimilitudeGroup B C} (hc : c ∈ TwistedLineStabiliser K ψ) : Par (cwG ψ c) := by
  induction hc using Subgroup.closure_induction with
  | mem x hx =>
    have := J.w_K hG hx.1
    exact ⟨this.1, this.2, hx.2⟩
  | one => rw [map_one]; exact par_one
  | mul x y _ _ hx hy => rw [map_mul]; exact par_mul hx hy
  | inv x _ hx => rw [map_inv]; exact par_inv hx

theorem action_level_compatibility {c m m' : TwistedUnitarySimilitudeGroup B C} (hc : c ∈ TwistedLineStabiliser K ψ) (hm : m ∈ MM (C := C) ψ) (hm' : m' ∈ MM (C := C) ψ)
    (hsl : Slope ψ m) (hsl' : Slope ψ m') (e : c * m = m' * c) : c ∈ MM (C := C) ψ := by
  rw [J.mem_levi_iff₂]
  have h00 := par_00 (localComponentGL_parabolic_of_mem J hG hc)
  rw [localComponentGL_val] at h00
  refine blockDiagonal_of_intertwines_dominant_corner Valued.v _ _ _ ((J.mem_levi_iff₂).1 hm) ((J.mem_levi_iff₂).1 hm') hsl.2 hsl'.2
    (fun h => by rw [h, map_zero] at h00; exact zero_ne_one h00) ?_
  rw [← localComponent_mul₃, ← localComponent_mul₃, e]

variable (hb : Base k E₀) (hs : SplitE E₀ w) (hKo : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C)))
  (hCz : ∀ a : ℚ, a ≠ 0 → ∃ c : TwistedUnitarySimilitudeGroup B C, IsTwistedOppositeCentral E₀ w a c)
include hb hs hKo hCz

theorem rest_in_K {a : TwistedUnitarySimilitudeGroup B C} (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) : J.rest a ∈ K :=
  zeta_K hb hs hKo hG hCz (actsTriviallyOnIgusa_rest J hs ha) (localProjection_rest J a)

theorem mem_level_of_actsTriviallyOnIgusa {a : TwistedUnitarySimilitudeGroup B C} (ha : TwistedActsTriviallyOnIgusa ψ E₀ a) (haM : a ∈ MM (C := C) ψ) : a ∈ K := by
  have hB := (J.mem_levi_iff₂).1 haM
  have hBi := (J.mem_levi_iff₂).1 (inv_mem haM)
  obtain ⟨a1, a2, -, -⟩ := (actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) a).1 ha
  obtain ⟨b1, b2, -, -⟩ := (actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) a⁻¹).1 (actsTriviallyOnIgusa_inv ha)
  rw [J.dec a]
  refine mul_mem (J.ι_K hG ⟨?_, ?_⟩) (rest_in_K J hG hb hs hKo hCz ha)
  · rw [localComponentGL_val]; exact intM_of_blockDiagonal_of_hasIdentityLowerRows hB a1 a2
  · rw [← map_inv, localComponentGL_val]; exact intM_of_blockDiagonal_of_hasIdentityLowerRows hBi b1 b2

theorem cl9 {x : TwistedUnitarySimilitudeGroup B C} (hx : TwistedActsTriviallyOnIgusa ψ E₀ x) : ∃ g : TwistedUnitarySimilitudeGroup B C, g⁻¹ * x * g ∈ K := by
  obtain ⟨a1, a2, -, -⟩ := (actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) x).1 hx
  obtain ⟨b1, b2, -, -⟩ := (actsTriviallyOnIgusa_iff (ψ := ψ) (E₀ := E₀) x⁻¹).1 (actsTriviallyOnIgusa_inv hx)
  obtain ⟨c, hc, hcs⟩ := ex_small (w := w) (Finset.univ : Finset (Bool × Fin (n + 1)))
    (fun p => if p.1 then cw ψ x 0 p.2 else cw ψ x⁻¹ 0 p.2)
  have h1 : ∀ j, j ≠ 0 → Valued.v (c * cw ψ x 0 j) ≤ 1 := fun j _ => by
    simpa using hcs (true, j) (Finset.mem_univ _)
  have h2 : ∀ j, j ≠ 0 → Valued.v (c * cw ψ x⁻¹ 0 j) ≤ 1 := fun j _ => by
    simpa using hcs (false, j) (Finset.mem_univ _)
  let d : GLw w (n + 1) := dG c hc
  refine ⟨J.ι d, ?_⟩
  have e : (J.ι d)⁻¹ * x * J.ι d = J.ι (d⁻¹ * cwG ψ x * d) * J.rest x := by
    conv_lhs => rw [J.dec x]
    rw [map_mul, map_mul, map_inv, mul_assoc ((J.ι d)⁻¹), mul_assoc (J.ι (cwG ψ x)), ← J.comm' d x]
    group
  rw [e]
  refine mul_mem (J.ι_K hG ⟨?_, ?_⟩) (rest_in_K J hG hb hs hKo hCz hx)
  · show IsIntegralLocalMatrix₂ (d⁻¹.val * (cwG ψ x).val * d.val)
    rw [localComponentGL_val]
    exact conj_int a1 a2 hc h1
  · have e2 : (d⁻¹ * cwG ψ x * d)⁻¹ = d⁻¹ * cwG ψ x⁻¹ * d := by rw [map_inv]; group
    rw [e2]
    show IsIntegralLocalMatrix₂ (d⁻¹.val * (cwG ψ x⁻¹).val * d.val)
    rw [localComponentGL_val]
    exact conj_int b1 b2 hc h2
end glob
end TwistedShimuraCohomology.SimilitudeFactorLemmas

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField Matrix TensorProduct
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂
open _root_.UnitarySimilitudeShimura.B1 hiding Inc splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL pt_red red_K
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Matrix
noncomputable section
namespace TwistedShimuraCohomology.SimilitudeFactorLemmas
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices
export _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices (exists_conj_dominant_corner)
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

end

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B (n + 1) w}
  {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}

theorem clause_eleven (J : Inc (C := C) ψ) (hG : GoodAt E₀ K ψ) {a b m : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ TwistedLineStabiliser K ψ) (hb : b ∈ TwistedLineStabiliser K ψ)
    (hm : m ∈ MM (C := C) ψ) (hsl : Slope ψ m) :
    ∃ c ∈ TwistedLineStabiliser K ψ, ∃ m' ∈ MM (C := C) ψ, Slope ψ m' ∧ a * m * b = c * m' * c⁻¹ := by
  have hB := (J.mem_levi_iff₂).1 hm
  obtain ⟨h, hp, hX1, hX2⟩ := exists_conj_dominant_corner (cw ψ m) hB hsl.2 (cwG ψ (b * a)) (localComponentGL_parabolic_of_mem J hG (mul_mem hb ha))
    (isBlockUpperTriangular_of_mul_eq_one hB.1 (localComponent_inv_mul₂ ψ m)).2
  have hι : J.ι h ∈ TwistedLineStabiliser K ψ := Subgroup.subset_closure ⟨J.ι_K hG ⟨hp.1, hp.2.1⟩, fun i hi => by
    rw [J.localComponent_inclusion]; exact hp.2.2 i hi⟩
  have hcw : cw ψ ((J.ι h)⁻¹ * (m * (b * a)) * J.ι h) = (h⁻¹).val * (cw ψ m * (cwG ψ (b * a)).val) * h.val := by
    rw [localComponent_mul₃, localComponent_mul₃, localComponent_mul₃, ← map_inv, J.localComponent_inclusion, J.localComponent_inclusion, localComponentGL_val, localComponent_mul₃]
  refine ⟨a * J.ι h, mul_mem ha hι, (J.ι h)⁻¹ * (m * (b * a)) * J.ι h, ?_, ⟨?_, ?_⟩, by group⟩
  · rw [J.mem_levi_iff₂, hcw]; exact hX1
  · show IsBlockUpperTriangular₅ _
    rw [hcw]; exact hX1.1
  · rw [hcw]; exact hX2
end glob
end TwistedShimuraCohomology.SimilitudeFactorLemmas

namespace TwistedShimuraCohomology.LocalRootEigenvalues
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.SimilitudeFactorLemmas in
open _root_.UnitarySimilitudeShimura.ParahoricSlopeMatrices hiding isCompact_KP lineStabiliser_le_subgroup isOpen_KP₂ par_cwG_of_mem_KP central clause_ten clause_eleven levi_of_mem_lineStabiliser cl6 mem_of_actsTriviallyOnIgusa_of_mem_MM commute_of_actsTriviallyOnIgusa₂ cl8 cl9 val_eq_zA_tmul_of_isOppositeCentral actsTriviallyOnIgusa_iota_unipotent actsTriviallyOnIgusa_conj₃ actsTriviallyOnIgusa_iff₂ actsTriviallyOnIgusa_inv₂ actsTriviallyOnIgusa_mul₂ actsTriviallyOnIgusa_one₃ actsTriviallyOnIgusa_rest₂ actsTriviallyOnIgusa_iota_of_hasIdentityLowerRows inv_val pr_inv pr_val_mul pr_val_one rest_central rest_in_K pr_rest_eq_one rest_val scal sim_inv sim_mul zeta_K iota_commute_of_hasIdentityLowerRows ι_comp in
theorem loc (hS : StSoft) : Loc := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S K w ψ hH hKo hKc hs hG
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hH.one; omega⟩
  obtain ⟨-, -, hsp, hcz, -⟩ := hS k E₀ B (n + 1) C S hH
  have hw : conjPlace k w ≠ w := AdelicSimilitudeGroup.split_ne hs
  obtain ⟨a, hinc, -, hct, hcomm⟩ := hsp w ψ hw
  let J : Inc (C := C) ψ := ⟨a, hinc, hcomm, hw⟩
  have hCz : ∀ q : ℚ, q ≠ 0 → ∃ c : TwistedUnitarySimilitudeGroup B C, IsTwistedOppositeCentral E₀ w q c := fun q hq => by
    obtain ⟨-, c, hc, -⟩ := hcz w q hs hq
    exact ⟨c, hc⟩
  have hb := hH.base
  refine ⟨fun m => J.mem_levi_iff₂, isOpen_parabolicLevel hKo hct, isCompact_parabolicLevel hKo hKc hct, actsTriviallyOnIgusa_one,
    fun a b ha hb => ⟨actsTriviallyOnIgusa_mul ha hb, actsTriviallyOnIgusa_inv ha⟩, fun n m hn hm => actsTriviallyOnIgusa_conj J hs hn hm,
    fun b hbK hP => cl6 J hs hG hbK hP,
    fun n hn hnM => ⟨mem_level_of_actsTriviallyOnIgusa J hG hb hs hKo hCz hn hnM, fun m hm => commute_of_actsTriviallyOnIgusa J hb hs hn hnM hm⟩,
    fun δ n hδ hsl hn => cl8 J hs hδ hsl hn, fun x hx => cl9 J hG hb hs hKo hCz hx,
    fun δ m n hδ hsl hm hn hnM e => clause_ten J hb hs hδ hsl hm hn hnM e,
    fun a ha b hb m hm hsl => clause_eleven J hG ha hb hm hsl,
    fun c hc m m' hm hm' hsl hsl' e => action_level_compatibility J hG hc hm hm' hsl hsl' e⟩
end TwistedShimuraCohomology.LocalRootEigenvalues

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraGeometry.AffineSpreading
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.AffineOrdinaryLocusAux
export _root_.UnitaryShimuraModels.AffineOrdinaryLocusAux (proj_proper shimuraModel_locallyOfFiniteType_isSeparated sh_qc spm_comp_spm₅)
open AbS






theorem gen_spread (hSh : ShEx) (hFib : GenFib) (hSm : GenSmooth) (hFld : ShField) (hPer : PerEx) (hAmp : HodgeBundleAmpleAlgebraic)
    (hSp : AmpleSpread) (c : TwistedCommonSetting) (i : Lev c.D) (R₁ : Type) [CommRing R₁] [IsDedekindDomain R₁] [Algebra R₁ c.k]
    [IsFractionRing R₁ c.k] (s₀ : 𝓞 c.k →+* R₁) (hs : Function.Injective s₀) (ok : i.Ok s₀)
    (hcomp : (algebraMap R₁ c.k).comp s₀ = algebraMap (𝓞 c.k) c.k) (S₀ : Sh i s₀) (ω : Coc S₀.X)
    (hω : Nonempty (HodgeBundleData S₀ ω)) :
    ∃ r : R₁, r ≠ 0 ∧ ∀ (κ : Type) [Field κ] (ρ : R₁ →+* κ), ρ r ≠ 0 → ∀ (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (b : Z ⟶ S₀.X),
      IsPullback b h S₀.f (spm ρ) → ω.Ample b := by
  obtain ⟨S', jM, j, hpb₁, -, -⟩ := ((hSh c.k c.D i R₁ s₀ hs ok).2 S₀).1 c.k (nonZeroDivisors R₁)
  have hinj : Function.Injective ((algebraMap R₁ c.k).comp s₀) := by
    rw [hcomp]; exact FaithfulSMul.algebraMap_injective _ _
  have sm : ∀ (s : 𝓞 c.k →+* c.k) (_ : s = algebraMap _ _) (S : Sh i s),
      SmoothOfRelativeDimension (c.D.N - 1) S.f := by
    intro s h S; subst h; exact hSm c i S
  have sm' := sm _ hcomp S'
  let σ : c.k →+* ℂ := c.I.φ.comp (algebraMap c.k Qb)
  obtain ⟨S'', jM₂, j₂, hpb₂, -, -, -⟩ := hFld c.k c.D i c.k ℂ σ _ S' hinj
  have hinj₂ : Function.Injective (σ.comp ((algebraMap R₁ c.k).comp s₀)) := σ.injective.comp hinj
  have hproj' := hFib c c.k _ hinj i S'
  have hproj'' := hFib c ℂ _ hinj₂ i S''
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.D.N - 1)
  have hsm'' : SmoothOfRelativeDimension (c.D.N - 1) S''.f := MorphismProperty.of_isPullback hpb₂ sm'
  have hpb := hpb₂.paste_horiz hpb₁
  rw [spm_comp_spm₅] at hpb
  let ρ : R₁ →+* ℂ := σ.comp (algebraMap R₁ c.k)
  have hρ : Function.Injective ρ := σ.injective.comp (IsFractionRing.injective R₁ c.k)
  have hρs : ρ.comp s₀ = sC c.k c.I.φ := by
    change σ.comp ((algebraMap R₁ c.k).comp s₀) = _
    rw [hcomp]; rfl
  obtain ⟨P, β, x, -, -, hT⟩ := hPer c i R₁ s₀ S₀ ρ S''.X S''.f (j₂ ≫ j) hρ hρs ok hpb
  have isAffineOpen_coverInter : IsAffineHom (j₂ ≫ j) := MorphismProperty.of_isPullback hpb.flip inferInstance
  have amp := hAmp S₀.X S''.X S''.f c.D.N P ω (j₂ ≫ j) isAffineOpen_coverInter hsm'' hproj'' (hT ω hω.some)
  have := S₀.flat
  have := sh_qc S₀
  have := (shimuraModel_locallyOfFiniteType_isSeparated S₀).1
  have := (shimuraModel_locallyOfFiniteType_isSeparated S₀).2
  have := proj_proper hproj'
  exact hSp.1 R₁ c.k ℂ σ S₀.X S'.X S''.X S₀.f S'.f j S''.f (j₂ ≫ j) ω hpb₁ hpb amp
end TwistedShimuraGeometry.AffineSpreading

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup IsLocalRing IsDedekindDomain
noncomputable section
namespace TwistedShimuraGeometry.AffineSpreading
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.AffineOrdinaryLocusAux
export _root_.UnitaryShimuraModels.AffineOrdinaryLocusAux (finite_places place_core proj_proper)
open AbS


theorem aff_aux (hSh : ShEx) (hPj : ShProj) (hOm : HodgeBundleExists₂) (hPer : PerEx) (hAmp : HodgeBundleAmpleAlgebraic) (hAS : AmpleSpread) (hH : Hasse)
    (hFib : GenFib) (hSm : GenSmooth) (hFld : ShField) (hO : ModuliObjectBaseChange) (c : TwistedCommonSetting) (i : Lev c.D) (dv : Div c.D)
    (R₁ : Type) [CommRing R₁] [IsDomain R₁] [Algebra (𝓞 c.k) R₁] (x : 𝓞 c.k)  (hx0 : x ≠ 0)
    (hx : x = (i.n : 𝓞 c.k) * (i.t : 𝓞 c.k) * c.D.dis) [IsLocalization.Away x R₁] :
    ∃ R : Finset (Pl c.k), ∀ w ∉ R, ∀ l : Loc c.D w, qw w = l.p →
      Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ) → ∃ S : Sh i (sW w), OrdAff l S := by
  have hM : Submonoid.powers x ≤ nonZeroDivisors (𝓞 c.k) := powers_le_nonZeroDivisors_of_noZeroDivisors hx0
  have : IsDedekindDomain R₁ := IsLocalization.isDedekindDomain (𝓞 c.k) hM R₁
  let s₀ : 𝓞 c.k →+* R₁ := algebraMap _ _
  have hs : Function.Injective s₀ := IsLocalization.injective R₁ hM
  have hu : IsUnit (s₀ x) := IsLocalization.Away.algebraMap_isUnit x
  have ok : i.Ok s₀ := by
    rw [hx, map_mul, map_mul] at hu
    have h1 := isUnit_of_mul_isUnit_left hu
    refine ⟨?_, ?_, isUnit_of_mul_isUnit_right hu⟩
    · simpa using isUnit_of_mul_isUnit_left h1
    · simpa using isUnit_of_mul_isUnit_right h1
  letI : Algebra R₁ c.k := IsLocalization.localizationAlgebraOfSubmonoidLe R₁ c.k (Submonoid.powers x) (nonZeroDivisors (𝓞 c.k)) hM
  have tow : IsScalarTower (𝓞 c.k) R₁ c.k :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R₁ c.k (Submonoid.powers x) (nonZeroDivisors (𝓞 c.k)) hM
  have : IsFractionRing R₁ c.k :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers x) R₁ c.k
  have hcomp : (algebraMap R₁ c.k).comp s₀ = algebraMap (𝓞 c.k) c.k := (IsScalarTower.algebraMap_eq _ _ _).symm
  obtain ⟨S₀⟩ := (hSh c.k c.D i R₁ s₀ hs ok).1
  obtain ⟨ω, ⟨hω⟩⟩ := hOm c.k c.D i R₁ s₀ S₀ hs ok
  obtain ⟨r, hr0, hr⟩ := gen_spread hSh hFib hSm hFld hPer hAmp hAS c i R₁ s₀ hs ok hcomp S₀ ω ⟨hω⟩
  obtain ⟨⟨a, y⟩, hay⟩ := IsLocalization.surj (Submonoid.powers x) r
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hay
    exact (mul_eq_zero.1 hay).elim hr0 (fun h => nonZeroDivisors.ne_zero (hM y.2) (hs (by simpa using h)))
  have hl0 : ((dv.l : ℕ) : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 dv.prime.ne_zero
  have hY : a * x * (dv.l : 𝓞 c.k) ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hx0) hl0
  refine ⟨(finite_places hY).toFinset, fun w hw l hq hv => ?_⟩
  have hw' : a * x * (dv.l : 𝓞 c.k) ∉ w.asIdeal := by simpa using hw
  have ha : a ∉ w.asIdeal := fun h => hw' (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have hxw : x ∉ w.asIdeal := fun h => hw' (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hlw : (dv.l : 𝓞 c.k) ∉ w.asIdeal := fun h => hw' (Ideal.mul_mem_left _ _ h)
  have hle : Submonoid.powers x ≤ w.asIdeal.primeCompl := (Submonoid.powers_le).2 hxw
  letI : Algebra R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) := IsLocalization.localizationAlgebraOfSubmonoidLe R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) (Submonoid.powers x) w.asIdeal.primeCompl hle
  have tow' : IsScalarTower (𝓞 c.k) R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) (Submonoid.powers x) w.asIdeal.primeCompl hle
  have : IsLocalization (w.asIdeal.primeCompl.map (algebraMap (𝓞 c.k) R₁)) (UnitarySimilitudeShimura.LocalizedIntegers w) :=
    IsLocalization.isLocalization_of_submonoid_le R₁ (UnitarySimilitudeShimura.LocalizedIntegers w) (Submonoid.powers x) w.asIdeal.primeCompl hle
  let α : R₁ →+* UnitarySimilitudeShimura.LocalizedIntegers w := algebraMap _ _
  have hα : α.comp s₀ = sW w := (IsScalarTower.algebraMap_eq _ _ _).symm
  obtain ⟨S₁, jM, j, hpb, hc, hpt⟩ := ((hSh c.k c.D i R₁ s₀ hs ok).2 S₀).1 (UnitarySimilitudeShimura.LocalizedIntegers w) (w.asIdeal.primeCompl.map (algebraMap (𝓞 c.k) R₁))
  have ok' : i.Ok (sW w) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using ok.1.map α
    · simpa using ok.2.1.map α
    · rw [← hα]; exact ok.2.2.map α
  have hamp : ∀ (v : UnitarySimilitudeShimura.Over c.k w) (Z : SmallScheme₄) (h : Z ⟶ Sp (UnitarySimilitudeShimura.primeResidueField v.P)) (b : Z ⟶ S₀.X),
      IsPullback b h S₀.f (spm (v.toRes.comp α)) → ω.Ample b := by
    intro v Z h b hb
    refine hr _ _ ?_ Z h b hb
    intro h0
    have h1 : (v.toRes.comp α) (r * algebraMap _ _ y.1) = (v.toRes.comp α) (algebraMap _ _ a) := congrArg _ hay
    rw [map_mul, h0, zero_mul] at h1
    have h2 : IsUnit (v.toRes (α (s₀ a))) := by
      have := GenericFibreUniqueness.localRing_unit w ha
      rw [← hα] at this
      exact this.map v.toRes
    exact h2.ne_zero h1.symm
  suffices key : ∀ (s : 𝓞 c.k →+* UnitarySimilitudeShimura.LocalizedIntegers w) (_ : s = sW w) (S₁ : Sh i s) (j : S₁.X ⟶ S₀.X) (jM : S₁.M ⟶ S₀.M)
      (_ : IsPullback j S₁.f S₀.f (spm α)) (_ : j ≫ S₀.c = S₁.c ≫ jM)
      (_ : ∀ (T : Type) [CommRing T] (s : UnitarySimilitudeShimura.LocalizedIntegers w →+* T) (u : NaiveModuliObject₂ i T), S₁.pt s u ≫ jM = S₀.pt (s.comp α) u),
      ∃ S : Sh i (sW w), OrdAff l S from key _ hα S₁ j jM hpb hc hpt
  intro s hs' S₂ j₂ jM₂ hpb₂ hc₂ hpt₂
  subst hs'
  have hdvr : IsDiscreteValuationRing (UnitarySimilitudeShimura.LocalizedIntegers w) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 c.k) w.ne_bot (UnitarySimilitudeShimura.LocalizedIntegers w)
  have hprop := proj_proper (hPj c.k c.D dv i (UnitarySimilitudeShimura.LocalizedIntegers w) (sW w) S₂ (GenericFibreUniqueness.injective_toLocalRing w) ok' (by
    simpa using GenericFibreUniqueness.localRing_unit w hlw))
  exact ⟨S₂, place_core hH hAS hO l i hq hv R₁ s₀ hs ok S₀ ω hω S₂ α hα j₂ jM₂ hpb₂ hc₂ hpt₂ hprop hamp⟩

end TwistedShimuraGeometry.AffineSpreading
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS HodgeBundleAmpleAlgebraic AmpleSpread Div Hasse Kw Lev Loc NaiveModuliObject₂ ModuliObjectBaseChange HodgeBundleExists₂ OrdAff SmallScheme₄ Sh ShEx ShField ShProj Sp qw sW spm)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.AffineSpreading in
open _root_.UnitaryShimuraModels.AffineOrdinaryLocusAux hiding aff_aux gen_spread in
theorem affineness_holds (hSh : ShEx) (hPj : ShProj) (hOm : HodgeBundleExists₂) (hPer : PerEx) (hAmp : HodgeBundleAmpleAlgebraic) (hAS : AmpleSpread) (hH : Hasse)
    (hFib : GenFib) (hSm : GenSmooth) (hFld : ShField) (hO : ModuliObjectBaseChange) : AffEx := by
  intro c i
  obtain ⟨s, hs⟩ := c.dat.ne
  obtain ⟨dv, -⟩ := c.div s hs
  have hn : (i.n : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.hn; omega)
  have ht : (i.t : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.ht; omega)
  have hd : c.D.dis ≠ 0 := sub_ne_zero.2 c.D.a_ne
  have hd0 := mul_ne_zero (mul_ne_zero hn ht) hd
  have : IsDomain (Localization.Away ((i.n : 𝓞 c.k) * (i.t : 𝓞 c.k) * c.D.dis)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd0)
  exact aff_aux hSh hPj hOm hPer hAmp hAS hH hFib hSm hFld hO c i dv
    (Localization.Away ((i.n : 𝓞 c.k) * (i.t : 𝓞 c.k) * c.D.dis)) _ hd0 rfl
end TwistedShimuraGeometry

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraGeometry.LocalConjugationLemmas
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ModelsAtPlaces
export _root_.UnitaryShimuraModels.ModelsAtPlaces (matrixConjAlgEquiv mem_conjSubgroup₂ norm_scalar)
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura hiding ForallShimuraModels AtW ConstU Del Ext UnitarySimilitudeGroupType GUs GoodAt Hyp ActsTriviallyOnIgusa InP IsOppositeCentral IsInc IsUOperatorElement IsUni LineStabiliser MM Model ShVar Sim Slope FixedPointsReduceToOrdinary Tower Tri ct cw cwG upW
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂
open _root_.UnitarySimilitudeShimura.B1 hiding Inc splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL pt_red red_K




section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {E₀ : Fld}

theorem localAtPlace_mul {a b : TwistedUnitarySimilitudeGroup B C} (ha : IsTwistedLocalAtPlace w a) (hb : IsTwistedLocalAtPlace w b) : IsTwistedLocalAtPlace w (a * b) := by
  obtain ⟨g, hg, e⟩ := ha
  obtain ⟨g', hg', e'⟩ := hb
  exact ⟨g * g', mul_mem hg hg', by simp [e, e']⟩

theorem localAtPlace_inv {a : TwistedUnitarySimilitudeGroup B C} (ha : IsTwistedLocalAtPlace w a) : IsTwistedLocalAtPlace w a⁻¹ := by
  obtain ⟨g, hg, e⟩ := ha
  exact ⟨g⁻¹, inv_mem hg, by simp [e]⟩

theorem conj_eq_of_oppositeCentral (h δ : TwistedUnitarySimilitudeGroup B C) {a : ℚ} (hz : IsTwistedOppositeCentral E₀ w a δ) : h * δ * h⁻¹ = δ := by
  obtain ⟨z, hz, -⟩ := hz
  have hc : ((h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)).val * (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by
    rw [hz]; exact (cen z _).symm
  have : h * δ = δ * h := Subtype.ext (Units.ext hc)
  rw [this, mul_inv_cancel_right]

theorem localComponent_conj (ψ : Spl B N w) (h δ : TwistedUnitarySimilitudeGroup B C) : cw ψ (h * δ * h⁻¹) = cw ψ h * cw ψ δ * cw ψ h⁻¹ := by
  rw [localComponent_mul₃, localComponent_mul₃]

theorem good_conj {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {ψ ψ' : Spl B N w} {h : TwistedUnitarySimilitudeGroup B C} (hA : IsTwistedLocalAtPlace w h)
    (hcw : ∀ δ, cw ψ' (h * δ * h⁻¹) = cw ψ δ) (hg : GoodAt E₀ K ψ') : GoodAt E₀ (cj h⁻¹ K) ψ := by
  refine ⟨fun δ hδ => ?_, fun δ hδ h1 h2 => ?_, fun a δ ha hz => ?_⟩
  · rw [mem_conjSubgroup₂, inv_inv] at hδ
    rw [← hcw]
    exact hg.1 _ hδ
  · rw [mem_conjSubgroup₂, inv_inv]
    refine hg.2.1 _ (localAtPlace_mul (localAtPlace_mul hA hδ) (localAtPlace_inv hA)) (by rw [hcw]; exact h1) ?_
    have : (h * δ * h⁻¹)⁻¹ = h * δ⁻¹ * h⁻¹ := by group
    rw [this, hcw]
    exact h2
  · rw [mem_conjSubgroup₂, inv_inv, conj_eq_of_oppositeCentral h δ hz]
    exact hg.2.2 a δ ha hz



theorem exists_spl (ψ : Spl B N w) (h : TwistedUnitarySimilitudeGroup B C) : ∃ ψ₁ : Spl B N w, ∀ δ, cw ψ₁ (h * δ * h⁻¹) = cw ψ δ := by
  refine ⟨ψ.trans (matrixConjAlgEquiv (cwG ψ h)⁻¹), fun δ => ?_⟩
  have : ∀ x : TwistedUnitarySimilitudeGroup B C, cw (ψ.trans (matrixConjAlgEquiv (cwG ψ h)⁻¹)) x = ((cwG ψ h)⁻¹).val * cw ψ x * (((cwG ψ h)⁻¹)⁻¹).val := fun x => rfl
  rw [this, localComponent_conj, ← localComponentGL_val ψ h, ← localComponentGL_val ψ h⁻¹, map_inv, inv_inv]
  have e1 : ((cwG ψ h)⁻¹).val * (cwG ψ h).val = 1 := (cwG ψ h).inv_mul
  have e2 : ((cwG ψ h)⁻¹).val * (cwG ψ h).val = 1 := (cwG ψ h).inv_mul
  calc _ = (((cwG ψ h)⁻¹).val * (cwG ψ h).val) * cw ψ δ * (((cwG ψ h)⁻¹).val * (cwG ψ h).val) := by
        simp only [mul_assoc]
    _ = _ := by rw [e1, one_mul, mul_one]

theorem good_move (hN : 1 < N) (ψ ψ₁ : Spl B N w) (a : GLw w N →* TwistedUnitarySimilitudeGroup B C) (inc : IsInc ψ a) (K : Subgroup (TwistedUnitarySimilitudeGroup B C))
    (g₁ : TwistedUnitarySimilitudeGroup B C) (hg : ∀ δ, cw ψ₁ δ = cw ψ (g₁ * δ * g₁⁻¹)) (hK : GoodAt E₀ K ψ) (hK₁ : GoodAt E₀ K ψ₁) :
    ∃ e ∈ K, ∀ δ, cw ψ (e * δ * e⁻¹) = cw ψ₁ δ := by
  have hcw : ∀ Y : GLw w N, cw ψ (a Y) = Y.val := fun Y => by rw [← localComponentGL_val, (inc Y).2]
  have hcw' : ∀ Y : GLw w N, cw ψ (a Y)⁻¹ = (Y⁻¹).val := fun Y => by rw [← map_inv, hcw]
  have hmem : ∀ Y : GLw w N, IsIntegralMatrix₅ Y.val → IsIntegralMatrix₅ (Y⁻¹).val → a Y ∈ K := fun Y h1 h2 =>
    hK.2.1 _ (inc Y).1 (by rw [hcw]; exact h1) (by rw [hcw']; exact h2)
  obtain ⟨c, u, hc, hu, hu', hgu⟩ := norm_scalar hN (cwG ψ g₁) (fun Y h1 h2 => by
    have := hK₁.1 _ (hmem Y h1 h2)
    rw [hg, localComponent_conj, hcw] at this
    rw [localComponentGL_val, ← map_inv, localComponentGL_val]
    exact this)
  refine ⟨a u, hmem u hu hu', fun δ => ?_⟩
  rw [localComponent_conj, hcw, hcw', hg, localComponent_conj, ← localComponentGL_val ψ g₁, ← localComponentGL_val ψ g₁⁻¹, map_inv]
  have hinv : ((cwG ψ g₁)⁻¹).val = c⁻¹ • (u⁻¹).val := by
    have h1 : (cwG ψ g₁).val * (c⁻¹ • (u⁻¹).val) = 1 := by
      rw [hgu, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      exact u.mul_inv
    calc _ = ((cwG ψ g₁)⁻¹).val * ((cwG ψ g₁).val * (c⁻¹ • (u⁻¹).val)) := by rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, (cwG ψ g₁).inv_mul, one_mul]
  rw [hinv, hgu]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
end
end TwistedShimuraGeometry.LocalConjugationLemmas

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraGeometry.LocalConjugationLemmas
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ModelsAtPlaces
export _root_.UnitaryShimuraModels.ModelsAtPlaces (conjSubgroup_eq_self mem_conjSubgroup₂ nat_notmem isOpen_conjSubgroup₂ prime_eq)
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura hiding ForallShimuraModels AtW ConstU Del Ext UnitarySimilitudeGroupType GUs GoodAt Hyp ActsTriviallyOnIgusa InP IsOppositeCentral IsInc IsUOperatorElement IsUni LineStabiliser MM Model Pack ShVar Sim Slope StA FixedPointsReduceToOrdinary StSoft Tower Tri ct cw cwG upW
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂
open _root_.UnitarySimilitudeShimura.B1 hiding Inc splitComponent_inv_mul splitComponent_mul splitComponent_mul_inv splitComponent_one val_splitComponentGL pt_red red_K



variable (c : TwistedCommonSetting)

theorem admissible_of_good {w : Pl c.k} (l : Loc c.D w) {i : Lev c.D} (h : l.Good i) : i.Ok (sW w) := by
  refine ⟨?_, ?_, GenericFibreUniqueness.localRing_unit w l.dis_notMem⟩
  · simpa using GenericFibreUniqueness.localRing_unit w (nat_notmem l.prime l.p_mem h.1)
  · simpa using GenericFibreUniqueness.localRing_unit w (nat_notmem l.prime l.p_mem h.2.1)

theorem small_level₂ {T : TwistedShimuraCohomology.Tower c.C c.I} (lk : ShimuraTowerIdentification c T) (i : Lev c.D) : T.sm (c.b.K i) :=
  (lk.sm _).2 ⟨i, 1, by ext x; simp [mem_conjSubgroup₂]⟩

theorem model_at (hMC : ModelConj) {T : TwistedShimuraCohomology.Tower c.C c.I} (lk : ShimuraTowerIdentification c T) {w : Pl c.k} {i : Lev c.D}
    {ψ₀ : Spl c.B c.D.N w} (M₀ : Model T c.E₀ (c.b.K i) ψ₀) (hg : GoodAt c.E₀ (c.b.K i) ψ₀) (h : TwistedUnitarySimilitudeGroup c.B c.C) :
    ∃ ψ₁ : Spl c.B c.D.N w, (∀ δ, cw ψ₁ (h * δ * h⁻¹) = cw ψ₀ δ) ∧ GoodAt c.E₀ (cj h (c.b.K i)) ψ₁ ∧
      ∃ M₁ : Model T c.E₀ (cj h (c.b.K i)) ψ₁, M₀.Aff → M₁.Aff := by
  obtain ⟨ψ₁, h₁⟩ := exists_spl ψ₀ h
  obtain ⟨g, M₁⟩ := hMC c.k c.E₀ c.B c.D.N c.C c.I T (c.b.K i) w ψ₀ ψ₁ h M₀ (small_level₂ c lk i) h₁
  exact ⟨ψ₁, h₁, g hg, M₁⟩

theorem core (hBD : PELDatumDictionary) (hMo : ModelEx) (hMC : ModelConj) (hAf : AffEx) (hMW : InfinitelyManySplitPlaces)
    (hSh : ShEx) (T : TwistedShimuraCohomology.Tower c.C c.I) (lk : ShimuraTowerIdentification c T) :
    (∀ (w : Pl c.k) (ψ : Spl c.B c.D.N w) (K₁ : Subgroup (TwistedUnitarySimilitudeGroup c.B c.C)), SplitE c.E₀ w → Far c.S w →
      IsOpen (K₁ : Set (TwistedUnitarySimilitudeGroup c.B c.C)) → IsCompact (K₁ : Set (TwistedUnitarySimilitudeGroup c.B c.C)) → GoodAt c.E₀ K₁ ψ →
      ∃ K ≤ K₁, T.sm K ∧ GoodAt c.E₀ K ψ ∧ Nonempty (Model T c.E₀ K ψ)) ∧
    ∀ K, T.sm K → (∃ R : Finset (Pl c.k), ∀ w ∉ R, ∀ ψ : Spl c.B c.D.N w, SplitE c.E₀ w → GoodAt c.E₀ K ψ →
        Nonempty (Model T c.E₀ K ψ)) ∧
      ∀ R : Finset (Pl c.k), ∃ w ∉ R, ∃ ψ : Spl c.B c.D.N w, SplitE c.E₀ w ∧ GoodAt c.E₀ K ψ ∧
        ∃ M : Model T c.E₀ K ψ, M.Aff := by
  have top : IsTopologicalGroup (TwistedUnitarySimilitudeGroup c.B c.C) := TwistedShimuraCohomology.TwistedSimilitudeGroup.tg
  obtain ⟨-, -, -, d4, d5⟩ := hBD c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base
  have mod : ∀ (w : Pl c.k) (ψ₀ : Spl c.B c.D.N w) (l : Loc c.D w) (i : Lev c.D), c.b.IsLoc l ψ₀ → SplitE c.E₀ w →
      Far c.S w → l.Good i → Nonempty (Model T c.E₀ (c.b.K i) ψ₀) := by
    intro w ψ₀ l i hl hs hf hi
    obtain ⟨S⟩ := (hSh c.k c.D i (LocalizedIntegers w) (sW w) (GenericFibreUniqueness.injective_toLocalRing w) (admissible_of_good c l hi)).1
    obtain ⟨M, -⟩ := hMo c T lk w l ψ₀ i S hl hs hf hi
    exact ⟨M⟩
  refine ⟨fun w ψ K₁ hs hf ho hc hg => ?_, fun K hK => ?_⟩
  · obtain ⟨l, ψ₀, hl⟩ := c.loc w hs ⟨ψ⟩
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := d5 w l ψ₀ hl hs
    obtain ⟨h, hA, hcw⟩ := e7 ψ
    obtain ⟨i, hi, hle⟩ := e6 _ (isOpen_conjSubgroup₂ h⁻¹ ho) (good_conj hA hcw hg)
    obtain ⟨M₀⟩ := mod w ψ₀ l i hl hs hf hi
    obtain ⟨gd, M', -⟩ := hMC c.k c.E₀ c.B c.D.N c.C c.I T (c.b.K i) w ψ₀ ψ h M₀ (small_level₂ c lk i) hcw
    refine ⟨cj h (c.b.K i), fun x hx => ?_, (lk.sm _).2 ⟨i, h, rfl⟩, gd (e5 i hi), ⟨M'⟩⟩
    rw [mem_conjSubgroup₂] at hx
    have := hle hx
    rw [mem_conjSubgroup₂, inv_inv] at this
    simpa [mul_assoc] using this
  · obtain ⟨i, h, rfl⟩ := (lk.sm K).1 hK
    obtain ⟨s, hs⟩ := c.dat.ne
    obtain ⟨dv, hdv⟩ := c.div s hs
    obtain ⟨R₁, hR₁⟩ := d4 i (c.b.eG.symm h)
    have hl0 : ((dv.l : ℕ) : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 dv.prime.ne_zero
    have far : ∀ w : Pl c.k, ((dv.l : ℕ) : 𝓞 c.k) ∉ w.asIdeal → Far c.S w := fun w hw =>
      ⟨s, hs, fun p hp hpw hps => hw (prime_eq hp dv.prime hps hdv ▸ hpw)⟩
    let Fd : Finset (Pl c.k) := (AffineOrdinaryLocusAux.finite_places hl0).toFinset
    have hFd : ∀ w : Pl c.k, w ∉ Fd → ((dv.l : ℕ) : 𝓞 c.k) ∉ w.asIdeal := fun w hw => by simpa [Fd] using hw
    refine ⟨⟨R₁ ∪ Fd, fun w hw ψ hsp hgood => ?_⟩, fun R => ?_⟩
    · simp only [Finset.mem_union, not_or] at hw
      obtain ⟨l, ψ₀, hl⟩ := c.loc w hsp ⟨ψ⟩
      have hi := (hR₁ w hw.1 l ψ₀ hl).1
      obtain ⟨-, -, -, -, e5, -, e7⟩ := d5 w l ψ₀ hl hsp
      obtain ⟨M₀⟩ := mod w ψ₀ l i hl hsp (far w (hFd w hw.2)) hi
      obtain ⟨ψ₁, h₁, gd₁, M₁, -⟩ := model_at c hMC lk M₀ (e5 i hi) h
      obtain ⟨h₂, -, hcw₂⟩ := e7 ψ
      have hg : ∀ δ, cw ψ₁ δ = cw ψ ((h₂ * h⁻¹) * δ * (h₂ * h⁻¹)⁻¹) := fun δ => by
        have e : δ = h * (h⁻¹ * δ * h) * h⁻¹ := by group
        have e' : (h₂ * h⁻¹) * δ * (h₂ * h⁻¹)⁻¹ = h₂ * (h⁻¹ * δ * h) * h₂⁻¹ := by group
        rw [e', hcw₂, ← h₁, ← e]
      have hw' := UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hsp
      obtain ⟨a, inc, -⟩ := TwistedShimuraCohomology.TwistedSimilitudeGroup.splitW (C := c.C) w ψ hw'
      obtain ⟨e, he, hce⟩ := good_move c.one_lt ψ ψ₁ a inc _ (h₂ * h⁻¹) hg hgood gd₁
      obtain ⟨-, M', -⟩ := hMC c.k c.E₀ c.B c.D.N c.C c.I T _ w ψ₁ ψ e M₁ hK hce
      rw [conjSubgroup_eq_self he] at M'
      exact ⟨M'⟩
    · obtain ⟨Ra, hRa⟩ := hAf c i
      obtain ⟨w, hw, p, hp, hpw, hsp, hq, hv⟩ := hMW c.k c.E₀ c.base (R ∪ R₁ ∪ Fd ∪ c.S ∪ Ra)
      simp only [Finset.mem_union, not_or] at hw
      obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := hw
      obtain ⟨ψ⟩ := c.dat.split w w4
      obtain ⟨l, ψ₀, hl⟩ := c.loc w hsp ⟨ψ⟩
      have hi := (hR₁ w w2 l ψ₀ hl).1
      obtain rfl : p = l.p := prime_eq hp l.prime hpw l.p_mem
      obtain ⟨-, -, -, -, e5, -, -⟩ := d5 w l ψ₀ hl hsp
      obtain ⟨S, hSo⟩ := hRa w w5 l hq hv
      obtain ⟨M₀, hAff⟩ := hMo c T lk w l ψ₀ i S hl hsp (far w (hFd w w3)) hi
      obtain ⟨ψ₁, -, gd₁, M₁, hA⟩ := model_at c hMC lk M₀ (e5 i hi) h
      exact ⟨w, w1, ψ₁, hsp, gd₁, M₁, hA (hAff hSo)⟩
end TwistedShimuraGeometry.LocalConjugationLemmas

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (InfinitelyManySplitPlaces ShEx)

theorem shVar_of (hUN : UnitarySimilitudeShimura.AbelianUniformisation) (hBr : AlgebraDatumExists) (hBD : PELDatumDictionary) (hTw : TowerEx) (hMo : ModelEx)
    (hMC : ModelConj) (hAf : AffEx) (hMW : InfinitelyManySplitPlaces) (hSh : ShEx) : TwistedShimuraCohomology.ShVar := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S base one dat I
  obtain ⟨D, b, rfl, hloc, hdiv⟩ := hBr k E₀ B N C S I.φ base one dat
  obtain ⟨sg, hsg, u1, u2⟩ := hUN
  let c : TwistedCommonSetting := { k := k, E₀ := E₀, B := B, C := C, S := S, D := D, I := I, b := b, base := base, one_lt := one,
                                    dat := dat, loc := hloc, div := hdiv, sg := sg, hsg := hsg, un1 := u1, un2 := u2 }
  obtain ⟨T, ⟨lk⟩⟩ := hTw c
  exact ⟨T, LocalConjugationLemmas.core c hBD hMo hMC hAf hMW hSh T lk⟩
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
