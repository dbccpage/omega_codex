import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def IsGaloisEquivariantPicHom {K k F F' : Type} [Field K] [Field k] [Field F] [Field F'] [Algebra K k] [Algebra k F]
    [Algebra k F'] (l : ℕ) (F₀ : Subfield F) (F₀' : Subfield F')
    (φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F') : Prop :=
  ∀ (d : k ≃ₐ[K] k) (s : ConstantPreservingAut₃ k F) (s' : ConstantPreservingAut₃ k F'), FixesSubfieldActsOnConstants F₀ d s → FixesSubfieldActsOnConstants F₀' d s' →
    ∀ x y : AddCommGroup.primaryComponent (Pic k F) l, y.1 = Pic.push s x.1 →
      φ y = Pic.push s' (φ x)

def PicHomFromCorrespondences {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (l : ℕ)
    (φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F') : Prop :=
  ∀ n : ℕ, ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)),
    (∀ i, IsFunField k (E i)) ∧ ∃ (a : ∀ i, F →ₐ[k] E i) (b : ∀ i, F' →ₐ[k] E i) (c : Fin r → ℤ),
      ∀ (x : AddCommGroup.primaryComponent (Pic k F) l) (D : HDiv k F) (D' : ∀ i, HDiv k (E i))
        (D'' : Fin r → HDiv k F'), l ^ n • x = 0 → x.1 = QuotientAddGroup.mk D →
        (∀ i, IsDivisorPullback₂ (a i) D (D' i) ∧ IsDivisorPushforward (b i) (D' i) (D'' i)) →
        φ x = QuotientAddGroup.mk (∑ i, c i • D'' i)

def ExistsUniversalDomain : Prop :=
  ∀ (k : Type) [Field k], ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω),
    IsAlgClosed Ω ∧ Cardinal.aleph0 ≤ Algebra.trdeg k Ω

def ExistsGenus : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∃ g : ℕ, IsGenus k F (g : ℤ)

def GenusZeroPicTorsionFree : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    IsGenus k F 0 → ∀ (y : Pic k F) (m : ℕ), 0 < m → m • y = 0 → y = 0

def ZarhinForCurves : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K K₂ k Ω : Type) [Field K] [Field K₂] [Field k]
    [Field Ω] [Algebra K K₂] [Algebra K k] [Algebra K Ω] [Algebra K₂ k] [Algebra K₂ Ω]
    [Algebra k Ω] [IsScalarTower K K₂ k] [IsScalarTower K₂ k Ω] [IsScalarTower K k Ω]
    [IsScalarTower K K₂ Ω], IsUniversalDomain p K k Ω → FiniteDimensional K K₂ →
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → l ≠ p →
    ∀ (F F' : Type) [Field F] [Field F'] [Algebra k F] [Algebra k F'] (F₀ : Subfield F)
      (F₀' : Subfield F') (g g' : ℕ), IsFunField k F → IsFunField k F' →
      Kf (k := k) K F₀ → Kf (k := k) K F₀' →
    ∀ (C : Cv K₂ Ω) (j : F →+* C.F) (e : HPlace k F → C.CurvePlace₂) (C' : Cv K₂ Ω) (j' : F' →+* C'.F)
      (e' : HPlace k F' → C'.CurvePlace₂), C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
      C.F₀ = Subfield.closure (Set.range (fun c : K₂ => algebraMap Ω C.F (algebraMap K₂ Ω c)) ∪
        j '' (F₀ : Set F)) →
      C'.F₀ = Subfield.closure (Set.range (fun c : K₂ => algebraMap Ω C'.F (algebraMap K₂ Ω c)) ∪
        j' '' (F₀' : Set F')) →
      CarriesFunctionFieldToCurve C (k0 K₂ k Ω) g j e → CarriesFunctionFieldToCurve C' (k0 K₂ k Ω) g' j' e' →
    ∀ φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F',
      IsGaloisEquivariantPicHom (K := K) l F₀ F₀' φ → PicHomFromCorrespondences l φ

theorem picHomFromCorrespondences_of_eq_zero {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (l : ℕ)
    (φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F') (_hl : 0 < l)
    (h : ∀ (x : AddCommGroup.primaryComponent (Pic k F) l) (m : ℕ), l ^ m • x = 0 → φ x = 0) :
    PicHomFromCorrespondences l φ := by
  intro n
  refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro x D D' D'' hx _ _
  rw [h x n hx]
  simp

theorem zarhinJacobianStatement_of_zarhinForCurves (hOm : ExistsUniversalDomain) (hGe : ExistsGenus) (hG0 : GenusZeroPicTorsionFree) (hCv : ZarhinForCurves)
    (hGx : FunctionFieldBecomesCurve) : ZarhinJacobianStatement := by
  intro p l _ _ K _ _ k _ _ _ F F' _ _ _ _ F₀ F₀' hlp hfg hF hF' hKf hKf' φ hφ
  haveI : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  obtain ⟨g, hg⟩ := hGe k F hF
  obtain ⟨g', hg'⟩ := hGe k F' hF'
  by_cases h0 : g = 0
  · subst h0
    refine picHomFromCorrespondences_of_eq_zero l φ hl0 fun x m hx => ?_
    have : x = 0 := by
      apply Subtype.ext
      have h1 : l ^ m • (x : Pic k F) = 0 := by
        have := congrArg Subtype.val hx
        simpa using this
      exact hG0 k F hF (by simpa using hg) _ (l ^ m) (pow_pos hl0 m) h1
    rw [this, map_zero]
  by_cases h0' : g' = 0
  · subst h0'
    refine picHomFromCorrespondences_of_eq_zero l φ hl0 fun x m hx => ?_
    have h1 : l ^ m • φ x = 0 := by rw [← map_nsmul, hx, map_zero]
    exact hG0 k F' hF' (by simpa using hg') _ (l ^ m) (pow_pos hl0 m) h1
  obtain ⟨Ω, _, _, hac, htr⟩ := hOm k
  letI : Algebra K Ω := ((algebraMap k Ω).comp (algebraMap K k)).toAlgebra
  haveI : IsScalarTower K k Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hUm : IsUniversalDomain p K k Ω := ⟨inferInstance, inferInstance, hac, htr⟩
  have hp : p.Prime := Fact.out
  obtain ⟨K1, hK1, hfd1, H1⟩ := hGx p K k Ω hp hUm F F₀ g hF hg (by omega) hKf
  obtain ⟨K2, hK2, hfd2, H2⟩ := hGx p K k Ω hp hUm F' F₀' g' hF' hg' (by omega) hKf'
  haveI := hfd1
  haveI := hfd2
  have hK : K1 ⊔ K2 ≤ k0 K k Ω := sup_le hK1 hK2
  have hfd : FiniteDimensional K ↥(K1 ⊔ K2) := inferInstance
  obtain ⟨C, j, e, hCmd, hCF, hLk⟩ := H1 (K1 ⊔ K2) hK le_sup_left hfd
  obtain ⟨C', j', e', hC'md, hC'F, hLk'⟩ := H2 (K1 ⊔ K2) hK le_sup_right hfd
  let ek : k ≃ₐ[K] (k0 K k Ω) := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)
  let φ0 : ↥(K1 ⊔ K2) →ₐ[K] k := ek.symm.toAlgHom.comp (IntermediateField.inclusion hK)
  letI : Algebra ↥(K1 ⊔ K2) k := φ0.toRingHom.toAlgebra
  haveI : IsScalarTower K ↥(K1 ⊔ K2) k := IsScalarTower.of_algebraMap_eq fun c => (φ0.commutes c).symm
  haveI : IsScalarTower ↥(K1 ⊔ K2) k Ω := IsScalarTower.of_algebraMap_eq fun x => by
    change (x : Ω) = algebraMap k Ω (ek.symm (IntermediateField.inclusion hK x))
    have := congrArg Subtype.val (ek.apply_symm_apply (IntermediateField.inclusion hK x))
    exact this.symm
  have hk0 : k0 (↥(K1 ⊔ K2)) k Ω = IntermediateField.extendScalars hK := by
    ext x
    rw [IntermediateField.mem_extendScalars]
    simp only [k0, AlgHom.mem_fieldRange, IsScalarTower.coe_toAlgHom']
  rw [← hk0] at hLk hLk'
  exact hCv p l K (↥(K1 ⊔ K2)) k Ω hUm hfd hfg hlp F F' F₀ F₀' g g' hF hF' hKf hKf' C j e C' j' e'
    hCmd hC'md hCF hC'F hLk hLk' φ hφ

end PadicSections.G.ZarhinThetaJacobians
