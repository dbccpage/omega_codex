import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.ArchimedeanParameters.Nonvacuity
import Gln.Functoriality.Statements.Assembly.LocalGlobal.WeilDeligneOperations
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.ArchimedeanExactness.UnitarySumLift
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.GaloisFamilyUniqueness₂
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
theorem exG {F Fb E : Type*} [Field F] [Field Fb] [Field E] [Algebra F Fb] [Normal F Fb] [Algebra F E]
    (ι : Fb →+* E) (h : ∀ a, ι (algebraMap F Fb a) = algebraMap F E a) (χ : E ≃ₐ[F] E) :
    ∃ g : Fb ≃ₐ[F] Fb, ∀ z, ι (g z) = χ (ι z) := by
  letI := ι.toAlgebra
  haveI : IsScalarTower F Fb E := IsScalarTower.of_algebraMap_eq fun a => (h a).symm
  exact ⟨χ.restrictNormal Fb, fun z => χ.restrictNormal_commutes Fb z⟩
def lin {N : ℕ} (Y : GL (Fin N) ℂ) : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
  LinearEquiv.ofLinearMap Y.val.mulVecLin (Y⁻¹).val.mulVecLin
    (LinearMap.ext fun u => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun u => by simp [Matrix.mulVec_mulVec])
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
theorem exI (v : RamanujanSelberg.Pl F) : ∃ ι : AlgebraicClosure F →+* (lf v).Kb,
    ∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a) := by
  let j : AlgebraicClosure F →ₐ[F] (lf v).Kb := IsAlgClosed.lift
  exact ⟨j.toRingHom, fun a => (j.commutes a).trans (IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb a)⟩
theorem exW (v : RamanujanSelberg.Pl F) (ι : AlgebraicClosure F →+* (lf v).Kb)
    (h : ∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)) (w : (lf v).W) :
    ∃ g : Gal(AlgebraicClosure F/F), ∀ z, ι (g z) = w.1.1 (ι z) := by
  exact exG ι (fun a => (h a).trans (IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb a).symm) (w.1.1.restrictScalars F)
omit [NumberField F] in
theorem exT (τ : F →+* ℂ) : ∃ θ : AlgebraicClosure F →+* ℂ, θ.comp (algebraMap F _) = τ := by
  letI := τ.toAlgebra
  let j : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨j.toRingHom, RingHom.ext fun a => j.commutes a⟩
theorem gal : GaloisFamilyUniqueness := by
  intro F _ _ N ρ φ φ' h h'
  refine ⟨fun v => ?_, fun τ => ?_⟩
  · obtain ⟨ι, hι⟩ := exI v
    obtain ⟨n0, X, hX⟩ := h.1 v ι hι
    obtain ⟨n1, X', hX'⟩ := h'.1 v ι hι
    refine ⟨X' * X⁻¹, by rw [n0, n1]; simp, fun w => ?_⟩
    obtain ⟨g, hg⟩ := exW v ι hι w
    have e := hX w g hg
    have e' := hX' w g hg
    have c : (X⁻¹).val * X.val = 1 := by simp
    have c' : X.val * (X⁻¹).val = 1 := by simp
    have e2 : (φ.fin v).ρ w = X.val * (ρ g).val * (X⁻¹).val := by
      rw [← e, mul_assoc, c', mul_one]
    calc (φ'.fin v).ρ w * (X' * X⁻¹).val = X'.val * (ρ g).val * (X⁻¹).val := by
          rw [Units.val_mul, ← mul_assoc, e']
      _ = X'.val * ((X⁻¹).val * X.val) * (ρ g).val * (X⁻¹).val := by rw [c, mul_one]
      _ = (X' * X⁻¹).val * (φ.fin v).ρ w := by rw [e2, Units.val_mul]; simp only [mul_assoc]
  · obtain ⟨θ, rfl⟩ := exT τ
    obtain ⟨X, hX⟩ := h.2 θ
    obtain ⟨X', hX'⟩ := h'.2 θ
    obtain ⟨d, hd, -⟩ := (ArchimedeanWeilGroup.nonVac F).2.1 θ
    refine ⟨Representation.Equiv.mk ((lin X).symm.trans (lin X')) fun w => ?_⟩
    refine LinearMap.ext fun u => ?_
    obtain ⟨z, rfl⟩ : ∃ z, u = lin X z := ⟨(lin X).symm u, by simp⟩
    have l : ∀ (Y : GL (Fin N) ℂ) z, lin Y z = Y.val *ᵥ z := fun _ _ => rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [l X, hX w (d w) (hd w), ← l X, LinearEquiv.symm_apply_apply, l X', l X', hX' w (d w) (hd w)]
end CompletedLFunctionTheory.GaloisFamilyUniqueness₂
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical TensorProduct
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.GaloisFamilyUniqueness₂
open AutomorphicRepresentation (Fam Rep)
open LocalCorrespondence (lf)
def tr {G U V : Type*} [Monoid G] [AddCommMonoid U] [AddCommMonoid V] [Module ℂ U] [Module ℂ V]
    (a : Representation ℂ G V) (e : U ≃ₗ[ℂ] V) : Representation ℂ G U where
  toFun g := e.symm.toLinearMap ∘ₗ a g ∘ₗ e.toLinearMap
  map_one' := by ext; simp
  map_mul' g h := by ext; simp
def trE {G U V : Type*} [Monoid G] [AddCommMonoid U] [AddCommMonoid V] [Module ℂ U] [Module ℂ V]
    (a : Representation ℂ G V) (e : U ≃ₗ[ℂ] V) : (tr a e).Equiv a :=
  Representation.Equiv.mk e fun g => LinearMap.ext fun u => by simp [tr]
theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (U : LocalCorrespondence.WD x n) : U.Iso U := ⟨1, by simp, fun w => by simp⟩
variable {F : Type} [Field F] [NumberField F]
theorem exDual {n : ℕ} (χ : Fam F n) : ∃ χ', CompletedLFunctionResults.IsDualParameterFamily χ χ' := by
  have e : (Fin n → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (Subspace.dual_finrank_eq).symm
  have h := fun v => (WeilDeligneDictionary.ops (lf v)).2.2.2.1 n (χ.fin v)
  choose U hU using h
  exact ⟨⟨U, fun τ => tr (χ.inf τ).dual e⟩, fun v => (hU v _).2 (iso_refl _), fun τ => ⟨trE _ e⟩⟩
theorem exists_tensor_family {n n' : ℕ} (φ : Fam F n) (φ' : Fam F n') : ∃ χ, φ.IsTensorFamily φ' χ := by
  have e : (Fin (n * n') → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n' → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_tensorProduct])
  have h := fun v => (WeilDeligneDictionary.ops (lf v)).2.1 n n' (φ.fin v) (φ'.fin v)
  choose U hU using h
  exact ⟨⟨U, fun τ => tr ((φ.inf τ).tprod (φ'.inf τ)) e⟩, fun v => (hU v _).2 (iso_refl _), fun τ => ⟨trE _ e⟩⟩
variable {N : ℕ}
omit [NumberField F] in
theorem pos (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (h : ρ ≠ 1) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | p
  · exact absurd (MonoidHom.ext fun g => Units.ext (Subsingleton.elim _ _)) h
  · exact p
theorem isobaric_singleton_of_cuspidal {rec : LocalCorrespondence.Rec} {π : Rep F N} {φ φ₁ : Fam F N} (hc : π.Cuspidal) (hu : π.Unitary) (hr : π.Rec rec φ₁) (hi : φ₁.Iso φ) :
    φ.IsIsobaricSum rec (fun _ : Fin 1 => π) 0 := by
  refine ⟨⟨fun _ => φ₁, fun _ => ⟨hc, hr⟩, fun v => ?_, fun τ => ?_⟩, fun _ => ?_⟩
  · obtain ⟨X, h1, h2⟩ := hi.1 v
    refine ⟨by simp, fun _ => X.val, ?_, fun _ => ⟨h1, fun w => ?_⟩⟩
    · rw [iSup_unique]; exact LinearMap.range_eq_top.2 (lin X).surjective
    · simpa [LocalCorrespondence.LF.nrm] using h2 w
  · obtain ⟨e⟩ := hi.2 τ
    exact ⟨e.symm.trans (ArchimedeanWeilGroup.WeakRelationFormalLift.oneEquiv fun _ => φ₁.inf τ).symm⟩
  · intro z
    obtain ⟨c, h1, h2⟩ := hu z
    exact ⟨c, by simpa using h1, h2⟩
end CompletedLFunctionTheory.GaloisFamilyUniqueness₂
namespace CompletedLFunctionTheory
theorem galoisFamilyUniqueness_holds : GaloisFamilyUniqueness := GaloisFamilyUniqueness₂.gal
theorem nV : NonVacuityReduction := fun P F _ _ => ⟨P F, fun _ χ => GaloisFamilyUniqueness₂.exDual χ, fun _ _ φ φ' => GaloisFamilyUniqueness₂.exists_tensor_family φ φ'⟩
theorem artinAdmissibleReduction_holds : ArtinAdmissibleReduction := by
  intro kit kd sl gu ga sm a ε rec hL F _ _ hF N ρ φ hc h1 hirr hker hG
  obtain ⟨π, φ₁, cu, un, hr, hG₁⟩ := (AutomorphicRepComparison.tAr kit kd AutomorphicRepComparison.models (AutomorphicRepComparison.cuspidalModelLifting_holds kit)).1 a ε rec hL F hF N ρ hc (GaloisFamilyUniqueness₂.pos ρ h1) hirr hker
  obtain ⟨T, hN, hT⟩ := (sm a ε rec hL F N 1 (fun _ => N) (fun _ => π) φ one_pos (GaloisFamilyUniqueness₂.isobaric_singleton_of_cuspidal cu un hr (gu F N ρ φ₁ φ hG₁ hG))).1
  have e : T = 0 := Multiset.eq_zero_of_forall_notMem fun t ht => by
    have hc' := hT t
    have : {i : Fin 1 | CompletedLFunctionResults.IsAbs π t} = ∅ := Set.eq_empty_of_forall_notMem fun _ hi => h1 (ga sl a ε rec hL F N ρ π φ₁ t hc hr hG₁ hi)
    rw [this, Set.ncard_empty] at hc'
    exact (Multiset.count_eq_zero.1 hc') ht
  exact e ▸ hN
end CompletedLFunctionTheory
end
end
