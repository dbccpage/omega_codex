import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLTower.GoodLevel

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

open Classical

def NoFiniteMeasureModule : Prop := ∀ (l : ℕ) [Fact l.Prime] (Y : ℕ → Type) [∀ n, Fintype (Y n)] (π : ∀ n, Y (n + 1) → Y n) (s : ∀ n, Equiv.Perm (Y n))
  (L : Submodule ℤ_[l] (∀ n, Y n → ℤ_[l])), (∀ (n : ℕ) (y : Y (n + 1)), π n (s _ y) = s n (π n y)) → (∀ n : ℕ, ∃ k : ℕ, s n ^ l ^ k = 1) →
  (∀ k : ℕ, ∃ n : ℕ, ∀ y, (s n ^ l ^ k) y ≠ y) → L.FG →
  (∀ μ ∈ L, (fun n y => μ n (s n y)) ∈ L ∧ ∀ (n : ℕ) (y : Y n), μ n y = ∑ y' ∈ Finset.univ.filter (fun y' => π n y' = y), μ (n + 1) y') → L = ⊥
def LevelFormSetup : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ (Φ U : Subgroup H) (r : ℕ) (x : Fin r → Φ), IsGoodProLLevel l ψ Φ U x → ∀ Φ' V : Subgroup H, Φ' ≤ Φ → IsOpen ((Φ'.subgroupOf Φ : Subgroup Φ) : Set Φ) →
  (∀ g : H, g ∈ Φ' ↔ (⇑ψ)^[1] g ∈ Φ') → IsOpen (V : Set H) → Φ' ≤ V → V ≤ U →
  ∀ w ∈ Φ', ∀ g ∈ U, ∀ a ∈ Φ, g⁻¹ * a * g ∈ V → (∀ a' ∈ Φ, a' * g ∉ V) → b V w (g⁻¹ * a * g) = 0
def FormRestrictionToLevels : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ (Φ U : Subgroup H) (r : ℕ) (x : Fin r → Φ), IsGoodProLLevel l ψ Φ U x → ∀ V V' : Subgroup H, IsOpen (V : Set H) → IsOpen (V' : Set H) → (∀ g : H, g ∈ (V ⊓ Φ) ↔ (⇑ψ)^[1] g ∈ (V ⊓ Φ)) →
  V ⊓ Φ ≤ V' → V' ≤ V → V ≤ U → ∀ w ∈ V ⊓ Φ, ∀ a ∈ V ⊓ Φ, b V w a = b V' w a
def FreeGroupDeterminants : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (r k : ℕ) (x : Fin r → H) (ψ : H ≃ₜ* H) (q : ℤ_[l]) (α : H →* Multiplicative (Fin r → ZMod (l ^ k)))
  (B B' : H → H → ℤ_[l]), CgFreeOn l x → IsOpen (α.ker : Set H) → Function.Surjective α → (∀ g : H, α (ψ g) = α g) → IsUnit q → 1 ≤ r →
  (∀ z ∈ ({(⊤, B), (α.ker, B')} : Set (Subgroup H × (H → H → ℤ_[l]))), ∀ w ∈ z.1, IsContinuousCharacterOn₂ z.1 (z.2 w) ∧ IsContinuousCharacterOn₂ z.1 (z.2 · w) ∧
    ((∀ v ∈ z.1, z.2 w v = 0) → ∀ χ : H → ℤ_[l], IsContinuousCharacterOn₂ z.1 χ → χ w = 0) ∧
    ∀ v ∈ z.1, z.2 (ψ w) (ψ v) = q * z.2 w v ∧ ∀ g : H, z.2 (g * w * g⁻¹) (g * v * g⁻¹) = z.2 w v) →
  (l : ℤ_[l]) ^ (r * k) ∣ q - 1
def GoodLevelMeasureProperty : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ (Φ U : Subgroup H) (r : ℕ) (x : Fin r → Φ), IsGoodProLLevel l ψ Φ U x → 1 ≤ r → ∃ (T : Finset H) (V : Subgroup H), IsOpen (V : Set H) ∧ V ≤ U ∧ V ⊓ Φ = (Subgroup.closure (T : Set H)).topologicalClosure ∧
  (∀ g : H, g ∈ (Subgroup.closure (T : Set H)).topologicalClosure ↔ (⇑ψ)^[1] g ∈ (Subgroup.closure (T : Set H)).topologicalClosure) ∧
  ∃ w ∈ (Subgroup.closure (T : Set H)).topologicalClosure, (∃ χ : H → ℤ_[l], IsContinuousCharacterOn₂ (Subgroup.closure (T : Set H)).topologicalClosure χ ∧ χ w ≠ 0) ∧
  ∀ V' : Subgroup H, V' ≤ V → IsOpen (V' : Set H) → (Subgroup.closure (T : Set H)).topologicalClosure ≤ V' →
    ∀ a ∈ (Subgroup.closure (T : Set H)).topologicalClosure, b V' w a = 0

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
def psU (ψ : H ≃ₜ* H) (U : Subgroup H) (hU : (∀ g : H, g ∈ U ↔ (⇑ψ)^[1] g ∈ U)) : U ≃ₜ U where
  toFun g := ⟨ψ g, (hU g).1 g.2⟩
  invFun g := ⟨ψ.symm g, (hU (ψ.symm g)).2 ((congrArg (· ∈ U) (ψ.apply_symm_apply (g : H))).mpr g.2)⟩
  left_inv g := Subtype.ext (ψ.symm_apply_apply (g : H))
  right_inv g := Subtype.ext (ψ.apply_symm_apply (g : H))
  continuous_toFun := ((map_continuous ψ).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((map_continuous ψ.symm).comp continuous_subtype_val).subtype_mk _
end

section
variable (l : ℕ) [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
def RightInvariantContinuousFunctions (Φ U : Subgroup H) : Subalgebra ℤ_[l] C(U, ℤ_[l]) where
  carrier := {f | ∀ g a : U, (a : H) ∈ Φ → f (g * a) = f g}
  mul_mem' := by
    intro f f' hf hf'
    simp only [Set.mem_ofPred_eq] at *
    intro g a ha
    simp [hf g a ha, hf' g a ha]
  add_mem' := by
    intro f f' hf hf'
    simp only [Set.mem_ofPred_eq] at *
    intro g a ha
    simp [hf g a ha, hf' g a ha]
  algebraMap_mem' := by
    intro c
    simp only [Set.mem_ofPred_eq]
    intro g a ha
    simp
def lt (Φ U : Subgroup H) (h : U) (f : RightInvariantContinuousFunctions l Φ U) : RightInvariantContinuousFunctions l Φ U :=
  ⟨(f : C(U, ℤ_[l])).comp (ContinuousMap.mulLeft h), fun g a ha => by simpa [mul_assoc] using f.2 (h * g) a ha⟩
def ps (ψ : H ≃ₜ* H) (Φ U : Subgroup H) (hΦ : (∀ g : H, g ∈ Φ ↔ (⇑ψ)^[1] g ∈ Φ)) (hU : (∀ g : H, g ∈ U ↔ (⇑ψ)^[1] g ∈ U)) : RightInvariantContinuousFunctions l Φ U ≃ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U where
  toFun f := ⟨(f : C(U, ℤ_[l])).comp (psU ψ U hU : C(U, U)), fun g a ha => by
    have e : (psU ψ U hU) (g * a) = (psU ψ U hU) g * (psU ψ U hU) a := Subtype.ext (map_mul ψ (g : H) (a : H))
    show (f : C(U, ℤ_[l])) ((psU ψ U hU) (g * a)) = (f : C(U, ℤ_[l])) ((psU ψ U hU) g)
    rw [e]
    exact f.2 _ _ ((hΦ a).1 ha)⟩
  invFun f := ⟨(f : C(U, ℤ_[l])).comp ((psU ψ U hU).symm : C(U, U)), fun g a ha => by
    have e : (psU ψ U hU).symm (g * a) = (psU ψ U hU).symm g * (psU ψ U hU).symm a := Subtype.ext (map_mul ψ.symm (g : H) (a : H))
    show (f : C(U, ℤ_[l])) ((psU ψ U hU).symm (g * a)) = (f : C(U, ℤ_[l])) ((psU ψ U hU).symm g)
    rw [e]
    exact f.2 _ _ ((hΦ (ψ.symm a)).2 (by simpa using ha))⟩
  map_add' f f' := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_smul' c f := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  left_inv f := Subtype.ext (ContinuousMap.ext fun g => by
    show (f : C(U, ℤ_[l])) ((psU ψ U hU) ((psU ψ U hU).symm g)) = (f : C(U, ℤ_[l])) g
    rw [Homeomorph.apply_symm_apply])
  right_inv f := Subtype.ext (ContinuousMap.ext fun g => by
    show (f : C(U, ℤ_[l])) ((psU ψ U hU).symm ((psU ψ U hU) g)) = (f : C(U, ℤ_[l])) g
    rw [Homeomorph.symm_apply_apply])
def tau (ψ : H ≃ₜ* H) (Φ U : Subgroup H) (hΦ : (∀ g : H, g ∈ Φ ↔ (⇑ψ)^[1] g ∈ Φ)) (hU : (∀ g : H, g ∈ U ↔ (⇑ψ)^[1] g ∈ U)) (P : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U) : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U :=
  (ps l ψ Φ U hΦ hU).toLinearMap ∘ₗ P ∘ₗ (ps l ψ Φ U hΦ hU).symm.toLinearMap
def IsCocycleOperator (Φ U : Subgroup H) (P : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U) : Prop := ∀ (f : RightInvariantContinuousFunctions l Φ U) (h g : U),
  (P f : C(U, ℤ_[l])) (h * g) = (P f : C(U, ℤ_[l])) h + (P (lt l Φ U h f) : C(U, ℤ_[l])) g
end
def InvariantMeasures₃ : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ (Φ U : Subgroup H) (r : ℕ) (x : Fin r → Φ), IsGoodProLLevel l ψ Φ U x → 1 ≤ r → ∀ μ : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] ℤ_[l], (∀ a : U, (a : H) ∈ Φ → ∀ f : RightInvariantContinuousFunctions l Φ U, μ (lt l Φ U a f) = μ f) → ∀ f : RightInvariantContinuousFunctions l Φ U, μ f = μ 1 * (f : C(U, ℤ_[l])) 1
def TowerCocycleStatement : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ (Φ U : Subgroup H) (r : ℕ) (x : Fin r → Φ), IsGoodProLLevel l ψ Φ U x → ∀ w ∈ Φ, (∀ a ∈ Φ, b U w a = 0) → ∃ P : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U, IsCocycleOperator l Φ U P ∧
  ∀ (V : Subgroup H) (f : RightInvariantContinuousFunctions l Φ U) (v : U), IsOpen (V : Set H) → Φ ≤ V → V ≤ U → (∀ g : U, (f : C(U, ℤ_[l])) g = if (g : H) ∈ V then 1 else 0) → (v : H) ∈ V → (P f : C(U, ℤ_[l])) v = b V w v
def CocyclePrincipalOfVanishing : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ (Φ U : Subgroup H) (r : ℕ) (x : Fin r → Φ), IsGoodProLLevel l ψ Φ U x → ∀ P : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U, IsCocycleOperator l Φ U P →
  (∀ (V : Subgroup H) (f : RightInvariantContinuousFunctions l Φ U) (v : U), IsOpen (V : Set H) → Φ ≤ V → V ≤ U → (∀ g : U, (f : C(U, ℤ_[l])) g = if (g : H) ∈ V then 1 else 0) → (v : H) ∈ V → (P f : C(U, ℤ_[l])) v = 0) →
  ∃ μ : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] ℤ_[l], ∀ (f : RightInvariantContinuousFunctions l Φ U) (g : U), (P f : C(U, ℤ_[l])) g = μ (lt l Φ U g f) - μ f
def TowerMeasureAuxiliary : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ (Φ U : Subgroup H) (r : ℕ) (x : Fin r → Φ), IsGoodProLLevel l ψ Φ U x → ∀ (hΦ : (∀ g : H, g ∈ Φ ↔ (⇑ψ)^[1] g ∈ Φ)) (hU : (∀ g : H, g ∈ U ↔ (⇑ψ)^[1] g ∈ U)),
  ∀ w ∈ Φ, (∀ a ∈ Φ, b U w a = 0) → (∃ χ : H → ℤ_[l], IsContinuousCharacterOn₂ Φ χ ∧ χ w ≠ 0) →
  ∃ (P : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U) (R : Polynomial ℤ), IsCocycleOperator l Φ U P ∧ P ≠ 0 ∧ IsWeilPolynomial₂ Q R ∧ R.sum (fun i a => a • (tau l ψ Φ U hΦ hU)^[i] P) = 0
def WeilWeightsAdd : Prop := ∀ (l Q q m : ℕ) [Fact l.Prime] (R R' : Polynomial ℤ) (d : ℕ → ℕ → ℤ_[l]), IsWeilPolynomial₂ Q R → IsWeilPolynomial₂ q R' → q ≠ Q ^ (2 * m) →
  (∀ i j : ℕ, R.sum (fun k a => (a : ℤ_[l]) * d (i + k) j) = 0 ∧ R.sum (fun k a => (a : ℤ_[l]) * d i (j + k)) = 0 ∧
    R'.sum (fun k a => (a : ℤ_[l]) * d (i + m * k) (j + m * k)) = 0) → d = 0
def TowerDeterminantStatement : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ (Φ U : Subgroup H) (r : ℕ) (x : Fin r → Φ), IsGoodProLLevel l ψ Φ U x → ∀ (hΦ : (∀ g : H, g ∈ Φ ↔ (⇑ψ)^[1] g ∈ Φ)) (hU : (∀ g : H, g ∈ U ↔ (⇑ψ)^[1] g ∈ U)),
  ∀ (P : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U) (R : Polynomial ℤ), IsCocycleOperator l Φ U P → IsWeilPolynomial₂ Q R → R.sum (fun i a => a • (tau l ψ Φ U hΦ hU)^[i] P) = 0 →
  ∀ f f' : RightInvariantContinuousFunctions l Φ U, P f * P f' = P (f * P f' + f' * P f)
def FreeOrbitMeasureFirstImplication : Prop := NoFiniteMeasureModule → LevelFormSetup
def FormRestrictionOfSetup : Prop := LevelFormSetup → FormRestrictionToLevels
def FreeOrbitMeasureOfEigenvalues : Prop := LevelFormSetup → FormRestrictionToLevels → FreeGroupDeterminants → GoodLevelMeasureProperty
def FreeOrbitMeasureSecondImplication : Prop := NoFiniteMeasureModule → InvariantMeasures₃
def FreeOrbitMeasureThirdImplication : Prop := LevelFormSetup → FormRestrictionToLevels → TowerCocycleStatement
def NzOf : Prop := InvariantMeasures₃ → TowerCocycleStatement → CocyclePrincipalOfVanishing → TowerMeasureAuxiliary
def FreeOrbitMeasureFourthImplication : Prop := WeilWeightsAdd → TowerDeterminantStatement
def GoodLevelOfFreeOrbitMeasures : Prop := GoodLevelExists₂ → GoodLevelMeasureProperty → TowerMeasureAuxiliary → TowerDeterminantStatement → ProLGoodLevelStatement

end ProLTower
end G
end PadicSections
