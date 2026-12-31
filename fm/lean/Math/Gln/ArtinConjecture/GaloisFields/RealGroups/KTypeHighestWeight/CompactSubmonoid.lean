import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypeHighestWeight.CartanProjection
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KTypeHighestWeight

theorem graph_join {G A B : Type} [Monoid G] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (ρA : G →* Module.End ℂ A) (ρB : G →* Module.End ℂ B) (n : A) (w : B)
    (hP : ∀ M : Submodule ℂ A, (∀ g, ∀ y ∈ M, ρA g y ∈ M) →
      ∃ P : A →ₗ[ℂ] A, (∀ y, P y ∈ M) ∧ (∀ y ∈ M, P y = y) ∧ ∀ g, P ∘ₗ ρA g = ρA g ∘ₗ P)
    (hG : ∀ f : G →₀ ℂ, Finsupp.linearCombination ℂ (fun g => ρA g n) f = 0 →
      Finsupp.linearCombination ℂ (fun g => ρB g w) f = 0) :
    ∃ L : A →ₗ[ℂ] B, L n = w ∧ ∀ g, L ∘ₗ ρA g = ρB g ∘ₗ L := by
  set Φ := Finsupp.linearCombination ℂ (fun g => ρA g n) with hΦ
  set Ψ := Finsupp.linearCombination ℂ (fun g => ρB g w) with hΨ
  have shA : ∀ g (f : G →₀ ℂ), Φ (Finsupp.mapDomain (g * ·) f) = ρA g (Φ f) := by
    intro g f
    rw [hΦ, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    have e : ((fun g => ρA g n) ∘ fun x => g * x) = (⇑(ρA g) ∘ fun g => ρA g n) := by
      funext h; simp [map_mul, Module.End.mul_apply]
    rw [e]
  have shB : ∀ g (f : G →₀ ℂ), Ψ (Finsupp.mapDomain (g * ·) f) = ρB g (Ψ f) := by
    intro g f
    rw [hΨ, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    have e : ((fun g => ρB g w) ∘ fun x => g * x) = (⇑(ρB g) ∘ fun g => ρB g w) := by
      funext h; simp [map_mul, Module.End.mul_apply]
    rw [e]
  obtain ⟨P, hP1, hP2, hP3⟩ := hP (LinearMap.range Φ) (by
    rintro g _ ⟨f, rfl⟩; exact ⟨_, shA g f⟩)
  have hk : LinearMap.ker Φ ≤ LinearMap.ker Ψ := fun f hf => hG f hf
  let ψ : LinearMap.range Φ →ₗ[ℂ] B :=
    (LinearMap.ker Φ).liftQ Ψ hk ∘ₗ (Φ.quotKerEquivRange.symm : LinearMap.range Φ →ₗ[ℂ] _)
  have hψ : ∀ (y : A) (hy : y ∈ LinearMap.range Φ) (f : G →₀ ℂ), Φ f = y → ψ ⟨y, hy⟩ = Ψ f := by
    rintro _ hy f rfl
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    simp
  have hc : ∀ y, P.codRestrict (LinearMap.range Φ) hP1 y = ⟨P y, hP1 y⟩ := fun _ => rfl
  refine ⟨ψ ∘ₗ P.codRestrict (LinearMap.range Φ) hP1, ?_, ?_⟩
  · have hn : Φ (Finsupp.single 1 1) = n := by
      rw [hΦ, Finsupp.linearCombination_single]; simp
    have hnm : n ∈ LinearMap.range Φ := ⟨_, hn⟩
    simp only [LinearMap.comp_apply, hc]
    rw [hψ _ _ (Finsupp.single 1 1) (by rw [hP2 n hnm, hn]), hΨ, Finsupp.linearCombination_single]
    simp
  · intro g
    apply LinearMap.ext; intro y
    obtain ⟨f, hf⟩ := hP1 y
    simp only [LinearMap.comp_apply, hc]
    have e1 : P (ρA g y) = Φ (Finsupp.mapDomain (g * ·) f) := by
      rw [shA, hf, ← LinearMap.comp_apply, hP3 g, LinearMap.comp_apply]
    rw [hψ _ _ _ e1.symm, hψ _ _ _ hf, shB]

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
variable {B : Base} (D : Datum B)

def UnitaryCompactSubmonoid : Submonoid ((D.K →+* ℂ) → GL (Fin D.N) ℂ) where
  carrier := {k | InUnitaryCompactSubgroup D k}
  mul_mem' {a b} ha hb := fun ι => ⟨by simp [Pi.mul_apply, (ha ι).1, (hb ι).1], by
    simpa [Pi.mul_apply, Units.val_mul] using Submonoid.mul_mem _ (ha ι).2 (hb ι).2⟩
  one_mem' := fun ι => ⟨rfl, by simpa using (Matrix.unitaryGroup (Fin D.N) ℂ).one_mem⟩

theorem adjointAction_mul₃ (k k' : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : adL D (k * k') = adL D k ∘ₗ adL D k' := by
  apply LinearMap.ext; intro X; funext ι
  simp [adL, ad, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem adjointAction_one₄ : adL D 1 = LinearMap.id := by
  apply LinearMap.ext; intro X; funext ι
  simp [adL, ad]

def rA (m : ℕ) : UnitaryCompactSubmonoid D →* Module.End ℂ (⋀[ℂ]^m (ComplexLieAlgebraCoordinates D)) where
  toFun k := exteriorPower.map m (adL D k.1)
  map_one' := by
    show exteriorPower.map m (adL D 1) = 1
    rw [adjointAction_one₄, exteriorPower.map_id]; rfl
  map_mul' a b := by
    show exteriorPower.map m (adL D (a.1 * b.1)) = _
    rw [adjointAction_mul₃, exteriorPower.map_comp]; rfl

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam

def Maschke : Prop := ∀ {B : Base} (D : Datum B) (m : ℕ) (M : Submodule ℂ (⋀[ℂ]^m (ComplexLieAlgebraCoordinates D))),
  (∀ k, InUnitaryCompactSubgroup D k → ∀ y ∈ M, exteriorPower.map m (adL D k) y ∈ M) →
  ∃ P : ⋀[ℂ]^m (ComplexLieAlgebraCoordinates D) →ₗ[ℂ] ⋀[ℂ]^m (ComplexLieAlgebraCoordinates D), (∀ y, P y ∈ M) ∧ (∀ y ∈ M, P y = y) ∧
    ∀ k, InUnitaryCompactSubgroup D k → P ∘ₗ exteriorPower.map m (adL D k) = exteriorPower.map m (adL D k) ∘ₗ P

def Graph : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (t : T0 D) (f : UnitaryCompactSubmonoid D →₀ ℂ),
  Finsupp.linearCombination ℂ (fun k : UnitaryCompactSubmonoid D =>
    exteriorPower.map D.β (adL D k.1) (exteriorPower.ιMulti ℂ D.β (positiveRootVector D j))) f = 0 →
  Finsupp.linearCombination ℂ (fun k : UnitaryCompactSubmonoid D => exteriorPower.map (D.β + 1) (adL D k.1)
    (exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t)))) f = 0

theorem core_of (hM : Maschke) (hG : Graph) : Core := by
  intro B D j t
  obtain ⟨L, h1, h2⟩ := graph_join (rA D D.β) (rA D (D.β + 1)) (exteriorPower.ιMulti ℂ D.β (positiveRootVector D j))
    (exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t)))
    (fun M hMs => by
      obtain ⟨P, p1, p2, p3⟩ := hM D D.β M (fun k hk y hy => hMs ⟨k, hk⟩ y hy)
      exact ⟨P, p1, p2, fun g => p3 g.1 g.2⟩)
    (fun f hf => hG D j t f hf)
  exact ⟨L, h1, fun k hk => h2 ⟨k, hk⟩⟩

theorem wedgeRaisingMap_of_maschke_of_graph (hM : Maschke) (hG : Graph) : WedgeRaisingMap := wedgeRaisingMap_of_core (core_of hM hG)

end ArtinGaloisProofs.KTypeHighestWeight
