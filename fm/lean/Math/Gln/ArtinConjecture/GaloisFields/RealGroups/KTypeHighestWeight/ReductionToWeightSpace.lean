import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypeHighestWeight.TwoRhoCharacter
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
variable {B : Base} (D : Datum B)

def nn (j : DworkFamily.St.Qb →+* ℂ) : ⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) := exteriorPower.ιMulti ℂ D.β (positiveRootVector D j)

def ww (j : DworkFamily.St.Qb →+* ℂ) (t : T0 D) : ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D) :=
  exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t))

def rr (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) :
    (⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D)) →ₗ[ℂ] (⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D)) :=
  (exteriorPower.map D.β (adL D k)).prodMap (exteriorPower.map (D.β + 1) (adL D k))

theorem exteriorPairAction_mul (k k' : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (v : ⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D)) :
    rr D (k * k') v = rr D k (rr D k' v) := by
  simp [rr, adjointAction_mul₃, exteriorPower.map_comp]

theorem exteriorPairAction_one (v : ⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D)) : rr D 1 v = v := by
  simp [rr, adjointAction_one₄, exteriorPower.map_id]

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam

def WtC : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (t : T0 D)
  (v : ⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D)),
  v ∈ Submodule.span ℂ (Set.range fun k : UnitaryCompactSubmonoid D => rr D k.1 (nn D j, ww D j t)) →
  (∀ k, InCompactTorus D k → rr D k v = chi D j k • v) → ∃ c : ℂ, v = c • (nn D j, ww D j t)

theorem graph_abs {G A B : Type} [Monoid G] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (ρA : G →* Module.End ℂ A) (ρB : G →* Module.End ℂ B) (v0 : A × B) (Tset : G → Prop) (χ : G → ℂ)
    (hM : ∀ M : Submodule ℂ (A × B), (∀ g, ∀ y ∈ M, (ρA g).prodMap (ρB g) y ∈ M) →
      ∃ P : (A × B) →ₗ[ℂ] (A × B), (∀ y, P y ∈ M) ∧ (∀ y ∈ M, P y = y) ∧
        ∀ g, P ∘ₗ (ρA g).prodMap (ρB g) = (ρA g).prodMap (ρB g) ∘ₗ P)
    (heig : ∀ g, Tset g → (ρA g).prodMap (ρB g) v0 = χ g • v0)
    (hW : ∀ v ∈ Submodule.span ℂ (Set.range fun g => (ρA g).prodMap (ρB g) v0),
      (∀ g, Tset g → (ρA g).prodMap (ρB g) v = χ g • v) → ∃ c : ℂ, v = c • v0)
    (hn : v0.1 = 0 → v0 = 0) (f : G →₀ ℂ)
    (hf : Finsupp.linearCombination ℂ (fun g => ρA g v0.1) f = 0) :
    Finsupp.linearCombination ℂ (fun g => ρB g v0.2) f = 0 := by
  let ρ : G → (A × B) →ₗ[ℂ] (A × B) := fun g => (ρA g).prodMap (ρB g)
  have hρ : ∀ g g' y, ρ (g * g') y = ρ g (ρ g' y) := by
    intro g g' y; simp [ρ, map_mul, Module.End.mul_apply]
  let C := Submodule.span ℂ (Set.range fun g => ρ g v0)
  have hCs : ∀ g, ∀ y ∈ C, ρ g y ∈ C := by
    intro g y hy
    have hle : C ≤ C.comap (ρ g) := by
      apply Submodule.span_le.2
      rintro _ ⟨g', rfl⟩
      show ρ g (ρ g' v0) ∈ C
      rw [← hρ]
      exact Submodule.subset_span ⟨g * g', rfl⟩
    exact hle hy
  let C0 := C ⊓ LinearMap.ker (LinearMap.fst ℂ A B)
  have hC0s : ∀ g, ∀ y ∈ C0, ρ g y ∈ C0 := by
    rintro g y ⟨hy1, hy2⟩
    refine ⟨hCs g y hy1, ?_⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.fst_apply] at hy2 ⊢
    simp [ρ, hy2]
  obtain ⟨P, hP1, hP2, hP3⟩ := hM C0 hC0s
  have hPr : ∀ g y, P (ρ g y) = ρ g (P y) := by
    intro g y
    exact congrArg (fun L => L y) (hP3 g)
  have hP0 : P v0 = 0 := by
    have hc0 : P v0 ∈ C0 := hP1 v0
    obtain ⟨c, hc⟩ := hW (P v0) hc0.1 (fun g hg => by
      show ρ g (P v0) = _
      rw [← hPr, show ρ g v0 = χ g • v0 from heig g hg, map_smul])
    have h1 : (P v0).1 = 0 := hc0.2
    rw [hc] at h1 ⊢
    rcases smul_eq_zero.1 (show c • v0.1 = 0 from h1) with h | h
    · simp [h]
    · simp [hn h]
  have hPC : ∀ y ∈ C, P y = 0 := by
    have hle : C ≤ LinearMap.ker P := by
      apply Submodule.span_le.2
      rintro _ ⟨g, rfl⟩
      show P (ρ g v0) = 0
      rw [hPr, hP0, map_zero]
    exact fun y hy => hle hy
  let vz := Finsupp.linearCombination ℂ (fun g => ρ g v0) f
  have hvzC : vz ∈ C := by
    show Finsupp.linearCombination ℂ (fun g => ρ g v0) f ∈ C
    rw [Finsupp.linearCombination_apply]
    exact (Finsupp.mem_span_range_iff_exists_finsupp).2 ⟨f, rfl⟩
  have hvz1 : vz.1 = Finsupp.linearCombination ℂ (fun g => ρA g v0.1) f := by
    have := Finsupp.apply_linearCombination ℂ (LinearMap.fst ℂ A B) (fun g => ρ g v0) f
    simpa [vz, ρ, Function.comp_def] using this
  have hvz2 : vz.2 = Finsupp.linearCombination ℂ (fun g => ρB g v0.2) f := by
    have := Finsupp.apply_linearCombination ℂ (LinearMap.snd ℂ A B) (fun g => ρ g v0) f
    simpa [vz, ρ, Function.comp_def] using this
  have hvzC0 : vz ∈ C0 := ⟨hvzC, by
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.fst_apply]; rw [hvz1, hf]⟩
  have hz : vz = 0 := (hP2 vz hvzC0).symm.trans (hPC vz hvzC)
  rw [← hvz2, hz]
  rfl

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam

theorem wedgePair_eq_zero_of_fst_eq_zero {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (t : T0 D) (h0 : nn D j = 0) :
    (nn D j, ww D j t) = 0 := by
  by_cases h : Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j)
  · exact absurd h0 (n_ne D j h)
  · have e2 : ww D j t = 0 := by
      simp only [ww, nvec_eq_zero_of_not_nonempty D j h]
      exact AlternatingMap.map_coord_zero _ (Fin.castAdd 1 ⟨0, beta_pos D⟩) (by rw [Fin.append_left]; rfl)
    rw [h0, e2]; rfl

theorem graph_of_weightSpace (hW : WtC) : Graph := by
  intro B D j t f hf
  exact graph_abs (rA D D.β) (rA D (D.β + 1)) (nn D j, ww D j t) (fun g => InCompactTorus D g.1) (fun g => chi D j g.1)
    (fun M hM' => by
      obtain ⟨P, h1, h2, h3⟩ := maschke2 D D.β (D.β + 1) M (fun k hk y hy => hM' ⟨k, hk⟩ y hy)
      exact ⟨P, h1, h2, fun g => h3 g.1 g.2⟩)
    (fun g hg => by
      show rr D g.1 (nn D j, ww D j t) = _
      simp only [rr, LinearMap.prodMap_apply, nn, ww, n_eig D j g.1 hg, w_eig D j g.1 hg t, Prod.smul_mk])
    (fun v hv hv' => hW D j t v hv (fun k hk => hv' ⟨k, hk.1⟩ hk))
    (wedgePair_eq_zero_of_fst_eq_zero D j t) f hf

theorem wedgeRaisingMap_of_weightSpace (hW : WtC) : WedgeRaisingMap := wedgeRaisingMap_of_graph (graph_of_weightSpace hW)

end ArtinGaloisProofs.KTypeHighestWeight
