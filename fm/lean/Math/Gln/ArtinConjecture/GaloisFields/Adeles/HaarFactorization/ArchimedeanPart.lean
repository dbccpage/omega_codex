import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.ConvolutionEigenfunction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanRegularity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.EigenfunctionModule₂

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def arch : RamanujanSelberg.G k r →* GL (Fin r) (NumberField.InfiniteAdeleRing k) :=
  Matrix.GeneralLinearGroup.map (RingHom.fst _ _)

theorem arch_eq_one {x : RamanujanSelberg.G k r} (hx : ∀ i j, (x.val i j).1 = if i = j then 1 else 0) : arch x = 1 := by
  ext i j
  show (x.val i j).1 = (1 : Matrix (Fin r) (Fin r) (NumberField.InfiniteAdeleRing k)) i j
  rw [hx i j, Matrix.one_apply]

theorem arch_of_eq_one {x : RamanujanSelberg.G k r} (hx : arch x = 1) (i j : Fin r) : (x.val i j).1 = if i = j then 1 else 0 := by
  have := congrArg (fun y : GL (Fin r) (NumberField.InfiniteAdeleRing k) => y.val i j) hx
  change (x.val i j).1 = (1 : Matrix (Fin r) (Fin r) (NumberField.InfiniteAdeleRing k)) i j at this
  rw [this, Matrix.one_apply]

theorem arch_jFin (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) : arch (RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r) = 1 := by
  apply arch_eq_one
  intro i j
  rw [jFin_fst]

theorem ext_one {x : RamanujanSelberg.G k r} (ha : arch x = 1) (hc : ∀ w, cpt w x = 1) : x = 1 := by
  ext i j : 2
  refine Prod.ext ?_ ?_
  · show (x.val i j).1 = ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1
    rw [arch_of_eq_one ha i j, one_fst]
  · apply RestrictedProduct.ext
    intro w
    have := congrArg (fun y : GL (Fin r) (w.adicCompletion k) => y.val i j) (hc w)
    change (x.val i j).2 w = (1 : Matrix (Fin r) (Fin r) (w.adicCompletion k)) i j at this
    show (x.val i j).2 w = ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 w
    rw [this, one_snd, Matrix.one_apply]
    split_ifs <;> rfl

theorem peel (h₀ : RamanujanSelberg.G k r → ℂ) (T : Finset (RamanujanSelberg.Pl k)) :
    (∀ w ∈ T, ∀ y g, h₀ (g * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ g) →
    ∀ x : RamanujanSelberg.G k r, arch x = 1 → (∀ w ∉ T, cpt w x = 1) → ∀ g, h₀ (g * x) = h₀ g := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ x ha hc g
    rw [ext_one ha (fun w => hc w (Finset.notMem_empty w)), mul_one]
  | insert v T hv ih =>
    intro hT x ha hc g
    obtain ⟨h1, h2⟩ := split_v v x
    set x' := x * (RamanujanSelberg.finitePlaceEmbedding v (cpt v x))⁻¹ with hx'
    have ha' : arch x' = 1 := by rw [hx', map_mul, map_inv, ha, arch_jFin, one_mul, inv_one]
    have hc' : ∀ w ∉ T, cpt w x' = 1 := by
      intro w hw
      by_cases hwv : w = v
      · subst hwv; exact h1
      · rw [hx', map_mul, map_inv, cpt_jFin_ne _ _ hwv, hc w (by simp [hwv, hw]), inv_one, mul_one]
    rw [h2, ← mul_assoc, hT v (Finset.mem_insert_self v T)]
    exact ih (fun w hw => hT w (Finset.mem_insert_of_mem hw)) x' ha' hc' g

theorem left_inv (h₀ : RamanujanSelberg.G k r → ℂ) (T : Finset (RamanujanSelberg.Pl k)) (hT : ∀ w ∈ T, ∀ y g, h₀ (g * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ g)
    (u : RamanujanSelberg.G k r) (hu : ∀ w ∉ T, cpt w u = 1) (hi : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) (g : RamanujanSelberg.G k r) :
    h₀ (u * g) = h₀ g := by
  have e : u * g = g * (g⁻¹ * u * g) := by group
  rw [e]
  refine peel h₀ T hT _ ?_ ?_ g
  · rw [map_mul, map_mul, arch_eq_one hi, mul_one, map_inv, inv_mul_cancel]
  · intro w hw
    rw [map_mul, map_mul, hu w hw, mul_one, map_inv, inv_mul_cancel]

end ArtinGaloisProofs.ArchimedeanRegularity
