import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSeriesBound.CentralInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralInvariance
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem bar_mul (g : GlobalChoices k) (x y : RamanujanSelberg.G k N) : g.bar (x * y) = g.bar x * g.bar y := by
  simp only [GlobalChoices.bar, map_mul]
theorem bar_inv (g : GlobalChoices k) (x : RamanujanSelberg.G k N) : g.bar x⁻¹ = (g.bar x)⁻¹ := by
  simp only [GlobalChoices.bar, map_inv]
theorem bar_one (g : GlobalChoices k) : g.bar (1 : RamanujanSelberg.G k N) = 1 := by
  simp only [GlobalChoices.bar, map_one]
theorem bar_bar (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp [GlobalChoices.bar, hcc]

theorem act_act (g : GlobalChoices k) (a y z : RamanujanSelberg.G k N) : g.act (g.act a y) z = g.act a (y * z) := by
  simp only [GlobalChoices.act, bar_mul, mul_inv_rev]; group

theorem act_one (g : GlobalChoices k) (a : RamanujanSelberg.G k N) : g.act a 1 = a := by
  simp [GlobalChoices.act, bar_one]

theorem act_mem_symmetricSpace_of_involutive₃ (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (s x : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) : g.InAdelicSymmetricSpace (g.act s x) := by
  unfold GlobalChoices.InAdelicSymmetricSpace at hs ⊢
  simp only [GlobalChoices.act, bar_mul, bar_inv, bar_bar g hcc]
  calc x⁻¹ * s * g.bar x * ((g.bar x)⁻¹ * g.bar s * x) = x⁻¹ * (s * g.bar s) * x := by group
    _ = 1 := by rw [hs]; group

theorem act_dia_mul₂ (g : GlobalChoices k) (z : (RamanujanSelberg.Ad k)ˣ) (s x : RamanujanSelberg.G k N) :
    g.act (RamanujanSelberg.blockScalarDiagonal N z * s) x = RamanujanSelberg.blockScalarDiagonal N z * g.act s x := by
  simp only [GlobalChoices.act]
  rw [show x⁻¹ * (RamanujanSelberg.blockScalarDiagonal N z * s) = (x⁻¹ * RamanujanSelberg.blockScalarDiagonal N z) * s by group, ← adelicScalar_comm_theta z x⁻¹]; group

theorem adelicScalar_mul_adelicScalar₂ (a b : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.blockScalarDiagonal N a : RamanujanSelberg.G k N) * RamanujanSelberg.blockScalarDiagonal N b = RamanujanSelberg.blockScalarDiagonal N (a * b) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [Units.val_mul, RamanujanSelberg.blockScalarDiagonal]
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : i = j <;> simp [Matrix.diagonal, h]

theorem bar_dia_eq_dia_map_conj (g : GlobalChoices k) (z : (RamanujanSelberg.Ad k)ˣ) :
    g.bar (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N (Units.map g.c.toRingHom.toMonoidHom z) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases h : i = j
  · subst h; simp [GlobalChoices.bar, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal]
  · simp [GlobalChoices.bar, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal, h]

theorem eq_one_of_dia_eq_one (hN : 0 < N) (u : (RamanujanSelberg.Ad k)ˣ) (h : (RamanujanSelberg.blockScalarDiagonal N u : RamanujanSelberg.G k N) = 1) : u = 1 := by
  have := congrArg (fun x : RamanujanSelberg.G k N => x.val ⟨0, hN⟩ ⟨0, hN⟩) h
  simp [RamanujanSelberg.blockScalarDiagonal] at this
  exact this

theorem rel_norm (g : GlobalChoices k) (hN : 0 < N) (z : kˣ) (s : RamanujanSelberg.G k N)
    (hs' : g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s)) (hs : g.InAdelicSymmetricSpace s) :
    z.val * IsCMField.complexConj k z.val = 1 := by
  set d : RamanujanSelberg.G k N := RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) with hd
  unfold GlobalChoices.InAdelicSymmetricSpace at hs hs'
  rw [bar_mul, hd, bar_dia_eq_dia_map_conj] at hs'
  have e : RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) *
      RamanujanSelberg.blockScalarDiagonal N (Units.map g.c.toRingHom.toMonoidHom (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z)) = (1 : RamanujanSelberg.G k N) := by
    set E : RamanujanSelberg.G k N := RamanujanSelberg.blockScalarDiagonal N (Units.map g.c.toRingHom.toMonoidHom (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z))
    calc d * E = d * E * (s * g.bar s) := by rw [hs, mul_one]
      _ = d * (E * s) * g.bar s := by group
      _ = d * (s * E) * g.bar s := by
        have hE : E * s = s * E := adelicScalar_comm_theta _ s
        rw [hE]
      _ = d * s * (E * g.bar s) := by group
      _ = 1 := hs'
  rw [adelicScalar_mul_adelicScalar₂] at e
  have e2 := congrArg Units.val (eq_one_of_dia_eq_one hN _ e)
  simp only [Units.val_mul, Units.coe_map, Units.val_one] at e2
  have h3 : g.c (algebraMap k (RamanujanSelberg.Ad k) z.val) = algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k z.val) := g.hc.2 _
  change algebraMap k (RamanujanSelberg.Ad k) z.val * g.c (algebraMap k (RamanujanSelberg.Ad k) z.val) = 1 at e2
  rw [h3, ← map_mul] at e2
  have : Nontrivial (RamanujanSelberg.Ad k) := by
    have : Nontrivial (InfiniteAdeleRing k) := inferInstance
    exact nontrivial_of_ne 0 1 fun h => zero_ne_one (congrArg Prod.fst h : (0 : InfiniteAdeleRing k) = 1)
  exact (algebraMap k (RamanujanSelberg.Ad k)).injective (e2.trans (map_one _).symm)

end ArtinGaloisProofs.ThetaCentralInvariance
