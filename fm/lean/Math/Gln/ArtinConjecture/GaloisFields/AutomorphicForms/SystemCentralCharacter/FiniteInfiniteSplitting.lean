import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.Statement
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

theorem scalar_val_eq_matrix_scalar {A : Type} [CommRing A] (N : ℕ) (z : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal N z : GL (Fin N) A).val = Matrix.scalar (Fin N) (z : A) := by
  ext a b
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal]

theorem scalar_comm_generalLinear {A : Type} [CommRing A] (N : ℕ) (z : Aˣ) (x : GL (Fin N) A) :
    RamanujanSelberg.blockScalarDiagonal N z * x = x * RamanujanSelberg.blockScalarDiagonal N z := by
  ext1
  simp only [Units.val_mul, scalar_val_eq_matrix_scalar]
  exact (Matrix.scalar_commute (z : A) (fun _ => Commute.all _ _) x.val).eq

theorem scalarGL_mul₄ {A : Type} [CommRing A] (N : ℕ) (a b : Aˣ) :
    RamanujanSelberg.blockScalarDiagonal N (a * b) = (RamanujanSelberg.blockScalarDiagonal N a : GL (Fin N) A) * RamanujanSelberg.blockScalarDiagonal N b := by
  ext1
  simp only [Units.val_mul, scalar_val_eq_matrix_scalar, map_mul]

theorem scalarGL_one₃ {A : Type} [CommRing A] (N : ℕ) : RamanujanSelberg.blockScalarDiagonal N (1 : Aˣ) = (1 : GL (Fin N) A) := by
  ext1
  simp [scalar_val_eq_matrix_scalar]

theorem scalarGL_inv {A : Type} [CommRing A] (N : ℕ) (z : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal N z : GL (Fin N) A)⁻¹ = RamanujanSelberg.blockScalarDiagonal N z⁻¹ := by
  rw [eq_comm, eq_inv_iff_mul_eq_one, ← scalarGL_mul₄, inv_mul_cancel, scalarGL_one₃]

set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] [IsCMField k]

theorem bar_mul (g : GlobalChoices k) {N : ℕ} (x y : RamanujanSelberg.G k N) : g.bar (x * y) = g.bar x * g.bar y := by
  simp [GlobalChoices.bar, map_mul]

theorem bar_inv (g : GlobalChoices k) {N : ℕ} (x : RamanujanSelberg.G k N) : g.bar x⁻¹ = (g.bar x)⁻¹ := by
  simp [GlobalChoices.bar, map_inv]

theorem bar_one (g : GlobalChoices k) {N : ℕ} : g.bar (1 : RamanujanSelberg.G k N) = 1 := by
  simp [GlobalChoices.bar]

theorem bar_bar (g : GlobalChoices k) {N : ℕ} (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  have h := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).1
  ext i j
  simp [GlobalChoices.bar, h]

theorem act_act (g : GlobalChoices k) {N : ℕ} (s a b : RamanujanSelberg.G k N) : g.act (g.act s a) b = g.act s (a * b) := by
  simp only [GlobalChoices.act, bar_mul, mul_inv_rev, mul_assoc]

theorem mem_symmetricSpace_act₃ (g : GlobalChoices k) {N : ℕ} {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) (x : RamanujanSelberg.G k N) : g.InAdelicSymmetricSpace (g.act s x) := by
  unfold GlobalChoices.InAdelicSymmetricSpace at *
  unfold GlobalChoices.act
  rw [bar_mul, bar_mul, bar_inv, bar_bar]
  calc x⁻¹ * s * g.bar x * ((g.bar x)⁻¹ * g.bar s * x) = x⁻¹ * (s * g.bar s) * x := by group
    _ = 1 := by rw [hs]; group

theorem one_mem_symmetricSpace (g : GlobalChoices k) {N : ℕ} : g.InAdelicSymmetricSpace (1 : RamanujanSelberg.G k N) := by
  unfold GlobalChoices.InAdelicSymmetricSpace; rw [bar_one, mul_one]

theorem finsum_mem_mul_left {α : Type} (s : Set α) (f : α → ℂ) (c : ℂ) :
    ∑ᶠ x ∈ s, c * f x = c * ∑ᶠ x ∈ s, f x := by
  by_cases hc : c = 0
  · simp [hc]
  rw [finsum_mem_def, finsum_mem_def]
  have : s.indicator (fun x => c * f x) = fun x => c * s.indicator f x := by
    funext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [this]
  exact (mul_finsum _ _).symm

theorem hecke_mul {N : ℕ} (v : RamanujanSelberg.Pl k) (t : GL (Fin N) (v.adicCompletion k)) (F : RamanujanSelberg.G k N → ℂ) (c : ℂ) :
    RamanujanSelberg.hecke v t (fun x => c * F x) = fun y => c * RamanujanSelberg.hecke v t F y := by
  funext y
  unfold RamanujanSelberg.hecke
  exact finsum_mem_mul_left _ _ _

theorem foldr_hecke_mul {N : ℕ} (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))) (F : RamanujanSelberg.G k N → ℂ)
    (c : ℂ) : l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => c * F x) =
      fun y => c * l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) F y := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldr_cons, ih]
    exact hecke_mul p.1 p.2 _ c

theorem exists_phi_ne (f : RamanujanSelberg.Form k) : ∃ g, f.φ g ≠ 0 := by
  by_contra hc
  push Not at hc
  exact f.cusp.ne (funext hc)

theorem cc_mul {f : RamanujanSelberg.Form k} {ω : (RamanujanSelberg.Ad k)ˣ → ℂ} (h : HasCentralCharacter₂ f ω) (a b : (RamanujanSelberg.Ad k)ˣ) :
    ω (a * b) = ω a * ω b := by
  obtain ⟨g, hg⟩ := exists_phi_ne f
  have h1 := h (a * b) g
  rw [scalarGL_mul₄, mul_assoc, h a, h b] at h1
  exact mul_right_cancel₀ hg (h1.symm.trans (by ring))

theorem map_algebraMap_scalarGL (N : ℕ) (a : kˣ) :
    Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (RamanujanSelberg.blockScalarDiagonal N a : GL (Fin N) k) =
      RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom a) := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map, scalar_val_eq_matrix_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem omega_k {f : RamanujanSelberg.Form k} {ω : (RamanujanSelberg.Ad k)ˣ → ℂ} (h : HasCentralCharacter₂ f ω) (a : kˣ) :
    ω (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom a) = 1 := by
  obtain ⟨g, hg⟩ := exists_phi_ne f
  have h1 := h (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom a) g
  rw [← map_algebraMap_scalarGL, f.cusp.inv] at h1
  exact mul_right_cancel₀ hg (h1.symm.trans (one_mul _).symm)

theorem zInf_mul_zFin (z : (RamanujanSelberg.Ad k)ˣ) : zInf z * zFin z = z := by
  apply Units.ext
  refine Prod.ext ?_ ?_
  · exact mul_one (z.val.1)
  · exact one_mul (z.val.2)

end ArtinGaloisProofs.SystemCentralCharacter
