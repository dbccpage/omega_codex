import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSeriesBound.NormOneScalars
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralInvariance
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

def ScInv (g : GlobalChoices k) (Φ : RamanujanSelberg.G k N → ℂ) : Prop := ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s →
  z.val * IsCMField.complexConj k z.val = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s

theorem term_resp (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (hN : 0 < N) (Φ : RamanujanSelberg.G k N → ℂ) (hΦ : ScInv g Φ)
    (x : RamanujanSelberg.G k N) (a b : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1})
    (h : ∃ z : kˣ, b.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * a.1.1) :
    Φ (g.act a.1.1 x) = Φ (g.act b.1.1 x) := by
  obtain ⟨z, e⟩ := h
  have hn := rel_norm g hN z a.1.1 (e ▸ b.2) a.2
  rw [e, act_dia_mul₂, hΦ _ z (act_mem_symmetricSpace_of_involutive₃ g hcc _ _ a.2) hn]

def T (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (hN : 0 < N) (Φ : RamanujanSelberg.G k N → ℂ) (hΦ : ScInv g Φ) (x : RamanujanSelberg.G k N) :
    g.RationalSymmetricSpaceModCenter N → ℂ :=
  Quot.lift (fun s => Φ (g.act s.1.1 x)) (fun a b h => term_resp g hcc hN Φ hΦ x a b h)

theorem theta_eq (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (hN : 0 < N) (Φ : RamanujanSelberg.G k N → ℂ) (hΦ : ScInv g Φ)
    (x : RamanujanSelberg.G k N) : g.θ Φ x = ∑' q, T g hcc hN Φ hΦ x q := by
  unfold GlobalChoices.θ
  congr 1; funext q
  conv_rhs => rw [← Quot.out_eq q]
  rfl

def fA (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (γ : RamanujanSelberg.G k N) (hγ : γ ∈ RationalGeneralLinear k N) (hb : g.bar γ ∈ RationalGeneralLinear k N)
    (s : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} :=
  ⟨⟨g.act s.1.1 γ, (RationalGeneralLinear k N).mul_mem ((RationalGeneralLinear k N).mul_mem ((RationalGeneralLinear k N).inv_mem hγ) s.1.2) hb⟩, act_mem_symmetricSpace_of_involutive₃ g hcc _ _ s.2⟩

theorem exists_fA_eq_dia_mul_fA (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (γ : RamanujanSelberg.G k N) (hγ : γ ∈ RationalGeneralLinear k N) (hb : g.bar γ ∈ RationalGeneralLinear k N)
    (a b : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1})
    (h : ∃ z : kˣ, b.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * a.1.1) :
    ∃ z : kˣ, (fA g hcc γ hγ hb b).1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) *
      (fA g hcc γ hγ hb a).1.1 := by
  obtain ⟨z, e⟩ := h
  exact ⟨z, by simp only [fA]; rw [e, act_dia_mul₂]⟩

def σA (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (γ : RamanujanSelberg.G k N) (hγ : γ ∈ RationalGeneralLinear k N) (hb : g.bar γ ∈ RationalGeneralLinear k N) :
    g.RationalSymmetricSpaceModCenter N ≃ g.RationalSymmetricSpaceModCenter N where
  toFun := Quot.map (fA g hcc γ hγ hb) (exists_fA_eq_dia_mul_fA g hcc γ hγ hb)
  invFun := Quot.map (fA g hcc γ⁻¹ ((RationalGeneralLinear k N).inv_mem hγ) (by rw [bar_inv]; exact (RationalGeneralLinear k N).inv_mem hb))
    (exists_fA_eq_dia_mul_fA g hcc _ _ _)
  left_inv := by
    intro q; induction q using Quot.ind with | mk a => ?_
    refine congrArg (Quot.mk _) (Subtype.ext (Subtype.ext ?_))
    simp only [fA, act_act, mul_inv_cancel, act_one]
  right_inv := by
    intro q; induction q using Quot.ind with | mk a => ?_
    refine congrArg (Quot.mk _) (Subtype.ext (Subtype.ext ?_))
    simp only [fA, act_act, inv_mul_cancel, act_one]

theorem theta_linv' (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (hN : 0 < N) (Φ : RamanujanSelberg.G k N → ℂ) (hΦ : ScInv g Φ)
    (γ : RamanujanSelberg.G k N) (hγ : γ ∈ RationalGeneralLinear k N) (hb : g.bar γ ∈ RationalGeneralLinear k N) (x : RamanujanSelberg.G k N) : g.θ Φ (γ * x) = g.θ Φ x := by
  rw [theta_eq g hcc hN Φ hΦ, theta_eq g hcc hN Φ hΦ]
  have e : T g hcc hN Φ hΦ (γ * x) = fun q => T g hcc hN Φ hΦ x (σA g hcc γ hγ hb q) := by
    funext q; induction q using Quot.ind with | mk a => ?_
    show Φ (g.act a.1.1 (γ * x)) = Φ (g.act (g.act a.1.1 γ) x)
    rw [act_act]
  rw [e]
  exact Equiv.tsum_eq (σA g hcc γ hγ hb) (T g hcc hN Φ hΦ x)

theorem bar_rat (g : GlobalChoices k) (γ : GL (Fin N) k) :
    g.bar (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ) ∈ RationalGeneralLinear k N := by
  refine ⟨Matrix.GeneralLinearGroup.map (IsCMField.complexConj k : k →+* k) γ, Units.ext (Matrix.ext fun i j => ?_)⟩
  simp only [GlobalChoices.bar]
  exact (g.hc.2 _).symm

theorem theta_rational_mul (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (hN : 0 < N) (Φ : RamanujanSelberg.G k N → ℂ) (hΦ : ScInv g Φ)
    (γ : GL (Fin N) k) (x : RamanujanSelberg.G k N) :
    g.θ Φ (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ * x) = g.θ Φ x :=
  theta_linv' g hcc hN Φ hΦ _ ⟨γ, rfl⟩ (bar_rat g γ) x

end ArtinGaloisProofs.ThetaCentralInvariance
