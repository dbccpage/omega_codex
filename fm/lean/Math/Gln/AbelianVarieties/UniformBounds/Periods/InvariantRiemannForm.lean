import Gln.AbelianVarieties.UniformBounds.VarietiesToLattices
import Gln.AbelianVarieties.UniformBounds.Periods.HermitianMatrices
import Gln.AbelianVarieties.EffectiveTheta.Forms.ConjugatePolarisation
import Gln.AbelianVarieties.EffectiveTheta.Forms.PeriodFrames

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.Pol
open Matrix ThetaBound

theorem exists_riemann_form {K : AbelianVarietyPoints.Fld} {A : AbelianVarietyPoints.AbVar K} {e : AbelianVarietyPoints.Qb →+* ℂ} {g : ℕ} (F : PeriodFrame A e g) :
    ∃ E, IsPolarisation F.complex E 0 := by
  have d := F.dim_eq
  subst d
  have x : ThetaGeometricPoints.IsExp (X := ThetaUniformization.UniformizationLemmas.cv A) F.parameter F.exp := ⟨F.isExp.1, F.isExp.2, F.isExp.3, F.isExp.4⟩
  obtain ⟨H, h1, h2⟩ := TorusPolarisation.T.riemann (B := ThetaUniformization.UniformizationLemmas.cv A) x (ThetaGeometricPoints.expLattice K (ThetaUniformization.UniformizationLemmas.cv A) _ _ _ _ x)
  have m : ∀ a, F.exp (F.period *ᵥ Pi.single a 1) = 0 := fun a => (F.kernel _).2 ⟨Pi.single a 1,
    congrArg _ (funext fun i => by simp [Pi.single_apply])⟩
  obtain ⟨E, a, p⟩ := form h1 F.isPeriod.1 F.isPeriod.2.1 fun a b => h2 _ (m a) _ (m b)
  exact ⟨E, a, p, 0, by simp⟩

theorem mem {K : AbelianVarietyPoints.Fld} {χ : AbelianVarietyPoints.Gal K →* Residues} (h : IsCyclotomic χ) (s : AbelianVarietyPoints.Gal K) : χ s ∈ ProfiniteIntegerRing := by
  simp only [ProfiniteIntegerRing, Subring.mem_iInf]
  exact fun N N' d => coh s.1 (χ s) (h s) N N' d

theorem inv {K : AbelianVarietyPoints.Fld} [NumberField K] {A : AbelianVarietyPoints.AbVar K} {e : AbelianVarietyPoints.Qb →+* ℂ} {g : ℕ}
    (F : PeriodFrame A e g) {χ : AbelianVarietyPoints.Gal K →* Residues} (h : IsCyclotomic χ) :
    ∃ E, Riemann F.complex E ∧ ∀ s, IsConjugateForm (F.law s) (χ s) E E := by
  obtain ⟨E, hE⟩ := exists_riemann_form F
  obtain ⟨c1, c2⟩ := conjugateForms K A e g F χ h E 0 hE
  let v : Residues →+* ZMod (16 : ℕ+) := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  refine avg F.law χ ((v.mapMatrix.toMonoidHom.comp F.law).prod (v.toMonoidHom.comp χ)) E (Riemann F.complex)
    (fun a b p q => ⟨by rw [transpose_add, p.1, q.1, neg_add], ?_⟩)
    (fun s => (c1 s).imp fun D k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩) fun s o => c2 s (congrArg Prod.fst o) (congrArg Prod.snd o)
  have := p.2.add q.2
  rw [← Matrix.mul_add] at this
  exact (congrArg (fun X => (F.complexᵀ * X).PosDef) (intCastMatrix_add (R := ℝ) a b)).mpr this

end AbelianUniformBounds.P.Pol

open AbelianUniformBounds.P.Pol Matrix in
theorem AbelianUniformBounds.P.pol (_ : AbelianUniformBounds.CoherentResidueProperties) : AbelianUniformBounds.InvariantPolarizationExistence := by
  intro K _
  obtain ⟨χ, h⟩ := ThetaBound.exists_isCyclotomic K
  refine ⟨fun s => ⟨χ (AbelianUniformBounds.gal s), mem h _⟩, fun A e g Φ ⟨F, hj, hl, _⟩ => ?_⟩
  obtain ⟨E, r, c⟩ := inv F h
  refine ⟨E, by rw [hj]; exact sq F.isPeriod.1 F.isPeriod.2.1, by rw [hj]; exact r, fun s => ?_⟩
  have k : (F.law (AbelianUniformBounds.gal s))ᵀ * E.map (↑) * F.law (AbelianUniformBounds.gal s) = χ (AbelianUniformBounds.gal s) • E.map (↑) := c (AbelianUniformBounds.gal s)
  rw [← hl] at k
  have z : (AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing E).map AbelianUniformBounds.ProfiniteIntegerRing.subtype = E.map (↑) := Matrix.ext fun i l => map_intCast AbelianUniformBounds.ProfiniteIntegerRing.subtype (E i l)
  apply Matrix.map_injective (f := AbelianUniformBounds.ProfiniteIntegerRing.subtype) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, z]
  refine k.trans ?_
  rw [← z]
  rfl
