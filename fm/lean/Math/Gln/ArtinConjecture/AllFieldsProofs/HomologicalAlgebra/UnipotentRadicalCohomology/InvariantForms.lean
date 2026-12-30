import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.FormDerivative
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFieldsLemmas.InvariantPolynomialForms
open AutomorphicCohomology AutomorphicCohomology.PolynomialRealEvaluation AutomorphicCohomology.DegreePartKroneckerTwist AutomorphicCohomology.TwistedActionValues AutomorphicCohomology.HeckeLinearInvariantsMap ArtinAllFieldsProofs.P3_11.KosQ
open ArithmeticGroupCohomology (Level)
variable {T Q M 𝒬 ℳ κ δ : Type} [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ]
variable {j : ℕ} {ι : Q →* 𝒬} {ι' : M →* ℳ} {π : Q →* M} {σ : M →* Q} {p : 𝒬 →* ℳ} {K : Subgroup 𝒬}
  {W : Q →* Matrix δ δ ℂ} {ad : M →* Matrix κ κ ℝ} {u : π.ker → κ → ℝ} {U : (κ → ℝ) → Matrix δ δ ℂ}
  {ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)} {Pm : δ → δ → MvPolynomial κ ℂ} {a : (Level.triv ℂ K).Act T}
  {a' : (Level.triv ℂ (K.map p)).Act T} {W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ}

theorem deg_polynomialForm_embedding (φ : PolynomialFormStatements.PolynomialForms κ δ j) : Deg j (ee j φ) := fun S r h => dif_neg h

theorem eq_zero_of_invariantForm_eq_zero (h : Dat ι ι' π σ p K W ad u U ρ Pm) (d : Finset κ × δ → ℂ) (hd : Deg j d) (h0 : ff Pm j d = 0) :
    d = 0 := by
  have h1 : DegreePartKroneckerTwist.res j d = 0 := by
    have := congrArg ev0 h0
    rw [show ff Pm j d = Phi Pm j (DegreePartKroneckerTwist.res j d) from rfl, ev0_Phi h.hP h.h0] at this
    rw [this]; funext P; simp [ev0, ev]
  funext ⟨S, r⟩
  by_cases hS : S.card = j
  · exact congrFun h1 (⟨S, hS⟩, r)
  · exact hd S r hS

theorem surj_inv (h : Dat ι ι' π σ p K W ad u U ρ Pm) (F : ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j)) (hF : Inv a ρ ι π F) :
    ∃ G : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg j (G.val x)) ∧ ToPolynomialFormFun Pm a G = F := by
  refine ⟨⟨fun x => ee j (F.val (Function.surjInv h.par.surj x)), fun k x => ?_⟩, fun x => deg_polynomialForm_embedding _, ArithmeticGroupCohomology.Fn.ext fun g => ?_⟩
  · obtain ⟨k0, hk0, e⟩ : ∃ k0 ∈ K, p k0 = k.1 := k.2
    have e' : p (Function.surjInv h.par.surj x * k0) = p (Function.surjInv h.par.surj (x * k.1)) := by
      rw [map_mul, Function.surjInv_eq h.par.surj, Function.surjInv_eq h.par.surj, e]
    show ee j (F.val (Function.surjInv h.par.surj (x * k.1))) = _
    rw [val_eq h F hF e', fn_right F _ hk0]
    exact (one_smul ℂ _).symm
  · show ff Pm j (ee j (F.val (Function.surjInv h.par.surj (p g)))) = F.val g
    rw [val_eq h F hF (Function.surjInv_eq h.par.surj (p g)).symm, ff_ee_eq_Phi_ev0, ← phi_of h F hF g]

theorem theta_eqv (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (hW : ∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) (q : Q)
    (G : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) :
    ToPolynomialFormFun Pm a (coefficientRepresentation a' (matRep W') ι' (π q) G) = coefficientRepresentation a ρ ι q (ToPolynomialFormFun Pm a G) := by
  have hn : q * (σ (π q))⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h.par.sec, mul_inv_cancel]
  have hfix : ∀ G' : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ),
      coefficientRepresentation a ρ ι (q * (σ (π q))⁻¹) (ToPolynomialFormFun Pm a G') = ToPolynomialFormFun Pm a G' :=
    fun G' => ArithmeticGroupCohomology.Fn.ext fun g => invariant_Ef0 h G' ⟨_, hn⟩ g
  conv_rhs => rw [show q = q * (σ (π q))⁻¹ * σ (π q) by group, map_mul, Module.End.mul_apply, ← coefficientTransfer_equivariant h hW, hfix]

end ArtinAllFieldsLemmas.InvariantPolynomialForms

open AutomorphicCohomology AutomorphicCohomology.PolynomialRealEvaluation AutomorphicCohomology.TwistedActionValues AutomorphicCohomology.HeckeLinearInvariantsMap in
theorem ArtinAllFieldsProofs.P3_11.invIsoL_holds : ArtinAllFieldsProofs.P3_11.InvIsoL := by
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U W' v a a' ρ hpar hW ha hv hρ
  choose Pm hPm using hpar.pol
  have hP : ∀ y r c, U y r c = ev y (Pm r c) := fun y r c => hPm r c y
  have h : ∀ j, Dat ι ι' π σ p K W ad u U (ρ j) Pm := fun j => dat hpar hv hP (hρ j)
  refine ⟨fun j => ToPolynomialFormHom Pm ha, 1, one_ne_zero, fun j G hG h0 => ?_, fun j F => ⟨fun hF => ?_, ?_⟩, fun j q G => ?_,
    fun j G H hH g => ?_⟩
  · refine ArithmeticGroupCohomology.Fn.ext fun x => ?_
    obtain ⟨g, rfl⟩ := hpar.surj x
    exact ArtinAllFieldsLemmas.InvariantPolynomialForms.eq_zero_of_invariantForm_eq_zero (h j) _ (hG _) (congrArg (fun f : ArithmeticGroupCohomology.Fn a (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ j) => f.val g) h0)
  · exact ArtinAllFieldsLemmas.InvariantPolynomialForms.surj_inv (h j) F fun n g =>
      congrArg (fun f : ArithmeticGroupCohomology.Fn a (AutomorphicCohomology.PolynomialFormStatements.PolynomialForms κ δ j) => f.val g) (hF n)
  · rintro ⟨G, -, rfl⟩ n
    exact ArithmeticGroupCohomology.Fn.ext fun g => invariant_Ef0 (h j) G n g
  · exact ArtinAllFieldsLemmas.InvariantPolynomialForms.theta_eqv (h j) hW q G
  · rw [one_smul]
    show AutomorphicCohomology.PolynomialFormStatements.dP j (ff Pm j (G.val (p g))) = ff Pm (j + 1) (H.val (p g))
    rw [hH, ArtinAllFieldsLemmas.InvariantPolynomialForms.dP_Phi hP hpar.hom]
