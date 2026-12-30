import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ComplexCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.TwistedRepresentation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Fam.F8B_hk2

section inf
variable {F : Type} [Field F] [NumberField F]

def chF (ρ : (RamanujanSelberg.Ad F)ˣ →* Circle) (h : IsUnitaryHeckeCharacter₆ ρ) : RamanujanSelberg.Form F := ⟨1, one_pos, toG ρ, ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h⟩

theorem characterFunction_mul_infinite_embedding (ρ : (RamanujanSelberg.Ad F)ˣ →* Circle) (w : InfinitePlace F) (E : w.Completion ≃+* ℂ)
    (h1 : ∀ z, ρ (infinitePlaceIdele₂ w E z) = 1) (g : RamanujanSelberg.G F 1) (x : GL (Fin 1) ℂ) : toG ρ (g * RamanujanSelberg.infinitePlaceEmbedding w E x) = toG ρ g := by
  rw [ArtinGaloisProofs.F8B_hk2.characterForm_mul, ArtinGaloisProofs.HeckeCharacterOfForm.gl1 x]
  show _ * (ρ (Matrix.GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding w E (RamanujanSelberg.blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det x)))) : ℂ) = _
  rw [show Matrix.GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w E (RamanujanSelberg.blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det x))) =
    infinitePlaceIdele₂ w E (Matrix.GeneralLinearGroup.det x) from rfl, h1, Circle.coe_one, mul_one]

theorem no_real (w : InfinitePlace F) (hw : w.IsComplex) (e : w.Completion ≃+* ℝ) : False := by
  let f : ℂ ≃+* ℝ := (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm.trans e
  have h : f Complex.I * f Complex.I = -1 := by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (f Complex.I)]

theorem capelli_const {H : Type} [Group H] (j : GL (Fin 1) ℂ →* H) (φ : H → ℂ) (hφ : ∀ g x, φ (g * j x) = φ g)
    (u : ℂ) (g : H) : RamanujanSelberg.capelli j u φ g = (({0} : Multiset ℂ).map (fun x => u + x)).prod * φ g := by
  have hl : ∀ X : Matrix (Fin 1) (Fin 1) ℂ, RamanujanSelberg.lie j X φ g = 0 := by
    intro X
    unfold RamanujanSelberg.lie
    simp only [hφ]
    exact deriv_const _ _
  unfold RamanujanSelberg.capelli
  rw [Fintype.sum_unique]
  have hf : List.finRange 1 = [0] := by decide
  simp [RamanujanSelberg.elementaryLieDerivative, hf, hl]

theorem inf_zero (ρ : (RamanujanSelberg.Ad F)ˣ →* Circle) (h : IsUnitaryHeckeCharacter₆ ρ) [IsTotallyComplex F]
    (h1 : ∀ w E z, ρ (infinitePlaceIdele₂ w E z) = 1) (τ : F →+* ℂ) : RamanujanSelberg.HasInfinitesimalCharacter τ (toG ρ) {0} := by
  refine ⟨fun e => (no_real _ (IsTotallyComplex.isComplex _) e).elim, fun E _ _ => ⟨by simp, ?_, ?_⟩⟩
  · intro g
    refine ⟨fun _ => toG ρ g, contDiffOn_const, fun x => characterFunction_mul_infinite_embedding ρ _ E (h1 _ E) g x⟩
  · exact capelli_const _ _ (fun g x => characterFunction_mul_infinite_embedding ρ _ E (h1 _ E) g x)

theorem infinitesimalChar_characterForm (tr : Tree) (ρ : (RamanujanSelberg.Ad F)ˣ →* Circle) (h : IsUnitaryHeckeCharacter₆ ρ) [IsTotallyComplex F]
    (h1 : ∀ w E z, ρ (infinitePlaceIdele₂ w E z) = 1) (τ : F →+* ℂ) : formInfinitesimalCharacter (chF ρ h) τ = {0} := by
  have hs : ArtinGalois.Aut.Sph (chF ρ h).φ := ArtinGaloisProofs.F8B_hk2.spherical_characterForm h
  have hI : HasFormInfinitesimalCharacter (chF ρ h) τ {0} :=
    ⟨toG ρ, ArtinGaloisProofs.F8B_hk2.self_mem_formSpace hs (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h), (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h).ne, inf_zero ρ h h1 τ⟩
  have huniq := (tr.conductorInfCharCompat₂ F (chF ρ h) hs).2.1 τ
  have hex : ∃ l, HasFormInfinitesimalCharacter (chF ρ h) τ l := ⟨_, hI⟩
  unfold formInfinitesimalCharacter
  rw [dif_pos hex]
  exact huniq.unique hex.choose_spec hI

end inf

section cond
variable {F : Type} [Field F] [NumberField F]

theorem uF_apply_eq_loc (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) : uF v x = ArtinGaloisProofs.F8B_cen.loc v x := by
  show Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 x)) = _
  rw [ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, ArtinGaloisProofs.HeckeCharacterOfForm.det_diagonalUnit_fin_one]

theorem unif_indep (ρ : (RamanujanSelberg.Ad F)ˣ →* Circle) {v : RamanujanSelberg.Pl F}
    (hu : ∀ u : (v.adicCompletionIntegers F)ˣ, ρ (uF v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u)) = 1)
    {ϖ ϖ' : (v.adicCompletion F)ˣ} (h : RamanujanSelberg.Unif v ϖ) (h' : RamanujanSelberg.Unif v ϖ') : ρ (uF v ϖ) = ρ (uF v ϖ') := by
  have hv : Valued.v (((ϖ * ϖ'⁻¹ : (v.adicCompletion F)ˣ)) : v.adicCompletion F) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀,
      show Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1 : ℤ) from h,
      show Valued.v (ϖ' : v.adicCompletion F) = WithZero.exp (-1 : ℤ) from h', mul_inv_cancel₀ (by simp)]
  have e1 := hu (intUnit (ϖ * ϖ'⁻¹) hv)
  have e2 : Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom (intUnit (ϖ * ϖ'⁻¹) hv) = ϖ * ϖ'⁻¹ :=
    Units.ext rfl
  rw [e2, ArtinGaloisProofs.F8B_hk2.uF_map_mul, map_mul] at e1
  have e3 : uF v ϖ'⁻¹ = (uF v ϖ')⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← ArtinGaloisProofs.F8B_hk2.uF_map_mul, inv_mul_cancel]
    exact (ArtinGaloisProofs.F8B_hk2.localIdeleHom v).map_one
  rw [e3, map_inv, mul_inv_eq_one] at e1
  exact e1

theorem satake_characterForm₂ (ρ : (RamanujanSelberg.Ad F)ˣ →* Circle) {v : RamanujanSelberg.Pl F}
    (hu : ∀ u : (v.adicCompletionIntegers F)ˣ, ρ (uF v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u)) = 1)
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) : RamanujanSelberg.Sat v (toG ρ) {(ρ (uF v ϖ) : ℂ)} :=
  ArtinGaloisProofs.F8B_hk2.satake_characterForm _ hu (fun ϖ' h' => by rw [unif_indep ρ hu h' hϖ])

end cond

section bound
variable {F : Type} [Field F] [NumberField F]

theorem one_le_q (v : RamanujanSelberg.Pl F) : (1 : ℝ) ≤ RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  have : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

theorem valuation_eq_one_of_mem_maximalCompact_one {v : RamanujanSelberg.Pl F} {g : GL (Fin 1) (v.adicCompletion F)} (hg : g ∈ RamanujanSelberg.KO v 1) :
    Valued.v (g.val 0 0) = 1 := by
  obtain ⟨kk, rfl⟩ := hg
  have hu : IsUnit (kk.val 0 0) := by
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) _ => M 0 0) kk.val_inv
    simp [Matrix.mul_apply] at h1
    exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  exact (integers_isUnit_iff (x := LocalCorrespondence.lf v)).1 hu

theorem characterFunction_invariant_congruence (ρ : (RamanujanSelberg.Ad F)ˣ →* Circle) (h : IsUnitaryHeckeCharacter₆ ρ) {v : RamanujanSelberg.Pl F} {e₀ : ℕ}
    (hSf : ∀ z : (v.adicCompletion F)ˣ, Valued.v (z : v.adicCompletion F) = 1 →
      Valued.v ((z : v.adicCompletion F) - 1) ≤ WithZero.exp (-(e₀ : ℤ)) → ρ (uF v z) = 1) :
    ∃ (ϖ : (v.adicCompletion F)ˣ) (ψ : RamanujanSelberg.G F 1 → ℂ), RamanujanSelberg.Unif v ϖ ∧ ψ ∈ ArtinGalois.Aut.SatakeSpan (toG ρ) ∧ ψ ≠ 0 ∧
      ∀ g ∈ RamanujanSelberg.KO v 1, (∀ i j : Fin 1, i.val + 1 = 1 →
        Valued.v (g.val i j - if j = i then 1 else 0) ≤ Valued.v (ϖ.val ^ e₀)) → ∀ x, ψ (x * RamanujanSelberg.finitePlaceEmbedding v g) = ψ x := by
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  have hs : ArtinGalois.Aut.Sph (toG ρ) := ArtinGaloisProofs.F8B_hk2.spherical_characterForm h
  refine ⟨ϖ, toG ρ, hϖ, ArtinGaloisProofs.F8B_hk2.self_mem_formSpace hs (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h), (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h).ne,
    fun g hg hc x => ?_⟩
  have hv : Valued.v (ϖ.val ^ e₀) = WithZero.exp (-(e₀ : ℤ)) := by
    rw [map_pow, show Valued.v ϖ.val = WithZero.exp (-1 : ℤ) from hϖ, ← WithZero.exp_nsmul]
    congr 1
    simp
  have h00 := hc 0 0 rfl
  rw [hv] at h00
  have h00' : Valued.v (g.val 0 0 - 1) ≤ WithZero.exp (-(e₀ : ℤ)) := by
    simpa using h00
  have hd : (Matrix.GeneralLinearGroup.det g : v.adicCompletion F) = g.val 0 0 := by
    show (g.val).det = _
    exact Matrix.det_fin_one _
  have h1 := hSf (Matrix.GeneralLinearGroup.det g) (by rw [hd]; exact valuation_eq_one_of_mem_maximalCompact_one hg) (by rw [hd]; exact h00')
  rw [ArtinGaloisProofs.F8B_hk2.characterForm_mul]
  show _ * (ρ (Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g)) : ℂ) = _
  rw [ArtinGaloisProofs.F8B_hk2.det_jFin, h1, Circle.coe_one, mul_one]

theorem conductor_le_characterForm (ρ : (RamanujanSelberg.Ad F)ˣ →* Circle) (h : IsUnitaryHeckeCharacter₆ ρ) {v : RamanujanSelberg.Pl F} {e₀ : ℕ}
    (hSf : ∀ z : (v.adicCompletion F)ˣ, Valued.v (z : v.adicCompletion F) = 1 →
      Valued.v ((z : v.adicCompletion F) - 1) ≤ WithZero.exp (-(e₀ : ℤ)) → ρ (uF v z) = 1) :
    ArtinGalois.AutomorphicAnalyticInputs.CondLe (chF ρ h) v e₀ :=
  characterFunction_invariant_congruence ρ h hSf

end bound

end ArtinGaloisProofs.FamilyCount
