import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.RegularCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.HeckeMatrices
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
section
open NumberField IsDedekindDomain Filter
open scoped Classical Topology Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence.fx
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
theorem isCM_sup_real (R M : Fld) [NumberField M] [IsCMField M] [NumberField (R ⊔ M : Fld)]
    (hR : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal R) : IsCMField (R ⊔ M : Fld) := by
  obtain ⟨φ, -⟩ := CharactersWithLocalConditions.exists_ext M (Classical.choice inferInstance)
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have cc : ∀ x, c (c x) = x := fun x => φ.injective (by rw [hc, hc, Complex.conj_conj])
  have memL : (R ⊔ M : Fld) ≤ (R ⊔ M : Fld).comap c.toAlgHom := sup_le
    (fun x hx => by
      show c x ∈ (R ⊔ M : Fld)
      rw [CharactersWithLocalConditions.mem_Gal.1 (hR c ⟨φ, hc⟩) x hx]
      exact (le_sup_left : R ≤ R ⊔ M) hx)
    (fun x hx => by
      show c x ∈ (R ⊔ M : Fld)
      rw [show x = ((⟨x, hx⟩ : M) : Qb) from rfl, conj_of φ c hc M]
      exact (le_sup_right : M ≤ R ⊔ M) (SetLike.coe_mem _))
  let σ : (R ⊔ M : Fld) ≃ₐ[ℚ] (R ⊔ M : Fld) :=
    { toFun := fun a => ⟨c a, memL a.2⟩
      invFun := fun a => ⟨c a, memL a.2⟩
      left_inv := fun a => Subtype.ext (cc a)
      right_inv := fun a => Subtype.ext (cc a)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      commutes' := fun q => Subtype.ext (by simp) }
  refine isCMField_of_isConj _ (σ := σ) ?_ ?_
  · intro h
    apply IsCMField.complexConj_ne_one (K := M)
    ext y
    have := congrArg (fun f : (R ⊔ M : Fld) ≃ₐ[ℚ] (R ⊔ M : Fld) => ((f ⟨y, (le_sup_right : M ≤ R ⊔ M) y.2⟩ : (R ⊔ M : Fld)) : Qb)) h
    simp only [AlgEquiv.one_apply] at this
    rw [← conj_of φ c hc M]
    exact this
  · intro ψ
    obtain ⟨ψ', hψ'⟩ := CharactersWithLocalConditions.exists_ext (R ⊔ M) ψ
    obtain ⟨c', hc'⟩ := CharactersWithLocalConditions.exists_conj ψ'
    have e : c⁻¹ * c' ∈ Gal (R ⊔ M : Fld) := by
      rw [CharactersWithLocalConditions.Gal_sup]
      refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (hR c ⟨φ, hc⟩)) (hR c' ⟨ψ', hc'⟩), CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_⟩
      rw [AlgEquiv.mul_apply, show x = ((⟨x, hx⟩ : M) : Qb) from rfl, conj_of ψ' c' hc' M, ← conj_of φ c hc M]
      exact c.symm_apply_apply _
    refine RingHom.ext fun x => ?_
    have e1 : c' (x : Qb) = c x := by
      have := CharactersWithLocalConditions.mem_Gal.1 e x x.2
      rw [AlgEquiv.mul_apply] at this
      have := congrArg c this
      rwa [show c (c⁻¹ (c' x)) = c' x from c.apply_symm_apply _] at this
    show starRingEnd ℂ (ψ x) = ψ (σ x)
    rw [← hψ', ← hψ', ← hc', e1]
    rfl
theorem ex_real {P : Ideal Zb} (hP : P.IsMaximal) {M : Fld} (hM : FiniteDimensional ℚ M) [(Gal M).Normal] :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ (Gal E).Normal ∧ AutomorphyLiftingStatement.loc E P = AutomorphyLiftingStatement.loc M P ∧ ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal E := by
  have tr := BaseChangeAndInduction.QuadraticRadicalTower.tr_bot
  obtain ⟨-, hreal⟩ := tr
  have : NumberField (⊥ : Fld) := nf ⊥
  let y := ptP ⊥ inferInstance P hP
  obtain ⟨E, ⟨-, fE, nE, -⟩, -, lE, rE⟩ := WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂ (⊥ : Fld) (⊥ : Fld) inferInstance
    ⟨le_rfl, fun g _ _ _ => Gal_bot _⟩ {y.v} Finset.univ (fun _ => P) (fun _ => M) (fun _ => True)
    (fun v hv => by
      obtain rfl := Finset.mem_singleton.1 hv
      refine ⟨hP, y.ov, bot_le, hM, fun g hg h hh => ?_⟩
      obtain ⟨gD, -⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨hD, hG⟩ := Subgroup.mem_inf.1 hh
      exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem gD hD) (inv_mem gD), Subgroup.Normal.conj_mem inferInstance _ hG g⟩)
  refine ⟨E, fE, ⟨fun n hn g => ?_⟩, lE y.v (Finset.mem_singleton_self _), fun c ⟨φ, hc⟩ => ?_⟩
  · have := nE.conj_mem ⟨n, Gal_bot n⟩ hn ⟨g, Gal_bot g⟩
    exact this
  · exact (rE _ (Finset.mem_univ _) (hreal.isReal _) c ⟨φ, rfl, hc⟩).2 trivial
end LocalLanglandsCorrespondence.fx
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Topology Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct fx
theorem fldX_of_fl (_ : PolarisedDeformation.K.Fl) : ExistsCMBaseField := by
  intro x
  have hP := x.max
  have nQ : NumberField (MaassForm.RatAsTotallyRealField.K : Fld) := inferInstance
  let v₀ := (PolarisedDeformation.pt MaassForm.RatAsTotallyRealField.K x.P hP).v
  obtain ⟨E₀, E, nE₀, nE, cmE, s, σ, η, s', σ', η', C₀, C, -, -, -, -, bE, hR, -⟩ := BaseChangeAndInduction.QuadraticRadicalTower.splitImaginaryQuadraticTower_exists {v₀}
  obtain ⟨sp0, sp1⟩ := hR v₀ (Finset.mem_singleton_self _)
  have d0 : Dec x.P ≤ Gal E₀ := fun g hg =>
    (BaseChangeAndInduction.Q.splitIn_iff C₀.le v₀).1 sp0 x.P hP (PolarisedDeformation.pt MaassForm.RatAsTotallyRealField.K x.P hP).ov ⟨hg, Gal_bot g⟩
  have d1 : Dec x.P ≤ Gal E := fun g hg =>
    (BaseChangeAndInduction.Q.splitIn_iff C.le _).1 (sp1 (PolarisedDeformation.pt E₀ x.P hP).v (PolarisedDeformation.ka.under_place_point C₀.le x.P hP)).1 x.P hP (PolarisedDeformation.pt E₀ x.P hP).ov
      ⟨hg, d0 hg⟩
  obtain ⟨M, hM, le, nm⟩ := exists_normal x.k
  have : (Gal M).Normal := ⟨fun x hx g => nm g x hx⟩
  obtain ⟨E₁, f₁, n₁, l₁, r₁⟩ := ex_real hP hM
  obtain ⟨K, hK, eK⟩ := fld_of_sub (x.D ⊔ Gal E₁) f₁ le_sup_right
  have lK : AutomorphyLiftingStatement.loc K x.P = x.D := by
    refine le_antisymm (fun g hg => ?_) fun g hg => ⟨hg.1, eK.ge (Subgroup.mem_sup_left hg)⟩
    obtain ⟨u, hu, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 (eK.le hg.2)
    obtain ⟨uD, -⟩ := Subgroup.mem_inf.1 hu
    obtain ⟨gD, -⟩ := Subgroup.mem_inf.1 hg
    have hn' : n ∈ AutomorphyLiftingStatement.loc E₁ x.P := Subgroup.mem_inf.2 ⟨by
      rw [show n = u⁻¹ * g by rw [← e]; group]
      exact mul_mem (inv_mem uD) gD, hn⟩
    rw [l₁] at hn'
    obtain ⟨nD, nG⟩ := Subgroup.mem_inf.1 hn'
    rw [← e]
    exact mul_mem hu (Subgroup.mem_inf.2 ⟨nD, Gal_anti le nG⟩)
  have rK : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal K := fun c hc => eK.ge (Subgroup.mem_sup_right (r₁ c hc))
  have nk : NumberField (K ⊔ E : Fld) := by
    have : FiniteDimensional ℚ K := hK
    exact nf _
  have cm : IsCMField (K ⊔ E : Fld) := isCM_sup_real K E rK
  have hle : E ≤ (K ⊔ E : Fld) := le_sup_right
  have sub : K ≤ PolarisedDeformation.kp (K ⊔ E) := fun a ha => ⟨(le_sup_left : K ≤ K ⊔ E) ha,
    (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1
      ((Subgroup.closure_le (Gal K)).2 (fun c hc => rK c hc) hg) a ha⟩
  refine ⟨K ⊔ E, nk, cm, ?_, ?_, ?_⟩
  · obtain ⟨u, E', i, l, ⟨m, y, h1, h2, h3⟩, r⟩ := bE
    exact ⟨isUnramifiedCMField_mono hle u, E', i, l.trans hle, ⟨m, y, h1, hle h2, h3⟩, r⟩
  · exact fun g hg => mem_Gal_sup.2 ⟨Gal_anti sub hg.2, d1 hg.1⟩
  · rw [← lK]
    refine le_antisymm (fun g hg => ⟨hg.1, (mem_Gal_sup.1 hg.2).1⟩) fun g hg => ⟨hg.1, mem_Gal_sup.2 ⟨hg.2, d1 hg.1⟩⟩
end LocalLanglandsCorrespondence
end
end
section
example : LocalLanglandsCorrespondence.GaloisWeilCharacterProperties → LocalLanglandsCorrespondence.ExistsRegularChar := LocalLanglandsCorrespondence.regCh
example : PolarisedDeformation.K.Fl → LocalLanglandsCorrespondence.ExistsCMBaseField := LocalLanglandsCorrespondence.fldX_of_fl
end
