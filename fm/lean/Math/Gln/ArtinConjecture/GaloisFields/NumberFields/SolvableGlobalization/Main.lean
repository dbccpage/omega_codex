import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableGlobalization.SolvableAutomorphisms
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.SolvableStatement
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.gwSol

theorem main : ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble := by
  intro F _ S y e hG
  classical
  choose P hPm hPo using fun v : RamanujanSelberg.Pl F => WeilDeligneTheory.exists_over F v
  let x : RamanujanSelberg.Pl F → Pt := fun v => ⟨F, inferInstance, v, P v, hPm v, hPo v⟩
  have hz : ∀ v ∈ S, ∃ z : Pt, ∃ hz : (x v).IsLocalExtension z, (∀ g ∈ (x v).D, ∀ h ∈ z.D, g * h * g⁻¹ ∈ z.D) ∧
      ∃ c : z.K ≃+* (y v).K, Continuous c ∧
        ∀ t : (x v).k, c (algebraMap z.k z.K (WeilDeligneTheory.F.inc hz.1 t)) = (e v).f (algebraMap (x v).k (x v).K t) :=
    fun v hv => glob (x v) (y v) (e v) (hG v hv)
  let Z : ∀ v, v ∈ S → Pt := fun v hv => (hz v hv).choose
  let M : RamanujanSelberg.Pl F → Fld := fun v => if h : v ∈ S then (Z v h).k else F
  have hMZ : ∀ v (hv : v ∈ S), M v = (Z v hv).k := fun v hv => by simp only [M, dif_pos hv]
  have hyp : WeilDeligneTheory.B.Hyp S P M := by
    intro v hv
    obtain ⟨hle, hn, -⟩ := (hz v hv).choose_spec
    rw [hMZ v hv]
    have hP : P v = (Z v hv).P := hle.2
    refine ⟨hPm v, hPo v, hle.1, (Z v hv).fd, ?_⟩
    intro g hg h hh
    rw [hP] at hh ⊢
    exact hn g hg h hh
  obtain ⟨E, ⟨hsol, -, -⟩, hloc⟩ := WeilDeligneTheory.B.inv_all (b := fun _ => True) (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ClassFieldsTheory.classFieldTheory_of_reciprocity.gr
    (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) weil hyp
  have : NumberField E := { to_finiteDimensional := hsol.1 }
  obtain ⟨hgal, hsolv⟩ := sol_aut hsol
  refine ⟨E, inferInstance, hsol.2.1.1, hgal, hsolv, ?_⟩
  intro v hv w hw
  obtain ⟨hle, -, c₂, hc₂, hc₂'⟩ := (hz v hv).choose_spec
  let a : Pt := ptP E hsol.1 (P v) (hPm v)
  have hxa : (x v).IsLocalExtension a := ⟨hsol.2.1.1, rfl⟩
  have hD : a.D = (Z v hv).D := by
    show AutomorphyLiftingStatement.loc E (P v) = AutomorphyLiftingStatement.loc (Z v hv).k (Z v hv).P
    rw [hloc v hv, hMZ v hv, ← hle.2]
  obtain ⟨c₁, hc₁, hc₁'⟩ := trans (x v) (Z v hv) a hle hxa hD
  let _ : Algebra F E := ClassFieldsTheory.I.alg hsol.2.1.1
  let w₀ : HeightOneSpectrum (𝓞 E) := a.v
  have hwa : w.under (𝓞 F) = w₀.under (𝓞 F) := by
    rw [hw]
    ext r
    show r ∈ v.asIdeal ↔ _
    rw [← hPo v]
    rfl
  obtain ⟨c₀, hc₀, hc₀'⟩ := conj w w₀ hwa
  refine ⟨c₀.trans (c₁.trans c₂), hc₂.comp (hc₁.comp hc₀), fun t => ?_⟩
  exact (congrArg (fun u => c₂ (c₁ u)) (hc₀' t)).trans ((congrArg c₂ (hc₁' t)).trans (hc₂' t))

end ArtinGaloisProofs.gwSol

theorem ArtinGalois.GrunwaldWangSolvable.grunwaldWangSolubleOfInputs_holds : ArtinGalois.GrunwaldWangSolvable.GrunwaldWangSolubleOfInputs := by
  unfold ArtinGalois.GrunwaldWangSolvable.GrunwaldWangSolubleOfInputs
  intro _ _
  exact ArtinGaloisProofs.gwSol.main
