import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.IntertwinerStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.LevelInvariants
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.OrdinaryLineInvariants
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel coefficientCohomology latticeCoefficientCohomology)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_ClassLine
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange ThetaMeasures
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem above_finite {p : ℕ} (hp : p.Prime) : {w : Pl E | Above p w}.Finite := by
  have h : Ideal.span {(p : 𝓞 E)} ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  refine (Ideal.finite_factors h).subset fun w hw => ?_
  show w.asIdeal ∣ Ideal.span {(p : 𝓞 E)}
  rw [Ideal.dvd_span_singleton]
  exact hw

def qh (ex : ℝ) (w : Pl E) : ℂˣ :=
  Units.mk0 ((((SymplecticTransfer.qv w : ℝ) ^ (-(ex / 2))) : ℝ) : ℂ)
    (by exact_mod_cast (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ w) _).ne')

theorem twist {n : ℕ} (ex : ℝ) (w : Pl E) (x : Fin (n + 1) → ℂˣ) (e : Fin (n + 1) → ℤ) :
    (∏ i, (((x i * qh ex w) ^ e i : ℂˣ) : ℂ)) = (∏ i, ((x i ^ e i : ℂˣ) : ℂ)) * detNormTwistFactor ex w e := by
  simp only [mul_zpow, Units.val_mul, Finset.prod_mul_distrib]
  congr 1
  simp only [qh, detNormTwistFactor, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [Finset.mul_sum, Real.rpow_sum_of_pos (SymplecticTransfer.residueCard_pos₃ w), Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ w).le]

variable [IsTotallyComplex E] {n : ℕ} [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [SimpleTraceFormula.LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

set_option maxHeartbeats 800000 in
theorem rank_ordinaryIntertwiners_le_one (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) {Zs : Submodule ℂ u.d.g.π.E} (hZ : u.d.g.π.IrrSub Zs)
    {X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n)} (o : IsArchComponent u.d.g X Zs) {p : ℕ} (hp : p.Prime) {m : Pl E → ℕ}
    (mp : ∀ w, ¬ Above p w → m w = 0) (v : AbsoluteValue ℂ ℝ) (hna : IsNonarchimedean v)
    (x : Pl E → Fin (n + 1) → ℂˣ) (hmono : ∀ w, Above p w → StrictMono fun i => v (x w i : ℂ)) :
    Module.rank ℂ (PTx u Zs X (principalCongruenceLevel₄ E (n + 1) m) p m x) ≤ 1 := by
  let Pp := (above_finite (E := E) hp).toFinset
  have hPp : ∀ w, w ∈ Pp ↔ Above p w := fun w => Set.Finite.mem_toFinset _
  have hm : {w | m w ≠ 0}.Finite := (above_finite (E := E) hp).subset fun w hw => by_contra fun h => hw (mp w h)
  have hd := exists_dat u hZ o hm
  let u₀ := hd.choose
  let P := hd.choose_spec.choose
  let Q := hd.choose_spec.choose_spec.choose
  have hspec := hd.choose_spec.choose_spec.choose_spec
  have fd : FiniteDimensional ℂ P := hspec.1
  have D : Dat (finiteAdelicAutomorphicRep u) (jG E n) (LocalCongruenceLevel E n m) (FiniteAdelicLevel E n m) P Q := hspec.2.2.1
  have hT := hspec.2.2.2
  let x' : Pp → Fin (n + 1) → ℂˣ := fun w i => x w.1 i * qh l.ex w.1
  have hb := line_bound D Pp (fun w hw => mp w fun h => hw ((hPp w).2 h)) v hna x' fun w i k hik => by
    show v ((x w.1 i * qh l.ex w.1 : ℂˣ) : ℂ) < v ((x w.1 k * qh l.ex w.1 : ℂˣ) : ℂ)
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul]
    exact mul_lt_mul_of_pos_right (hmono w.1 ((hPp _).1 w.2) hik) (v.pos (Units.ne_zero _))
  have hmem : ∀ T : PTx u Zs X (principalCongruenceLevel₄ E (n + 1) m) p m x, T.1 u₀ ∈ P ∧ (T.1 u₀ = 0 → T.1 = 0) := fun T => by
    refine hT T.1 T.2.1 (fun z => (T.2.2 z).1.1) fun z k hk => ?_
    have h := (Submodule.mem_iInf _).1 (T.2.2 z).1.2 ⟨k, hk⟩
    exact sub_eq_zero.1 (LinearMap.mem_ker.1 h)
  let f : PTx u Zs X (principalCongruenceLevel₄ E (n + 1) m) p m x →ₗ[ℂ] u.d.g.π.E :=
    { toFun := fun T => T.1 u₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmu : ∀ (w : Pp) (e : Fin (n + 1) → ℤ), (∏ i, ((x' w i ^ e i : ℂˣ) : ℂ)) =
      (∏ i, ((x w.1 i ^ e i : ℂˣ) : ℂ)) * detNormTwistFactor l.ex w.1 e := fun w e => by
    simp only [x']
    exact twist l.ex w.1 (x w.1) e
  refine (LinearMap.rank_le_of_injective (f.codRestrict (P ⊓ ⨅ (w : Pp) (e : Fin (n + 1) → ℤ) (_ : Monotone e),
      Module.End.maxGenEigenspace (lop (finiteAdelicAutomorphicRep u) (jG E n) (LocalCongruenceLevel E n m) w.1 (SymplecticTransfer.tμ (n + 1) w.1 e))
        (∏ i, ((x' w i ^ e i : ℂˣ) : ℂ))) fun T => ⟨(hmem T).1, ?_⟩) ((injective_iff_map_eq_zero _).2 fun T h => ?_)).trans hb
  · refine (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun e => (Submodule.mem_iInf _).2 fun he => ?_
    refine (congrArg (Module.End.maxGenEigenspace (lop (finiteAdelicAutomorphicRep u) (jG E n) (LocalCongruenceLevel E n m) w.1 (SymplecticTransfer.tμ (n + 1) w.1 e)))
      (hmu w e)).symm.le ?_
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1
      (T.2.2 u₀).2 w.1) ((hPp _).1 w.2)) e) he
  · exact Subtype.ext ((hmem T).2 (congrArg Subtype.val h))

end ArtinAllFieldsLemmas.JO3_d11_ClassLine

namespace ThetaMeasures
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem classLine2_holds : ThetaMeasures.ClassLine2 := by
  unfold ThetaMeasures.ClassLine2
  intro E _ _ n _ _ wt V _ _ ρ p m S T _ _ a θ Pi v x hB M X o
  exact ArtinAllFieldsLemmas.JO3_d11_ClassLine.rank_ordinaryIntertwiners_le_one M.u (M.u.spectralCorrespondence₂.irr _ _ M.cor).1 o hB.prime hB.mp v hB.nonarch x hB.mono

end ThetaMeasures
