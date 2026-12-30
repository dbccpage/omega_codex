import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.IntertwinerStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.IntertwinerExpansionLinearAlgebra
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel coefficientCohomology latticeCoefficientCohomology)
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_ClassExp2
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange ThetaMeasures
open UnitaryBaseChange.FlathDecompositionLemmas
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [SimpleTraceFormula.LG (GfN E n)]
  {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

theorem eqv_rep (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) (g : GfN E n) (y : u.M.Y) :
    u.i (u.M.π g y) = fun p => finiteAdelicAutomorphicRep u g (u.i y p) :=
  funext fun p => u.harm.eqv g y p

theorem indep_deg (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) (Zs : Submodule ℂ u.d.g.π.E) (L : Level ℂ (GLa E (n + 1))) (s : Finset ℕ)
    (nn : ℕ → ℕ) (g : ∀ k, Fin (nn k) → u.M.Y) (hg : ∀ k ∈ s, ∀ i, g k i ∈ Y3 u Zs L k)
    (ind : ∀ k ∈ s, LinearIndependent ℂ (g k)) :
    LinearIndependent ℂ (fun q : Σ k : s, Fin (nn k) => u.i (g q.1 q.2)) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  rintro ⟨⟨k, hk⟩, a⟩
  have e0 : u.i (∑ i, c ⟨⟨k, hk⟩, i⟩ • g k i) = 0 := by
    funext p
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    by_cases hp : p.1.card = k
    · have e := congrFun hc p
      simp only [Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at e
      rw [Fintype.sum_eq_single (⟨k, hk⟩ : s) fun j hj => Finset.sum_eq_zero fun i _ => ?_] at e
      · exact e
      · have hne : p.1.card ≠ (j : ℕ) := fun h => hj (Subtype.ext (h.symm.trans hp))
        have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hg j j.2 i).1.2 p) hne
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply] at this
        rw [this, smul_zero]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hg k hk i).1.2 p) hp
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply] at this
      rw [this, smul_zero]
  have e1 := u.harm.inj (e0.trans (map_zero u.i).symm)
  exact Fintype.linearIndependent_iff.1 (ind k hk) (fun i => c ⟨⟨k, hk⟩, i⟩) e1 a

theorem mem_ordinaryIntertwiners (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) (Zs : Submodule ℂ u.d.g.π.E) (X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n))
    (L : Level ℂ (GLa E (n + 1))) (p : ℕ) (m : Pl E → ℕ) (x : Pl E → Fin (n + 1) → ℂˣ)
    (T : X.E →L[ℂ] u.d.g.π.E) (hT : T ∈ BoundedIntertwiners X u.d.g.π u.d.g.j1) (hv : ∀ z, T z ∈ Zs)
    (hK : ∀ k ∈ ((pulledBackGeneralLinearLevel L).K : Set (GfN E n)), ∀ z, finiteAdelicAutomorphicRep u k (T z) = T z)
    (hd : ∀ (d : {d : Pl E × (Fin (n + 1) → ℤ) // Above p d.1 ∧ Monotone d.2}) z,
      T z ∈ Module.End.maxGenEigenspace ((finiteAdelicAutomorphicRep u).asAlgebraHom (tG m d.1.1 d.1.2))
        ((∏ j, ((x d.1.1 j ^ d.1.2 j : ℂˣ) : ℂ)) * detNormTwistFactor l.ex d.1.1 d.1.2)) : T ∈ PTx u Zs X L p m x := by
  refine Submodule.mem_inf.2 ⟨hT, ?_⟩
  intro z
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hv z, ?_⟩, ?_⟩
  · refine (Submodule.mem_iInf _).2 fun k => ?_
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact hK k.1 k.2 z
  · exact (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun hw => (Submodule.mem_iInf _).2 fun e =>
      (Submodule.mem_iInf _).2 fun he => hd ⟨(w, e), hw, he⟩ z

set_option maxHeartbeats 800000 in
theorem exp_bound (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) {Zs : Submodule ℂ u.d.g.π.E} (hZ : u.d.g.π.IrrSub Zs)
    {X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n)} (o : IsArchComponent u.d.g X Zs) (L : Level ℂ (GLa E (n + 1)))
    (hL : ∀ k : (pulledBackGeneralLinearLevel L).K, ((pulledBackGeneralLinearLevel L).χ k : ℂ) = 1) (p : ℕ) (m : Pl E → ℕ) (x : Pl E → Fin (n + 1) → ℂˣ)
    (s : Finset ℕ) (nn : ℕ → ℕ) (g : ∀ k, Fin (nn k) → u.M.Y)
    (hg : ∀ k ∈ s, ∀ i, g k i ∈ Y3x u Zs L p m x k) (ind : ∀ k ∈ s, LinearIndependent ℂ (g k)) :
    ((∑ k ∈ s, nn k : ℕ) : Cardinal) ≤ Module.rank ℂ (u.w.RelativeLieCochains (ur X)) * Module.rank ℂ (PTx u Zs X L p m x) := by
  have hP := pk' u.d.g u.groupStructure₃ hZ o
  refine Exists.elim hP fun ip P => ?_
  let D := {d : Pl E × (Fin (n + 1) → ℤ) // Above p d.1 ∧ Monotone d.2}
  let μ : D → ℂ := fun d => (∏ j, ((x d.1.1 j ^ d.1.2 j : ℂˣ) : ℂ)) * detNormTwistFactor l.ex d.1.1 d.1.2
  have h1 := bound hZ P (C := u.w.RelativeLieCochains (ur X)) u.groupStructure₃ (finiteAdelicAutomorphicRep u) (fun _ _ => rfl)
    (K := ((pulledBackGeneralLinearLevel L).K : Set (GfN E n))) (fun d : D => tG m d.1.1 d.1.2) μ
  let U0 : Submodule ℂ (X.E →L[ℂ] u.d.g.π.E) := PTx u Zs X L p m x
  have h2 := h1 U0 (fun T hT hv hK hd => mem_ordinaryIntertwiners u Zs X L p m x T hT hv hK hd)
  have eU : Module.rank ℂ U0 = Module.rank ℂ (PTx u Zs X L p m x) := rfl
  clear_value U0
  refine Exists.elim h2 fun Rg hRg => ?_
  obtain ⟨hr, hmem⟩ := hRg
  rw [← eU]
  have mem : ∀ q : (Σ k : s, Fin (nn k)), u.i (g q.1 q.2) ∈ Rg := by
    rintro ⟨⟨k, hk⟩, i⟩
    obtain ⟨⟨⟨hz, -⟩, hfix⟩, hgen⟩ := hg k hk i
    refine hmem _ (fun q => hz q trivial) (fun q => (((u.harm.range _).1 ⟨_, rfl⟩).2 q).1)
      (fun T => adj_co hZ T ((u.harm.range _).1 ⟨_, rfl⟩).1) (fun q hq => ?_) fun d => ?_
    · have e2 : u.M.π q (g k i) = g k i := by
        have := (Submodule.mem_iInf _).1 hfix ⟨q, hq⟩
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          hL ⟨q, hq⟩, one_smul, sub_eq_zero] at this
        exact this
      exact (eqv_rep u q (g k i)).symm.trans (congrArg u.i e2)
    · have g1 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1
        ((Submodule.mem_iInf _).1 hgen d.1.1) d.2.1) d.1.2) d.2.2
      exact gen_map (f := u.i)
        (fun y => funext fun q => alg_int (f := (LinearMap.proj q).comp u.i) u.M.π (finiteAdelicAutomorphicRep u)
          (fun h y => congrFun (eqv_rep u h y) q) _ y) g1
  have li : LinearIndependent ℂ (fun q => (⟨_, mem q⟩ : Rg)) :=
    LinearIndependent.of_comp Rg.subtype (indep_deg u Zs L s nn g (fun k hk i => (hg k hk i).1) ind)
  have e1 := li.cardinal_le_rank
  rw [Cardinal.mk_fintype, Fintype.card_sigma] at e1
  simp only [Fintype.card_fin] at e1
  rw [Finset.sum_coe_sort s nn] at e1
  exact e1.trans hr

end ArtinAllFieldsLemmas.JO3_d11_ClassExp2

namespace ThetaMeasures
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

set_option maxHeartbeats 800000 in
theorem classExp2_holds : ThetaMeasures.ClassExp2 := by
  unfold ThetaMeasures.ClassExp2
  intro E _ _ n _ _ wt V _ _ ρ p m S T _ _ a θ Pi v x _ M
  have hZ := (M.u.spectralCorrespondence₂.irr _ _ M.cor).1
  obtain ⟨X, o⟩ := UnitaryBaseChange.FlathDecompositionLemmas.exX M.u.d.g M.u.groupStructure₃ hZ
  exact ⟨X, o, fun s nn g hg ind =>
    ArtinAllFieldsLemmas.JO3_d11_ClassExp2.exp_bound M.u hZ o _ (fun _ => rfl) p m x s nn g hg ind⟩

end ThetaMeasures
