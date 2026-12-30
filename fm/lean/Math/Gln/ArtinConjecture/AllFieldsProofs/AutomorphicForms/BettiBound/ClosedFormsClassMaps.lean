import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Lemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.DeRhamClass
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.DifferenceOperator
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.BettiHarmonicTwistedHecke

theorem exists_esymm (N : ℕ) (c : Fin N → ℂ) : ∃ A : Multiset ℂ, ∀ j : Fin N, A.esymm (j.val + 1) = c j := by
  let d : Fin N → ℂ := fun i => (-1) ^ (N - i.val) * c (Fin.rev i)
  let Q : Polynomial ℂ := ∑ i : Fin N, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ)
  have hQ : Q.degree < N := Polynomial.degree_sum_fin_lt d
  have hP : (Polynomial.X ^ N + Q).Monic := Polynomial.monic_X_pow_add hQ
  have hdeg : (Polynomial.X ^ N + Q).natDegree = N := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact hQ
  refine ⟨(Polynomial.X ^ N + Q).roots, fun j => ?_⟩
  have h1 := Polynomial.coeff_eq_esymm_roots_of_card (p := Polynomial.X ^ N + Q)
    IsAlgClosed.card_roots_eq_natDegree (k := (Fin.rev j).val) (by rw [hdeg]; exact (Fin.rev j).isLt.le)
  rw [hdeg, hP.leadingCoeff, one_mul] at h1
  have h2 : (Polynomial.X ^ N + Q).coeff (Fin.rev j).val = d (Fin.rev j) := by
    simp only [Q, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow,
      Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [if_neg (Fin.rev j).isLt.ne, zero_add]
  have h3 : N - (Fin.rev j).val = j.val + 1 := by simp [Fin.val_rev]; omega
  rw [h2] at h1
  simp only [d, Fin.rev_rev, h3] at h1
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h1).symm

def compAct {𝒢 : Type} [Group 𝒢] {L : ArithmeticGroupCohomology.Level ℂ 𝒢} {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
    (a : L.Act T) (φ : T' →ₐ[ℂ] T) : L.Act T' where
  op t := a.op (φ t)
  mem t := a.mem (φ t)
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg s

open AutomorphicCohomology
open LocallySymmetricDeRham (IsStarShapedChart Disc OpenLev)
variable {G A ι κ δ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  (w : S.CoefficientSystem δ) (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf)

def Good (k : ℕ) (c : AutomorphicCohomology.Frm G Gf ι δ) : Prop := AutomorphicCohomology.Form w Γ L c ∧ AutomorphicCohomology.HasFormDegree k c ∧ AutomorphicCohomology.dExt w c = 0

variable {w Γ L} {k : ℕ} {T : Type} [CommRing T] [Algebra ℂ T]

theorem good_lin (hLG : HasCompactOpenSubgroupBasis Gf) {c c' : AutomorphicCohomology.Frm G Gf ι δ} (s : ℂ) (h : Good w Γ L k c) (h' : Good w Γ L k c') :
    Good w Γ L k (s • c + c') := by
  obtain ⟨-, -, hCalc, -⟩ := AutomorphicCohomology.deRhamInputs_holds
  have e := (hCalc G A ι κ Gf δ S w hLG Γ L).1 c c' s h.1 h'.1
  exact ⟨e.1, fun x p hp => by simp [h.2.1 x p hp, h'.2.1 x p hp], by rw [e.2.1, h.2.2, h'.2.2]; simp⟩

theorem heck_phiModuleDegree (t : MonoidAlgebra ℂ Gf) {c : AutomorphicCohomology.Frm G Gf ι δ} (h : AutomorphicCohomology.HasFormDegree k c) : AutomorphicCohomology.HasFormDegree k (AutomorphicCohomology.heckeActionForm t c) := by
  intro x p hp
  unfold AutomorphicCohomology.heckeActionForm
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single g r => simp [ArithmeticGroupCohomology.transl_single, h _ p hp]

theorem good_hecke_op (hLG : HasCompactOpenSubgroupBasis Gf) (a : L.Act T) (t : T) {c : AutomorphicCohomology.Frm G Gf ι δ} (h : Good w Γ L k c) :
    Good w Γ L k (AutomorphicCohomology.heckeActionForm (a.op t) c) := by
  obtain ⟨-, -, hCalc, -⟩ := AutomorphicCohomology.deRhamInputs_holds
  have e := ((hCalc G A ι κ Gf δ S w hLG Γ L).2.1 c h.1).2.2.2.2.2.2.2.1 (a.op t) (a.mem t)
  refine ⟨e.1, heck_phiModuleDegree _ h.2.1, ?_⟩
  rw [e.2.1, h.2.2]
  funext x
  show ArithmeticGroupCohomology.transl _ (a.op t) (0 : Gf → _) x.2 = 0
  simp

theorem hecke_eq_of_sub_mem_ideal (hLG : HasCompactOpenSubgroupBasis Gf) {s t : MonoidAlgebra ℂ Gf} (hst : s - t ∈ L.ideal) {c : AutomorphicCohomology.Frm G Gf ι δ}
    (h : AutomorphicCohomology.Form w Γ L c) : AutomorphicCohomology.heckeActionForm s c = AutomorphicCohomology.heckeActionForm t c := by
  obtain ⟨-, -, hCalc, -⟩ := AutomorphicCohomology.deRhamInputs_holds
  have e := ((hCalc G A ι κ Gf δ S w hLG Γ L).2.1 c h).2.2.2.2.2.2.2.2.1 _ hst
  funext x
  have e' := congrFun e x
  simp only [AutomorphicCohomology.heckeActionForm, map_sub, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at e' ⊢
  exact e'

theorem cl_transfer (hLG : HasCompactOpenSubgroupBasis Gf) {T' : Type} [CommRing T'] [Algebra ℂ T'] {a : L.Act T} {b : L.Act T'}
    {cl : AutomorphicCohomology.Frm G Gf ι δ → AutomorphicCohomology.latticeCoefficientCohomology w Γ a k} {cl' : AutomorphicCohomology.Frm G Gf ι δ → AutomorphicCohomology.latticeCoefficientCohomology w Γ b k}
    (hcl : AutomorphicCohomology.ClMap w Γ a k cl) (hcl' : AutomorphicCohomology.ClMap w Γ b k cl') {c : AutomorphicCohomology.Frm G Gf ι δ} (hc : Good w Γ L k c)
    (t : T) (s : T') (h : b.op s = a.op t) : t • cl c = 0 ↔ s • cl' c = 0 := by
  have hg := good_hecke_op hLG a t hc
  rw [← hcl.hk c t hc.1 hc.2.1 hc.2.2, ← hcl'.hk c s hc.1 hc.2.1 hc.2.2, h,
    hcl.ker _ hg.1 hg.2.1 hg.2.2, hcl'.ker _ hg.1 hg.2.1 hg.2.2]

section lin
variable {Y X T₀ : Type} [AddCommGroup Y] [Module ℂ Y] [CommRing T₀] [Algebra ℂ T₀] [AddCommGroup X] [Module T₀ X]
  (P : Submodule ℂ Y) (F : Y → X)
  (hlin : ∀ (s : ℂ) y y', y ∈ P → y' ∈ P → F (s • y + y') = algebraMap ℂ T₀ s • F y + F y')
include hlin

theorem gen_eig (A B : Module.End ℂ Y) (t : T₀) (q b : ℂ) (hB : ∀ y ∈ P, B y ∈ P ∧ F (B y) = t • F y)
    (hA : ∀ y ∈ P, A y = q • B y) (hinj : ∀ y ∈ P, F y = 0 → y = 0) (y : Y) (hy : y ∈ P) (N : ℕ)
    (hN : (t - algebraMap ℂ T₀ b) ^ N • F y = 0) : y ∈ A.maxGenEigenspace (b * q) := by
  have hpow : ∀ j, ∃ z ∈ P, F z = (t - algebraMap ℂ T₀ b) ^ j • F y ∧ ((A - (b * q) • 1) ^ j) y = q ^ j • z := by
    intro j
    induction j with
    | zero => exact ⟨y, hy, by rw [pow_zero, one_smul], by simp⟩
    | succ j ih =>
      obtain ⟨z, zP, zc, ze⟩ := ih
      obtain ⟨h1, h2⟩ := hB z zP
      refine ⟨(-b) • z + B z, add_mem (P.smul_mem _ zP) h1, ?_, ?_⟩
      · rw [hlin _ _ _ zP h1, h2, zc, smul_smul, smul_smul, ← add_smul, pow_succ']
        congr 1
        rw [map_neg]; ring
      · rw [pow_succ', Module.End.mul_apply, ze, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.End.one_apply, hA z zP]
        module
  obtain ⟨z, zP, zc, ze⟩ := hpow N
  rw [hN] at zc
  rw [hinj z zP zc, smul_zero] at ze
  exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨N, ze⟩

theorem indep {nn : ℕ} (g : Fin nn → Y) (hg : ∀ i, g i ∈ P) (f : Fin nn → X) (hgf : ∀ i, F (g i) = f i)
    (h0 : F 0 = 0) (hind : ThetaMeasures.IndepC (T := T₀) f) : LinearIndependent ℂ g := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ s : Finset (Fin nn), (∑ i ∈ s, c i • g i) ∈ P ∧
      F (∑ i ∈ s, c i • g i) = ∑ i ∈ s, algebraMap ℂ T₀ (c i) • f i := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using h0
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hlin _ _ _ (hg i) ih.1, hgf, ih.2]
      exact ⟨add_mem (P.smul_mem _ (hg i)) ih.1, rfl⟩
  refine hind c ?_
  rw [← (hsum Finset.univ).2, hc, h0]

end lin

end ArtinAllFieldsLemmas.BettiHarmonicTwistedHecke
