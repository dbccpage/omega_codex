import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

def a01 : PlaneConfiguration (Fin 2) := ⟨![0, 1], by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩

def Std (b : PuncturedLine a01) (γ δ : Path b b) : Prop :=
  b.1 = 1 / 2 ∧ ∀ s : unitInterval,
    (γ s).1 = Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) / 2 ∧
    (δ s).1 = 1 - Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) / 2

def Tri (B : Fam) (e : F2 → F2) : Prop :=
  ∀ (b : PuncturedLine a01) (γ δ : Path b b), Std b γ δ → ∃ c ∈ ProfiniteFundamentalGroup (inc a01 b), ∀ w : F2,
    B _ (profinitePathMap (inc a01) (ev (cls γ) (cls δ) w)) =
      c * profinitePathMap (inc a01) (ev (cls γ) (cls δ) (e w)) * c⁻¹

section
variable {K : Type} [Field K]

abbrev PlaneCurveOverLine {I : Type} (ι : K →+* ℂ) (S : I ↪ K) (g : K[X][X]) : Type :=
  {w : PuncturedLine (cf ι S) × ℂ // (g.map (mapRingHom ι)).evalEval w.1.1 w.2 = 0}

def rp {I : Type} (ι : K →+* ℂ) (S : I ↪ K) (g : K[X][X]) : C(PlaneCurveOverLine ι S g, M (Option I)) :=
  (inc (cf ι S)).comp ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩

def Tr (ι σ : K →+* ℂ) (E : Fam) : Prop :=
  ∀ g : K[X][X], g.Monic → (g.map (algebraMap K[X] (RatFunc K))).Separable →
    ∃ (I : Type) (_ : Finite I) (S : I ↪ K), (∃ i, S i = 0) ∧ (∃ i, S i = 1) ∧
      (∀ z : PuncturedLine (cf ι S), (g.map (eval₂RingHom ι z.1)).Separable) ∧
      (∀ z : PuncturedLine (cf σ S), (g.map (eval₂RingHom σ z.1)).Separable) ∧
      ∀ (u v r s : K) (x y : PlaneCurveOverLine ι S g) (x' y' : PlaneCurveOverLine σ S g),
        x.1.1.1 = ι u → x.1.2 = ι r → y.1.1.1 = ι v → y.1.2 = ι s →
        x'.1.1.1 = σ u → x'.1.2 = σ r → y'.1.1.1 = σ v → y'.1.2 = σ s →
        ∀ p ∈ P x y, ∃ p' ∈ P x' y', E _ (profinitePathMap (rp ι S g) p) = profinitePathMap (rp σ S g) p'
end

def tw (j : Qb →+* ℂ) (σ : Qb ≃ₐ[ℚ] Qb) : Qb →+* ℂ := j.comp (σ : Qb →+* Qb)

def TeichmullerClauseA : Prop := ∀ m f, IsGrothendieckTeichmullerPair m f → ∃ B, Sys m B ∧ Tri B (act m f)
def GrothendieckTeichmullerFact1 : Prop := ∀ m B, Sys m B → ∃ f, IsGrothendieckTeichmullerPair m f ∧ Tri B (act m f)
def TeichmullerRationalClause : Prop := ∀ m B, Sys m B → ∃ E, Good (algebraMap ℚ ℂ) (algebraMap ℚ ℂ) E B
def TeichmullerClauseB : Prop := ∀ m B, Sys m B → ∀ (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam) (d : ℕ),
  Good ι σ E B → (∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) → Q ι σ E d
def InductionStep₂ : Prop := ∀ m B, Sys m B → ∀ (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsAlgebraic ℤ L] (ι : L →+* ℂ) (σ : K →+* ℂ) (E : Fam),
  (∀ p : K[X], Irreducible p → p.natDegree < Module.finrank K L → p.natDegree = 1) →
  Good (ι.comp (algebraMap K L)) σ E B →
  ∃ (σ' : L →+* ℂ) (E' : Fam), σ'.comp (algebraMap K L) = σ ∧ Good ι σ' E' B ∧
    Agree (ι.comp (algebraMap K L)) E E'
def TeichmullerClauseC : Prop := ∀ m B, Sys m B → ∀ j, ∃ σ E, Good j (tw j σ) E B
def ZornStep : Prop := TeichmullerRationalClause → InductionStep₂ → TeichmullerClauseC
def EndomorphismStatement : Prop := ∀ (B : Fam) (K : Type) [Field K] [IsAlgClosed K] (ι σ : K →+* ℂ) (E : Fam),
  Pre ι σ E B → (∀ d, Q ι σ E d) → Tr ι σ E
def GaloisActionStatement : Prop := ∀ j σ, ∃ m B E, Sys m B ∧ Pre j (tw j σ) E B ∧ Tr j (tw j σ) E
def JoinStep : Prop := ∀ j, ∃ π, Mark j π ∧ ∀ σ B E e,
  Pre j (tw j σ) E B → Tr j (tw j σ) E → Tri B e → Ind π σ e
def GrothendieckTeichmullerFact2 : Prop := ∀ j π σ m f m' f', Mark j π → IsGrothendieckTeichmullerPair m f → IsGrothendieckTeichmullerPair m' f' →
  Ind π σ (act m f) → Ind π σ (act m' f') → m = m' ∧ f = f'
def BelyiStep : Prop := ∀ j π σ σ' e, Mark j π → Ind π σ e → Ind π σ' e → σ = σ'

theorem main_of (h1 : TeichmullerClauseA) (h2 : GrothendieckTeichmullerFact1) (h3 : TeichmullerRationalClause) (h4 : TeichmullerClauseB) (h5 : InductionStep₂) (h6 : ZornStep) (h7 : EndomorphismStatement)
    (h8 : GaloisActionStatement) (h9 : JoinStep) (h10 : GrothendieckTeichmullerFact2) (h11 : BelyiStep) : Main := by
  intro j
  obtain ⟨π, hm, hj⟩ := h9 j
  refine ⟨π, hm, fun σ => ?_, fun m f h => ?_⟩
  · obtain ⟨m, B, E, hs, hp, ht⟩ := h8 j σ
    obtain ⟨f, hg, hr⟩ := h2 m B hs
    have hi := hj σ B E _ hp ht hr
    refine ⟨(m, f), ⟨hg, hi⟩, fun s hs' => ?_⟩
    obtain ⟨e1, e2⟩ := h10 j π σ _ _ _ _ hm hs'.1 hg hs'.2 hi
    exact Prod.ext e1 e2
  · obtain ⟨B, hs, hr⟩ := h1 m f h
    obtain ⟨σ, E, hg⟩ := h6 h3 h5 m B hs j
    have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed
    have hq : ∀ d, Q j (tw j σ) E d := fun d => h4 m B hs Qb _ _ E d hg fun p hp _ =>
      natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible Qb hp)
    have hi := hj σ B E _ hg.1 (h7 B Qb _ _ E hg.1 hq) hr
    exact ⟨σ, hi, fun σ' h' => h11 j π _ _ _ hm h' hi⟩

end PadicSections.GrothendieckTeichmullerTheory
