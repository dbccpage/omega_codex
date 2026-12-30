import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.Statement
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.AbsoluteConvergence
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCrossBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.FactorAbsoluteConvergence

def Cv {P : Places} (u v : P.P → ℂ) : Prop := Summable fun p => u p * v (bar p)

section pairing
variable {P : Places} {u v w : P.P → ℂ}

lemma pairingConverges_of_finite_support (h : (Function.support u).Finite) : Cv u v :=
  summable_of_ne_finset_zero (s := h.toFinset) fun p hp => by
    rw [show u p = 0 by simpa using hp, zero_mul]

lemma pairingConverges_symm (M : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (h : Cv u v) : Cv v u := by
  let e : P.P ≃ P.P := ⟨bar, bar, bar_bar' M hP, bar_bar' M hP⟩
  refine (e.summable_iff.2 h).congr fun p => ?_
  show u (bar p) * v (bar (bar p)) = _
  rw [bar_bar' M hP, mul_comm]

lemma pairingConverges_zero_right : Cv u (0 : P.P → ℂ) := by simp [Cv, summable_zero]

lemma pairingConverges_add_right (h : Cv u v) (h' : Cv u w) : Cv u (v + w) :=
  (Summable.add h h').congr fun p => by simp [mul_add]

lemma D_add (h : Cv u v) (h' : Cv u w) : D u (v + w) = D u v * D u w := by
  simp only [D, ← Complex.exp_add, pr, Pi.add_apply, mul_add]
  congr 1
  exact Summable.tsum_add h h'

lemma D_comm (M : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (u v : P.P → ℂ) : D u v = D v u := by
  simp only [D, pairing_comm_data M hP u v]

end pairing

variable {B : Base} {c : Consts} {W : TowerWithFamilies B} (M : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) {i : W.Fam}

def Line (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (g : Grp B) : Prop :=
  0 ≤ g.1.re ∧ ∀ ξ ∈ g.2, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i

def v (W : TowerWithFamilies B) (g : Grp B) : B.P → ℂ := sh (W.J g.2) g.1

lemma sh_J_nil (γ : ℂ) : sh (W.J []) γ = 0 := by
  funext p
  simp [sh, TowerWithFamilies.J]

include M hW

lemma block {b : ℝ} (hb : 0 ≤ b) (hι : 0 < W.ι i)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ)) ≤ b)
    (γ : ℂ) (hγ : 4 * W.ι i ≤ γ.re) (l' : List (Ptc B)) (hl' : ∀ ξ ∈ l', W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i) :
    ∀ l : List (Ptc B), (∀ ξ ∈ l, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i) →
      Cv (sh (W.J l) γ) (W.J l') ∧
        (l.map fun a => (l'.map fun a' => W.pf γ a a').prod).prod = D (sh (W.J l) γ) (W.J l')
  | [], _ => by
    rw [sh_J_nil]
    simp [Cv, D, pr, summable_zero]
  | x :: l, hl => by
    obtain ⟨P, e⟩ := J_right M hW hb (by positivity : (0 : ℝ) < W.ι i / 4) hd γ x (hl x List.mem_cons_self).1 l'
      fun a' ha' => ⟨(hl' a' ha').1, by
        rw [(hl x List.mem_cons_self).2, (hl' a' ha').2, abs_of_pos hι]
        linarith⟩
    obtain ⟨Q, f⟩ := block hb hι hd γ hγ l' hl' l fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [J_cons, sh_add']
    refine ⟨(P.1.add Q).congr fun p => by simp [add_mul], ?_⟩
    simp only [List.map_cons, List.prod_cons, f, e, D, pr, ← Complex.exp_add, Pi.add_apply, add_mul]
    congr 1
    exact (Summable.tsum_add P.1 Q).symm

lemma pair {b : ℝ} (hb : 0 ≤ b) (hι : 0 < W.ι i)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ)) ≤ b)
    (g g' : Grp B) (hg : Line W c i g) (hg' : Line W c i g') (h4 : g'.1.re = 4 * W.ι i) :
    Cv (v W g) (v W g') ∧
      (g.2.map fun ξ => (g'.2.map fun ξ₁ => W.pf (g.1 + g'.1) ξ ξ₁).prod).prod = D (v W g) (v W g') := by
  obtain ⟨hs, e⟩ := block M hW hb hι hd (g.1 + g'.1) (by rw [Complex.add_re, h4]; linarith [hg.1]) g'.2 hg'.2 g.2 hg.2
  have he : ∀ p, v W g p * v W g' (bar p) = sh (W.J g.2) (g.1 + g'.1) p * W.J g'.2 (bar p) := fun p => by
    have h1 := term_split M hW.pl (W.J g.2) (W.J g'.2) g.1 g'.1 p
    simp only [v]
    rw [h1]
    simp only [sh]
    ring
  refine ⟨(hs.congr fun p => (he p).symm), ?_⟩
  rw [e, D, D, pr, pr, tsum_congr he]

lemma row {b : ℝ} (hb : 0 ≤ b) (hι : 0 < W.ι i)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ)) ≤ b)
    (g : Grp B) (hg : Line W c i g) :
    ∀ gs : List (Grp B), (∀ g' ∈ gs, Line W c i g' ∧ g'.1.re = 4 * W.ι i) →
      Cv (v W g) (TotalGroupData W gs) ∧
        (gs.map fun g' => (g.2.map fun ξ => (g'.2.map fun ξ₁ => W.pf (g.1 + g'.1) ξ ξ₁).prod).prod).prod =
          D (v W g) (TotalGroupData W gs)
  | [], _ => by simp [TotalGroupData, pairingConverges_zero_right, D, pr]
  | x :: gs, hl => by
    obtain ⟨P, e⟩ := pair M hW hb hι hd g x hg (hl x List.mem_cons_self).1 (hl x List.mem_cons_self).2
    obtain ⟨Q, f⟩ := row hb hι hd g hg gs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hj : TotalGroupData W (x :: gs) = v W x + TotalGroupData W gs := by simp [TotalGroupData, v]
    rw [hj]
    refine ⟨pairingConverges_add_right P Q, ?_⟩
    rw [List.map_cons, List.prod_cons, f, e, D_add P Q]

lemma crossD_eq {b : ℝ} (hb : 0 ≤ b) (hι : 0 < W.ι i)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ)) ≤ b) :
    ∀ (gs : List (Grp B)) (Θ : B.P → ℂ), (∀ g ∈ gs, Line W c i g ∧ g.1.re = 4 * W.ι i) →
      (∀ g ∈ gs, Cv (v W g) Θ) → Cv Θ (TotalGroupData W gs) ∧ AuxiliaryFactorMean.crossD W Θ gs = D Θ (TotalGroupData W gs) * LabelledConfigurationBounds.cross W gs
  | [], Θ, _, _ => by simp [TotalGroupData, pairingConverges_zero_right, D, pr, AuxiliaryFactorMean.crossD, LabelledConfigurationBounds.cross]
  | x :: gs, Θ, hl, hΘ => by
    have hl' : ∀ y ∈ gs, Line W c i y ∧ y.1.re = 4 * W.ι i := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hP : Cv Θ (v W x) := pairingConverges_symm M hW.pl (hΘ x List.mem_cons_self)
    obtain ⟨R, r⟩ := row M hW hb hι hd x (hl x List.mem_cons_self).1 gs hl'
    obtain ⟨-, f⟩ := crossD_eq hb hι hd gs (Θ + v W x) hl' fun y hy =>
      pairingConverges_add_right (hΘ y (List.mem_cons_of_mem _ hy))
        (pairingConverges_symm M hW.pl (pair M hW hb hι hd x y (hl x List.mem_cons_self).1 (hl' y hy).1 (hl' y hy).2).1)
    obtain ⟨Q, -⟩ := crossD_eq hb hι hd gs Θ hl' fun y hy => hΘ y (List.mem_cons_of_mem _ hy)
    have hj : TotalGroupData W (x :: gs) = v W x + TotalGroupData W gs := by simp [TotalGroupData, v]
    refine ⟨hj ▸ pairingConverges_add_right hP Q, ?_⟩
    show D (v W x) Θ * AuxiliaryFactorMean.crossD W (Θ + v W x) gs = _
    rw [f, hj, D_add hP Q, LabelledConfigurationBounds.cross, r, D_comm M hW.pl (Θ + v W x), D_comm M hW.pl (v W x) Θ,
      D_add (pairingConverges_symm M hW.pl Q) (pairingConverges_symm M hW.pl R), D_comm M hW.pl (TotalGroupData W gs) Θ,
      D_comm M hW.pl (TotalGroupData W gs) (v W x)]
    ring

lemma cross_eq {b : ℝ} (hb : 0 ≤ b) (hι : 0 < W.ι i)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) ((W.ι i / 4 : ℝ) : ℂ)) ≤ b)
    (a₀ : B.P → ℂ) (cf : List (Ptc B)) (gs : List (Grp B)) (ha : (Function.support a₀).Finite)
    (hcf : ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i) (hgs : ∀ g ∈ gs, Line W c i g ∧ g.1.re = 4 * W.ι i) :
    D a₀ (W.J cf) * AuxiliaryFactorMean.crossD W (W.J cf + a₀) gs = LabelledConfigurationBounds.cross W ((0, cf) :: gs) * D a₀ (TotalGroupData W ((0, cf) :: gs)) := by
  have h0 : Line W c i (0, cf) := ⟨le_of_eq (by simp), hcf⟩
  have hv : v W ((0, cf) : Grp B) = W.J cf := sh_zero _
  obtain ⟨R, r⟩ := row M hW hb hι hd (0, cf) h0 gs hgs
  rw [hv] at R r
  obtain ⟨-, f⟩ := crossD_eq M hW hb hι hd gs (W.J cf + a₀) hgs fun g hg =>
    pairingConverges_add_right (pairingConverges_symm M hW.pl (hv ▸ (pair M hW hb hι hd (0, cf) g h0 (hgs g hg).1 (hgs g hg).2).1))
      (pairingConverges_symm M hW.pl (pairingConverges_of_finite_support ha))
  have hj : TotalGroupData W ((0, cf) :: gs) = W.J cf + TotalGroupData W gs := by
    rw [← hv]; simp [TotalGroupData, v]
  rw [f, LabelledConfigurationBounds.cross, hj, r, D_add (pairingConverges_of_finite_support ha) (pairingConverges_of_finite_support ha), D_comm M hW.pl (W.J cf + a₀),
    D_add (pairingConverges_symm M hW.pl R) (pairingConverges_symm M hW.pl (pairingConverges_of_finite_support ha)), D_comm M hW.pl (TotalGroupData W gs) (W.J cf),
    D_comm M hW.pl (TotalGroupData W gs) a₀]
  ring

end ArtinGaloisProofs.MeanCrossBound
