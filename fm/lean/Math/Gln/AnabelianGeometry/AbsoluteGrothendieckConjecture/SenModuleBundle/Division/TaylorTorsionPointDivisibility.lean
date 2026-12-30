import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Division.Division
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness

namespace AbsoluteGrothendieck.SenModuleBundle.Div

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

theorem divisibilityViaTaylor_holds (Y : leafFunctionData S L) : divisibilityViaTaylor Y := by
  intro hW hInj f hf ⟨n1, hn1, hT⟩
  refine divisionFromRestrictions_holds Y f hf ⟨n1, hn1, fun n hn => ?_⟩
  have hn0 : L.n0 ≤ n := hn1.trans hn
  exact hInj hW n hn0 _ (Y.levelRestriction_mem₂ n hn0 f (hf _ (Y.rho_mem n))) (hT n hn)

theorem tay_mono0 (Y : leafFunctionData S L) (hT : taylorExpansionRingHom S L Y)
    (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) (f : S.PS) :
    taylorExpansionAtChar S χ (S.mono 0 f) = f := by
  rw [(hT χ hχ).2.2.1, AddChar.map_zero_eq_one, aedeca_lin_zero, aedeca_expLin_zero, map_one,
    one_mul, one_mul]

def taylorRestrictionRingHom (Y : leafFunctionData S L) (hT : taylorExpansionRingHom S L Y) (n : ℕ) (hn : L.n0 ≤ n)
    (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) :
    tateAlgebraEqualRadius Cp S.g (Y.rho n) →+* S.PS :=
  RingHom.mk'
    { toFun := fun x => taylorExpansionAtChar S χ (Y.jt n x)
      map_one' := by
        change taylorExpansionAtChar S χ (Y.jt n 1) = 1
        rw [← map_one (C (σ := Fin S.g) (R := Cp)), Y.jt_C n hn, tay_mono0 Y hT χ hχ, map_one]
      map_mul' := fun x y => by
        change taylorExpansionAtChar S χ (Y.jt n (x.1 * y.1)) = _
        rw [Y.jt_mul n hn _ x.2 _ y.2, (hT χ hχ).2.1] }
    (fun x y => by
      change taylorExpansionAtChar S χ (Y.jt n (x.1 + y.1)) = _
      rw [Y.jt_add n hn _ x.2 _ y.2, (hT χ hχ).1]
      rfl)

theorem taylorRestrictionRingHom_apply (Y : leafFunctionData S L) (hT : taylorExpansionRingHom S L Y) (n : ℕ) (hn : L.n0 ≤ n)
    (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) (x : tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    taylorRestrictionRingHom Y hT n hn χ hχ x = taylorExpansionAtChar S χ (Y.jt n x) := rfl

def matrixLiftToSubring {A : Type*} [Ring A] (Rs : Subring A) {m : ℕ} (M : Matrix (Fin m) (Fin m) A)
    (h : ∀ i j, M i j ∈ Rs) : Matrix (Fin m) (Fin m) Rs :=
  fun i j => ⟨M i j, h i j⟩

theorem matrixLiftToSubring_map {A : Type*} [Ring A] (Rs : Subring A) {m : ℕ} (M : Matrix (Fin m) (Fin m) A)
    (h : ∀ i j, M i j ∈ Rs) : (matrixLiftToSubring Rs M h).map Rs.subtype = M := by
  ext i j
  rfl

theorem matrix_map_subtype_entry_mem {A : Type*} [Ring A] (Rs : Subring A) {m : ℕ} (M : Matrix (Fin m) (Fin m) Rs)
    (i j : Fin m) : M.map Rs.subtype i j ∈ Rs := (M i j).2

end

end AbsoluteGrothendieck.SenModuleBundle.Div
