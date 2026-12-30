import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.ConjugateDistinct
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm

set_option autoImplicit false
noncomputable section
open scoped Classical Kronecker Matrix
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
namespace ArtinGaloisProofs.HodgeTateWeightRelation
variable {p : ℕ} [Fact p.Prime]

def ch (e : Γ p → (PadicAlgClosure p)ˣ) : LocalGaloisMatrixFunction p 1 := PadicHodge.dgL fun _ : Fin 1 => e

theorem character_val_eq (e : Γ p → (PadicAlgClosure p)ˣ) (g : Γ p) (i j : Fin 1) : (ch e g).val i j = e g := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [ch, PadicHodge.dgL]

theorem norm_one_of {x : Ql p} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  apply le_antisymm
  · calc ‖x‖ = ‖(x - 1) + 1‖ := by ring_nf
      _ ≤ max ‖x - 1‖ ‖(1 : Ql p)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := by rw [norm_one]; exact max_le h.le le_rfl
  · by_contra hc
    push Not at hc
    have : ‖(1 : Ql p)‖ ≤ max ‖1 - x‖ ‖x‖ := by
      calc ‖(1 : Ql p)‖ = ‖(1 - x) + x‖ := by ring_nf
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_one, norm_sub_rev] at this
    exact absurd this (not_le.2 (max_lt h hc))

theorem near_mul {x y : Ql p} {r : ℝ} (hr : r ≤ 1) (hx : ‖x - 1‖ < r) (hy : ‖y - 1‖ < r) : ‖x * y - 1‖ < r := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rw [norm_mul, norm_one_of (lt_of_lt_of_le hx hr), one_mul]; exact hy

theorem hasHodgeTate_unique {n : ℕ} {H : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p n} {γ : Γ p} {M M' : Multiset ℤ}
    (h : HasHodgeTateWeightMultiset H ρ γ M) (h' : HasHodgeTateWeightMultiset H ρ γ M') : M = M' :=
  Multiset.ext.2 fun i => (h i).trans (h' i).symm

theorem deRham_hasHodgeTate_character_mul {H : Subgroup (Γ p)} {a b : Γ p → (PadicAlgClosure p)ˣ} {x y : ℤ}
    (hA : IsDeRhamLocalRep H (ch a) ∧ HasHodgeTateWeightMultiset H (ch a) 1 {x}) (hB : IsDeRhamLocalRep H (ch b) ∧ HasHodgeTateWeightMultiset H (ch b) 1 {y}) :
    IsDeRhamLocalRep H (ch (a * b)) ∧ HasHodgeTateWeightMultiset H (ch (a * b)) 1 {x + y} := by
  have C := ctx p
  have hτ : ∀ g ∈ H, (ch (a * b) g).val =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((ch a g).val ⊗ₖ (ch b g).val) := by
    intro g _
    ext i j
    fin_cases i; fin_cases j
    simp [character_val_eq, Matrix.kroneckerMap_apply]
  obtain ⟨-, d, t⟩ := C.law.tens 1 1 H (ch a) (ch b) (ch (a * b)) hτ
  refine ⟨d hA.1 hB.1, ?_⟩
  have := (t (C.law.hodgeTateOfDeRham _ _ _ hA.1) (C.law.hodgeTateOfDeRham _ _ _ hB.1)).2 1 _ _ hA.2 hB.2
  simp only [Multiset.singleton_bind, Multiset.map_singleton] at this
  exact this

theorem core {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) {e1 e2 e3 e4 : Γ p → (PadicAlgClosure p)ˣ} {w1 w2 w3 w4 : ℤ}
    (h1 : IsDeRhamLocalRep H (ch e1) ∧ HasHodgeTateWeightMultiset H (ch e1) 1 {w1}) (h2 : IsDeRhamLocalRep H (ch e2) ∧ HasHodgeTateWeightMultiset H (ch e2) 1 {w2})
    (h3 : IsDeRhamLocalRep H (ch e3) ∧ HasHodgeTateWeightMultiset H (ch e3) 1 {w3}) (h4 : IsDeRhamLocalRep H (ch e4) ∧ HasHodgeTateWeightMultiset H (ch e4) 1 {w4})
    (n : ∀ γ ∈ H, ‖(e1 γ : Ql p) - 1‖ < (p : ℝ)⁻¹ ∧ ‖(e2 γ : Ql p) - 1‖ < (p : ℝ)⁻¹ ∧
      ‖(e3 γ : Ql p) - 1‖ < (p : ℝ)⁻¹ ∧ ‖(e4 γ : Ql p) - 1‖ < (p : ℝ)⁻¹)
    (hl : ∀ γ ∈ H, ArtinSoluble.P.padicLogarithm (e1 γ : Ql p) + ArtinSoluble.P.padicLogarithm (e2 γ : Ql p) =
      ArtinSoluble.P.padicLogarithm (e3 γ : Ql p) + ArtinSoluble.P.padicLogarithm (e4 γ : Ql p)) :
    w1 + w2 = w3 + w4 := by
  have C := ctx p
  have T1 := deRham_hasHodgeTate_character_mul h1 h2
  have T2 := deRham_hasHodgeTate_character_mul h3 h4
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hp0 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have lg : ∀ {x : Ql p}, ‖x - 1‖ < (p : ℝ)⁻¹ → ArtinSoluble.L.HasLog p x := fun h =>
    ArtinSoluble.L.HasLog.of_norm p (norm_one_of (h.trans hp0))
  have eq : ∀ g ∈ H, ch (e1 * e2) g = ch (e3 * e4) g := by
    intro g hg
    obtain ⟨a1, a2, a3, a4⟩ := n g hg
    have v : ((e1 * e2) g : Ql p) = ((e3 * e4) g : Ql p) := by
      simp only [Pi.mul_apply, Units.val_mul]
      refine ArtinSoluble.L.HasLog.eq_of_padicLog_eq (near_mul hp1 a1 a2) (near_mul hp1 a3 a4) ?_
      rw [(lg a1).padicLog_mul (lg a2), (lg a3).padicLog_mul (lg a4)]
      exact hl g hg
    refine Units.ext ?_
    ext i j
    rw [character_val_eq, character_val_eq, v]
  obtain ⟨-, -, -, d, -⟩ := C.law.res 1 H H (ch (e1 * e2)) (ch (e3 * e4)) 1 1 o (fun g hg => by simpa using hg)
    (fun g hg => by simpa using (eq g hg).symm)
  have t1 : PadicHodge.HasHT H (ch (e1 * e2)) (1 * 1) {w1 + w2} := by rw [mul_one]; exact T1.2
  have t := ((d (C.law.hodgeTateOfDeRham _ _ _ T1.1)).2 1 {w1 + w2}).1 t1
  exact Multiset.singleton_inj.1 (hasHodgeTate_unique t T2.2)

end ArtinGaloisProofs.HodgeTateWeightRelation
