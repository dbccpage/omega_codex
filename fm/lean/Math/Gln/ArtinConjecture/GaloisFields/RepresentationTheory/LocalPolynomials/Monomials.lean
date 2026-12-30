import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactnessAndTorus
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LocalPolynomialMean
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

instance cptI (n : ℕ) (sp : Prop) : CompactSpace (grp n sp) := ArtinGaloisProofs.A6Grp.cpt n sp
instance bsI (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

theorem openPos {n : ℕ} {sp : Prop} (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] (h : μ.IsMulLeftInvariant) :
    μ.IsOpenPosMeasure :=
  isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp)

theorem cont_val (n : ℕ) (sp : Prop) : Continuous fun g : grp n sp => g.val.val :=
  continuous_subtype_val.comp continuous_subtype_val

theorem continuous_PLX (n : ℕ) (sp : Prop) (ζ : ℂ) (s : PlaceSide sp) (m : ℕ+) : Continuous (LocalSideVariable n sp ζ s m) := by
  have h1 := cont_val n sp
  have h2 : Continuous fun g : grp n sp => ((ζ • g.val.val) ^ (m : ℕ)).trace :=
    Continuous.matrix_trace ((h1.const_smul ζ).pow _)
  have h3 : Continuous fun g : grp n sp => (g.val.val ^ (m : ℕ)).trace := Continuous.matrix_trace (h1.pow _)
  unfold LocalSideVariable
  refine Continuous.div_const (Continuous.sub ?_ continuous_const) _
  by_cases hsp : sp
  · by_cases hs : s.1 = true
    · simp only [hsp, hs, if_true]; exact Complex.continuous_conj.comp h2
    · simp only [hsp, hs, if_true, if_false, Bool.false_eq_true]; exact h2
  · simp only [hsp, if_false]; exact h3

theorem cont_lmono (n : ℕ) (sp : Prop) (ζ : ℂ) (ν : PlaceSide sp × ℕ+ →₀ ℕ) : Continuous (localMonomial n sp ζ ν) := by
  unfold localMonomial
  show Continuous fun g => ∏ a ∈ ν.support, LocalSideVariable n sp ζ a.1 a.2 g ^ ν a
  exact continuous_finsetProd _ fun a _ => (continuous_PLX n sp ζ a.1 a.2).pow _

def mono (n : ℕ) (sp : Prop) (ζ : ℂ) (ν : PlaceSide sp × ℕ+ →₀ ℕ) : C(grp n sp, ℂ) := ⟨localMonomial n sp ζ ν, cont_lmono n sp ζ ν⟩

theorem term_le {sp : Prop} (ν : PlaceSide sp × ℕ+ →₀ ℕ) (x : PlaceSide sp × ℕ+) : (x.2 : ℕ) * ν x ≤ localWeightedDegree ν := by
  unfold localWeightedDegree Finsupp.sum
  by_cases hx : x ∈ ν.support
  · exact Finset.single_le_sum (f := fun sk => (sk.2 : ℕ) * ν sk) (fun _ _ => Nat.zero_le _) hx
  · rw [Finsupp.notMem_support_iff.1 hx, mul_zero]; exact Nat.zero_le _

theorem finite_nu (sp : Prop) (e : ℕ) : {ν : PlaceSide sp × ℕ+ →₀ ℕ | localWeightedDegree ν ≤ e}.Finite := by
  let X : Finset (PlaceSide sp × ℕ+) := Finset.univ ×ˢ (Finset.range e).image (fun k => (⟨k + 1, k.succ_pos⟩ : ℕ+))
  let ν₀ : PlaceSide sp × ℕ+ →₀ ℕ := ∑ x ∈ X, Finsupp.single x e
  refine (Set.finite_Iic ν₀).subset fun ν hν => ?_
  simp only [Set.mem_ofPred_eq] at hν
  show ν ≤ ν₀
  intro x
  have hx := term_le ν x
  have hpos : 1 ≤ (x.2 : ℕ) := x.2.pos
  by_cases h0 : ν x = 0
  · rw [h0]; exact Nat.zero_le _
  · have hxX : x ∈ X := by
      refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨(x.2 : ℕ) - 1, ?_, ?_⟩⟩
      · rw [Finset.mem_range]
        have : (x.2 : ℕ) * 1 ≤ (x.2 : ℕ) * ν x := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 h0)
        omega
      · apply PNat.eq; simp only [PNat.mk_coe]; omega
    have hv : ν₀ x = e := by
      simp only [ν₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_ite_eq' X x (fun _ => e), if_pos hxX]
    rw [hv]
    have : 1 * ν x ≤ (x.2 : ℕ) * ν x := Nat.mul_le_mul_right _ hpos
    omega

def BoundedDegreeMonomials (n : ℕ) (sp : Prop) (ζ : ℂ) (e : ℕ) : Set C(grp n sp, ℂ) := mono n sp ζ '' {ν | localWeightedDegree ν ≤ e}

theorem finite_Smon (n : ℕ) (sp : Prop) (ζ : ℂ) (e : ℕ) : (BoundedDegreeMonomials n sp ζ e).Finite := (finite_nu sp e).image _

theorem Smon_subset_of_le (n : ℕ) (sp : Prop) (ζ : ℂ) {e e' : ℕ} (h : e ≤ e') : BoundedDegreeMonomials n sp ζ e ⊆ BoundedDegreeMonomials n sp ζ e' :=
  Set.image_mono fun _ hν => le_trans hν h

theorem locPoly_iff (n : ℕ) (sp : Prop) (ζ : ℂ) (e : ℕ) (h : grp n sp → ℂ) :
    h ∈ LocPoly n sp ζ e ↔ ∃ f ∈ Submodule.span ℂ (BoundedDegreeMonomials n sp ζ e), ⇑f = h := by
  have hS : {h | ∃ ν : PlaceSide sp × ℕ+ →₀ ℕ, localWeightedDegree ν ≤ e ∧ h = localMonomial n sp ζ ν} =
      ContinuousMap.coeFnLinearMap ℂ '' BoundedDegreeMonomials n sp ζ e := by
    ext h; constructor
    · rintro ⟨ν, hν, rfl⟩; exact ⟨mono n sp ζ ν, ⟨ν, hν, rfl⟩, rfl⟩
    · rintro ⟨f, ⟨ν, hν, rfl⟩, rfl⟩; exact ⟨ν, hν, rfl⟩
  unfold LocPoly
  rw [hS, Submodule.span_image]
  simp only [Submodule.mem_map]
  rfl

theorem lmono_zero (n : ℕ) (sp : Prop) (ζ : ℂ) : localMonomial n sp ζ 0 = fun _ => 1 := by
  funext g; simp [localMonomial]

theorem eq_zero_of_wdeg_le_zero {sp : Prop} (ν : PlaceSide sp × ℕ+ →₀ ℕ) (h : localWeightedDegree ν ≤ 0) : ν = 0 := by
  ext x
  have hx := term_le ν x
  have hpos : 1 ≤ (x.2 : ℕ) := x.2.pos
  have : 1 * ν x ≤ (x.2 : ℕ) * ν x := Nat.mul_le_mul_right _ hpos
  simp only [Finsupp.coe_zero, Pi.zero_apply]; omega

theorem Smon_zero_subset_singleton_one (n : ℕ) (sp : Prop) (ζ : ℂ) : BoundedDegreeMonomials n sp ζ 0 ⊆ {1} := by
  rintro f ⟨ν, hν, rfl⟩
  rw [eq_zero_of_wdeg_le_zero ν hν]
  ext g; simp [mono, lmono_zero]

theorem one_mem (n : ℕ) (sp : Prop) (ζ : ℂ) : (1 : C(grp n sp, ℂ)) ∈ BoundedDegreeMonomials n sp ζ 0 :=
  ⟨0, by simp [localWeightedDegree], by ext g; simp [mono, lmono_zero]⟩

end ArtinGaloisProofs.a12_l7n_triv7
