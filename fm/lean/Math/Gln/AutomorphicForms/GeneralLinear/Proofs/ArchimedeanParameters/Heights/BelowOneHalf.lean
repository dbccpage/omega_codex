import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Heights.Sorting

open Filter Complex
open scoped Topology Classical ComplexConjugate

namespace GeneralLinearForms.Proofs₂.ParameterHeights
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.Sorting₂

def HeightsBelowHalf (X : Multiset CharacterEntry) : Prop := ∀ x ∈ X, |x.2.re| < 1 / 2
def IsPairwiseUnrelated (X : Multiset CharacterEntry) : Prop := ∀ x ∈ X, ∀ y ∈ X, ¬ IsLinkedBelow ℂ x y

theorem nlt (x y : CharacterEntry) (h : -1 < (x.2 - y.2).re) : ¬ IsLinkedBelow ℂ x y := by
  rw [lt_iff]
  rintro ⟨m, hm⟩
  have := congrArg Complex.re hm
  have e1 : (((x.1 - y.1).natAbs : ℂ) / 2).re = ((x.1 - y.1).natAbs : ℝ) / 2 := by
    rw [show (((x.1 - y.1).natAbs : ℂ) / 2) = ((((x.1 - y.1).natAbs : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re, e1] at this
  have h1 : (0 : ℝ) ≤ ((x.1 - y.1).natAbs : ℝ) / 2 := by positivity
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem HeightsBelowHalf.nl {X : Multiset CharacterEntry} (h : HeightsBelowHalf X) : IsPairwiseUnrelated X := by
  intro x hx y hy
  refine nlt x y ?_
  have h1 := abs_lt.1 (h x hx)
  have h2 := abs_lt.1 (h y hy)
  rw [Complex.sub_re]; linarith [h1.1, h2.2]

theorem isPairwiseUnrelated_singleton (x : CharacterEntry) : IsPairwiseUnrelated {x} := by
  intro a ha b hb
  rw [Multiset.mem_singleton] at ha hb
  subst ha; subst hb
  exact nlt _ _ (by simp)

theorem unq (hunl : UnlinkedRearrangementUnique) (X Y : Multiset CharacterEntry) (hA : X.map (rA ℂ) = Y.map (rA ℂ)) (hB : X.map (rB ℂ) = Y.map (rB ℂ))
    (hX : IsPairwiseUnrelated X) (hY : IsPairwiseUnrelated Y) : X = Y :=
  hunl Y.toList X Y ⟨by rw [Multiset.coe_toList]; exact hA, by rw [Multiset.coe_toList]; exact hB, hX⟩
    ⟨by rw [Multiset.coe_toList], by rw [Multiset.coe_toList], hY⟩

theorem rA_real_eq_snd₂ : rA ℝ = Prod.snd := by
  funext x; unfold rA dd; rw [Module.finrank_self]; simp

theorem pR_eq_map_rA (X : Multiset CharacterEntry) : pR X = X.map (rA ℂ) := by
  unfold pR; exact Multiset.map_congr rfl fun x _ => by rw [rA_eq_snd_add_half_fst]; ring

theorem rA_multiset_sum (X : Multiset CharacterEntry) : rA ℂ X.sum = (X.map (rA ℂ)).sum := by
  induction X using Multiset.induction with
  | empty => simp [rA_eq_snd_add_half_fst]
  | cons a s ih => rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]; simp only [rA_eq_snd_add_half_fst, Prod.snd_add, Prod.fst_add]; push_cast; ring
theorem rB_multiset_sum (X : Multiset CharacterEntry) : rB ℂ X.sum = (X.map (rB ℂ)).sum := by
  induction X using Multiset.induction with
  | empty => simp [rB_eq_snd_sub_half_fst]
  | cons a s ih => rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]; simp only [rB_eq_snd_sub_half_fst, Prod.snd_add, Prod.fst_add]; push_cast; ring

theorem neg_A (X : Multiset CharacterEntry) : (X.map fun x => -x).map (rA ℂ) = (X.map (rA ℂ)).map fun z => -z := by
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp, rA_eq_snd_add_half_fst, Prod.snd_neg, Prod.fst_neg]; push_cast; ring
theorem neg_B (X : Multiset CharacterEntry) : (X.map fun x => -x).map (rB ℂ) = (X.map (rB ℂ)).map fun z => -z := by
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp, rB_eq_snd_sub_half_fst, Prod.snd_neg, Prod.fst_neg]; push_cast; ring
theorem neg_ht {X : Multiset CharacterEntry} (h : HeightsBelowHalf X) : HeightsBelowHalf (X.map fun x => -x) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  simpa using h y hy

theorem map_neg_fst_map_rA (X : Multiset CharacterEntry) : (X.map fun x => ((-x.1, x.2) : CharacterEntry)).map (rA ℂ) = X.map (rB ℂ) := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp, rA_eq_snd_add_half_fst, rB_eq_snd_sub_half_fst]; push_cast; ring
theorem map_neg_fst_map_rB (X : Multiset CharacterEntry) : (X.map fun x => ((-x.1, x.2) : CharacterEntry)).map (rB ℂ) = X.map (rA ℂ) := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp, rA_eq_snd_add_half_fst, rB_eq_snd_sub_half_fst]; push_cast; ring
theorem Ht_map_neg_fst {X : Multiset CharacterEntry} (h : HeightsBelowHalf X) : HeightsBelowHalf (X.map fun x => ((-x.1, x.2) : CharacterEntry)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  exact h y hy

theorem multiset_map_finset_sum₁₇ {ι α β : Type} (s : Finset ι) (m : ι → Multiset α) (g : α → β) : (∑ i ∈ s, m i).map g = ∑ i ∈ s, (m i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) m s

theorem no_iso {R : Type} [Ring R] (e : R ≃+* ℝ) (e' : R ≃+* ℂ) : False := by
  have h : (e (e'.symm I)) * (e (e'.symm I)) = -1 := by
    rw [← map_mul, ← map_mul, I_mul_I, map_neg, map_neg, map_one, map_one]
  nlinarith [mul_self_nonneg (e (e'.symm I))]

end GeneralLinearForms.Proofs₂.ParameterHeights
