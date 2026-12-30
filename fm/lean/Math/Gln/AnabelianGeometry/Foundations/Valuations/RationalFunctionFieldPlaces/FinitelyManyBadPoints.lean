import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SeparablePolynomial
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.ConjugatePlaces
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ChebotarevStepStatement

noncomputable section

namespace PadicSections
namespace G
namespace ExceptionalPlacesFinite₂

open Polynomial HE LineArithmeticStep ConstantResidueUnique PolynomialResidueEval FixedOfSplitRoots SeparableGeneratorBezout

variable (p : ℕ) [Fact p.Prime]

def Good {n : ℕ} (d : Fin n → SeparablePolynomialData p) (α : RatFuncZModClosure p) : Prop :=
  ∀ i, aeval α (d i).D ≠ 0 ∧ RootsIn p (d i).F α

theorem frob_alg : (frobenius (RatFuncZModClosure p) p).comp (algebraMap (ZMod p) (RatFuncZModClosure p)) =
    algebraMap (ZMod p) (RatFuncZModClosure p) := RingHom.ext_zmod _ _

theorem aeval_frob (α : RatFuncZModClosure p) (g : Polynomial (ZMod p)) :
    aeval (α ^ p) g = (aeval α g) ^ p := by
  rw [← frobenius_def, ← frobenius_def, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.hom_eval₂, frob_alg]

theorem ev_frob (α : RatFuncZModClosure p) :
    (frobenius (RatFuncZModClosure p) p).comp (aeval α : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).toRingHom =
      (aeval (α ^ p) : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).toRingHom := by
  ext q
  · simp [frobenius_def, ← map_pow, ZMod.pow_card]
  · simp [frobenius_def]

theorem good_frob {n : ℕ} (d : Fin n → SeparablePolynomialData p) {α : RatFuncZModClosure p} (h : Good p d α) :
    Good p d (α ^ p) := by
  intro i
  obtain ⟨hD, hR⟩ := h i
  refine ⟨?_, ?_⟩
  · rw [aeval_frob]; exact pow_ne_zero _ hD
  · intro t ht he
    obtain ⟨M, hM, htM⟩ := id ht
    set u := t ^ (p ^ (M - 1)) with hu
    have huk : u ∈ kF p := (kF p).pow_mem ht _
    have hup : u ^ p = t := by
      rw [hu, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hM, htM]
    have h0 : frobenius (RatFuncZModClosure p) p
        (((d i).F.map (aeval α : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).toRingHom).eval u) = 0 := by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, ev_frob, frobenius_def, hup,
        ← Polynomial.eval_map]
      exact he
    have h1 := (frobenius (RatFuncZModClosure p) p).injective (h0.trans (map_zero _).symm)
    obtain ⟨g, hg⟩ := hR u huk h1
    exact ⟨g, by rw [← hup, hg, aeval_frob]⟩

theorem good_frob_pow {n : ℕ} (d : Fin n → SeparablePolynomialData p) {α : RatFuncZModClosure p} (h : Good p d α) (k : ℕ) :
    Good p d (α ^ (p ^ k)) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ, pow_mul]; exact good_frob p d ih

theorem splitOff_of {n : ℕ} (d : Fin n → SeparablePolynomialData p) (N : Subgroup (RatFuncZModGaloisGroup p))
    (hdN : ∀ c : RatFuncZModGaloisGroup p, (∀ i, ∀ ρ ∈ (d i).R, c ρ = ρ) → c ∈ N)
    (Si : Set (ValuationSubring (RatFunc (ZMod p)))) {a : RatFuncZModClosure p} (hak : a ∈ kF p)
    (hg : Good p d a)
    (hSi : ∀ k, ∀ W : ValuationSubring (RatFuncZModClosure p), W.valuation (cX p - a ^ (p ^ k)) < 1 →
      W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) ∉ Si)
    (f D : ℕ) : ChebotarevFiniteFieldSplit.SplitOff p N Si (p ^ f) D a := by
  intro i _ W hW
  rw [← pow_mul] at hW
  refine ⟨hSi _ W hW, ?_⟩
  rw [DecompositionGroupsClosure, Subgroup.closure_le]
  rintro c ⟨W', hW', hc⟩
  obtain ⟨m, hm, ham⟩ := id hak
  obtain ⟨j, -, hj⟩ := FrobeniusConjugatePoints.conj_close p a hak m hm ham W W' hW'.symm (f * i) hW
  have hpk : a ^ (p ^ j) ∈ kF p := (kF p).pow_mem hak _
  have hgj := good_frob_pow p d hg j
  apply hdN c
  intro i' ρ hρ
  exact fix_of_split p W' hpk hj (d i').F (d i').monic (d i').R (d i').split (d i').A (d i').B
    (d i').D (d i').bez (hgj i').1 (hgj i').2 hρ c hc

theorem finite_points_over_valuationSubring (w : ValuationSubring (RatFunc (ZMod p))) :
    {a : RatFuncZModClosure p | a ∈ kF p ∧ ∃ k, ∃ W : ValuationSubring (RatFuncZModClosure p),
      W.valuation (cX p - a ^ (p ^ k)) < 1 ∧
      W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) = w}.Finite := by
  classical
  by_cases hne : {a : RatFuncZModClosure p | a ∈ kF p ∧ ∃ k, ∃ W : ValuationSubring (RatFuncZModClosure p),
      W.valuation (cX p - a ^ (p ^ k)) < 1 ∧
      W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) = w}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.finite_empty
  obtain ⟨a₀, ha₀k, k₀, W₀, hW₀, hc₀⟩ := hne
  obtain ⟨m₀, hm₀, ham₀⟩ := id ha₀k
  refine (Set.Finite.image (fun j => a₀ ^ (p ^ j)) (Set.finite_lt_nat m₀)).subset ?_
  rintro a ⟨hak, k, W, hW, hc⟩
  obtain ⟨j, -, hj⟩ := FrobeniusConjugatePoints.conj_close p a₀ ha₀k m₀ hm₀ ham₀ W₀ W (hc₀.trans hc.symm) k₀ hW₀
  have he : a ^ (p ^ k) = a₀ ^ (p ^ j) :=
    ConstantResidueUnique.residue_unique p W ((kF p).pow_mem hak _) ((kF p).pow_mem ha₀k _) hW hj
  obtain ⟨m, hm, ham⟩ := id hak
  have hmk : k ≤ m * k := Nat.le_mul_of_pos_left k (by omega)
  have h1 : a = a₀ ^ (p ^ (j + (m * k - k))) := by
    calc a = a ^ (p ^ (m * k)) := (FrobeniusPeriodicSubfield.iter p ham k).symm
      _ = (a ^ (p ^ k)) ^ (p ^ (m * k - k)) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hmk]
      _ = a₀ ^ (p ^ (j + (m * k - k))) := by rw [he, ← pow_mul, ← pow_add]
  refine ⟨(j + (m * k - k)) % m₀, Nat.mod_lt _ (by omega), ?_⟩
  show a₀ ^ (p ^ ((j + (m * k - k)) % m₀)) = a
  rw [h1, ← FrobeniusConjugatePoints.pow_mod p a₀ m₀ ham₀]

theorem finite_points_over_finite_set (Si : Set (ValuationSubring (RatFunc (ZMod p)))) (hSi : Si.Finite) :
    {a : RatFuncZModClosure p | a ∈ kF p ∧ ∃ k, ∃ W : ValuationSubring (RatFuncZModClosure p),
      W.valuation (cX p - a ^ (p ^ k)) < 1 ∧
      W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) ∈ Si}.Finite := by
  refine (hSi.biUnion fun w _ => finite_points_over_valuationSubring p w).subset ?_
  rintro a ⟨hak, k, W, hW, hc⟩
  exact Set.mem_biUnion hc ⟨hak, k, W, hW, rfl⟩

end ExceptionalPlacesFinite₂
end G
end PadicSections
