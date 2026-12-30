import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.BinomialExpansion
import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.MeanCutExchange
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegInsertion
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.A6Poly

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

lemma tame_S (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {nB : ℕ} {a : B.P → ℂ} (ha : Tame W c i nB a) :
    ∀ p, pl p ∈ W.S → a p = 0 := by
  obtain ⟨m, s, d, u, J, -, hk, rfl⟩ := ha
  intro p hp
  refine Finset.sum_eq_zero fun k _ => ?_
  have hd : d k p = 0 := by
    rcases (hk k).2.2.2 with h | h | ⟨π, -, h⟩
    · rw [h]; simp [TowerWithFamilies.φ, off, hp]
    · rw [h]; simp [st, TowerWithFamilies.φ, off, ((hM B.toPlaces hB).1 p).2.2.1, hp]
    · rw [h]; simp [TowerWithFamilies.dat, off, hp]
  split_ifs <;> simp [sh, hd]

lemma tame_part {nB : ℕ} {a : B.P → ℂ} (ha : Tame W c i nB a) (lo hi : ℝ) : Tame W c i nB (part lo hi a) := by
  obtain ⟨m, s, d, u, J, hm, hk, rfl⟩ := ha
  refine ⟨m, s, d, u, fun k => J k ∩ Set.Ioc lo hi, hm, fun k => ⟨(hk k).1, (hk k).2.1,
    (hk k).2.2.1.inter Set.ordConnected_Ioc, (hk k).2.2.2⟩, ?_⟩
  funext p
  simp only [part, Set.mem_inter_iff, Set.mem_Ioc]
  by_cases h : lo < nm p ∧ (nm p : ℝ) ≤ hi
  · rw [if_pos h]; refine Finset.sum_congr rfl fun k _ => ?_; simp [h]
  · rw [if_neg h]; refine (Finset.sum_eq_zero fun k _ => ?_).symm
    rw [if_neg]; tauto

lemma part_fin (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (lo hi : ℝ) (a : B.P → ℂ) :
    (Function.support (part lo hi a)).Finite :=
  ((hM B.toPlaces hB).2.1 hi).1.subset fun p hp => by
    simp only [Function.mem_support, part, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    exact hp.1.2

lemma part_le (lo hi : ℝ) (a : B.P → ℂ) (p : B.P) : ‖part lo hi a p‖ ≤ ‖a p‖ := by
  simp only [part]; split_ifs
  · rfl
  · simp

lemma part_ne {lo hi : ℝ} {a : B.P → ℂ} {p : B.P} (h : part lo hi a p ≠ 0) : lo < nm p ∧ (nm p : ℝ) ≤ hi := by
  simp only [part, ne_eq, ite_eq_right_iff, Classical.not_imp] at h; exact h.1

lemma sh_norm (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) := by
  simp only [sh, norm_mul, Complex.norm_natCast_cpow_of_pos (ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hM hB p)]
  simp

lemma sh_le (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) {u : ℂ} (hu : 0 ≤ u.re) (p : B.P) :
    ‖sh a u p‖ ≤ ‖a p‖ := by
  rw [sh_norm hM hB]
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hM hB p
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))

lemma sh_ne {a : B.P → ℂ} {u : ℂ} {p : B.P} (h : sh a u p ≠ 0) : a p ≠ 0 := by
  intro h0; apply h; simp [sh, h0]

lemma sh_fin {a : B.P → ℂ} (ha : (Function.support a).Finite) (u : ℂ) : (Function.support (sh a u)).Finite :=
  ha.subset fun p hp => sh_ne hp

lemma lf_mem_lenK (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {b : B.P → ℂ} {L : ℝ} (hfin : (Function.support b).Finite)
    (hS : ∀ p, pl p ∈ W.S → b p = 0) (hL : ∀ p, b p ≠ 0 → (nm p : ℝ) ≤ L) :
    (fun g => AuxiliaryFactorMean.lf W i b g) ∈ W.LenK i L := by
  have e : (fun g => AuxiliaryFactorMean.lf W i b g) = ArtinGaloisProofs.A6Wick.lf W i b := rfl
  rw [e, ArtinGaloisProofs.A6Wick.lf_eq_sum W i hfin]
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
  have hp' : b p ≠ 0 := by simpa using hp
  exact compactLengthSpace_monotone W i (hL p hp') (ArtinGaloisProofs.A6Wick.x_mem W i p fun h => hp' (hS p h))

lemma list_prod_mem_lenK (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {α : Type} (F : α → W.K → ℂ) {L : ℝ} (hL : 1 ≤ L) :
    ∀ l : List α, (∀ a ∈ l, F a ∈ W.LenK i L) → (fun x => (l.map fun a => F a x).prod) ∈ W.LenK i (L ^ l.length)
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]; exact ArtinGaloisProofs.A6Wick.one_mem W i
  | a :: l, h => by
    have h1 := list_prod_mem_lenK hM hB F hL l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := mul_mem_compactLengthSpace W hM hB i (h a List.mem_cons_self) h1
    rw [List.length_cons, pow_succ, mul_comm]
    convert h2 using 1
    funext x; simp [List.map_cons, List.prod_cons]

lemma pow_mem (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {f : W.K → ℂ} {L : ℝ} (hf : f ∈ W.LenK i L) :
    ∀ n : ℕ, f ^ n ∈ W.LenK i (L ^ n)
  | 0 => by simp only [pow_zero]; exact ArtinGaloisProofs.A6Wick.one_mem W i
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_mem_compactLengthSpace W hM hB i (pow_mem hM hB hf n) hf

end ArtinGaloisProofs.LegInsertion
