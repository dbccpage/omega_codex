import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CrystallineInclusion
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.FrobeniusInvariantPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
noncomputable section
namespace ArtinAllFieldsProofs.ConjugateCharacterPeriod
open PadicHodge PadicHodge.W ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
abbrev K : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}

variable (p) in
abbrev H : Subgroup (Γ p) := (K p).fixingSubgroup

variable (p) in
theorem exists_root : ∃ ξ : Qp p, IsPrimitiveRoot ξ (p ^ 2 - 1) := by
  have q1 := Nat.one_lt_pow (n := 2) (by omega) hp.1.one_lt
  have n0 : NeZero (p ^ 2 - 1) := ⟨by omega⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ 2 - 1)

variable {ξ : Qp p} (hξ : IsPrimitiveRoot ξ (p ^ 2 - 1))
include hξ

theorem root_pow : ξ ^ p ^ 2 = ξ := by
  have q1 := Nat.one_lt_pow (n := 2) (by omega) hp.1.one_lt
  rw [show p ^ 2 = (p ^ 2 - 1) + 1 by omega, pow_succ, hξ.1, one_mul]

theorem root_ne : ξ ^ p ≠ ξ := fun e => by
  have h2 := hp.1.two_le
  have : p ^ 2 = p * p := sq p
  have l : p - 1 < p ^ 2 - 1 := by rw [this]; have : 2 * p ≤ p * p := Nat.mul_le_mul_right p h2; omega
  refine hξ.pow_ne_one_of_pos_of_lt (by omega) l ?_
  have n0 : ξ ≠ 0 := hξ.ne_zero (by omega)
  apply mul_right_cancel₀ n0
  rw [one_mul, ← pow_succ, show p - 1 + 1 = p by omega, e]

theorem mem_K : ξ ∈ K p := IntermediateField.subset_adjoin _ _ hξ.1

theorem mem_H {g : Γ p} : g ∈ H p ↔ g ξ = ξ := by
  rw [H, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h ξ (mem_K hξ), fun h x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    have n0 : NeZero (p ^ 2 - 1) := ⟨by have := Nat.one_lt_pow (n := 2) (by omega) hp.1.one_lt; omega⟩
    obtain ⟨i, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one hx
    rw [map_pow, h]
  | algebraMap x => exact g.commutes x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

theorem exists_teichmuller_element_bcris : ∃ b : Bcris p, φB b = b ^ p ∧ φB (φB b) = b ∧ Cris.incl p b = al ξ ∧ ∀ g ∈ H p, σB g b = b := by
  obtain ⟨y, y1, e⟩ := ArtinSoluble.C.Rec.ReciprocityPeriods.fD_digit_eq_teichmuller (f := 2) (by omega) (root_pow hξ)
  have φy : ∀ z : Fl p, φB (cB (aC (tm z))) = cB (aC (tm (z ^ p))) := fun z => by
    rw [φB, extendBcris_acrisToBcris, eA_aC_eq_aC_map, frobenius_teichmuller_ainf₂]
  have i1 : Cris.incl p (cB (aC (tm y))) = al ξ := by
    have L : PeriodModulesAndTowers.PeriodRingRegularity.lam p (aC (tm y)) = _ := PeriodModulesAndTowers.PeriodRingRegularity.lam_cc _
    rw [Cris.incl_acris_image_eq, L]
    exact (congrArg (dD p) e.symm).trans (dD_fD_eq_al ξ)
  refine ⟨cB (aC (tm y)), ?_, ?_, i1, fun g hg => Cris.incl_injective ?_⟩
  · rw [φy]; simp only [tm, map_pow]
  · rw [φy, φy, ← pow_mul, ← sq, y1]
  · rw [Cris.incl_σ, i1, galois_al, (mem_H hξ).1 hg]

theorem conj_root (s : Γ p) : s ξ = ξ ∨ s ξ = ξ ^ p := by
  obtain ⟨b, h1, h2, h3, -⟩ := exists_teichmuller_element_bcris hξ
  have q : ∀ c : Bcris p, φB c = c → ∀ a, Cris.incl p c = al a → s a = a := fun c hc a ha => by
    obtain ⟨r, hr⟩ := exists_qq_eq_of_mem_Be_inter_Fil_zero (show Cris.incl p c ∈ be p from Cris.mem_bcrisFrobeniusInvariants_iff.2 ⟨c, hc, rfl⟩) (ha ▸ (leadingTerm_zero_al a).mem)
    rw [ha, qq_eq_al_algebraMap] at hr
    rw [← al.injective hr, s.commutes]
  have f0 : s (ξ + ξ ^ p) = ξ + ξ ^ p := q (b + φB b) (by rw [map_add, h2, add_comm]) _ (by
    rw [h1, map_add, map_pow, h3, ← map_pow, ← map_add])
  have f1 : s (ξ * ξ ^ p) = ξ * ξ ^ p := q (b * φB b) (by rw [map_mul, h2, mul_comm]) _ (by
    rw [h1, map_mul, map_pow, h3, ← map_pow, ← map_mul])
  rw [map_add, map_pow] at f0
  rw [map_mul, map_pow] at f1
  have : (s ξ - ξ) * (s ξ - ξ ^ p) = 0 := by linear_combination s ξ * f0 - f1
  rcases mul_eq_zero.1 this with h | h
  exacts [.inl (sub_eq_zero.1 h), .inr (sub_eq_zero.1 h)]

omit hξ
theorem conj_mem {g s : Γ p} (hg : g ∈ H p) : s⁻¹ * g * s ∈ H p := by
  obtain ⟨ξ, hξ⟩ := exists_root p
  have k := (mem_H hξ).1 hg
  refine (mem_H hξ).2 ?_
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  rcases conj_root hξ s with h | h
  · rw [h, k, ← h]; simp [h]
    exact s.symm_apply_eq.2 h.symm
  · rw [h, map_pow, k, ← h]; exact s.symm_apply_apply ξ

theorem conj_K {s : Γ p} {x : Qp p} (hx : x ∈ K p) : s x ∈ K p := by
  obtain ⟨ξ, hξ⟩ := exists_root p
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin _ _ (show _ = _ by rw [← map_pow, show x ^ (p ^ 2 - 1) = 1 from hx, map_one])
  | algebraMap x => rw [s.commutes]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | inv x _ a => rw [map_inv₀]; exact inv_mem a
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b

theorem sq_mem {s : Γ p} (hs : s ∉ H p) : s * s ∈ H p := by
  obtain ⟨ξ, hξ⟩ := exists_root p
  refine (mem_H hξ).2 ?_
  have h : s ξ = ξ ^ p := (conj_root hξ s).resolve_left fun h => hs ((mem_H hξ).2 h)
  rw [AlgEquiv.mul_apply, h, map_pow, h, ← pow_mul, ← sq, root_pow hξ]

end ArtinAllFieldsProofs.ConjugateCharacterPeriod
