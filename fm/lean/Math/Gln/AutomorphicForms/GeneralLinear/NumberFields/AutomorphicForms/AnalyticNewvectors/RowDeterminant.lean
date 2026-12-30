import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace Row
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem hess {σ : Equiv.Perm (Fin (m + 1))} (h : ∀ a, (σ a).val ≤ a.val + 1) (a : Fin (m + 1)) : σ (Fin.last m) ≤ a → a.val < m → (σ a).val = a.val + 1 := by
  induction a using WellFoundedGT.induction with
  | ind a ih =>
    intro h1 h2
    obtain ⟨b, hb⟩ := σ.surjective ⟨a.val + 1, by omega⟩
    have e : (σ b).val = a.val + 1 := congrArg Fin.val hb
    have := h b
    rcases (show a ≤ b from Fin.le_def.2 (by omega)).eq_or_lt with rfl | c
    · exact e
    have c' := Fin.lt_def.1 c
    rcases b.le_last.eq_or_lt with rfl | d
    · have := Fin.le_def.1 h1; omega
    · have := ih b c (h1.trans c.le) d; omega
theorem cont (θ : R →ₗ[ℂ] ℂ) {ι : Type} (x y : ι → R) (l : List ι) : ∀ S, Continuous fun s : ℂ => θ (S * (l.map fun a => s • x a + y a).prod) := by
  induction l with
  | nil => exact fun S => continuous_const (y := θ (S * 1))
  | cons a l ih => exact fun S => ((continuous_id.smul (ih (S * x a))).add (ih (S * y a))).congr fun s => by simp [mul_add, add_mul, mul_assoc]
theorem prod_smul {ι : Type} (w : ι → ℂ) (x : ι → R) (l : List ι) : (l.map fun a => w a • x a).prod = (l.map w).prod • (l.map x).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, smul_smul, mul_comm]

variable (E : Fin (m + 1) → Fin (m + 1) → R) (κ : Fin (m + 1) → ℂ) (c : ℂ)
def A0 (u : ℂ) (a b : Fin (m + 1)) : R := E a b + (if b = a then u + κ a else 0) • 1
def A1 (u : ℂ) (a b : Fin (m + 1)) : R := if a < b then (if b.val = a.val + 1 then c else 0) • 1 else A0 E κ u a b
variable {E κ c} (hc : ∀ a b a' b', b ≠ a' → b' ≠ a → Commute (E a b) (E a' b'))
include hc
theorem cm (u) {a b a' b'} (h : a < b ∨ a < a' ∧ a < b') : Commute (A1 E κ c u a b) (E a' b') := by
  unfold A1
  split
  · exact (Commute.one_left _).smul_left _
  · exact (hc _ _ _ _ (by omega) (by omega)).add_left ((Commute.one_left _).smul_left _)
theorem upper (θ : R →ₗ[ℂ] ℂ) (h : ∀ a b T, a < b → θ (E a b * T) = (if b.val = a.val + 1 then c else 0) * θ T) (u) (σ : Fin (m + 1) → Fin (m + 1))
    (l : List (Fin (m + 1))) (hl : l.Pairwise (· < ·)) : ∀ S, (∀ a ∈ l, ∀ b, a < b → Commute S (E a b)) →
      θ (S * (l.map fun a => A0 E κ u a (σ a)).prod) = θ (S * (l.map fun a => A1 E κ c u a (σ a)).prod) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    intro S hS
    rw [List.pairwise_cons] at hl
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [← ih hl.2 _ fun a' ha b hb => (hS a' (by simp [ha]) b hb).mul_left (cm hc u (.inr ⟨hl.1 _ ha, (hl.1 _ ha).trans hb⟩))]
    by_cases d : a < σ a
    · rw [A1, if_pos d, A0, if_neg d.ne', zero_smul, add_zero, (hS a (by simp) _ d).eq, mul_assoc, h _ _ _ d]
      simp only [mul_smul_comm, smul_mul_assoc, map_smul, mul_one, smul_eq_mul]
    · rw [A1, if_neg d]

theorem last_row (c0 : c ≠ 0) (J : Submodule ℂ R) (j1 : 1 ∈ J) (j2 : ∀ T ∈ J, ∀ a b, a.val < m → T * E a b ∈ J)
    (j3 : ∀ a b T, a < b → E a b * T - (if b.val = a.val + 1 then c else 0) • T ∈ J) (j4 : ∀ u, ArchimedeanModels.rdt (A0 E κ u) ∈ J)
    (j : Fin (m + 1)) : E (Fin.last m) j ∈ J := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff J _).1 fun θ hθ => ?_
  rw [Submodule.mem_dualAnnihilator] at hθ
  let l := (List.finRange m).map Fin.castSucc
  have lm : ∀ a, a ∈ l ↔ a.val < m := fun a => ⟨fun h => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; exact b.2,
    fun h => List.mem_map.2 ⟨⟨a, h⟩, by simp, rfl⟩⟩
  have cl : ∀ u (σ : Equiv.Perm (Fin (m + 1))), ∀ T ∈ J, T * (l.map fun a => A1 E κ c u a (σ a)).prod ∈ J := fun u σ =>
    List.prod_induction (fun x => ∀ T ∈ J, T * x ∈ J) (fun a b ha hb T h => mul_assoc T a b ▸ hb _ (ha T h)) (by simp) fun x hx T h => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      unfold A1 A0
      split <;> simp only [mul_add, mul_smul_comm, mul_one]
      exacts [J.smul_mem _ h, J.add_mem (j2 T h _ _ ((lm a).1 ha)) (J.smul_mem _ h)]
  let P : Equiv.Perm (Fin (m + 1)) → Prop := fun σ => (∀ a, (σ a).val ≤ a.val + 1) ∧ σ (Fin.last m) ≤ j
  have k1 : ∀ u, ∑ σ with P σ, (σ.sign : ℤ) • θ (E (Fin.last m) (σ (Fin.last m)) * (l.map fun a => A1 E κ c u a (σ a)).prod) = 0 := fun u => by
    rw [← hθ _ (j4 u), ArchimedeanModels.rdt, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have := upper hc θ (κ := κ) (fun a b T h => by simpa only [map_sub, map_smul, sub_eq_zero, smul_eq_mul] using hθ _ (j3 a b T h)) u σ _
      (List.pairwise_lt_finRange _) 1 fun _ _ _ _ => .one_left _
    have c1 := cl u σ 1 j1
    simp only [one_mul] at this c1
    rw [map_zsmul, this, List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, A1,
      if_neg (Fin.le_last _).not_gt, A0, mul_add, mul_smul_comm, map_add, map_smul, mul_one, hθ _ c1, smul_zero, add_zero]
    by_cases h : ∀ a, (σ a).val ≤ a.val + 1
    · rw [(Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        have := (lm a).1 ha
        exact cm hc u ((le_or_gt _ a).imp (fun e => Fin.lt_def.2 (by have := hess h a e this; omega)) fun e => ⟨this, e⟩)).eq]
      split_ifs with p
      · rfl
      · rw [hθ _ (cl u σ _ (ih _ (not_le.1 fun e => p ⟨h, e⟩))), smul_zero]
    · obtain ⟨a, ha⟩ := not_forall.1 h
      have := (σ a).2
      rw [if_neg fun p => h p.1, List.prod_eq_zero (List.mem_map.2 ⟨a, (lm a).2 (by omega), by
        rw [A1, if_pos (Fin.lt_def.2 (by omega)), if_neg (by omega), zero_smul]⟩)]
      simp
  have k2 := congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (continuous_finsetSum (Finset.univ.filter P) fun σ _ =>
    (cont θ (fun a => if a < j then A1 E κ c 0 a (σ a) else 0) (fun a => (if a < j then if σ a = a then 1 else 0 else c) • 1) l
      (E (Fin.last m) (σ (Fin.last m)))).const_smul (σ.sign : ℤ)) (continuous_const (y := 0)) fun s (hs : s ≠ 0) => by
      have := congrArg ((l.map fun a => if a < j then s else 1).prod • ·) (k1 s⁻¹)
      simp only [Finset.smul_sum, smul_zero] at this
      refine Eq.trans (Finset.sum_congr rfl fun σ hσ => ?_) this
      rw [smul_comm, ← map_smul, ← mul_smul_comm, ← prod_smul]
      refine congrArg (fun x => (σ.sign : ℤ) • θ (E (Fin.last m) (σ (Fin.last m)) * List.prod x)) (List.map_congr_left fun a ha => ?_)
      obtain ⟨p1, p2⟩ := (Finset.mem_filter.1 hσ).2
      split_ifs with d e
      · simp [A1, A0, e, add_smul, smul_smul, hs]; abel
      · simp [A1, A0, e]
      · have := hess p1 a (p2.trans (not_lt.1 d)) ((lm a).1 ha)
        simp [A1, Fin.lt_def, this]) 0
  let τ := Fin.cycleIcc j (Fin.last m)
  have t1 : ∀ a < j, τ a = a := fun a => Fin.cycleIcc_of_lt
  have t2 : τ (Fin.last m) = j := Fin.cycleIcc_of_last j.le_last
  have t3 : ∀ a, j ≤ a → a.val < m → (τ a).val = a.val + 1 := fun a h1 h2 => by
    rw [show τ a = a + 1 from Fin.cycleIcc_of_ge_of_lt h1 h2, Fin.val_add_one_of_lt h2]
  simp only [Pi.smul_apply, zero_smul, zero_add, prod_smul, List.map_const', List.prod_replicate, one_pow, mul_smul_comm, mul_one, map_smul] at k2
  rw [Finset.sum_eq_single_of_mem τ, t2] at k2
  · refine (smul_eq_zero.1 ((smul_eq_zero.1 k2).resolve_left (by simp))).resolve_left (List.prod_ne_zero fun h => ?_)
    obtain ⟨a, -, e⟩ := List.mem_map.1 h
    by_cases d : a < j <;> simp [d, t1, c0] at e
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ?_, t2.le⟩
    have := (τ a).2
    rcases lt_or_ge a j with d | d
    · rw [t1 a d]; omega
    · have := t3 a d; omega
  · intro σ hσ d
    obtain ⟨p1, p2⟩ := (Finset.mem_filter.1 hσ).2
    by_cases f : ∀ a < j, σ a = a
    · have p3 : σ (Fin.last m) = j := p2.eq_or_lt.elim id fun e => absurd (σ.injective (f _ e) ▸ e) j.le_last.not_gt
      refine (d (Equiv.ext fun a => ?_)).elim
      rcases lt_or_ge a j with d | d
      · rw [t1 a d, f a d]
      rcases a.le_last.eq_or_lt with rfl | e
      · rw [t2, p3]
      · exact Fin.ext ((hess p1 a (p2.trans d) e).trans (t3 a d e).symm)
    · push Not at f
      obtain ⟨a, f1, f2⟩ := f
      rw [List.prod_eq_zero (List.mem_map.2 ⟨a, (lm a).2 (f1.trans_le j.le_last), by simp [f1, f2]⟩)]
      simp
end Row

end GeneralLinearForms.Growth
