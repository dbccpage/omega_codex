import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.NonsplitInduction
noncomputable section
namespace ArtinSoluble.X.CyclicBaseChange₂.BaseChangeParameter₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.ga Finset
variable {x y : Pt} {μ : x.Kˣ →* ℂˣ} {d n : ℕ} {θ φ : G → ℂ}

theorem res_mul (H θ φ) : restrictConjCharacter H 1 (θ * φ) = restrictConjCharacter H 1 θ * restrictConjCharacter H 1 φ := by ext g; by_cases h : g ∈ H <;> simp [restrictConjCharacter, subgroupExtendByZero₃, h]
theorem res_add (H θ φ) : restrictConjCharacter H 1 (θ + φ) = restrictConjCharacter H 1 θ + restrictConjCharacter H 1 φ := by ext g; by_cases h : g ∈ H <;> simp [restrictConjCharacter, subgroupExtendByZero₃, h]
theorem restrict_dualCharacter (H θ) : restrictConjCharacter H 1 (dv θ) = dv (restrictConjCharacter H 1 θ) := by
  ext g; simp [restrictConjCharacter, subgroupExtendByZero₃, dv]
  split_ifs with a b b
  exacts [rfl, (b (H.inv_mem a)).elim, (a (H.inv_mem_iff.1 b)).elim, rfl]
theorem res_zero (H) : restrictConjCharacter H 1 0 = 0 := by ext g; simp [restrictConjCharacter, subgroupExtendByZero₃]

theorem conj_mem {Γ : Type} [Group Γ] {H K : Subgroup Γ} (f : H →* ℂˣ) (k : ∀ w, f w = 1 ↔ w.1 ∈ K) {t g} (a : t ∈ H) (b : g ∈ H) : t⁻¹ * g * t ∈ K ↔ f ⟨g, b⟩ = 1 :=
  (k ((⟨t, a⟩ : H)⁻¹ * ⟨g, b⟩ * ⟨t, a⟩)).symm.trans (by rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm])

theorem m1_sum {ι : Type} (s : Finset ι) {f : ι → G → ℂ} (h : ∀ i, IC x n (f i)) : m1 x (∑ i ∈ s, f i) = ∑ i ∈ s, m1 x (f i) :=
  (m1_multiset_sum _ (Multiset.forall_mem_map_iff.2 fun i _ => ⟨_, h i⟩)).trans (by simp)

open Classical in
theorem m1_irr (h : IrC x n θ) : m1 x θ = if θ = chQ x 1 then 1 else 0 := by
  have := trivialMult_irred_mul_dual h (isIrredWeilChar_reciprocityChar (μ := 1) continuous_const)
  rw [dual_reciprocityChar, show (1 : x.Kˣ →* ℂˣ)⁻¹ = 1 from rfl, mul_reciprocityChar_one (ic_of_irC h)] at this
  convert this

theorem isCharacter_induction {p : (G → ℂ) → Prop} (h : IC x n θ) (zero : p 0) (add : ∀ n m θ φ, IrC x n θ → IC x m φ → p φ → p (θ + φ)) : p θ := by
  obtain ⟨M, k, e, -⟩ := exists_irred_decomposition_of_isWeilChar h
  rw [← e]; clear e
  induction M using Multiset.induction with
  | empty => exact zero
  | cons a M ih =>
    rw [Multiset.forall_mem_cons] at k
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact add _ _ _ _ k.1 (exists_ic_multiset_sum _ (Multiset.forall_mem_map_iff.2 fun a m => ⟨_, ic_of_irC (k.2 a m)⟩)).choose_spec (ih k.2)

theorem exists_add (h : IC x n θ) : m1 x θ ≠ 0 → ∃ m φ, IC x m φ ∧ θ = chQ x 1 + φ := by
  refine isCharacter_induction (p := fun θ => m1 x θ ≠ 0 → ∃ m φ, IC x m φ ∧ θ = chQ x 1 + φ) h (absurd m1_zero) fun n m θ φ a b ih ne => ?_
  rw [m1_add (ic_of_irC a) b, m1_irr a] at ne
  split_ifs at ne with e
  · exact ⟨_, _, b, by rw [e]⟩
  obtain ⟨_, φ, c, rfl⟩ := ih (by omega)
  exact ⟨_, _, isWeilChar_add (ic_of_irC a) c, add_left_comm ..⟩

variable (x y μ d) in
structure Step : Prop where
  le : x.IsLocalExtension y
  cont : Continuous μ
  pos : 0 < d
  pow : ∀ a, (μ a : ℂ) ^ d = 1
  gen : ∃ w, orderOf (μ (weilReciprocityMap x w) : ℂ) = d
  ker : ∀ w : x.W, μ (weilReciprocityMap x w) = 1 ↔ w.1 ∈ y.W

namespace Step
variable (S : Step x y μ d)
include S

theorem ic (j : ℕ) : IC x 1 (chQ x (μ ^ j)) := isCharacter_chQ (S.cont.pow j)

theorem res (θ) (j : ℕ) : restrictConjCharacter y.W 1 (θ * chQ x (μ ^ j)) = restrictConjCharacter y.W 1 θ := congrArg subgroupExtendByZero₃ <| funext fun g => by
  have m := ((WeilDeligneTheory.E.memW S.le).1 g.2).1
  simp [chQ, subgroupExtendByZero_of_mem₂ _ m, (S.ker ⟨g, m⟩).2 g.2]

theorem frob_ne (h : IC x n θ) (ne : m1 y (restrictConjCharacter y.W 1 θ) ≠ 0) : ∑ j ∈ range d, m1 x (θ * chQ x (μ ^ j)) ≠ 0 := by
  obtain ⟨_, -, -, -, fi, -⟩ := (weil.sub x y S.le).2
  obtain ⟨T, _, r, hr⟩ := exists_reps x.W y.W fi
  have := (hr.ex 1 (one_mem _)).nonempty
  have ind := fun {n θ} (h : IC y n θ) => (IsSmoothCharacterBounded.ind weil S.le (isWeilCharacter_iff.1 h)).isWeilCharacter₂
  have eq := fun {n θ} (h : IC y n θ) {g} (m : g ∈ x.W) => induceCharacter_eq_sum hr θ (fun u _ hu g => ClassFieldsTheory.X.cls h hu g) m
  have key : ∀ {n θ}, IC x n θ → (m1 x (induceCharacter x.W y.W (restrictConjCharacter y.W 1 θ)) = 0 ↔ ∑ j ∈ range d, m1 x (θ * chQ x (μ ^ j)) = 0) := fun {n θ} h => by
    have e : ∑ j ∈ range d, induceCharacter x.W y.W (restrictConjCharacter y.W 1 θ) = ∑ j ∈ (univ : Finset T) ×ˢ range d, θ * chQ x (μ ^ j.2) := by
      ext g
      by_cases m : g ∈ x.W; swap
      · simp [induceCharacter, chQ, subgroupExtendByZero_of_not_mem _ m]
      have cj : ∀ t, (r t)⁻¹ * g * r t ∈ y.W ↔ μ (weilReciprocityMap x ⟨g, m⟩) = 1 := fun t =>
        conj_mem (μ.comp (weilReciprocityMap x)) S.ker (hr.mem t) m
      simp only [Finset.sum_apply, eq (isWeilChar_restrict S.le h) m, sum_product]
      by_cases o : μ (weilReciprocityMap x ⟨g, m⟩) = 1
      · simp [restrictConjCharacter, chQ, subgroupExtendByZero₃, cj, m, o, fun t => ClassFieldsTheory.X.cls h (hr.mem t) g, mul_left_comm]
      · simp [restrictConjCharacter, chQ, subgroupExtendByZero₃, cj, m, o, ← mul_sum, geom_sum_eq, S.pow]
    replace e := congrArg (m1 x) e
    rw [m1_sum _ fun _ => ind (isWeilChar_restrict S.le h), m1_sum _ fun j : T × ℕ => isWeilChar_mul h (S.ic j.2), sum_product] at e
    simpa [S.pos.ne'] using e.congr_left (z := 0)
  obtain ⟨_, φ, hφ, e⟩ := exists_add (isWeilChar_restrict S.le h) ne
  have one := fun x => isCharacter_chQ (x := x) (μ := 1) continuous_const
  have add : induceCharacter x.W y.W (chQ y 1 + φ) = induceCharacter x.W y.W (chQ y 1) + induceCharacter x.W y.W φ := by
    ext g
    by_cases m : g ∈ x.W
    · simp only [Pi.add_apply, eq (isWeilChar_add (one y) hφ) m, eq (one y) m, eq hφ m, sum_add_distrib]
    · simp [induceCharacter, subgroupExtendByZero_of_not_mem _ m]
  rw [Ne, ← key h, e, add, m1_add (ind (one y)) (ind hφ), Nat.add_eq_zero_iff, ← show _ = chQ y 1 from restrict_reciprocityChar_eq_comp_norm S.le 1 S.le.1, key (one x), sum_eq_zero_iff]
  intro z
  have := z.1 0 (mem_range.2 S.pos)
  rw [show μ ^ 0 = 1 by ext; simp, mul_reciprocityChar_one (one x), m1_irr (isIrredWeilChar_reciprocityChar (μ := 1) continuous_const), if_pos rfl] at this
  omega

theorem frob (h : IC x n θ) : m1 y (restrictConjCharacter y.W 1 θ) = ∑ j ∈ range d, m1 x (θ * chQ x (μ ^ j)) := by
  refine isCharacter_induction (p := fun θ => m1 y (restrictConjCharacter y.W 1 θ) = ∑ j ∈ range d, m1 x (θ * chQ x (μ ^ j))) h (by simp [res_zero, m1_zero]) fun n m θ φ a b ih => ?_
  simp only [res_add, add_mul, m1_add (isWeilChar_restrict S.le (ic_of_irC a)) (isWeilChar_restrict S.le b), fun j => m1_add (isWeilChar_mul (ic_of_irC a) (S.ic j)) (isWeilChar_mul b (S.ic j)), sum_add_distrib, ih, add_left_inj]
  by_cases z : ∑ j ∈ range d, m1 x (θ * chQ x (μ ^ j)) = 0
  · rw [z]; exact by_contra (S.frob_ne (ic_of_irC a) · z)
  simp only [fun j => m1_irr (isIrredWeilChar_mul_of_dim_one a (S.ic j))] at z ⊢
  obtain ⟨j, mj, e⟩ := exists_ne_zero_of_sum_ne_zero z
  replace e : θ * chQ x (μ ^ j) = chQ x 1 := by_contra fun n => e (if_neg n)
  rw [sum_eq_single_of_mem j mj, if_pos e, ← S.res θ j, e, show _ = chQ y 1 from restrict_reciprocityChar_eq_comp_norm S.le 1 S.le.1, m1_irr (isIrredWeilChar_reciprocityChar (μ := 1) continuous_const), if_pos rfl]
  obtain ⟨w, o⟩ := S.gen
  have k : ∀ j : ℕ, θ * chQ x (μ ^ j) = chQ x 1 → (μ (weilReciprocityMap x w) : ℂ) ^ j = (θ w)⁻¹ := fun j e => eq_inv_of_mul_eq_one_right (by simpa [chQ] using congrFun e w)
  exact fun i mi ne => if_neg fun e' => ne (pow_injOn_Iio_orderOf (by simpa [o] using mi) (by simpa [o] using mj) ((k i e').trans (k j e).symm))

theorem pair {m} (h : IC x n θ) (h' : IC x m φ) : m1 y (restrictConjCharacter y.W 1 θ * dv (restrictConjCharacter y.W 1 φ)) = ∑ j ∈ range d, m1 x (θ * dv (φ * chQ x (μ ^ j))) := by
  have sy : ∀ {x n m θ φ}, IC x n θ → IC x m φ → m1 x (θ * dv φ) = m1 x (φ * dv θ) := fun a b =>
    (trivialMult_dualChar (isWeilChar_mul a (isWeilChar_dual b))).symm.trans (congrArg _ (funext fun g => by simp [dv, mul_comm]))
  rw [sy (isWeilChar_restrict S.le h) (isWeilChar_restrict S.le h'), ← restrict_dualCharacter, ← res_mul, S.frob (isWeilChar_mul h' (isWeilChar_dual h))]
  exact sum_congr rfl fun j _ => by rw [sy h (isWeilChar_mul h' (S.ic j)), mul_right_comm]

theorem exists_tw {m} (h : IrC x n θ) (h' : IrC x m φ) (ne : m1 y (restrictConjCharacter y.W 1 θ * dv (restrictConjCharacter y.W 1 φ)) ≠ 0) : n = m ∧ ∃ j : ℕ, θ = φ * chQ x (μ ^ j) := by
  obtain ⟨j, -, e⟩ := exists_ne_zero_of_sum_ne_zero (S.pair (ic_of_irC h) (ic_of_irC h') ▸ ne)
  have t := isIrredWeilChar_mul_of_dim_one h' (S.ic j)
  obtain rfl : θ = φ * chQ x (μ ^ j) := by simpa [trivialMult_irred_mul_dual h t] using e
  exact ⟨Nat.cast_injective ((isWeilChar_apply_one (ic_of_irC h)).symm.trans (isWeilChar_apply_one (ic_of_irC t))), j, rfl⟩

end Step

theorem innerProduct_twist_eq_trivialMultiplicity {ψ} (g : GoodPsi x ψ) {M N : Multiset (LocalHarmonicAnalysis.LinkedSegments.Cl x)} (a : AllCuspidal M) (b : AllCuspidal N) (c : Continuous μ) :
    ip M (N.map (BaseChangeAndInduction.tw μ)) = m1 x ((M.map (wc x)).sum * dv ((N.map (wc x)).sum * chQ x μ)) :=
  ((LocalLanglandsCorrespondence.M.is x ψ _ (LocalLanglandsCorrespondence.M.rf Top.localLanglands_supercuspidal x ψ g).1 (M, (M.map (wc x)).sum) (.base _ ⟨a, rfl⟩)).2.2 _ (.tw (N, (N.map (wc x)).sum) μ c (.base _ ⟨b, rfl⟩))).2

end ArtinSoluble.X.CyclicBaseChange₂.BaseChangeParameter₂
