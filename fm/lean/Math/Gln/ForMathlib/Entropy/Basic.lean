import Gln.ForMathlib.Analysis.SumBounds
import Gln.ForMathlib.Entropy.Uniform
import Gln.ForMathlib.Probability.Independent

open Function Filter Real Finset
open scoped BigOperators

namespace Discrete

variable {Γ Δ α β : Type} [Fintype Γ] [Fintype Δ]

theorem IsBalanced.expect_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (φ : Δ → ℝ) :
    𝔼 x, φ (f x) = 𝔼 y, φ y := by
  obtain ⟨γ, r, bijective⟩ := hf
  obtain ⟨_, _⟩ := And.intro (Nonempty.map f ‹_›) (Nonempty.map r ‹_›)
  have := Finite.of_surjective r (Prod.snd_surjective.comp bijective.2)
  have := Fintype.ofFinite γ
  simp [Fintype.expect_bijective _ bijective _ (φ ·.1) fun _ => rfl,
    ← univ_product_univ, expect_product]

theorem IsBalanced.prob_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (p : Δ → Prop) :
    univ.prob (p <| f ·) = univ.prob p := by
  classical simpa only [prob_eq_expect] using hf.expect_comp (if p · then 1 else 0)

noncomputable def entropy (X : SampleSpace → α) : ℝ :=
  limUnder atTop fun I => univ.entropy fun w : Pattern I => X (updateFinset 0 I w)

variable {X : SampleSpace → α} {Y : SampleSpace → β} {T : SampleSpace → Γ}

theorem Uniform.entropy_comp (hT : Uniform T) (κ : Γ → α) :
    entropy (κ ∘ T) = 𝔼 x, univ.surprisal κ (κ x) := by
  refine (tendsto_const_nhds.congr' (hT.eventually_exists_eq_comp_pattern.mono ?_)).limUnder_eq
  rintro I ⟨f, hf, rfl⟩
  simp only [Finset.entropy, surprisal, ← hf.expect_comp, ← hf.prob_comp, comp_apply,
    pattern_updateFinset]

theorem Uniform.entropy_eq (hT : Uniform T) : entropy T = log (Fintype.card Γ) := by
  have := hT.nonempty
  classical simpa [surprisal, ← expect_ite_eq_prob, expect_eq_sum_div_card] using hT.entropy_comp id

theorem entropy_comp_injective {f : α → β} (hf : Injective f) : entropy (f ∘ X) = entropy X := by
  simp only [entropy, Finset.entropy, surprisal, comp_apply, hf.eq_iff]

theorem entropy_const (a : α) : entropy (fun _ => a) = 0 :=
  ((uniform_pattern ∅).entropy_comp fun _ => a).trans (by simp)

theorem entropy_pair_add_entropy_le {γ : Type} {Z : SampleSpace → γ} (hX : IsLocal X)
    (hY : IsLocal Y) (hZX : Z.FactorsThrough X) (hZY : Z.FactorsThrough Y) :
    entropy (pair X Y) + entropy Z ≤ entropy X + entropy Y := by
  obtain ⟨I, hXI, hYI⟩ := hX.exists_dependsOn_and hY
  obtain ⟨h, rfl⟩ : ∃ h, Z = h ∘ pattern I := exists_eq_comp_pattern fun _ _ eq => hZX (hXI eq)
  obtain ⟨f, rfl⟩ : ∃ f, X = f ∘ pattern I := exists_eq_comp_pattern hXI
  obtain ⟨g, rfl⟩ : ∃ g, Y = g ∘ pattern I := exists_eq_comp_pattern hYI
  have of_f : h.FactorsThrough f := (pattern_surjective I).forall₂.2 hZX
  have of_g : h.FactorsThrough g := (pattern_surjective I).forall₂.2 hZY
  have transfer {δ : Type} (κ : Pattern I → δ) : entropy (κ ∘ pattern I) = univ.entropy κ :=
    (uniform_pattern I).entropy_comp κ
  calc entropy ((fun w => (f w, g w)) ∘ pattern I) + entropy (h ∘ pattern I)
      = univ.entropy (fun w => (f w, g w)) + univ.entropy h := by rw [transfer, transfer]
    _ ≤ univ.entropy f + univ.entropy g := entropy_prod_add_le of_f of_g
    _ = entropy (f ∘ pattern I) + entropy (g ∘ pattern I) := by rw [transfer, transfer]

theorem entropy_le_of_factorsThrough (hX : IsLocal X) (h : Y.FactorsThrough X) :
    entropy Y ≤ entropy X := by
  have diagonal : entropy (pair X X) = entropy X :=
    entropy_comp_injective (f := fun a => (a, a)) fun _ _ => congrArg Prod.fst
  linarith [entropy_pair_add_entropy_le hX hX h h]

theorem entropy_nonneg (hX : IsLocal X) : 0 ≤ entropy X :=
  entropy_const () ▸ entropy_le_of_factorsThrough hX fun _ _ _ => rfl

theorem Uniform.entropy_le_of_expect_abs_le (hT : Uniform T) {κ : Γ → Δ → ℤ} {b s : ℝ} (pos : 0 < s)
    (le : ∀ i, 𝔼 x, |(κ x i : ℝ)| ≤ b) : entropy (κ ∘ T) ≤
      Fintype.card Δ * (log (1 + 2 / s) + s * b) := by
  classical
  have := hT.nonempty
  let ℓ (z : ℤ) := log (1 + 2 / s) + s * |(z : ℝ)|
  have total (t : Finset ℤ) := calc ∑ z ∈ t, exp (-ℓ z)
    _ = (∑ z ∈ t, exp (-s) ^ z.natAbs) / (1 + 2 / s) := by
        simp [ℓ, ← sub_eq_add_neg, exp_sub, exp_log
          (by positivity : 0 < 1 + 2 / s), ← exp_nat_mul, sum_div, mul_comm]
    _ ≤ 1 := by grw [sum_exp_neg_pow_natAbs_le pos, div_self_le_one]
  calc entropy (κ ∘ T) ≤ 𝔼 x, ∑ i, ℓ (κ x i) := by
        refine hT.entropy_comp κ ▸ entropy_le_expect univ_nonempty
          (t := Fintype.piFinset fun i => univ.image (κ · i))
          (by simp) (fun a => ∑ i, ℓ (a i)) ?_
        simp only [← sum_neg_distrib, exp_sum, ← prod_univ_sum (f := fun _ z => exp (-ℓ z))]
        exact prod_le_one₀ (fun _ _ => by positivity) fun _ _ => total _
    _ = ∑ i, (log (1 + 2 / s) + s * 𝔼 x, |(κ x i : ℝ)|) := by
      simp [ℓ, expect_sum_comm, expect_add_distrib, mul_expect]
    _ ≤ _ := by grw [le, sum_const, card_univ, nsmul_eq_mul]

theorem entropy_pair_le (hX : IsLocal X) (hY : IsLocal Y) :
    entropy (pair X Y) ≤ entropy X + entropy Y := by
  simpa [entropy_const] using
    entropy_pair_add_entropy_le (Z := fun _ => ()) hX hY (fun _ _ _ => rfl) fun _ _ _ => rfl

attribute [irreducible] entropy

end Discrete
