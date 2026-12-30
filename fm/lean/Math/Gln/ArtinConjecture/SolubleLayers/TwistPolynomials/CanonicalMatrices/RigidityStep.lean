import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Rigidity

namespace ArtinSoluble.G.Can
open Matrix Charts Finset

set_option linter.unusedSectionVars false
variable {K Q H H' Γ ι : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype H] [DecidableEq H] [Group H]
  [Fintype H'] [DecidableEq H'] [Group H'] [LinearOrderedCommGroupWithZero Γ]

def Bounded (v : Valuation K Γ) (M : Matrix ι ι K) : Prop :=
  ∃ w : ι → Γ, (∀ i, w i ≠ 0) ∧ ∀ a b, w a * v (M a b) ≤ w b

def Huge (v : Valuation K Γ) (g : Matrix Q Q K) : Prop :=
  ∀ (k : ℕ) (e : Fin k ⊕ Fin k → Q), Function.Injective e → ∀ R : Matrix (Fin k) (Fin k) K,
    (∀ i j, v (g (e (.inr i)) (e (.inl j)) - R i j) ≤ 1) → R.det ≠ 0

variable {v : Valuation K Γ} {g : Matrix Q Q K} {G B : Matrix (Q × H) (Q × H) K}
  {G' : Matrix (Q × H') (Q × H') K} {φ : H' →* H} {s : H → H'}

theorem Huge.one_lt (h : Huge v g) (a b) (n : a ≠ b) : 1 < v (g a b) := not_le.1 fun le =>
  h 1 (Sum.elim (fun _ => b) fun _ => a)
    ((Function.injective_of_subsingleton _).sumElim (Function.injective_of_subsingleton _) fun _ _ => n.symm)
    0 (by simpa) (by simp)

theorem Huge.not_mem (h : Huge v g) (hB : Bounded v B) {k : ℕ} (e : Fin (k + 1 + (k + 1)) ↪ Q)
    {W : Submodule K (Fin (k + 1 + (k + 1)) → K)} (hW : Module.finrank K W ≤ k) :
    ¬ ∀ i x, (fun j => g (e i) (e j) - ∑ y, B (e i, x) (e j, y)) ∈ W := fun mem => by
  obtain ⟨w, w0, hw⟩ := hB
  choose x hx using fun i => Finite.exists_max fun y => w (e i, y)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm _, Monotone ((fun i => w (e i, x i)) ∘ σ) := ⟨_, Tuple.monotone_sort _⟩
  let f : Fin (k + 1) ⊕ Fin (k + 1) ≃ _ := finSumFinEquiv.trans σ
  let r (i : Fin (k + 1)) : W := ⟨_, mem (f (.inr i)) (x (f (.inr i)))⟩
  have := h (k + 1) (e ∘ f) (e.injective.comp f.injective) (of fun i j => (r i).1 (f (.inl j))) fun i j => by
    simp only [r, of_apply, Function.comp_apply, sub_sub_cancel]
    refine v.map_sum_le fun y _ => (mul_le_iff_le_one_right (zero_lt_iff.2 (w0 _))).1
      ((hw _ _).trans ((hx _ y).trans (hσ ?_)))
    simp [Fin.le_def]; omega
  have li : LinearIndependent K r :=
    .of_comp (LinearMap.funLeft K K (f ∘ .inl) ∘ₗ W.subtype) (linearIndependent_rows_of_det_ne_zero this)
  simpa using li.fintype_card_le_finrank.trans hW

theorem Bounded.eq_zero [Nontrivial Q] (hB : Bounded v B) (hg : ∀ a b, a ≠ b → 1 < v (g a b)) (f : Q × H → K)
    (hf : ∀ a q, ∑ y, B a (q, y) * f (q, y) = f a * g a.1 q) (b) : f b = 0 := by
  obtain ⟨w, w0, hw⟩ := hB
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => w a * v (f a)
  suffices f a = 0 by simpa [this, w0 b] using ha b
  by_contra n
  obtain ⟨q, hq⟩ := exists_ne a.1
  refine (hg _ _ hq.symm).not_ge ((mul_le_iff_le_one_right (v.pos_iff.2 n)).1 ?_)
  rw [← map_mul, ← hf]
  refine v.map_sum_le fun y _ => le_of_mul_le_mul_left (le_trans ?_ (ha (q, y))) (zero_lt_iff.2 (w0 a))
  rw [map_mul, ← mul_assoc]; gcongr; exact hw _ _

variable (φ G' G) in
structure Cover : Prop where
  surj : Function.Surjective φ
  prime : (Nat.card φ.ker).Prime
  inv : ∀ (δ : φ.ker) q q' x y, G' (q, δ * x) (q', δ * y) = G' (q, x) (q', y)
  push : ∀ q q' x y, ∑ δ : φ.ker, G' (q, x) (q', δ * y) = G (q, φ x) (q', φ y)

variable (G' s) in
def blk (θ : φ.ker →* K) : Matrix (Q × H) (Q × H) K :=
  of fun a b => ∑ δ : φ.ker, G' (a.1, s a.2) (b.1, δ * s b.2) * θ δ

theorem exists_ker {x y : H'} (h : φ x = φ y) : ∃ δ : φ.ker, δ * x = y := ⟨⟨y * x⁻¹, by simp [h]⟩, by simp⟩

theorem bijective_section (hs : ∀ x, φ (s x) = x) : Function.Bijective fun a : H × φ.ker => a.2 * s a.1 := by
  refine ⟨?_, fun y => ?_⟩
  · rintro ⟨x, δ⟩ ⟨y, γ⟩ h
    obtain rfl : x = y := by simpa [hs, φ.mem_ker.1 δ.2, φ.mem_ker.1 γ.2] using congrArg φ h
    simpa using h
  · obtain ⟨δ, h⟩ := exists_ker (hs (φ y))
    exact ⟨(φ y, δ), h⟩

theorem sum_section (hs : ∀ x, φ (s x) = x) (F : H' → K) : ∑ y, F y = ∑ x, ∑ δ : φ.ker, F (δ * s x) := by
  rw [← Fintype.sum_prod_type', ← (bijective_section hs).sum_comp]

theorem exists_chars (K : Type) [Field K] [IsAlgClosed K] [CharZero K] {Δ : Type} [Group Δ] [Finite Δ]
    (h : (Nat.card Δ).Prime) : ∃ η : Δ → Δ →* K, Function.Bijective η ∧ η 1 = 1 := by
  have := Fact.mk h
  have : IsCyclic Δ := isCyclic_of_prime_card rfl
  let := IsCyclic.commGroup (α := Δ)
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Δ K
  exact ⟨_, (e.symm.trans MonoidHom.toHomUnitsMulEquiv.symm).bijective, map_one _⟩

namespace Cover
variable (h : Cover G G' φ)
include h

theorem transpose : Cover Gᵀ G'ᵀ φ := ⟨h.surj, h.prime, fun δ q q' x y => h.inv δ q' q y x, fun q q' x y =>
  (Fintype.sum_equiv (.inv _) _ _ fun δ => by simpa using h.inv δ q' q y (δ.1⁻¹ * x)).trans (h.push q' q y x)⟩

theorem row (z q) : ∑ y, G' z (q, y) = ∑ y, G (z.1, φ z.2) (q, y) := by
  choose s hs using h.surj
  rw [sum_section hs]
  exact sum_congr rfl fun y _ => by rw [← hs y, ← h.push, hs]

theorem sums (hs : Sums g G) : Sums g G' :=
  ⟨fun z q => (h.row z q).trans (hs.row _ q), fun z q => (h.transpose.row z q).trans (hs.col _ q)⟩

theorem induction {P : H' → Prop} {δ : φ.ker} (n : δ ≠ 1) (hP : ∀ y, P y → P (δ * y)) (γ : φ.ker) {y} (hy : P y) :
    P (γ * y) := by
  have := Fact.mk h.prime
  obtain ⟨k, rfl⟩ := mem_powers_of_prime_card (g' := γ) rfl n
  induction k with
  | zero => simpa
  | succ k ih => simpa [pow_succ', mul_assoc] using hP _ ih

theorem sep (hG : Sep G) (nc : ∀ q q' x, q ≠ q' → ¬ ∀ (δ : φ.ker) y, G' (q, x) (q', δ * y) = G' (q, x) (q', y)) :
    Sep G' := fun q q' n x x' e => by
  obtain ⟨δ, rfl⟩ := exists_ker (hG q q' n (φ x) (φ x') (h.surj.forall.2 fun y => by simp [← h.push, e]))
  by_contra k
  exact nc q q' x n fun γ y => h.induction (P := fun z => G' (q, x) (q', z) = G' (q, x) (q', y)) (δ := δ)
    (by rintro rfl; simp at k) (fun z hz => by rw [← hz, e, h.inv]) γ rfl

theorem sep_of_bounded (hG : Sep G) (hs : Sums g G) (inv : ∀ k q q' x y, G (q, k * x) (q', k * y) = G (q, x) (q', y))
    (hg : ∀ a b, a ≠ b → 1 ≤ v (g a b)) (hm : v (Nat.card φ.ker) < 1) (hB : Bounded v G') : Sep G' := by
  refine h.sep hG fun q q' x n e => ?_
  obtain ⟨w, w0, hw⟩ : ∃ w : Q × H → Γ, (∀ a, w a ≠ 0) ∧
      ∀ q q' x y, w (q, φ x) * v (G' (q, x) (q', y)) ≤ w (q', φ y) := by
    obtain ⟨w, w0, hw⟩ := hB
    have (a : Q × H) := Set.exists_max_image {x | φ x = a.2} (fun x => w (a.1, x)) (Set.toFinite _) (h.surj a.2)
    choose m m1 m2 using this
    refine ⟨fun a => w (a.1, m a), fun _ => w0 _, fun q q' x y => ?_⟩
    obtain ⟨δ, hδ⟩ := exists_ker (φ := φ) (Eq.symm (m1 (q, φ x)))
    rw [← h.inv δ, hδ]
    exact (hw _ _).trans (m2 (q', φ y) _ (by simp [φ.mem_ker.1 δ.2]))
  have pick {ι : Type} [Fintype ι] (f : ι → K) (hf : 1 ≤ v (∑ i, f i)) : ∃ i, 1 ≤ v (f i) := by
    by_contra! k
    exact hf.not_gt (v.map_sum_lt one_ne_zero fun i _ => k i)
  have mono (q q' x y) (u : 1 ≤ v (G (q, x) (q', y))) : w (q, x) ≤ w (q', y) := by
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (h.surj x) (h.surj y)
    obtain ⟨δ, hδ⟩ := pick _ ((h.push q q' x y).symm ▸ u)
    simpa [φ.mem_ker.1 δ.2] using (le_mul_of_one_le_right' hδ).trans (hw q q' x _)
  obtain ⟨y, hy⟩ := pick _ ((hs.row (q, φ x) q').symm ▸ hg q q' n)
  obtain ⟨z, hz⟩ := pick _ ((hs.row (q', y) q).symm ▸ hg q' q n.symm)
  have up (k : H) : w (q, k * φ x) ≤ w (q, k * z) :=
    (mono q q' _ (k * y) (by rwa [inv])).trans (mono _ _ _ _ (by rwa [inv]))
  have back (m : ℕ) : w (q, z) ≤ w (q, (z * (φ x)⁻¹) ^ (m + 1) * φ x) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; simpa [mul_assoc] using ih.trans (up _)
  specialize back (Fintype.card H - 1)
  rw [Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one, one_mul] at back
  obtain ⟨y, rfl⟩ := h.surj y
  have le := (mul_le_iff_le_one_right (zero_lt_iff.2 (w0 _))).1
    ((hw q q' x y).trans ((mono _ _ _ _ hz).trans back))
  simp only [← h.push, e, sum_const, card_univ, nsmul_eq_mul, map_mul, ← Nat.card_eq_fintype_card] at hy
  exact hm.not_ge (hy.trans (mul_le_of_le_one_right' le))

variable [IsAlgClosed K] [CharZero K]

theorem exists_char : ∃ θ : φ.ker →* K, θ ≠ 1 := by
  obtain ⟨η, ⟨inj, -⟩, h1⟩ := exists_chars K h.prime
  have := Finite.one_lt_card_iff_nontrivial.1 h.prime.one_lt
  obtain ⟨δ, n⟩ := exists_ne (1 : φ.ker)
  exact ⟨η δ, h1 ▸ inj.ne n⟩

theorem exists_section (x : H') : ∃ s : H → H', (∀ y, φ (s y) = y) ∧ s (φ x) = x := by
  choose s hs using h.surj
  exact ⟨fun y => s y * (s (φ x))⁻¹ * x, by simp [hs], by simp⟩

theorem sep_of_bracket_principalMinor_ne_zero (hG : Sep G)
    (hb : ∀ s, (∀ x, φ (s x) = x) → ∀ (θ : φ.ker →* K) a b, a ≠ b → br (pminor (blk G' s θ)) a b ≠ 0) : Sep G' := by
  refine h.sep hG fun q q' x n e => ?_
  obtain ⟨θ, hθ⟩ := h.exists_char
  obtain ⟨s, hs, hx⟩ := h.exists_section x
  have ne : (q, φ x) ≠ (q', φ x) := by simpa
  refine hb s hs θ _ _ ne ?_
  rw [bracket_principalMinor _ ne]
  simp [blk, hx, e, ← Finset.mul_sum, sum_hom_units_eq_zero θ hθ]

variable (hB : ∀ s, (∀ x, φ (s x) = x) → ∀ θ : φ.ker →* K, θ ≠ 1 → Bounded v (blk G' s θ))
include hB

theorem spread (hg : Huge v g) (hs : Sums g G) (hG : Spread G) : Spread G' := by
  intro k e W hW Y
  induction Y using WellFoundedLT.induction with | _ Y ih => ?_
  intro cl x₀ hx₀
  have onto := hG k e W hW (φ '' Y) (by
    rintro _ ⟨x, hx, rfl⟩ y hy i
    obtain ⟨y, rfl⟩ := h.surj y
    simp only [← h.push]
    rw [← Finset.sum_fn]
    exact W.sum_mem fun δ _ => cl x hx _ (fun k => hy ⟨_, k, by simp [φ.mem_ker.1 δ.2]⟩) i) _ ⟨x₀, hx₀, rfl⟩
  choose s sY hsec using onto
  by_cases! two : ∃ δ : φ.ker, δ ≠ 1 ∧ ∃ x ∈ Y, δ * x ∈ Y
  · obtain ⟨δ, n, x, hx⟩ := two
    intro y
    obtain ⟨γ, hγ⟩ := exists_ker (hsec (φ y))
    refine hγ ▸ h.induction (P := (· ∈ Y)) n (fun z hz => ?_) γ (sY _)
    by_contra out
    refine out (ih {x | x ∈ Y ∧ δ * x ∈ Y} ⟨fun _ => And.left, fun k => out (k hz).2⟩ (fun a ha b hb i => ?_) x hx z).2
    rcases not_and_or.1 hb with hb | hb
    exacts [cl a ha.1 b hb i, by simpa only [h.inv] using cl _ ha.2 _ hb i]
  · obtain ⟨θ, hθ⟩ := h.exists_char
    refine (hg.not_mem (hB s hsec θ hθ) e hW fun i x => ?_).elim
    have : (fun j => g (e i) (e j) - ∑ y, blk G' s θ (e i, x) (e j, y)) =
        ∑ y, ∑ δ : φ.ker, (1 - θ δ) • fun j => G' (e i, s x) (e j, δ * s y) := by
      ext j
      rw [← (h.sums hs).row (e i, s x), sum_section hsec]
      simp [blk, sub_mul, mul_comm (θ _)]
    refine this ▸ W.sum_mem fun y _ => W.sum_mem fun δ _ => ?_
    obtain rfl | n := eq_or_ne δ 1
    exacts [by simp, W.smul_mem _ (cl _ (sY x) _ (two δ n _ (sY y)) i)]

theorem once [Nontrivial Q] (hg : ∀ a b, a ≠ b → 1 < v (g a b)) (hG : Once g G) : Once g G' := fun f hf => by
  let F (θ : φ.ker →* K) (q : Q) (y : H') : K := ∑ ε : φ.ker, θ ε * f (q, ε.1⁻¹ * y)
  have eqv (θ q y) (γ : φ.ker) : F θ q (γ * y) = θ γ * F θ q y := by
    simp only [F, Finset.mul_sum]
    exact (Fintype.sum_equiv (.mulLeft γ) _ _ fun ε => by simp [mul_assoc]).symm
  have int (θ q x q') : ∑ y, G' (q, x) (q', y) * F θ q' y = F θ q x * g q q' := by
    simp only [F, Finset.mul_sum, Finset.sum_mul]
    refine sum_comm.trans (sum_congr rfl fun ε _ => ?_)
    rw [mul_assoc, ← hf (q, _), Finset.mul_sum]
    exact Fintype.sum_equiv (.mulLeft ε.1⁻¹) _ _ fun y => by rw [← h.inv ε⁻¹]; exact mul_left_comm _ _ _
  have zero (θ) (hθ : θ ≠ 1) (q x) : F θ q x = 0 := by
    obtain ⟨s, hs, hx⟩ := h.exists_section x
    rw [← hx]
    refine (hB s hs θ hθ).eq_zero hg (fun a => F θ a.1 (s a.2)) (fun a q' => ?_) (q, φ x)
    rw [← int, sum_section hs]
    simp only [blk, of_apply, eqv, Finset.sum_mul, mul_assoc]
  have inv (q x) (γ : φ.ker) : f (q, γ * x) = f (q, x) := by
    obtain ⟨η, ⟨inj, -⟩, -⟩ := exists_chars K h.prime
    have u : IsUnit (of fun i ε => η i ε) :=
      linearIndependent_rows_iff_isUnit.1 ((linearIndependent_monoidHom φ.ker K).comp η inj)
    have := mulVec_injective_iff_isUnit.2 u (a₁ := fun ε => f (q, ε.1⁻¹ * (γ * x))) (a₂ := fun ε => f (q, ε.1⁻¹ * x))
      (funext fun i => (eqv (η i) q x γ).trans (show _ = F (η i) q x by
        by_cases k : η i = 1
        exacts [by simp [k], by simp [zero _ k]]))
    simpa using congrFun this 1
  choose s hs using h.surj
  have desc (q x) : f (q, s (φ x)) = f (q, x) := by
    obtain ⟨γ, hγ⟩ := exists_ker (hs (φ x))
    rw [← inv _ _ γ, hγ]
  intro q x x'
  rw [← desc q x, ← desc q x']
  refine hG (fun a => f (a.1, s a.2)) (fun a q' => ?_) q _ _
  rw [← hf (a.1, s a.2), sum_section hs]
  simp only [inv, ← Finset.sum_mul, h.push, hs]

end Cover
end ArtinSoluble.G.Can
