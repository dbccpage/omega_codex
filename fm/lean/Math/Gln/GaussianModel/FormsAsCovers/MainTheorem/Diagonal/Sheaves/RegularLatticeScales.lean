import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeQuotientLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.ShiftedTest

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding PartialClassEmbedding.Test Native
open LatticeTranslates (ball Nearby Differs)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {H : P → ℝ} {l : Filter I} {N K : ℕ} {δ θ ε : ℝ}

variable (B H l κ) in
structure Scales where
  E : I → B.cone
  h : I → (convex P).Convex
  eq (i) : (h i).1 = H + E i
  deep : Tendsto E l B.deep
  up (i) : 0 ≤ (E i).1
  T (i) : Test (X.self.all.axes (h i))
  plain (i) : (T i).IsPlain ∧ (T i).γ = (convex P).polar (h i)
  g (i) : κ → Deg (h i)

theorem LatticeTranslates.Nearby.shrinks {S} {c : ℝ} (near : ∀ ⦃E⦄, IsConvex E → 0 ≤ E → Nearby X.self.wide ((· + E) '' ball X H ε) θ) (x : H ∈ ball X H ε) (y : S ∈ ball X H ε) (pos : 0 < c) :
    Shrinks X (c • S) (c • H) θ := fun R cv up => by
  obtain ⟨u, -, unit, k⟩ := (near (Divisors.smul_mem (inv_pos.2 pos).le cv) (smul_nonneg (inv_pos.2 pos).le up)).lowers ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ pos.le
  simp only [mul_comm c θ, mul_smul, smul_add c, smul_inv_smul₀ pos.ne'] at k
  exact ⟨u, unit, by rwa [add_smul, one_smul]⟩

namespace Scales
variable (S : Scales κ B H l) (β : Set (X.self.Fn →ₒ X.self.Fn))

def IsSmall (N : ℕ) : Prop := ∀ᶠ i in l, ∀ j, 0 ≤ (S.g i j).1 ∧ (S.g i j).1 ≤ S.E i ∧ (S.E i).1 - S.g i j ∈ B.cone ∧ (convex P).Dominates ((N : ℝ)⁻¹ • (S.E i).1) (S.g i j)

def IsSteady [NeZero d] (ε s a : ℝ) (lag : ℕ := 0) : Prop := ∃ (ρ : _ → P → P) (W : _), W ∈ ball X H ε ∧ H ≤ W ∧
  (∀ g ∈ β, LatticeTranslates.Moves (X := X) g (ρ g) ∧ (∀ i, (S.E i).1 ∘ ρ g = S.E i) ∧ H ∘ ρ g ∈ ball X H ε ∧ H ∘ ρ g ≤ W) ∧
    ∀ γ : I → β, ∃ (q : I → _) (D : ∀ i, Test (X.self.all.axes (q i))) (z : ∀ i, κ → Deg (q i)),
      LatticeTranslates.IsDriftOfEarlierTests S.T (fun i => ρ (γ i)) s D lag ∧ (∀ i j, (z i j).1 = S.g i j) ∧ HasDeepNorm X l D z a

variable [NeZero d] {A : I → Native X} (L : ∀ i, (A i).Limit)

abbrev limit : Deep B H l := ⟨S.E, S.h, S.eq, S.deep, (L · |>.host)⟩

def fibre (cv : IsConvex H) (i) : Deg (S.h i) := ⟨H, 1, by
  rw [one_smul, S.eq]; constructor <;> first | exact Divisors.add_mem (Divisors.add_mem cv (B.convex (S.E i).2)) cv | simpa using! B.convex (S.E i).2⟩

def base (cv : IsConvex H) (i) : Deg (S.h i) := ⟨S.E i, eq_sub_of_add_eq' (S.eq i).symm ▸ ((convex P).polar (S.h i) - S.fibre cv i).2⟩

abbrev fat (cv : IsConvex H) (U : P → ℝ) (i) (Z) := (L i).fat Z (S.fibre cv i) (S.base cv i) 0 U

theorem hull_le_enlargement (cv U i Z) : (L i).hull (Z (d • (convex P).polar (S.h i))) (U + (2 * d : ℝ) • (S.E i).1) ≤ S.fat L cv U i Z 0 := le_sup_of_le_right (by simp [base])

end Scales

theorem dominates_mono {E g : P → ℝ} {a b : ℝ} (cv : IsConvex E) (l : a ≤ b) (h : (convex P).Dominates (a • E) g) : (convex P).Dominates (b • E) g :=
  h.imp (fun k => by convert Divisors.add_mem k (Divisors.smul_mem (sub_nonneg.2 l) cv) using 0; exact Iff.of_eq (congrArg IsConvex (by module)))
    fun k => by convert Divisors.add_mem k (Divisors.smul_mem (sub_nonneg.2 l) cv) using 0; exact Iff.of_eq (congrArg IsConvex (by module))

theorem eventually_forall_of_seq {α : Type} {p : I → α → Prop} (h : ∀ γ : I → α, ∀ᶠ i in l, p i (γ i)) : ∀ᶠ i in l, ∀ a, p i a := by
  obtain _ | _ := isEmpty_or_nonempty α; · exact .of_forall fun _ => isEmptyElim
  exact (h fun i => Classical.epsilon (¬p i ·)).mono fun i k a => by_contra fun n => Classical.epsilon_spec (p := (¬p i ·)) ⟨a, n⟩ k

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_uniformLattices [NeZero d] (K : ℕ) (lag : ℕ := 0) : ∃ (N : ℕ) (C : ℝ≥0), 4 ≤ C ∧ K + 3 * d + 2 ≤ N ∧ ∀ {P : Type} (κ : Type) [Divisors P] [Fintype κ] {X : Model P d} {H} (cv : IsConvex H), IsLarge H →
    ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∀ η > 0, ∀ᶠ θ in 𝓝[>] 0, ∃ ε > 0, ∀ {I : Type} {B : Base X} {l : Filter I} {β s a} (S : Scales κ B H l), S.IsSmall N → S.IsSteady β ε s a lag → 1 ≤ s →
      a ∈ Set.Ioc 0 1 → ∃ U, IsConvex U ∧ (2 * d : ℝ) • H ≤ U ∧ ∀ {A : I → Native X} (L : ∀ i, (A i).Limit) {Γ Z : ∀ i, Deg (S.h i) → _} {x : I → ℝ} {ζ},
        (∀ᶠ i in l, (A i).Quotient (S.T i) (S.g i) N δ m η ζ (Γ i) (Z i) (x i) ∧ ∀ D, (L i).Keeps (Γ i D)) → ∀ᶠ i in l, letI h := (convex P).polar (S.h i)
          (∀ V ∈ [Γ i, Z i], ∀ n ≤ K, ∀ t ∈ Set.Ico 0 (n + δ),
            𝔤 ((L i).killed (S.g i) U (Γ i) V (S.fibre cv i) (S.base cv i) (t, t)) ((L i).lim (V ((n + 3 * d : ℝ) • h))) ≤ ↑(η + η)) ∧
          ∃ b : Bool → _ → ℝ, (∀ g ∈ β, |b true g - b false g - x i| ≤ s * C * (η + a * ζ)) ∧ ∀ k, letI V := cond k (Γ i) (Z i)
            (L i).host.TranslatesApproximateTest (S.T i) H β K θ (m / η) (C * η) ((L i).hull (V (d • h)) (U + (2 * d : ℝ) • (S.E i).1)) (lengths V) (b k) := by
  obtain ⟨J, one, calm⟩ := LatticeTranslates.exists_calm_shifted d K lag
  obtain ⟨N, far⟩ := exists_gt (after d 3 J + next d J + J + K + 3 * d + 2)
  refine ⟨N, (2 * J + 1) * latticeLimitConstantCost d N J + 4, le_add_self, by omega, fun {P} κ _ _ X H cv large δ ⟨pδ, narrow⟩ m η pos => ?_⟩
  have tiny (c : ℝ) {ε} (p : 0 < ε) := (tendsto_nhdsWithin_of_tendsto_nhds (s := .Ioi 0) ((continuous_const_mul c).tendsto' 0 0 (mul_zero _))).eventually_le_const p
  filter_upwards [Ioo_mem_nhdsGT pδ, tiny (8 * d) one_pos, tiny ((Fintype.card κ + 1) * (8 * d * m)) (NNReal.coe_pos.2 pos)] with θ ⟨pθ, lt⟩ small thin
  have zero : 0 ≤ d * θ * m ∧ 0 ≤ Fintype.card κ * (d * θ * m) := ⟨by positivity, by positivity⟩
  obtain ⟨ε₁, p₁, calm⟩ := calm (X := X) (large.isBig cv le_rfl) large _ le_rfl θ ⟨pθ, by linarith⟩ (m / η)
  obtain ⟨ε₂, p₂, near⟩ := LatticeTranslates.exists_nearby (X := X) (large.isBig cv le_rfl) (div_pos pθ (Nat.cast_pos.2 (show 0 < N by omega)))
  have balls {D} (k : D ∈ ball X H (min ε₁ ε₂)) : D ∈ ball X H ε₁ ∧ D ∈ ball X H ε₂ := by
    constructor <;> exact ⟨k.1, fun p => (k.2 p).imp_right (·.trans (mul_le_mul_of_nonneg_right (by simp) (X.weak_pos p).le))⟩
  refine ⟨_, lt_min p₁ p₂, fun {I B l β s a} S little ⟨ρ, W, mem, above, labels, steady⟩ ls la => ?_⟩
  have nonneg := large.nonneg
  have le : (2 * d : ℝ) • H ≤ (2 * d + θ) • W := smul_le_smul (le_add_of_nonneg_right pθ.le) above (by positivity) (nonneg.trans above)
  refine ⟨_, Divisors.smul_mem (by positivity) mem.1, le, fun {A} L Γ Z x ζ q => ?_⟩
  obtain rfl | _ := l.eq_or_neBot; · exact eventually_bot
  have big (i) : X.IsBig (S.h i) := large.isBig (S.h i).2 (S.eq i ▸ le_add_of_nonneg_right (S.up i))
  obtain ⟨y, pair⟩ := (q.mono fun i q => q.1.exists_isPair (K := J) (m' := m / η) (L i) (big i) q.2 (S.plain i).1 pθ lt small (by linarith only [thin, zero])
    (div_mul_cancel₀ _ pos.ne').ge (by omega)).choice
  filter_upwards [little, q, pair, eventually_forall_of_seq (l := l) (p := fun i (g : β) => ∃ b : Bool → ℝ, |b true - b false - (y i true - y i false)| ≤
      s * J * (↑(latticeLimitConstantCost d N J * η) + a * ↑(ζ + latticeLimitConstantCost d N J * η)) ∧ ∀ k, letI Λ := (L i).hull (cond k (Γ i) (Z i) (d • (convex P).polar (S.h i)))
        Fits (S.T i) K θ (m / η) (J * (latticeLimitConstantCost d N J * η)) (LatticeTranslates.moved g (L i).w) (fun D => Λ ((D.1 + (2 * d : ℝ) • (S.h i).1) ∘ ρ g))
          (fun n => (𝔤 (Λ ((n + 2 * d : ℝ) • (S.h i).1)) ⊥).toNNReal) (b k)) fun γ => by
      obtain ⟨r, D, z, differs, same, norm⟩ := steady γ
      refine calm (g := (γ · |>.1)) (w := (L · |>.w)) (Z := fun i k => (L i).lim (cond k (Γ i) (Z i) (d • (convex P).polar (S.h i)))) differs
        (fun i => ⟨B.convex (S.E i).2, S.up i, S.eq i⟩) norm la (by rw [latticeLimitConstantCost_def]; positivity) ls ((little.and pair).mono fun i ⟨k, _, pair⟩ => ?_)
      have o := labels _ (γ i).2
      simp only [same]
      exact ⟨(S.plain i).1, o.1, o.2.1 i, (balls o.2.2.1).1, pair, fun j => ⟨(k j).1, dominates_mono (B.convex (S.E i).2) (by gcongr <;> norm_cast <;> omega) (k j).2.2.2⟩⟩]
    with i little ⟨q, keeps⟩ ⟨diff, _⟩ fits
  have gap {V x} (q : (A i).Quotient (S.T i) (S.g i) N δ m η ζ (Γ i) V x) (n) (o : n ≤ K) (t) := q.gap (n := n) (t := t) (H := S.fibre cv i) (E := S.base cv i) (L i) (big i)
    (Subtype.ext (S.eq i).symm) ⟨cv, B.convex (S.E i).2⟩ ⟨nonneg, S.up i⟩ (fun j => ⟨B.convex (little j).2.2.1, (little j).1, (little j).2.1⟩) pθ (by linarith only [small])
    (by linarith only [thin, zero]) le (LatticeTranslates.Nearby.shrinks near ⟨cv, fun p => ⟨nonneg p, by simpa using (mul_pos p₂ (X.weak_pos p)).le⟩⟩ (balls mem).2 (by positivity)) narrow (by omega)
  refine ⟨List.forall_mem_cons.2 ⟨gap q.top, List.forall_mem_singleton.2 (gap q)⟩, ?_⟩
  obtain ⟨_, u, v⟩ := q.tame
  choose! b close fits using fun g (o : g ∈ β) => fits ⟨g, o⟩
  have cost : J * (latticeLimitConstantCost d N J * η) + ((d + 2) ^ N + 1) * η ≤ ((2 * J + 1) * latticeLimitConstantCost d N J + 4) * η := by
    grw [show (d + 2) ^ N + 1 ≤ latticeLimitConstantCost d N J from (le_add_right le_add_self).trans (latticeLimitConstantCost_def d N J).ge]
    exact (le_self_add (b := (J * latticeLimitConstantCost d N J + 4) * η)).trans_eq (by ring)
  have room (g) (o : g ∈ β) : θ • H + (2 * d : ℝ) • (S.h i).1 ∘ ρ g ≤ (2 * d + θ) • W + (2 * d : ℝ) • (S.E i).1 := by
    rw [S.eq i, Pi.add_comp, (labels g o).2.1]; grw [(labels g o).2.2.2, above]; exact le_of_eq (by module)
  refine ⟨fun k g => b g k, fun g o => (diff ▸ close g o).trans ?_,
    Bool.forall_bool.2 ⟨v.limit_translate_bound (L i) (big i) (q.keeps _ keeps) pδ.le (by omega) cost room (fits · · false),
      u.limit_translate_bound (L i) (big i) keeps pδ.le (by omega) cost room (fits · · true)⟩⟩
  rw [mul_assoc s, mul_assoc s]; gcongr s * ?_
  have := la.1
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (NNReal.one_le_coe.2 (le_add_self.trans (latticeLimitConstantCost_def d N J).ge)) (show 0 ≤ J * (a * ζ) by positivity),
    mul_le_mul_of_nonneg_left la.2 (show (0 : ℝ) ≤ J * latticeLimitConstantCost d N J * η by positivity),
    show (0 : ℝ) ≤ (latticeLimitConstantCost d N J + 4) * (η + a * ζ) + J * latticeLimitConstantCost d N J * (a * ζ) by positivity]

end FormsAsCovers.Summit.Diagonal
