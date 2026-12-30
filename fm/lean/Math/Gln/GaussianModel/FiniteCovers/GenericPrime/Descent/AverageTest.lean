import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.Probe
import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.Refinement
import Gln.GaussianModel.FiniteCovers.Probes.Zeros

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives Isolation MeasureTheory Filter Probes Real
open Set hiding pair_comm
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (S : Scene P)

def Close (x : ℝ) (z₀ : Z) (ξ : ℝ) (z : Z) : Prop := dist (Z.phase z) (Z.phase z₀) ≤ x⁻¹ ∧ Z.pos z ∈ Ioo ξ (ξ + 1)

theorem cellIn_round (n : ℕ) {Φ : Z → L.SubspaceFlag} (h : ∀ z, (Φ z).In P.ConstW) : CellIn P.ConstW fun z => Φ (S.round n z) :=
  ⟨(S.isRounding n).stepwise.comp Φ, fun _ => h _⟩

theorem passes : ∃ C : ℕ, ∀ᶠ x : ℕ in atTop, ∀ (c : Comb) (n : ℕ) [NeZero n] {Ψ : Z → L.SubspaceFlag} (h : ∀ z, (Ψ z).In P.ConstW) (Φ : Z → L.SubspaceFlag) (g g' : L.SubspaceFlag)
    (z₀ : Z) (ξ δ : ℝ) (E : Finset Nat.Primes), c.Bounded x → n ≤ x → x ^ C ≤ exp ξ → δ ∈ Icc (0 : ℝ) x → ∑ p ∈ E, log p / p ≤ (x ^ 4 : ℝ)⁻¹ →
      (∀ z, (Φ z).In P.ConstW ∧ (Φ z).mean = 0 ∧ ‖Φ z‖ ≤ x) → (∀ y ∈ ({g, g'} : Set _), y.In P.ConstW ∧ IsNormal y ∧ ‖y‖ ≤ x) →
      (∀ z, Close x z₀ ξ z → g + Φ (S.round n z) = g') → letI F := fine c n (cellIn_round S n h)
      (∀ p ∈ P.good, p ∉ E → ∀ θ, IsConj (P.cls p) θ → ∀ z, Close x z₀ ξ (z * θ) → c.profile z ≠ 0 → -δ ≤ pair (Φ (S.round n (z * θ))) (F.m z)) →
        ∀ᶠ y in P.c.generic, 𝔼 t, pair ((F.M t).avg y) g ≤ 𝔼 t, pair ((F.M t).avg y) g' + (δ + (x : ℝ)⁻¹) := by
  obtain ⟨C₁, probe⟩ := exists_cellFlag_bound_near_colour S
  obtain ⟨C₂, hom⟩ := homogeneous P
  obtain ⟨C₃, zeros⟩ := P.zeros_mean S.rate
  obtain ⟨C₄, cells⟩ : ∃ C : ℕ, ∀ n, HasCells P (S.round n) (C * (1 + S.a * n)) := ⟨_, fun n => (S.exists_round.choose_spec.choose_spec n).2⟩
  refine ⟨73 + (C₁ + 7) * (C₂ + C₃), ?_⟩
  filter_upwards [probe, eventually_ge_atTop (100 + 8 * C₂ + C₃ + C₄ * (1 + S.a))] with x probe big c n _ Ψ h Φ g g' z₀ ξ δ E B nx high hδ few φ hg add cross
  set F := fine c n (cellIn_round S n h)
  obtain ⟨β, η, b, ε, pr, ⟨η0, ηx⟩, b0, err, m, le, var, supp, priced⟩ := probe z₀ ξ
  have x1 : (1 : ℝ) ≤ x := by linarith [B.large]
  have pw {i j : ℕ} (l : i ≤ j) : (x : ℝ) ^ i ≤ x ^ j := pow_le_pow_right₀ x1 l
  have x7 : (x : ℝ) ≤ x ^ 7 := le_self_pow₀ x1 (by simp)
  have xQ : (x : ℝ) ≤ x ^ (C₁ + 7) := le_self_pow₀ x1 (by simp)
  have close {z} (n : β z ≠ 0) : Close x z₀ ξ z :=
    ⟨supp z n, Ioo_subset_Ioo_right (by simpa using inv_le_one_of_one_le₀ x1) (Zeros.of_le_strip pr.profile.nonneg le n).1⟩
  have tall {C} (l : C ≤ C₂ + C₃) : (x : ℝ) ^ 73 * (x ^ (C₁ + 7)) ^ C ≤ exp ξ := by rw [← pow_mul, ← pow_add]; exact (pw (by gcongr)).trans high
  have mψ (t) : mass (F.M t).ψ = 2 * c.b := c.mass_profile
  have hw : ((x ^ 7 : ℕ) : ℝ) ∈ Icc (2 * c.b + 2 : ℝ) (x ^ 7) := by push_cast; exact ⟨B.b.trans x7, le_rfl⟩
  have probed (t) : (F.M t).Probed (x ^ 7) β ξ η (x ^ (C₁ + 7)) (x ^ 73) := by
    refine ⟨⟨pr.profile, fun {z} k => by_contra fun n => ?_, by linarith [mψ t, hw.1, pr.mass_le, pr.η_le]⟩, pr, ⟨mψ t ▸ hw.1, hw.2.trans (pw (by simp))⟩,
      (inv_anti₀ (by positivity) (pw (by simp))).trans m, one_le_pow₀ x1,
      (nearBdl_fine c n (cells n) (S.isRounding n).stepwise (by positivity) h _ (B.mono x7) ((Nat.cast_le.2 nx).trans x7) hw t).mono ?_ (by positivity)⟩
    · have := (log_le_iff_le_exp (by positivity)).2 ((pw (i := 2) (by omega)).trans high)
      rw [log_pow] at this
      push_cast at this; linarith [(close n).2.1, (abs_le.1 (B.abs_pos_le k.1)).2]
    · calc _ ≤ (x : ℝ) ^ 7 * x ^ 7 * (x * x ^ 2 * ((x ^ 7) ^ 2) ^ 4) := by
            gcongr
            · exact B.large
            · norm_cast; nlinarith [Nat.mul_le_mul_left (C₄ * S.a) nx, Nat.zero_le (C₄ * S.a), Nat.zero_le (C₂ * x), Nat.zero_le (C₃ * x)]
        _ = _ := by ring
  have combed (t) : (F.M t).SeparatedStripHypotheses β ξ η (x ^ (C₁ + 7)) x := by
    have B' := B.mono xQ
    refine ⟨⟨_, .univ, c.ξ, c.h, c.ℓ, η / x, by simpa using B'.J, ⟨B'.ℓ, c.ℓ_le_half⟩, fun i _ => ⟨⟨c.h_pos i, (B.h i).2⟩, B'.ξ i⟩, fun i _ j _ e => ?_,
      fun i _ z => c.profile_eq, fun z k => by simpa using c.exists_of_profile k.1, le.trans fun z => ?_, ?_⟩, ⟨by positivity, xQ⟩, fun u => by grw [var, ← xQ]⟩
    · obtain l | l := e.lt_or_gt <;> have := c.apart l <;> grind
    · exact Cells.slab_mono (by positivity) (preimage_mono (Ioo_subset_Ioo_right (by linarith [B.ℓ]))) z
    · have := c.ℓ_pos
      rw [Finset.card_univ, Fintype.card_fin]; grw [B.J, c.ℓ_le_half]; field_simp; norm_num
  have τ : CellIn P.IsSubspaceOfW fun z => Φ (S.round n z) := (cellIn_round S n fun z => (φ z).1).mono fun _ => And.right
  have b1 : (1 : ℝ) ≤ 2 * c.b := by have := c.two_le; norm_cast; omega
  have key := zeros (s := .univ) (M := F.M) (δ := fun _ => δ / (2 * c.b)) (A := x) (B := x) (τ := fun _ z => Φ (S.round n z)) E Finset.univ_nonempty
    (fun t _ => F.ψ_eq t) (fun t _ => probed t) (fun t _ => combed t) (tall (by simp)) b0 (fun _ _ => τ)
    (fun _ _ => priced n nx Φ (fun z => (φ z).1) fun z => (φ z).2.2) (.const _) (fun _ => ⟨by have := hδ.1; positivity, (div_le_self hδ.1 b1).trans hδ.2⟩)
    x.cast_nonneg fun p good θ conj => .of_forall fun z a ⟨_, _, k, _⟩ => by
      simp only [(φ _).2.1, zero_sub]
      split_ifs with e
      · exact Finset.expect_le Finset.univ_nonempty fun t _ => (neg_le_abs _).trans ((abs_meanOn_le ..).trans
          ((mul_le_of_le_one_right (Flag.norm_nonneg _) (by simpa using rk_le_one _)).trans (φ _).2.2))
      · have := cross p good e θ conj z (close a) k
        rw [F.pair_eq k (φ _).2.1, c.mass_profile] at this
        rw [Finset.expect_neg_distrib, le_div_iff₀ (by positivity)]; linarith
  rw [integral_mul_const, ← mass, c.mass_profile, mul_div_cancel₀ _ (by positivity)] at key
  have near (y) (k : y ∈ ({g, g'} : Set _)) := eventually_all.2 fun t =>
    hom (probed t) (tall (by simp)) (by omega) (by linarith [mψ t, B.b]) ηx (hg y k).1 (hg y k).2.1 (hg y k).2.2
  filter_upwards [near g (by simp), near g' (by simp)] with y a a'
  have sum : g.map (jet _) + cellFlag (P.K (x ^ 7)) β (fun z => Φ (S.round n z)) = g'.map (jet _) := by
    have f := pr.fibred (w := x ^ 7) (pow_pos (by omega) _)
    have w (y) (k : y ∈ ({g, g'} : Set _)) : y.In P.IsSubspaceOfW := fun t => ((hg y k).1 t).2
    have s (z) := In.add (w g (by simp)) (τ.isIn z) (isLat_class (On _)) (On.closed _ _)
    rw [← f.cellFlag_const, ← f.cellFlag_const, ← f.cellFlag_add (.const (w g (by simp))) τ s]
    exact f.cellFlag_congr ⟨τ.stepwise.comp (g + ·), s⟩ (.const (w g' (by simp))) (.of_forall fun z k => add z (close k))
  have l := Finset.expect_le_expect (s := .univ) fun t _ => show pair ((F.M t).on (x ^ 7) β) (cellFlag (P.K (x ^ 7)) β fun z => Φ (S.round n z)) ≤
      pair ((F.M t).avg y) g' - pair ((F.M t).avg y) g + 2 * ((4 * C₂ + 2) / x ^ 3) by
    have := (le_pair_add_right ((F.M t).on (x ^ 7) β) _ _).trans_eq (congrArg _ sum)
    linarith [abs_le.1 (a t), abs_le.1 (a' t)]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const] at l
  have small : x * η + C₃ * (x ^ 7 : ℕ) * (b * η + ε) + x * x * ∑ p ∈ E, log p / p + 2 * ((4 * C₂ + 2) / x ^ 3) ≤ (x : ℝ)⁻¹ := by
    have c₃ : (C₃ : ℝ) ≤ x := by norm_cast; omega
    have c₂ : (4 * C₂ + 2 : ℝ) ≤ x := by norm_cast; omega
    grw [err, few, ηx, c₃, c₂, ← pw (i := 3) (j := 12) (by simp)]
    push_cast; field_simp; linarith [B.large]
  linarith

end FiniteCoverTheory.Generic.Descent
