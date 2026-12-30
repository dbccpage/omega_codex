import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.FreeModuleOfWord

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes
open Grand.GradedComplexes (Kills)
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {G B S R I : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Language.Rich 𝔸} [Ring R] [BigLength R] {M : GrMod 𝒜 (Spaces R)} {Q Q' : 𝔸.Mod R} {𝒰 𝒱 : Set (Lift.Chart A)} {h : G} {e η : ℝ}

theorem Shadows.andThen (a : Shadows 𝒰 h K e M Q) (b : Shadows 𝒰 h K η (coh 0 Q) Q') (pos : 0 ≤ e) : Shadows 𝒰 h K (e + η) M Q' :=
  ⟨fun n m => le_add_of_nonneg_of_le pos (b.1 n m), fun n m => (abs_sub_le ..).trans (add_le_add (a.2 n m) (b.2 n m)), fun x n m => by linarith [a.3 x n m, b.3 x n m],
    fun c => add_assoc _ e η ▸ b.4 (a.4 c).some⟩

variable (A) in
abbrev wholeChart : Lift.Chart A := ⟨1, fun _ : Fin 1 => 1, fun _ => rfl, fun _ => ⟨0, Ideal.subset_span ⟨0, (pow_zero _).symm⟩⟩, zero_mem _⟩

theorem Shadows.exists_carries [Fintype I] [Inhabited I] (s : Shadows 𝒰 h K η M Q) (one : wholeChart A ∈ 𝒰) {t : I → Frac A → (M ⟶ M)}
    (frac : ∀ i q, q.1 ∈ 𝒰 → IsFraction (q.1.s q.2) q.1.u (t i q)) {X} {ω : _ → (X ⟶ X)} (c : Carries M h e 𝒱 ω) : ∃ k : Carries (coh 0 Q) h (e + η) ∅ ω,
      ∀ i q, q.1 ∈ 𝒰 → ∀ {x y : X ⟶ X}, x ≫ c.fst = y ≫ c.fst ≫ (t i q).app _ →
        x ≫ k.fst ≫ (coh 0 Q).act _ ((r + 1) • h + q.1.u.g) q.1.u.x = y ≫ k.fst ≫ (coh 0 Q).act _ _ (q.1.s q.2).x := by
  classical
  let Y := (⨁ fun _ : I => M.obj ((r + 1) • h)) ⊞ M.obj ((numbers r).b • h)
  let p : Y ⟶ _ := biprod.fst ≫ biproduct.desc fun _ => 𝟙 _
  let j (i : I) : _ ⟶ Y := biproduct.ι _ i ≫ biprod.inl
  obtain ⟨k⟩ := s.carries (X := Y) (e := 0) (ω := fun | .row => biprod.snd ≫ biprod.inr | .sec x => p ≫ M.act _ _ x ≫ biprod.inr | .frac q => biprod.fst ≫ biproduct.desc (t · q |>.app _) ≫ j default)
    ⟨p, biprod.snd, by simp, by simp, fun q m => biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ fun i => by simp [p, j, (frac i q m).2]) (by simp [p]),
      by have := epi_of_epi_fac (show j default ≫ p = 𝟙 _ by simp [j, p]); simp [rank_of_epi], by simp [rank_of_epi], by grw [add_zero]; exact rank_comp_le_left ..⟩
  obtain ⟨α, first, eq⟩ : ∃ α, k.fst = p ≫ α ∧ j default ≫ k.fst = α := by
    refine ⟨_, ?_, rfl⟩
    have unit : (1 : Form 𝒜).x = 1 := rfl
    have id (i) : (t i ⟨wholeChart A, 0⟩).app ((r + 1) • h) = 𝟙 _ := by simpa [unit] using (frac i ⟨wholeChart A, 0⟩ one).2 ((r + 1) • h) ((r + 1) • h)
    have := k.frac ⟨wholeChart A, 0⟩ one
    rw [show (r + 1) • h + (wholeChart A).u.g = _ from add_zero _] at this
    simpa [id, p, unit] using this.symm
  obtain ⟨β, second⟩ : ∃ β, k.snd = biprod.snd ≫ β := ⟨_, k.row.symm.trans (Category.assoc ..)⟩
  have sec x : M.act _ _ x ≫ β = α ≫ (coh 0 Q).act _ _ x := by simpa [first, second, j, p] using j default ≫= k.sec x
  have a := k.first; have b := k.second; have i := k.inj
  grw [first, rank_comp_le_right] at a; rw [second, rank_epi_comp] at b; simp only [second, rank_epi_comp, rank_of_mono biprod.inr] at i
  refine ⟨⟨c.fst ≫ α, c.snd ≫ β, (reassoc_of% c.row) _, fun x => by rw [reassoc_of% c.sec, sec, Category.assoc], nofun, by linarith only [a, c.first, rank_sylvester c.fst α],
    by linarith only [b, c.second, rank_sylvester c.snd β], by linarith only [i, c.inj, rank_sylvester c.snd β]⟩, fun i q m x y e => ?_⟩
  have : (t i q).app _ ≫ α ≫ (coh 0 Q).act _ ((r + 1) • h + q.1.u.g) q.1.u.x = α ≫ (coh 0 Q).act _ _ (q.1.s q.2).x := by
    have := j i ≫= k.frac q m
    simp only [Category.assoc, reassoc_of% eq] at this
    simpa [first, j, p] using this
  simp only [Category.assoc, reassoc_of% e, this]

end

def HasTwoRoundings (d K L n : ℕ) [NeZero d] (C : ℝ) : Prop := ∀ {P R σ : Type} [Divisors P] [CommMonoid σ] [Ring R] [Algebra ℚ R] [BigLength R] {X : Summit.Model P d} {Y : X.Over} {H}
  {𝔸} [Same (Y.all.axes H) 𝔸] {M : GrMod (Y.all.deg H) (Spaces R)} (e : σ →* End M) {𝒰 : Set (Lift.Chart (Y.all.rich H))} {E g m η}, letI A := Y.all.rich H
  IsAmple A 𝔸.h → 0 ≤ m ∧ 0 ≤ η → IsSupple L 𝔸 M E (Y.all.of 𝔸.h 1) m η → (∀ c ∈ 𝒰, Dom A ((n : ℝ)⁻¹ • 𝔸.h) c.u.g ∧ ∀ j, ∃ x, IsFraction (c.s j) c.u (e x)) →
  E ∈ A.nef ∧ Dom A 𝔸.h E ∧ (E + E).1 ≤ 𝔸.h → g ∈ A.nef → (∃ y ∈ Submonoid.closure (Lift.Chart.u '' 𝒰), 0 ≤ (g - y.g).1 ∧ (n • (g - y.g)).1 ≤ E) →
  ∃ Q₀ Q : (Y.all.axes H).Mod R, (Lift.Inv 𝒰 Q₀ ∧ ∀ ⦃q : Frac A⦄ ⦃x⦄ ⦃j : ℕ⦄, q.1 ∈ 𝒰 → IsFraction (q.1.s q.2) q.1.u (e x) → e (x ^ j) = 0 → Kills (q.1.s q.2 ^ j) (𝟙 Q₀.obj)) ∧
    Lift.Inv 𝒰 Q ∧ (∀ w, Dom A g w.g → Kills (equation Y.all E * w) (𝟙 Q₀.obj) → Kills w (𝟙 Q.obj)) ∧ Shadows 𝒰 𝔸.h K (C * η) M Q ∧ size 𝔸.h Q ≤ C * (m + η)

set_option maxHeartbeats 1200000 in
theorem exists_eventually_hasTwoRoundings (d K : ℕ) [NeZero d] (far : d + 2 ≤ K ∧ (numbers d).b ∈ Icc 1 K) : ∃ L ≥ K, ∃ C ≥ 0, ∀ᶠ n in atTop, HasTwoRoundings d K L n C := by
  obtain ⟨M, M0, inside⟩ := ((eventually_gt_atTop 0).and (exists_inside d K far)).exists
  obtain ⟨N, N0, round⟩ := ((eventually_gt_atTop 0).and (exists_inherits d (K + wallRows d M + 1))).exists
  obtain ⟨A, A0, cost'⟩ : ∃ A ≥ (0 : ℝ), A = N + (1 + M * wallCostConstant d) * (1 + 2 * N) := ⟨_, by positivity, rfl⟩
  obtain ⟨C, first, second⟩ := ((eventually_ge_atTop A).and (eventually_ge_atTop (cost d 1 * (d + 1) * (1 + 2 * A)))).exists
  refine ⟨K + wallRows d M + 1 + N, by omega, C, A0.le.trans first, (eventually_ge_atTop (wallRows d M * M + M + N)).mono fun n big => ?_⟩
  intro P R σ _ _ _ _ _ X Y H 𝔸 _ W e 𝒰 E g m η ample ⟨m0, η0⟩ fair charts ⟨cE, dom, twice⟩ cg flat
  obtain ⟨y, mem, pos, less⟩ := flat
  have nef := ample.nef; have M1 : (0 : ℝ) < M := Nat.cast_pos.2 M0; have z : 0 ≤ N * η := by positivity
  have small {c} (i : c ∈ 𝒰) {j : ℕ} (p : 0 < j) (l : j ≤ n := by omega) := (charts c i).1.of_le nef (inv_anti₀ (Nat.cast_pos.2 p) (Nat.cast_le.2 l))
  have whole c (i : c ∈ 𝒰) := ((charts c i).1.of_le nef n.cast_inv_le_one).congr (one_smul ..) rfl
  obtain ⟨Q₀, keeps, span⟩ := round 𝔸 e ample
  have main {a} (i : ℕ) (e : i • 𝔸.h = a) (l : 1 ≤ i ∧ i ≤ K + wallRows d M + 1 + N := by omega) : koszulHomologyLength₃ 𝔸 W a ≤ η := e ▸ (fair.1 i (mem_Icc.2 l)).1
  have old := span.shadows (𝒰 := 𝒰) nef (by simp) (by simp only [mem_Icc] at far ⊢; omega) whole fun i _ j _ _ => main (i + j) (add_smul ..)
  have inv : Lift.Inv 𝒰 Q₀ := fun c i => keeps.unit c (small i N0) (charts c i).2
  have sum {a b} (u : Dom (Y.all.rich H) ((M : ℝ)⁻¹ • 𝔸.h) a) (v : Dom (Y.all.rich H) g b) : Dom (Y.all.rich H) ((M : ℝ)⁻¹ • (𝔸.h + M • g)) (a + b) :=
    (u.add v).congr (by rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ M1.ne']) rfl
  obtain ⟨Q, unit, kill, near⟩ := inside (Q := Q₀) (y := y ^ M) (E := E) (Δ := M • (g - y.g)) (η := (1 + 2 * N) * η) ample (Lift.nef_of_mem (pow_mem mem M)) (nsmul_mem cg M)
    (by rw [show (y ^ M).g = M • y.g from rfl]; module) (nsmul_nonneg pos _) ⟨by rw [smul_smul]; exact (nsmul_le_nsmul_left pos (by omega)).trans less, twice⟩
    ((ObjectProperty.isIso_hom_iff _).2 (inv.isIso (pow_mem mem M))) inv (fun c i => ⟨whole c i, (sum (small i M0) (.zero cg)).congr rfl (add_zero _)⟩) fun j i => by
      have lt := mem_Icc.1 i; have k := Icc_subset_Ico_right (Nat.lt_add_one _) i
      replace i : j ∈ Icc 1 (K + wallRows d M + 1 + N) := mem_Icc.2 (by omega)
      have up := span.len_le (c := j • 𝔸.h + E) (add_mem (nsmul_mem nef j) cE) (nef_trans (nef_sub nef (mem_Ico.1 k).2) (by convert dom.2 using 1; rw [succ_nsmul, add_sub_add_left_eq_sub]))
        fun t l => ⟨main (t + 1) rfl, by rw [add_right_comm, ← add_smul]; exact (fair.1 _ (mem_Icc.2 (by omega))).2⟩
      exact ⟨by linarith only [old.1 j (Ico_subset_Icc_self k), z, η0], by rw [← succ_nsmul]; linarith only [old.3 (Y.all.of 𝔸.h 1) j k, fair.2 j i],
        by linarith only [up, fair.4 j i, le_of_abs_le (old.2 j (Ico_subset_Icc_self k))]⟩
  have sub : K ≤ K + wallRows d M + 1 := by omega
  replace near := Shadows.andThen ⟨(old.1 · <| Icc_subset_Icc_right sub ·), (old.2 · <| Icc_subset_Icc_right sub ·), (old.3 · · <| Ico_subset_Ico_right sub ·), old.4⟩ near z
  rw [show (N * η + ((1 + 2 * N) * η + M * (wallCostConstant d * ((1 + 2 * N) * η))) : ℝ) = A * η by rw [cost']; ring] at near
  have le := mul_le_mul_of_nonneg_right first η0
  refine ⟨Q₀, Q, ⟨inv, fun _ _ _ i => keeps.nil (small i N0)⟩, unit, fun w k => kill w ((sum (.zero (PointedCone.smul_mem _ (by positivity) nef)) k).congr rfl (zero_add _)),
    ⟨(near.1 · · |>.trans le), (near.2 · · |>.trans le), fun x j i => by grw [near.3 x j i, le], fun c => ⟨(near.4 c).some.mono (add_le_add le_rfl le)⟩⟩, ?_⟩
  have row j (i : j ∈ range (d + 1)) : Tests.Mods.row Q (j • 𝔸.h + 𝔸.h) ≤ (1 + 2 * A) * (m + η) := by
    replace i : j + 1 ∈ Icc 1 K := by rw [mem_range] at i; rw [mem_Icc]; omega
    have := near.irreg _ i
    rw [← succ_nsmul]; rw [irreg] at this
    linear_combination this + neg_le_of_abs_le (near.len _ i) + fair.3 _ (Icc_subset_Icc_right (by omega) i) + 2 * A * m0
  have := size_tw (K := 1) nef (Dom.of_abs nef (x := -1) (by simp)) ((Shear.tw _ _ 𝔸.h).obj Q)
  simp only [size_eq_sum, Tests.Mods.row_tw, neg_one_smul, neg_add_cancel_right] at this ⊢
  have _ := cost_twist_constant_pos d 1
  grw [this, sum_le_card_nsmul _ _ _ row, ← second]; exact le_of_eq (by simp; ring)

end FormsAsCovers.Summit.Far.Line
