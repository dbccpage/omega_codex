import Gln.GaussianModel.Varieties.WeilCohomology.SubvarietyClass
import Gln.GaussianModel.Varieties.WeilCohomology.MainTheorem

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety TensorProduct Module Family
open Omega (rows)
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {X : Variety Qbar} [e : Embedded X S] (γ : Germs F R)

theorem defect_cut {s : Set S.Mark} {I : ℕ → Ideal X.A} [∀ i, X.Homog (I i)] (sub : ∀ m ∈ s, ∀ᶠ i in γ.filter, I i ≤ (m.ideal (S.units (γ.n i))).map e.reduce) {a : S.ι → ℝ}
    (H : ∀ b ≥ a, Tendsto (fun i => share γ (I i) b i) γ.filter (𝓝 (γ.dim (α := Unit) ((·, 1) '' s) b)) ∧ ∀ i, (X.O.sub (I i)).Good (e.degree fun j => ⌈b j * (S.units (γ.n i) j : ℕ)⌉)) :
    γ.defect (α := Unit) ((·, 1) '' s) a = 0 := by
  replace H (n : ℕ) := H (a · + n) fun _ => le_add_of_nonneg_right n.cast_nonneg
  refine γ.defect_nonneg.antisymm' <| le_of_tendsto_of_tendsto' (γ.tendsto_defect_part _ a) (by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum .univ fun (T : Finset (Fin (S.width + 1))) _ =>
      tendsto_sub_nhds_zero_iff.2 (γ.tendsto_dim_part (α := Unit) ((·, 1) '' s) (a · + T.card))) fun u => ?_
  obtain ⟨t, l, f, k⟩ := (Problem.part_finite _ u).exists_subset_finite_image_eq (Problem.part_subset _ u)
  have := f.to_subtype
  have d := γ.tendsto_defect (α := Unit) (fun m : t => m.1) (fun _ => 1) (fun _ _ => 1) (by simp) a
  rw [← Set.image_eq_range (·, 1)] at d
  rw [← k]
  refine le_of_tendsto_of_tendsto d (tendsto_finsetSum _ fun T _ => (tendsto_share X γ f _).sub (H _).1) ((f.eventually_all.2 fun m k => sub m (l k)).mono fun i l => ?_)
  obtain ⟨v, inj⟩ := exists_toMarks (R := R) f (le_iInf₂ l)
  have q : Seq _ _ (Rep.coker v) := ⟨v, Rep.toCoker v, inj, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩
  have b := (q.defect (e.axes (S.units (γ.n i))).form (e.degree fun j => ⌈a j * (S.units (γ.n i) j : ℕ)⌉)).2.1
  rw [defect_of_good (M := (X.O.sub (I i)).times R R) _ fun n => degree_add e _ n ▸ Rep.Present.good ((H n).2 i) R, add_zero, defect_rep _ (f.image _)] at b
  simp only [share, ← sub_div, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (le_of_eq_of_le (by rw [Set.image_eq_range]; rfl) (b.trans ((defect_le ..).trans_eq (Finset.sum_congr rfl fun T _ => ?_)))) (γ.volAt_pos S i).le
  rw [degree_add_sum, ← dim_marks (R := R) f, ← dim_ideal (R := R), q.dim, add_sub_cancel_left]

end GaussianVarieties.Class

namespace Arakelov.Hodge
open GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Filter Topology CategoryTheory MonoidalCategory CartesianMonoidalCategory
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) {X Y : Obj} [X.Moving] [Y.Moving] (f : X ⟶ Y)

theorem regular_power (I : Ideal X.var.A) [X.var.Homog I] : ∃ a₀, ∀ c ≤ (1 : ℝ), ∀ s : Set X.S.Mark, (∀ m ∈ s, ∀ᶠ n : ℕ in atTop, I ^ ⌈c * n⌉₊ ≤ (m.ideal fun _ => n).map X.e.reduce) →
    (∀ a : _ → ℝ, ∀ U ∈ 𝓝 (power I γ c), ∃ b ≤ c, power I γ b ∈ U ∧ ∃ t ⊆ s, t.Finite ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f ∈ X.var.deg (X.e.degree (⌈a · * n⌉)), (∀ m ∈ t, f ∈ (m.ideal fun _ => n).map X.e.reduce) → ∀ x ∈ X.var.irr, ∃ r : ℕ, x ^ r * f ∈ I ^ ⌈b * n⌉₊) →
    s.Countable → γ.RegularFrom (α := Unit) a₀ ((·, 1) '' s) := (exists_good I 1).imp fun C good c one s sub near count => by
  have G {a : _ → ℝ} (high : (fun _ => (C : ℝ)) ≤ a) {b} (l : b ≤ c) (i) := good b (l.trans one) _ (γ.pos i) (fun j => ⌈a j * (X.S.units (γ.n i) j : ℕ)⌉) fun j => by
    rw [units_moving]; rify; grw [← Int.le_ceil, ← high j]
  replace sub (m) (k : m ∈ s) : ∀ᶠ i in γ.filter, I ^ ⌈c * γ.n i⌉₊ ≤ (m.ideal (X.S.units (γ.n i))).map X.e.reduce := by
    simpa only [units_moving] using γ.tendsto.eventually (sub m k)
  refine ⟨count.image _, fun _ low => Class.defect_cut γ sub fun a k => ?_⟩
  have high := le_trans low k
  specialize near a
  refine ⟨Class.CutsOut.tendsto_of_le sub fun ε p => ?_, G high le_rfl⟩
  have lim {b} (l : b ≤ c) := Germs.tendsto_share_chi (lim_power I γ b) (G high l)
  obtain ⟨b, l, lt, t, le, fin, h⟩ := near _ ((show Continuous fun y => Λ.chi (Λ.line _ γ (X.S.round a) * y) - Λ.chi (Λ.line _ γ (X.S.round a) * power I γ c) by fun_prop).tendsto _
    |>.eventually_lt_const ((sub_self _).trans_lt p))
  refine ⟨t, le, fin, ((((lim l).sub (lim le_rfl)).eventually_le_const lt).and (γ.tendsto.eventually h)).mono fun i ⟨lt, h⟩ =>
    (div_le_div_of_nonneg_right (Nat.cast_le.2 (Submodule.finrank_mono fun f m => ?_)) (γ.volAt_pos ..).le).trans (sub_le_iff_le_add'.1 lt)⟩
  refine ⟨mem_of_good _ (G high l i) ((Mod.good_congr (X.var.O.incl _) ⟨Subtype.val_injective, fun a =>
    ⟨⟨a, by simp [Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg (min_le_right c 0) (γ.n i).cast_nonneg)]⟩, rfl⟩⟩).1 (G high (min_le_left c 0) i)) m.2 ?_, m.2⟩
  rw [units_moving] at m
  exact h f m.2 (by simpa using m.1)

theorem regular_marks : ∃ a₀, ∀ c ∈ Set.Ioc 0 1, ∃ s ⊆ marks f c, γ.RegularFrom (α := Unit) a₀ ((·, 1) '' s) ∧
    γ.cl (α := Unit) (X ⊗ Y).var ((·, 1) '' s) = power (lift (𝟙 X) f).map.imageIdeal γ c := (regular_power γ (lift (𝟙 X) f).map.imageIdeal).imp fun a₀ h c m => by
  obtain ⟨p, cont, -, k⟩ := power_eq γ (lift (𝟙 X) f) (X.dim_tensor Y).symm
  choose P x y using fun (B : ℕ) (b : {b : ℚ // 0 < (b : ℝ) ∧ b < c}) => Jets.exists_points f.map (B + 1) b.2.1 (left_lt_add_div_two.2 b.2.2)
  let t (B b) : Set (X ⊗ Y).S.Mark := (fun q => Jets.coordsMark (q.1.map ((Variety.Map.id _).pair f.map)) q.2) '' SetLike.coe (P B b)
  have le : ⋃ (B) (b), t B b ⊆ marks f c := Set.iUnion₂_subset fun B b _ ⟨q, m, e⟩ => ⟨q.1, q.2, (x B b q m).1, (x B b q m).2.trans_lt (add_div_two_lt_right.2 b.2.2), e⟩
  have sub (m k) := eventually_le_mark f (m := m) (le k)
  refine ⟨_, le, (fun near => ⟨h c m.2 _ sub near (Set.countable_iUnion fun B => Set.countable_iUnion fun b => (P B b).countable_toSet.image _),
    (isCycle_power _ γ _ sub (.of_forall near)).2⟩) fun a U u => ?_⟩
  obtain ⟨d, l, near⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds
    (((show Continuous fun c => 1 - c ^ Y.dim • p c by fun_prop).tendsto c |>.eventually_mem (k c m.1 ▸ u)).and (lt_mem_nhds m.1)))
  obtain ⟨b, l⟩ := exists_rat_btwn (show d < c from l)
  obtain ⟨B, le⟩ := Finite.exists_le (⌈a ·⌉₊)
  have (n : ℕ) (o : 0 < n) (i) : ⌈a i * n⌉ ≤ (B + 1 : ℝ) * n := by grw [Int.ceil_lt_add_one, Nat.ceil_le.1 (le i)]; linarith [(Nat.one_le_cast (α := ℝ)).2 o]
  exact ⟨b, l.2.le, k b (near l).2 ▸ (near l).1, t B ⟨b, (near l).2, l.2⟩, Set.subset_iUnion₂ (s := t) _ _, (Finset.finite_toSet _).image _,
    (eventually_gt_atTop 0).mono fun n o g m k => y B ⟨b, (near l).2, l.2⟩ n o (⌈a · * n⌉) (this n o) g m fun q m => Set.forall_mem_image.1 k m⟩

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels]

theorem dim_regular {a k} {B : Problem X.S F Unit} (r : γ.RegularFrom a B) (l : a + 1 ≤ k) : γ.dim B (fun _ => k) = Λ.chi (Λ.line X.var γ (fun _ => k) * γ.cl _ B) := by
  simpa using Germs.dim_eq_chi (X := X.var) (a := fun _ => k) fun b h => r.2 b fun j => (Nat.cast_le.2 (by omega)).trans (h j)

theorem span_thick : Submodule.span ℝ {γ.cl (X ⊗ Y).var B | (B : Problem (X ⊗ Y).S F Unit) (a) (_ : γ.RegularFrom a B ∧ ∀ c ∈ Set.Ioc 0 1, ∃ s ⊆ marks f c,
    letI W := (·, 1) '' s ∪ B; γ.RegularFrom a W ∧ γ.cl (X ⊗ Y).var W = γ.cl (X ⊗ Y).var B * power (lift (𝟙 X) f).map.imageIdeal γ c)} = ⊤ := by
  refine top_unique ((γ.rational_eq_top _).ge.trans ((Product.span_smoothOn X.S γ _).ge.trans (Submodule.span_mono ?_)))
  rintro _ ⟨B, h, rfl⟩
  obtain ⟨m, flat⟩ := h.flat
  obtain ⟨a, r⟩ := regular_marks γ f
  obtain ⟨b, reg⟩ := h.flat.regular
  refine ⟨B, a + m + 1 + b, ⟨reg.mono (by omega), fun c l => (r c l).imp fun s => .imp_right fun r => ?_⟩, rfl⟩
  have := flat (X ⊗ Y).var (e := (1 : Sym).toEmbedding) (A := ∅) r.1 (by rintro _ ⟨_, _, rfl⟩ _; exact .of_fixed (by simp)) (by simpa using Product.liesOn_univ _)
  rw [Product.copy_refl, r.2] at this
  exact ⟨this.1.mono (by omega), this.2⟩

end Arakelov.Hodge
