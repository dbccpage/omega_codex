import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Descent

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds
open GaussianFoundations.TestsBoundedBy (even odd)
open MulOpposite (op)
open Submodule (span subset_span)

local notation "I" => ℕ × ℕ × ℕ

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ n : ℕ} {X : Model P d} {X₀ : Model P₀ d₀} {B : Fibration X} {B₀ : Fibration X₀} {s : ℝ} {D : Val B₀.V → ℝ}

structure BaseLink (B₀ : Fibration X₀) (B : Fibration X) extends Link X₀ X where
  base : B₀.Ω →ₒ B.Ω
  emb_base (a : B₀.Ω) : emb B.Ω X.F (base a) = old (emb B₀.Ω X₀.F a)

namespace BaseLink

variable (ℓ : BaseLink B₀ B) (S : B.Square)

abbrev low : B₀.Ω →ₒ X.F := ℓ.old.comp (emb B₀.Ω X₀.F)

theorem low_const (a) : ℓ.low (emb _ _ a) = emb _ _ (ℓ.j a) := (congrArg ℓ.old (B₀.tower a)).trans (ℓ.const a)

def Carries (Z : B.Seed) : Prop := ∀ ⦃D : P₀ → ℝ⦄ ⦃ε : ℝ⦄, IsConvex D → 0 < ε → ∃ (b : ℕ) (s : ℝ), ∃ δ > 0, ∀ η > 0, ∀ᶠ V in X₀.systems D,
  ∀ W ∈ B₀.chart.variety.sections ((b : ℝ) • B₀.cube), ∀ᶠ m in late,
    ∃ N ⊇ ℓ.old '' V, N.Finite ∧ B.Bounded ((ℓ.base '' ·) '' W) η (s * Z.κ m) (tens N (Z.A m)) ∧ ¬HasFewFunctions B.L δ ((s - ε) * Z.κ m) (tens N (Z.A m))

theorem exists_packing {W} (m : W ∈ B₀.chart.variety.sections D) (p : 0 < n) (l : s ≤ n) : ∃ U ∈ B₀.chart.variety.sections D, ∀ ⦃η V⦄ ⦃κ : ℕ⦄, 0 < κ →
    B.Bounded ((ℓ.base '' ·) '' U) η (s * κ) V → ∃ x : B.Packing n × Set B₀.Ω, ∑ j, ‖x.1.e j‖ ≤ s ∧ ‖x.1.y‖ ≤ η ∧ x.2 ∈ W ∧
      ∀ v ∈ span X.kᵐᵒᵖ (ev '' V), ∃ c : Fin n → span X₀.kᵐᵒᵖ x.2, S.Solves x.1 κ (S.x v) (ℓ.low <| c ·) := by
  have lim : Tendsto (fun N : Set B₀.Ω => ev '' N) (B₀.chart.variety.sections D) (B₀.chart.variety.sections D) := fun _ m =>
    ((B₀.chart.variety.eventually_finite _).and (Free.eventually_copy m)).mono fun _ h => let ⟨γ, e⟩ := exists_move_on even h.1.countable; mem_of_eq_of_mem (image_congr e) (h.2 γ)
  refine ⟨_, (lim.comp lim).eventually (Free.eventually_copy m), ?_⟩
  rintro η V κ pos ⟨_, ⟨N, m, rfl⟩, t, ft, size, under⟩
  obtain ⟨u, e, y, γ, sum, small, h⟩ := exists_packed ft pos size under p l
  refine ⟨(⟨u, e, y, ∅⟩, _), sum, small, m γ, fun v i => ?_⟩
  obtain ⟨c, m, d⟩ := h v i
  choose p m k using fun j => ℓ.span_le ℓ.low ℓ.low_const (N := (γ • ·) '' (ev '' (ev '' N))) (z := c j)
    (by simpa only [image_image, map_smul, map_ev, ℓ.emb_base, OpHom.comp_apply] using m j)
  refine ⟨fun j => ⟨p j, m j⟩, ?_⟩
  simpa [Fibration.Square.Solves, ← k, ← ℓ.emb_base, S.x_emb, S.x_base] using map_dvd S.x d

theorem exists_free {κ : I → ℕ} {V : I → Set X.F} (pos : ∀ q, 0 < κ q)
    (h : ∀ η > 0, ∀ W ∈ B₀.chart.variety.sections D, ∀ᶠ q in tripleUltrafilter, B.Bounded ((ℓ.base '' ·) '' W) η (s * κ q) (V q)) :
    ∃ (n : ℕ) (u : Fin n → Ambient X.F S.G tripleUltrafilter κ) (e : Fin n → UltraPower X.k tripleUltrafilter), ∑ j, ‖e j‖ ≤ s ∧
      Ambient.of X.F tripleUltrafilter κ (S.x '' V ·) ≤ span _ (range fun j => op (emb _ (UltraPower X.F tripleUltrafilter) (e j)) • u j) ∧
      ∀ w : I → X.F, (∀ᶠ q in tripleUltrafilter, w q ∈ span X.kᵐᵒᵖ (ev '' V q)) → ∃ c : Fin n → I → B₀.Ω, (∀ j, Tendsto (fun q => ({c j q} : Set B₀.Ω)) tripleUltrafilter (B₀.chart.variety.sections D)) ∧
        S.vec κ (S.x <| w ·) = ∑ j, op (emb _ (UltraPower X.F tripleUltrafilter) (e j) * .mk tripleUltrafilter (ℓ.low <| c j ·)) • u j := by
  have (C : Pads X₀.k B₀.V) (D) : (C.sections D).IsCountablyGenerated := inferInstance
  obtain ⟨W, basis⟩ := @exists_antitone_basis _ _ (this B₀.chart.variety.toPads D)
  obtain ⟨n, n0, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop s)).exists
  have : Nonempty (B.Packing n) := ⟨0, 0, 0, ∅⟩
  obtain ⟨x, k⟩ := exists_diagonal_choice_eventually (p := fun k q (x : B.Packing n × Set B₀.Ω) => ∑ j, ‖x.1.e j‖ ≤ s ∧ ‖x.1.y‖ ≤ 1 / (k + 1) ∧ x.2 ∈ W k ∧
      ∀ v ∈ span X.kᵐᵒᵖ (ev '' V q), ∃ c : Fin n → span X₀.kᵐᵒᵖ x.2, S.Solves x.1 (κ q) (S.x v) (ℓ.low <| c ·)) fun j =>
    let ⟨U, m, k⟩ := ℓ.exists_packing S (basis.mem j) n0 large
    (h _ (Nat.one_div_pos_of_nat (n := j)) U m).mono fun q b => (k (pos q) b).imp fun _ h _ l => ⟨h.1, h.2.1.trans (Nat.one_div_le_one_div l), basis.2 l h.2.2.1, h.2.2.2⟩
  have small : Tendsto (fun q => ‖(x q).1.y‖) tripleUltrafilter (𝓝 0) := Metric.tendsto_nhds.2 fun ε p =>
    let ⟨j, l⟩ := exists_nat_one_div_lt p; (k j).mono fun _ h => by simpa using h.2.1.trans_lt l
  refine ⟨n, fun j => S.vec κ fun q => S.x ((x q).1.u j), fun j => .mk tripleUltrafilter (x · |>.1.e j),
    le_of_tendsto (tendsto_finsetSum _ fun _ _ => UltraPower.tendsto_rank ..) ((k 0).mono fun _ h => h.1), fun v i => ?_, fun w m => ?_⟩
  · obtain ⟨z, m, rfl⟩ := S.mem_of.1 i
    obtain ⟨c, e⟩ := ((k 0).mono fun q h => S.exists_solves (x := (x q).1) (κ := κ q) (forall_mem_image.2 (forall_mem_image.2 fun v i =>
      let ⟨_, d⟩ := h.2.2.2 _ (subset_span ⟨v, i, rfl⟩); ⟨_, map_ev S.x v ▸ d⟩)) (m q)).choice
    rw [S.vec_of_solves small e]
    exact Submodule.sum_mem _ fun j _ => by rw [MulOpposite.op_mul, mul_smul]; exact Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
  obtain ⟨c, e⟩ := Filter.skolem.1 (((k 0).and m).mono fun q h => h.1.2.2.2 _ h.2)
  exact ⟨fun j => (c · j), fun j => tendsto_single (basis.1.tendsto_right_iff.2 fun j _ => (k j).mono fun _ h => h.2.2.1) (c · j |>.2), S.vec_of_solves small e⟩

end BaseLink

end FormsAsCovers.Summit.Far
