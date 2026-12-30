import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Top

open Grand Grand.Limit Filter Topology Main Fibres Products.Lat Second
open Robustness.Polytopes (Thetas)
open Real (exp exp_pos)

variable {G : Given} (Θ : Choices G → Thetas G.n) (early : ∀ C A, Θ { C with atlases := A } = Θ C)

theorem _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.zero_fading {C : Choices G} {A : C.FilterPositions} (S : Support A) (a : ℂ) : 0 ∈ fading S a :=
  ⟨_, IsConvex.zero, fun _ _ _ p => .of_forall fun _ => ⟨0, abs_zero.trans_le p.le, .of_forall fun _ => by intros; simp⟩⟩

set_option maxHeartbeats 3200000 in
theorem _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.signals_of : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], ∃ Φ : ℝ → ℝ, Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ ∀ A : C.FilterPositions,
    ∃ 𝓛 : (Fin 2 → Choices.signs) → Set (ℕ → PolarisedTester C.Top), (∀ a, 0 ∈ 𝓛 a) ∧ ∀ k > 0, ∀ g, ∃ s, ∀ Q₁, IsFit C k Q₁ → ∃ r₁, ∀ Q : Fin 2 → _, Q 1 = Q₁ → IsFit C k (Q 0) →
      ∀ (Ψ : ∀ a, A.FarTestFamily a (𝓛 a)) p (𝒰 : Filter ℕ) [𝒰.NeBot], 𝒰 ≤ periodic C.S → ∀ᶠ H in polars C.Top, C.top.IsBig H.1 →
        ∃ F : C.Frame Q H, F.frame.r₁ = r₁ ∧ F.pad = p ∧ Tendsto F.L F.frame.𝒰 𝒰 ∧ Signals F Ψ Φ g s := by
  filter_upwards [eventually_ready G] with C ready _
  obtain ⟨Φ, μ, κ, pκ, h₁, h₂, h₃, close, mean⟩ := ready.exists_mean
  refine ⟨Φ, h₁, h₂, h₃, fun A => ?_⟩
  obtain ⟨S⟩ : Nonempty (Support A) := inferInstance
  refine ⟨fun a => fading S (a 0), fun a => UnramifiedPlaces.PotentialAutomorphy.Empty.zero_fading S _, fun k pk w => ?_⟩
  obtain ⟨B, pB, edge⟩ := ready.exists_edge S
  choose V edge dom using edge
  obtain ⟨c, fits, layer⟩ := ((ready.eventually_fits pk pB).and (ready.eventually_layer S)).exists
  obtain ⟨m, pm, em⟩ : ∃ m > 0, (fdeg G.n : ℝ) / (∫ t, C.bandData.window (frank G.n) t) = m := ⟨_, div_pos (by simp [G.bases.two]) (C.bandData.integral_window_pos _), rfl⟩
  have pg := gain_pos (C := C); have p : 0 < gain C * m * κ := by positivity
  obtain ⟨e, low, K, s, stages⟩ := ready.exists_stages p c w
  refine ⟨s, fun Q₁ first => ?_⟩
  obtain ⟨k₁, s₁⟩ := first.shape
  refine ⟨k₁ * 8 - 1, ?_⟩
  rintro Q rfl other Ψ pad 𝒰 _ le
  have fit : ∀ i, IsFit C k (Q i) := Fin.forall_fin_two.2 ⟨other, first⟩
  obtain ⟨⟨k₀, s₀⟩, N, big⟩ := And.intro other.shape (eventually_all.2 (fit · |>.big)).exists
  have := fun a => (Ψ a).second.countable
  obtain ⟨M, lim, slow, quiet⟩ := exists_ratio S (J := Σ a, (Ψ a).second.J) le _ fun j => ((Ψ j.1).second.mem j.2).2
  filter_upwards [exists_frame C ready.charts (k := ![k₀, k₁]) (fit · |>.plus.1) (Fin.forall_fin_two.2 ⟨s₀ 0, s₁ 1⟩)
    pad ⟨B, pB, edge⟩ (le.trans inf_le_left) lim slow, quiet, layer, eventually_all.2 stages,
    eventually_all.2 fun a : Choices.signs => ready.hasLifts a, eventually_countable_forall.2 fun n => eventually_deg (C.top.isBig_chart n).1,
    eventually_countable_forall.2 fun i : ℕ × ℕ => mean (A.y₁ + i.2) (S.core i.1),
    eventually_countable_forall.2 fun L => (eventually_deg (edge L).1.1).and (eventually_deg (dom L).1)] with H frame quiet layer stages lifts chart mean mem large
  obtain ⟨F, count, same, rim, ours⟩ := frame large
  replace fits := fits (F := F) p (fit · |>.plus) (fit · |>.most) ours fun L => rim ▸ (edge L).2
  refine ⟨F, count, same, ours.lim, isFull fits ours ours.polytope big chart, (lifts · ours fits), e, low, K, fun δ o => ?_⟩
  obtain ⟨h, g, R, layer, eq⟩ := layer F p δ o
  have depth (n) := mul_nonneg o.1.le (F.pos n).2.1.le
  have eff (n) := (smul_nonneg (depth n) (S.core _).nonneg).trans (eq n).2.1.ge
  obtain ⟨D, eD⟩ : ∃ D : _ → Deg H, ∀ n, (D n).1 = (δ * F.N' n) • (S.W (F.L n) ⊔ 0) :=
    ⟨fun n => ⟨_, Submodule.smul_mem _ _ ((Submodule.add_mem_iff_right _ (mem (F.L n)).1).1 (mem _).2)⟩, fun _ => rfl⟩
  have sub (n) : (R n).1 ≤ D n := (eq n).2.1.trans_le ((smul_le_smul_of_nonneg_left (S.le _).1 (depth n)).trans (eD n).ge)
  have wall (n) : Transport.Dom (C.top.self.all.rich H) (F.frame.deg Products.First.ray n) (D n) := by
    have k := Divisors.add_mem (F.frame.two.isConvex n) (((plus_lens C 0 (F.pos n).2.1.le).add (plus_rest F n)).add ((edge (F.L n)).1.smul (mul_nonneg (sub_nonneg.2 o.2) (F.pos n).2.1.le))).1
    change IsConvex ((F.frame.deg _ n).1 + (D n).1) ∧ IsConvex ((F.frame.deg _ n).1 - (D n).1)
    rw [deg_ray, ours.round, eD, rim]
    refine And.imp (fun c => ?_) (fun c => ?_) (dom (F.L n)) <;> exact (congrArg IsConvex (by module)).mp (Divisors.add_mem k (Divisors.smul_mem (depth n) c))
  refine ⟨fun a n => filtered A.weights (fun j => plain C a (A.y₁ + j) H (twice C a 0 (R n)) / (δ * F.N' n * κ)) (2 * F.L n), ?_, fun a =>
    (stages a ours fits layer fun n => ⟨(eq n).1, eff n, (eq n).2.2⟩).imp fun E ⟨each, signal⟩ => ⟨fun σ => ⟨(each σ).1, 
      ⟨D, fun n => ⟨(eff n).trans (sub n), ?_⟩, fun ψ => ?_⟩, (each σ).2.2⟩, fun x n => ?_⟩⟩
  · obtain ⟨B, bound⟩ := A.weights.bounded
    have late (j) := (tendsto_position A.y₁ j).comp (ours.lim.mono_right (le.trans inf_le_left))
    refine (Finset.sum_const_zero (M := ℝ) ▸ tendsto_finsetSum .univ fun (j : Fin A.weights.m) _ => bdd_le_mul_tendsto_zero' B (.of_forall fun n => bound ↑(2 * F.L n) j) (close.comp (late j))).congr' ?_
    filter_upwards [eventually_all.2 fun j : Fin A.weights.m => ((late j).eventually_gt_atTop 1).and ((ours.lim.mono_right le).eventually (avoids_position (A := A) (y := A.y₁) (by simp) j (c := 3) (by norm_num)))] with n k
    simp only [filtered]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_div, mean (F.L n, _) (k j).1 (k j).2 large _ (depth n) _ (eq n).2.1, mul_div_cancel_left₀ _ (mul_pos (mul_pos o.1 (F.pos n).2.1) pκ).ne']
    exact mul_sub ..
  · have kills : Model.Over.Kills ((E σ).M n) (D n) := fun _ _ l => (each σ).2.1 n _ _ ((add_le_add_right (sub n) _).trans l)
    exact ⟨kills, wall n⟩
  · rw [show F.t₂ (Ψ a) ψ = ((Ψ a).second.c ψ.1).sum fun j c => c • F.scaled 2 ((Ψ a).second.x j).1 from funext fun n => by
      simp [Choices.Frame.t₂, Choices.Frame.scaled, Flight.test, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm (legUnit * _ * _)]]
    exact (cancelling ..).sum_mem fun j _ => Submodule.smul_mem _ _ (quiet ⟨a, j⟩ ours fun n => ⟨_, depth n, eD n⟩)
  obtain ⟨y, signal⟩ := signal (F.τ₂ (Ψ a) (Ψ a).plain) x n
  rw [signal, Choices.Frame.τ₂, (Ψ a).test_plain, em]
  simp only [Choices.Frame.scaled, FactorWithLines.basic, filtered, Option.elim, Pi.smul_apply, Finset.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum, scales, Scales.unit]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨⟨_, _, -⟩, _⟩ := And.intro (F.pos n) o.1
  rw [← ready.plain_twist large a _ y]; field_simp [legUnit_pos.ne']

include early in
theorem _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.signals : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], ∃ Φ : ℝ → ℝ, Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ ∀ A : C.FilterPositions,
    ∃ 𝓛 : (Fin 2 → Choices.signs) → Set (ℕ → PolarisedTester C.Top), (∀ a, 0 ∈ 𝓛 a) ∧ ∀ r > (0 : ℕ), ∀ g, ∃ s, ∀ᶠ j in atTop, ∀ n₁ R₁, IsPolytope R₁ → R₁ ∘ C.total.val n₁ ∈ Set.Icc 0 majorant →
      ∃ r₁, ∀ᶠ j₂ in atTop, ∀ n R, IsPolytope R → R ∘ C.total.val n ∈ Set.Icc 0 majorant →
      ∀ (Ψ : ∀ a, A.FarTestFamily a (𝓛 a)) p (𝒰 : Filter ℕ) [𝒰.NeBot], 𝒰 ≤ periodic C.S →
      ∀ᶠ H in polars C.Top, C.top.IsBig H.1 →
        ∃ F : C.Frame ![C.polytope (Θ C) r j₂ + R ∘ C.total.val n, C.polytope (Θ C) r j + R₁ ∘ C.total.val n₁] H,
          F.frame.r₁ = r₁ ∧ F.pad = p ∧ Tendsto F.L F.frame.𝒰 𝒰 ∧ Signals F Ψ Φ g s := by
  filter_upwards [UnramifiedPlaces.PotentialAutomorphy.Empty.signals_of, eventually_isFit Θ early] with C h fit _
  refine h.imp fun Φ ⟨a, b, c, h⟩ => ⟨a, b, c, fun A => (h A).imp fun 𝓛 => .imp_right fun h r p g => ?_⟩
  obtain ⟨k, pos, fit⟩ := fit r p
  have more {Q n R} (x : IsFit C k Q) (poly : IsPolytope R) (m : R ∘ C.total.val n ∈ Set.Icc 0 majorant) :=
    x.add (l := 1) poly m.1 (.of_le (legs_chain C ▸ Robustness.Polytopes.legs_nonneg _) (m.2.trans (one_smul ..).ge))
  exact (h (k + 1) (by positivity) g).imp fun s h => fit.mono fun j x _ _ poly m => (h _ (more x poly m)).imp fun _ h => fit.mono fun j₂ y n R poly m => h ![_, _] rfl (more y poly m)

end FormsAsCovers.Summit.Near.Top
