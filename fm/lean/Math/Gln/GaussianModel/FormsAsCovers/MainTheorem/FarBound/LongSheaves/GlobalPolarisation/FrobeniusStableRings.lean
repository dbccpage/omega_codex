import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.WallTestNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Defect
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.ProfileTests

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global
open Filter Transport
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open Fibres (polars)

variable {P₀ P ι : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d₀ d : ℕ} [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d}
  (f : Line.Product ι X₀ X) [f.IsPerfect] {H : (convex P).Convex} {u : P → ℝ}

theorem convex_of_hasSum {J : Type} {v : J → P → ℝ} {a : J → ℝ} (c : ∀ i, IsConvex (v i)) (sum : Summable a) (le : ∀ i p, |v i p| ≤ a i * majorant p) (eq : ∀ p, HasSum (v · p) (u p)) :
    IsConvex u := Divisors.limit_mem fun ε pos => by
  obtain ⟨s, near⟩ := (Metric.tendstoUniformly_iff.1 (tendstoUniformly_tsum (f := fun i p => v i p / majorant p) sum fun i p => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (majorant_pos p), div_le_iff₀ (majorant_pos p)]; exact le i p) ε pos).exists
  refine ⟨∑ i ∈ s, v i, (convex P).Convex.sum_mem fun i _ => c i, fun p => (div_le_iff₀ (majorant_pos p)).1 ?_⟩
  simpa [Real.dist_eq, tsum_div_const, (eq p).tsum_eq, ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos (majorant_pos p)] using (near p).le

structure IsStable (H : (convex P).Convex) : Prop where
  big : X.IsBig H.1
  middle : H.1 ∘ middle f ∈ Deg H
  stretch (m : ℤ) : H.1 ∘ f.stretch (2 ^ m) ∈ Deg H

theorem convex_stretch (c : IsConvex u) (m : ℤ) : IsConvex (u ∘ f.stretch (2 ^ m)) := (f.frobenius (by positivity)).hom.isPull.convex c

theorem frequently_stable : ∃ᶠ H in polars P, IsStable f H := fun bad => by
  obtain ⟨_, cF, bad⟩ := Fibres.exists_polar bad
  obtain ⟨U, big, mem⟩ := Fibres.exists_big_polar X (Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) cF))
  have cM := convex_middle f U.2
  obtain ⟨G, eG⟩ : ∃ G, U.1 + U.1 ∘ middle f = G := ⟨_, rfl⟩
  have cG : IsConvex G := eG ▸ IsConvex.add U.2 cM; have G0 p : 0 ≤ G p := eG ▸ add_nonneg (big.2 _) (big.2 _)
  obtain ⟨M, M0, near⟩ := ((eventually_ge_atTop 0).and (eventually_near f cG)).exists
  obtain ⟨A, size⟩ := ((convex_middle f cG).add ((convex_tips f).const_mul M0)).exists_size
  let c (m : ℤ) : ℝ := 4⁻¹ ^ m.natAbs
  have c0 m : 0 < c m := by positivity
  have sum : Summable fun m : ℤ => (2⁻¹ : ℝ) ^ m.natAbs * A := .mul_right _ (.of_nat_of_neg (by simpa using summable_geometric_two) (by simpa using summable_geometric_two))
  have le (m : ℤ) p : c m * G (f.stretch (2 ^ m) p) ≤ 2⁻¹ ^ m.natAbs * A * majorant p := by
    have := tips_nonneg f p
    calc _ ≤ c m * (2 ^ m.natAbs * G (middle f p) + M * (2 ^ m.natAbs * tips f p)) := by
          grw [sub_le_iff_le_add'.1 (le_of_abs_le (near _)), tips_stretch, middle, f.fst_stretch]
          gcongr
          exacts [le_mul_of_one_le_left (G0 _) (one_le_pow₀ one_le_two), by simpa [-Nat.cast_natAbs] using zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (Int.le_natAbs (a := m))]
      _ = 2⁻¹ ^ m.natAbs * (G (middle f p) + M * tips f p) := by rw [show (2⁻¹ : ℝ) = 4⁻¹ * 2 by norm_num, mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (le_of_abs_le (size p)) (by positivity)).trans (mul_assoc ..).ge
  choose H eq using fun p => (sum.mul_right _).of_nonneg_of_le (fun m => mul_nonneg (c0 m).le (G0 _)) (le · p)
  have convex {a : ℤ → ℝ} {K : ℝ} {u : P → ℝ} (K0 : 0 ≤ K) (range : ∀ m, a m ∈ Set.Icc 0 (K * c m)) (e : ∀ p, HasSum (fun m => a m * G (f.stretch (2 ^ m) p)) (u p)) : IsConvex u :=
    convex_of_hasSum (fun m => (convex_stretch f cG m).const_mul (range m).1) (sum.mul_left K) (fun m p => by
      have := G0 (f.stretch (2 ^ m) p)
      grw [Function.comp, abs_of_nonneg (mul_nonneg (range m).1 this), (range m).2, mul_assoc, le]; linarith) e
  have cH : IsConvex H := convex zero_le_one (fun m => ⟨(c0 m).le, (one_mul _).ge⟩) eq
  have above : IsConvex (H - G) := convex (a := fun m => if m = 0 then 0 else c m) zero_le_one (fun m => by split <;> simp [(c0 m).le]) fun p => by simpa [c] using hasSum_ite_sub_hasSum (eq p) 0
  have low : U.1 ≤ H := fun p => le_trans (by simpa [c, ← eG] using big.2 (middle f p)) (le_hasSum (eq p) 0 fun m _ => mul_nonneg (c0 m).le (G0 _))
  have dom {u : P → ℝ} {K : ℝ} (K0 : 0 ≤ K) (x : IsConvex u) (y : IsConvex (K • H - u)) : u ∈ Deg ⟨H, cH⟩ := ⟨K, (cH.const_mul K0).add x, y⟩
  refine bad ⟨H, cH⟩ (Fibres.deg_le (dom zero_le_one U.2 ((above.add cM).congr fun _ => by simp [← eG]; ring)) mem)
    ⟨⟨cH, big.2.trans low, big.3.trans_le (Summit.Free.vol_mono (X := X) U.2 cH low)⟩, ?_, fun l => dom (K := 4 ^ l.natAbs) (by simp) (convex_stretch f cH l) ?_⟩
  · refine Set.mem_of_eq_of_mem (funext fun p => (eq (middle f p)).tsum_eq.symm.trans ?_)
      (Submodule.smul_mem _ ((∑' m, c m) * 2) (dom zero_le_one cM ((above.add U.2).congr fun _ => by simp [← eG]; ring)))
    simp only [← eG, Pi.add_apply, Function.comp, middle, Line.Product.stretch, f.fst_pair, f.υ_pair, Pi.zero_def, mul_zero, tsum_mul_right, Pi.smul_apply, smul_eq_mul]; ring
  refine convex (a := fun m => 4 ^ l.natAbs * c m - c (m - l)) (K := 4 ^ l.natAbs) (by simp) (fun m => ⟨sub_nonneg.2 ((inv_mul_le_iff₀ (by simp)).1 ?_), sub_le_self _ (c0 _).le⟩) fun p => ?_
  · rw [← inv_pow, ← pow_add]; exact pow_le_pow_of_le_one (by simp) (by norm_num) (by omega)
  refine (((eq p).mul_left (4 ^ l.natAbs)).sub ((Equiv.subRight l).hasSum_iff.2 (eq (f.stretch (2 ^ l) p)))).congr_fun fun m => ?_
  rw [Function.comp, Equiv.subRight_apply, f.stretch_stretch, ← zpow_add₀ two_ne_zero, sub_add_cancel]; ring

namespace IsStable
variable {f} (s : IsStable f H) {p : Deg H}

include s in
theorem fits (mem : ∀ e, Line.pole f.υ e ∈ Deg H) : f.lines.Fits ⟨H.1 ∘ (f.pair · 0), f.convex H.2⟩ H := ⟨((convex P₀).polar ⟨_, f.convex H.2⟩).2, s.middle, mem⟩

abbrev deg (m : ℤ) : Deg H →ₗ[ℝ] Deg H := (f.frobenius (r := 2 ^ m) (by positivity)).hom.isPull.deg (s.stretch m)

theorem deg_deg {m l : ℤ} (e : l + m = 0) (p) : s.deg m (s.deg l p) = p := Subtype.ext <| funext fun _ => congrArg p.1 <| by
  rw [f.stretch_stretch, ← zpow_add₀ two_ne_zero, e, zpow_zero, f.stretch_one]

theorem ample (am : IsAmple (X.self.all.rich H) p) (m) : IsAmple (X.self.all.rich H) (s.deg m p) := by
  obtain ⟨⟨c, c0, x⟩, K, K0, -, y⟩ := And.intro am ((eventually_gt_atTop 0).and ((IsAmple.polar (A := X.self.all.rich H)).eventually (s.deg (-m) ((convex P).polar H)))).exists
  have nef {a} (k : a ∈ (X.self.all.rich H).nef) : s.deg m a ∈ (X.self.all.rich H).nef := convex_stretch f k m
  refine ⟨c / K, by positivity, Set.mem_of_eq_of_mem ?_ (add_mem (nef x) (PointedCone.smul_mem _ (div_pos c0 K0).le (nef y)))⟩
  rw [map_sub, map_sub, map_smul, map_smul, s.deg_deg (neg_add_cancel m), smul_sub, smul_smul, div_mul_cancel₀ _ K0.ne', sub_add_sub_cancel]; rfl

end FormsAsCovers.Summit.Far.Global.IsStable
