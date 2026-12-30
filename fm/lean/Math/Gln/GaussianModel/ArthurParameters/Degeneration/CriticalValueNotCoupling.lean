import Gln.GaussianModel.ArthurParameters.Degeneration.CriticalValuesDense
import Gln.GaussianModel.ArthurParameters.Degeneration.Gluing.SmallCovering
import Gln.GaussianModel.ArthurParameters.Degeneration.HyperplaneSection.Degree
import Gln.GaussianModel.ArthurParameters.Degeneration.HyperplaneSection.SmoothMember

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Carrier Total Glue Filter
open Test (twist)
variable {k : Type} [Field k] [IsGround k] {X : Variety k} [X.Projective] [X.Integral] {Γ H : Type} [Group Γ] [AddCommGroup H] [Module ℂ H]
  {C : X.Covering Γ} [C.Smooth] [C.Small] {ρ : Representation ℂ Γ H} {T : Bool → Cone k} {𝒦 : Carrier C T} {x : ∀ i, (T i).EigenvectorSplitting} {ℓ n : ℕ}
set_option linter.unusedSectionVars false

theorem Datum.Target.degree_eq_zero (hard : Lefschetz C ρ) {D : Datum 𝒦} (N : D.Target) (det : D.R.Detects N.x) {φ : D.cover.Test ρ}
    (fix : twist D.ω φ = φ) (small : N.hom.pull φ ∈ Covering.below _ ρ 1) : N.cover.degreeOn ρ N.V.generic (N.hom.pull φ) = 0 := by
  have : D.cover.Small := inferInstanceAs ((covering D.R).comap D.proj).Small
  obtain ⟨q, pos, free⟩ := exists_free (isClosed_zeros D.cover.I) fun P z => omega_stable (Datum.mem_Z.1 z)
  have z : N.z ∈ D.cover.Z := by simpa using N.hom.mem_Z.1 (mem_Z N.V.generic)
  have deep {P} (l : N.z ≤ P) : D.Deep P := by
    obtain ⟨w, rfl⟩ := (range_pt_cut D.W N.z.ideal).ge l
    exact deep_of_over (over_pt w) (𝒦.core_subset _ (mem_core w))
  have lim : Tendsto (· * q) atTop atTop := tendsto_id.atTop_mul_const' pos
  have large {γ} (m : γ ∈ D.lattice) (r : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ w, D.proj.deg γ + (j * q - r) • D.ω ∈ (N.i.pt w).cone := by
    have e {j} (l : r ≤ j * q) : D.proj.deg γ + (j * q - r) • D.ω = D.proj.deg γ - r • D.ω + j • q • D.ω := by rw [sub_nsmul _ l]; module
    filter_upwards [lim.eventually_ge_atTop r, eventually_free (g := D.proj.deg γ - r • D.ω) (isClosed_Ici (a := N.z)) (fun P l => free P (mem_zeros_of_le z l))
      fun P l => (lim.eventually (((tendsto_sub_atTop_nat r).eventually (deep l γ m)).and (eventually_ge_atTop r))).exists.imp fun j h => by rw [← e h.2]; exact h.1] with j l h w
    exact e l ▸ h _ (le_pt w)
  obtain ⟨γ, lat, member⟩ := N.exists_section det
  obtain ⟨j, ⟨a, b⟩, pencil, l⟩ := (((large lat 0).and (large D.e_mem 1)).and (lim.eventually ((D.exists_pencil (deep le_rfl)).and (eventually_ge_atTop 1)))).exists
  specialize member (j * q - 1)
  rw [Nat.sub_add_cancel l] at member
  exact hard D.W D.theta D.orbifold D.cover D.rational D.covers ((j * q) • D.ω) (fun P z => mul_smul j q D.ω ▸ nsmul_mem (free P z) j) pencil N.z z
    (smooth det.smooth) (member fun w => ⟨a w, b w⟩) φ (nsmul_mem (show D.ω ∈ Stack.fixing φ from fix) _) small

namespace Carrier
variable (f : 𝒦.Eigenform x ρ ℓ n)

theorem Eigenform.against_self {R : 𝒦.Rees} [G : Fact R.Good] {c : 𝒦.Sites} (S : R.Special c) {y} (h : y ∈ (T c.1).probes) :
    C.against ρ ((𝒦.chart c.2).pt ((T c.1).point y)) (f.ξ c.1) =
      ((∑ d ∈ (x c.1).weights, (x c.1).mass d : ℝ) * (x c.1).profile y) • ρ (𝒦.sheet c.2 ((𝒦.chart c.2).pt ((T c.1).point y))) (f.f c.1 c.2) := by
  refine (ρ.apply_bijective (𝒦.sheet c.2 ((𝒦.chart c.2).pt ((T c.1).point y)))⁻¹).1 ?_
  have := congrArg ((T c.1).pairing y) (res_sum_extension (x := x) (ρ := ρ) S (f.f c.1))
  simp only [map_sum, pairing_extension S h, Cone.pairing_tmul] at this
  rw [f.ξ_eq, map_sum, map_sum, this, map_smul, Representation.inv_self_apply, Complex.ofReal_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun d m => (x _).degree_part d m y h]

theorem Eigenform.ne_critical (p : ℕ) [Fact p.Prime] [CharP k p] (hard : Lefschetz C ρ) (dual : ∀ i, (T i).Dual) (z : (T false).Detector)
    (profile : (x false).profile z.z ≠ 0) (dim : ∀ c : 𝒦.Site false, ℓ + ((𝒦.chart c).pt ((T false).point z.z)).dim ≤ X.dim)
    {A N : ℕ} {e w : Bool → ℕ} (pos : 0 < N * A) (deep : ∀ i, ∀ d ∈ (x i).weights, 𝒦.a i * d < N * e i) {R : 𝒦.Rees} (good : R.Good) (S : ∀ c, R.Special c)
    (pol : R.Polarised (fun i => N • 𝒦.side A 0 (w + e) i) fun i => N • 𝒦.side A e w i + (𝒦.L false + 𝒦.L true, 0))
    (det : ∀ c : 𝒦.Site false, R.Detects ((𝒦.chart c).pt ((T false).point z.z)))
    (ne : 𝒦.critical x n A e w N false ≠ (-1) ^ (n + 1) * ∑ d ∈ (x false).weights, (x false).mass d) (ne' : f.b false ≠ 0) :
    f.b false * f.b true ≠ (𝒦.critical x n A e w N false * 𝒦.critical x n A e w N true : ℝ) := fun eq => by
  let h i : 𝒦.Deg := N • 𝒦.side A 0 (w + e) i
  let δ : 𝒦.Deg := (𝒦.L false + 𝒦.L true, fun c => N * e c.1)
  have m i : h i + δ = N • 𝒦.side A e w i + (𝒦.L false + 𝒦.L true, 0) := Prod.ext rfl (funext fun c => by simp [h, δ, side]; split <;> ring)
  let D : Datum 𝒦 := ⟨R, good, h, δ, (funext m ▸ pol :), N * A, pos, fun i => (mul_smul N A (𝒦.L i)).symm, rfl, n⟩
  have : Fact R.Good := ⟨good⟩
  let r i : ℂ := (-1) ^ (n + 1) * 𝒦.critical x n A e w N i
  have sign : ((-1) ^ (n + 1) * (-1) ^ (n + 1) : ℂ) = 1 := by simp [← mul_pow]
  let β i := bif i then -r false else f.b false
  obtain ⟨Ξ, supp, pull, zero⟩ := exists_glue f dual S (fun i => h i + δ) β
    (Bool.forall_bool.2 ⟨⟨N * A + 1, 1, by simp only [h, δ, side, Prod.fst_add, Prod.smul_fst]; module⟩, 1, N * A + 1, by simp only [h, δ, side, Prod.fst_add, Prod.smul_fst]; module⟩) fun i => by
    obtain ⟨P, t, one, solves, deg⟩ := (x i).solve ((N * A + 1) * 𝒦.a i) (𝒦.a i) (n + 1) (-(N * w i)) (N * e i) (deep i)
    refine ⟨P, t, r i, one, fun c => ?_, fun y m => (deg y m).trans (congrArg (· * _) ?_), ?_⟩
    · have sum : (𝒦.chart c).deg (𝒦.L false + 𝒦.L true) = 𝒦.a i • (T i).lam := by
        have a := 𝒦.near c; have b := 𝒦.far c
        cases i <;> simp only [Bool.not] at b <;> simp [a, b]
      simp only [weight, m, Prod.fst_neg, Prod.fst_add, Prod.smul_fst, map_neg, map_add _ (N • _), sum, map_nsmul, side, 𝒦.near, 𝒦.far]
      convert solves using 5 <;> first | module | simp
    · simp only [r, critical]; push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by rw [mul_left_comm, ← mul_pow]; congr 2; ring
    push_cast at eq
    cases i <;> simp only [β, r, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false]
    · ring
    linear_combination eq - 𝒦.critical x n A e w N false * 𝒦.critical x n A e w N true * sign
  obtain ⟨c, fc⟩ := Function.ne_iff.1 f.ne
  have core := pt_mem_core (𝒦 := 𝒦) (c := ⟨false, c⟩) ((T false).memIdealOfMemInvariantSubvarieties z.mem)
  obtain ⟨y, o⟩ := good.up ((𝒦.chart c).pt ((T false).point z.z))
  obtain ⟨P, graph⟩ := Datum.exists_graph (D := D) (S := .univ) core o trivial
  let V : D.Target := ⟨c, _, core, y, o, P, graph⟩
  have : (C.comap (X.cutMap V.x.ideal)).Smooth := ⟨fun x _ => (det c).smooth x (bot_le (α := Ideal _))⟩
  obtain ⟨φ, fix, small, deg⟩ := V.exists_detected (det c).smooth Ξ (fun i => β i • f.ξ i) supp zero (fun i => (pull i).trans (map_smul ..).symm)
    (fun i => Covering.Hom.pull_mem_below (p := p) (C.hom (X.cutMap V.x.ideal)) (Submodule.smul_mem _ _ (f.below i)) (by rw [dim_cut_point]; have : ℓ + V.x.dim ≤ _ := dim c; omega)) (by
      have a : C.against ρ V.x (f.ξ false) = _ := f.against_self (S ⟨false, c⟩) z.mem
      have b : C.against ρ V.x (f.ξ true) = _ := f.meets c _ z.mem
      rw [Fintype.sum_bool, map_add, map_smul, map_smul, a, b, smul_smul, smul_smul, ← add_smul]
      refine smul_ne_zero (fun h => ne (Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero ne' profile) ?_))) ((map_ne_zero_iff _ (ρ.apply_bijective _).1).2 fc)
      simp only [β, r, Bool.cond_true, Bool.cond_false] at h
      push_cast at h ⊢
      linear_combination -(-1) ^ (n + 1) * h - f.b false * (x false).profile z.z * 𝒦.critical x n A e w N false * sign)
  exact deg (V.degree_eq_zero hard (det c) fix small)

theorem exists_gap (p : ℕ) [Fact p.Prime] [CharP k p] {z : (T false).Detector} (degen : 𝒦.Degenerates z) (dual : ∀ i, (T i).Dual)
    (pos : ∀ i, (x i).Positive n) (profile : (x false).profile z.z ≠ 0) (dim : ℓ + ((T false).point z.z).dim ≤ X.dim) {u v : ℝ} (le : 𝒦.bound x n ≤ u) (l : u < v) :
    ∃ t ∈ Set.Ioo u v, ∀ (H : Type) [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ Γ H), Lefschetz C ρ →
      ∀ f : 𝒦.Eigenform x ρ ℓ n, f.b false * f.b true ≠ t := by
  obtain ⟨A, e, w, size, crit⟩ := 𝒦.exists_critical pos le l ((-1) ^ (n + 1) * ∑ d ∈ (x false).weights, (x false).mass d)
  have deep : ∀ᶠ N : ℕ in atTop, ∀ i, ∀ d ∈ (x i).weights, 𝒦.a i * d < N * e i := eventually_all.2 fun i => (eventually_all_finset _).2 fun d _ =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const' (Int.natCast_pos.2 (size i).1)).eventually_gt_atTop _
  obtain ⟨N, ⟨R, good, S, pol, det⟩, ⟨mem, ne⟩, deep, hN⟩ := ((degen.2 A e w size).and_eventually (crit.and (deep.and (eventually_gt_atTop 0)))).exists
  have hA : 0 < A := Nat.pos_of_ne_zero fun h => by
    have a : (0 : ℝ) < e false := mod_cast (size false).1
    have b := (size false).2.1
    simp only [h, Nat.cast_zero, zero_mul] at b; linarith
  have : 0 ≤ 𝒦.bound x n := by have := 𝒦.s_pos; unfold bound; positivity
  exact ⟨_, mem, fun H _ _ ρ hard f eq => f.ne_critical p hard dual z profile (fun c => (Nat.add_le_add_left (degen.1 c) _).trans dim) (Nat.mul_pos hN hA) deep good
    (fun c => (S c).some) pol det ne (fun h => ((this.trans le).trans_lt mem.1).ne' (Complex.ofReal_eq_zero.1 (by rw [← eq, h, zero_mul]))) eq⟩

end Carrier
end ArthurParameters.Cut
