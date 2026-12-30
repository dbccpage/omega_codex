import Gln.GaussianModel.Arakelov.Currents.CycleModels.KoszulSubspaces
import Gln.GaussianModel.Arakelov.ThetaMultipliers.PureClosure

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace Arakelov.Current
open Filter Topology Theta Theta.Core Pres GaussianVarieties CategoryTheory

theorem faithful {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r} {x : 𝒜.Axes r} {T : 𝒜.Mod Λ} (h : TorsionFree x T .univ) : Steps.Faithful x ⟨.id _, id⟩ T :=
  fun a m z => by
    choose e z using z
    refine (map_eq_zero_iff _ T.emb_injective).1 (mem_of_pow (z := (T.ops <| x.axis ·)) (L := fun _ : ℤ => ⊥) (u := 1) (a := 0) (by simp) (fun _ _ => .map (.all ..) _) _ e (Nat.lt_succ_self _)
      (fun _ _ v z => funext fun a => h a trivial _ fun j => (T.op_apply rfl v).symm.trans (congrFun (z j) _)) fun j => ?_)
    rw [← map_pow, T.ops_emb _ rfl]; exact (congrArg _ (z j)).trans (map_zero _)

theorem exists_pureClosure_data (R : Type) [Ring R] [Algebra Qbar R] [Multipliers R] (r n : ℕ) : ∃ (K : Heart.Bundle R r) (w : ℕ), IsLinear K ∧ ∀ {A Λ : Type} [Ring A] [Ring Λ] {𝒜 : Graded ℚ A}
    (x : 𝒜.Axes r) (T : (𝒜.tensor R).Mod Λ) (o : ℚ), x.IsRegular → x.cone = .nonneg ℚ → x.unit = 1 → TorsionFree (x.tensor R) T .univ →
      letI X := system K (x.tensor R) (fresh R 𝒜); ∃ M : ∀ a, Submodule Λ (∀ i, T ((X.twist a).src i)),
        (∀ a b (g : X.twist a ⟶ X.twist b), ∀ m ∈ M a, mat T _ _ (val g) m ∈ M b) ∧
        (∀ a, ∀ m ∈ M a, mat T _ (X.twist a).tgt X.rel m = 0 ∧ ∃ (P : Pres _) (g : P ⟶ X.twist a) (k : _), mat T P.src P.tgt P.rel k = 0 ∧ mat T _ _ (val g) k = m ∧
          ∀ᶠ d in 𝓝 0, ∀ k, mat T (d + P.src ·) (d + P.tgt ·) P.rel k = 0 → mat T _ _ (val g) k ∈ M (a + d)) ∧
        ∀ a, |a - o| ≤ n → (mat T ((low K (x.tensor R) w).twist a).src _ (val (cover K (x.tensor R) (fresh R 𝒜) w) :)).range ≤ M a ∧
          ∀ z : ∀ U, _, (∀ U, z U ∈ M (x.from a U)) → (∀ i, T.koszul (x.tensor R).form (x.from a · + X.src i) (z · i) = 0) →
            ∃ y : ∀ U, _, (∀ U, y U ∈ M (x.from a U)) ∧ ∀ i, T.koszul (x.tensor R).form (x.from a · + X.src i) (y · i) = (z · i) := by
  obtain ⟨m, e⟩ : ∃ m, m = n + r + 1 := ⟨_, rfl⟩
  obtain ⟨k, h⟩ := Multipliers.out (R := R) r
  obtain ⟨Θ, -, h⟩ := h (2 * m + r + 3 + (r + 1) * (r + 1))
  have high := h.high
  have : 0 ≤ ((r + 1) * (r + 1) : ℤ) := by positivity
  push_cast at high
  have t : 0 ≤ Θ.t := by omega
  refine ⟨_, 2 * m + r + 4, isLinear Θ, fun {_ _ _ _ 𝒜} x T o reg cone unit free => ?_⟩
  have big := isRegular_tensor (R := R) reg
  obtain ⟨𝒢, opens, good, exact⟩ := Θ.exists_kanExtension_regularity_data (c := fresh R 𝒜) (n := 2 * m) (𝓕 := 𝓝 0) big t
    (fun e l => fine_tensor (b := 2 * m + 1) Θ.1 h.two reg (Set.mem_of_eq_of_mem (by module) l) (by push_cast; omega)) (o - m)
    (mem_of_superset (Icc_mem_nhds neg_one_lt_zero one_pos) fun _ h => by simpa [Graded.Axes.ball, Graded.Axes.window, cone, unit, neg_le_iff_add_nonneg] using h) (pure_le_nhds _)
    (by simpa [nhds_prod_eq] using tendsto_add (a := (0 : ℚ)) (b := 0))
  let H := o - m + (Θ.t + (r + 1) * Θ.c) • x.unit
  have zero a : ∀ m ∈ tors (x.tensor R) H T a, m = 0 := by
    obtain ⟨⟨k, p⟩, N, q⟩ := exists_nat_ge (H - a), exists_nat_ge |a|
    refine tors_eq_zero _ H T (N := N + k) (fun a _ => free a trivial) k a ?_ (by simp [cone, unit]; linarith)
    constructor <;> simp [cone, unit] <;> linarith [abs_le.1 q, Nat.cast_nonneg (α := ℚ) k]
  have inj a : Function.Injective ((tors (x.tensor R) H T).proj a) := (injective_iff_map_eq_zero _).2 fun m z => zero a m ((Submodule.Quotient.mk_eq_zero _).1 z)
  have all {P : Pres (x.tensor R)} (p : 𝒢.good P) {k} (z : mat T P.src P.tgt P.rel k = 0) : k ∈ Core.pure H T 𝒢 P := by
    have F : Steps.Faithful (x.tensor R) ⟨.id _, id⟩ T := faithful free
    refine mem_pure.2 ⟨P, p, 𝟙 P, ⟨_, fun n => funext fun j => (hom_mat (tors _ H T).proj k j).symm.trans ?_⟩, by rw [Steps.map_id]⟩
    exact (congrArg _ (congrFun (F.mat_null z n) j)).trans (map_zero _)
  have solves {P : Pres (x.tensor R)} {k} (h : k ∈ Core.pure H T 𝒢 P) : mat T P.src P.tgt P.rel k = 0 := funext fun j => zero _ _ (rel_mem_tors h j)
  refine ⟨fun a => Core.pure H T 𝒢 _, fun _ _ g _ h => mat_mem_pure h g, fun a v h => ⟨solves h, ?_⟩, fun a l => ⟨?_, fun z => ?_⟩⟩
  · obtain ⟨P, p, g, k, e⟩ := Core.mem_pure.1 h
    obtain ⟨u, eq⟩ := Function.Surjective.piMap (fun _ => Submodule.mkQ_surjective _) k.1
    refine ⟨P, g, u, solves (mem_pure.2 ⟨P, p, 𝟙 P, k, by rw [Steps.map_id, ← eq]; rfl⟩), funext fun j => inj _ ((hom_mat ..).trans (.trans ?_ (congrFun e j))),
      (opens _ p).mono fun d p k z => ?_⟩
    · rw [Steps.coe_map, ← eq]; rfl
    obtain ⟨b, rfl⟩ : ∃ b, b - a = d := ⟨d + a, by simp⟩
    rw [add_sub_cancel]; exact mat_mem_pure (all p z) (move g b)
  · rintro _ ⟨v, rfl⟩
    have low : o - m - (r + 5) • x.unit - (a + (Θ.bundle.tw 2 - (2 * m + r + 4 : ℕ)) • x.unit) ∈ x.cone := by
      rw [Θ.tw_two, e]; simp only [cone, unit, AddSubmonoid.mem_nonneg, zsmul_eq_mul, nsmul_eq_mul]; push_cast; linarith [abs_le.1 l, Nat.cast_nonneg (α := ℚ) r]
    refine mat_mem_pure (pure_free (good _ rfl fun _ => low) (fun b o u k => ?_) v) (twistMap (cover Θ.bundle _ (fresh R 𝒜) _) a)
    obtain ⟨s, z⟩ := (Filter.eventually_all.2 k.2).exists
    have := (fine_cols (e := b - Θ.t • x.unit) (P := (Theta.low Θ.bundle _ (2 * m + r + 4)).twist a) (fresh R 𝒜) Θ big t fun _ =>
      Set.mem_of_eq_of_mem (by simp only [H]; module) (add_mem (add_mem o low) (x.zsmul_mem_cone (m := (r + 1) * Θ.c + 1) (by positivity)))).reg.eq_zero (v := (u · ()))
        ((mem_cols ..).2 fun i => Graded.cast (k.1 i ())) (fun j => (rels_pow _ _ _ j s _).trans (funext fun i => by
          obtain ⟨_, -, z⟩ := z j; simpa using congr($z i ()).symm)) le_rfl
    exact Matrix.ext fun i _ => congrFun this i
  have exact (k : ℕ) (le : k ≤ r + 1) := exact (a + k • x.unit) (by
    qify at le e; constructor <;> simp [cone, unit] <;> linarith [abs_le.1 l, Nat.cast_nonneg (α := ℚ) k]) (top (x.tensor R) (tors (x.tensor R) H T).quot)
  exact exact_pure (by have := (exact 0 bot_le).1; rwa [zero_smul, add_zero] at this) (fun U => (exact _ (card_finset_fin_le U)).2 (closed_top _ _ T)) fun _ _ => zero _

end Arakelov.Current
