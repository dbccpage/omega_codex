import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.FractionNorms
noncomputable section
open Filter Topology ArtinSoluble.C.Rec ArtinSoluble.C.Rec.Disc
open scoped Nat
namespace ArtinSoluble.Z.K.ResidueDiscCover
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {ι G V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [T2Space V]

namespace Frame
variable (S : Frame p ι G V) (𝒰 : Subalgebra ℂ_[p] (G → ℂ_[p]))

structure Lvl where
  hol : ∀ f ∈ 𝒰, f ∈ S.D.hol
  max : ∀ f ∈ 𝒰, ∀ r : ℝ, (∀ a, ‖f (S.v a)‖ ≤ r) → ∀ x, ‖f x‖ ≤ r
  Λ : OpenAddSubgroup V
  compact : IsCompact (Λ : Set V)
  R : Set (G → ℂ_[p])
  one : 1 ∈ R
  int : ∀ f ∈ R, f ∈ S.D.int
  good : ∀ f ∈ R, f ∈ 𝒰 ∧ S.Step f ∧ ∀ a b, a - b ∈ Λ → f (S.v a) = f (S.v b)
  flip : ∀ f ∈ R, ∀ a, (fun x => f (S.v a - x)) ∈ R
  t : ι → G → ℂ_[p]
  par : ∀ i, t i ∈ R ∧ t i 0 = 0
  span : ∀ f ∈ R, ∃ g : ι → G → ℂ_[p], (∀ i, g i ∈ R) ∧ ∀ x, f x - f 0 = ∑ i, g i x * t i x
  existsVanishingOnTorsion : ∀ j : ℕ, j ≠ 0 → ∃ Δ ∈ R, Δ 0 = j ^ Fintype.card ι ∧ ∀ a, j • a ∈ Λ → a ∉ Λ → Δ (S.v a) = 0

open scoped Classical

def ind (p : ℕ) [Fact p.Prime] (Λ : OpenAddSubgroup V) (j : ℕ) (x : V) : ℂ_[p] := if j • x ∈ Λ then 1 else 0

variable {j : ℕ} {Ψ ν ν' : V → ℂ_[p]} {f Δ : G → ℂ_[p]} {s s' : Finset V} {r ε : ℝ}

theorem ind_spec {Λ : OpenAddSubgroup V} (c : IsCompact (Λ : Set V)) (h : j ≠ 0) :
    ind p Λ j ∈ locallyConstantCompactSupport p V ∧ ‖S.fr 0 1 (ind p Λ j)‖ = ‖(j : ℂ_[p]) ^ Fintype.card ι‖ * ‖S.fr 0 1 (ind p Λ 1)‖ := by
  have m : ind p Λ 1 ∈ locallyConstantCompactSupport p V := by convert ind_mem (p := p) c Λ.isOpen; ext; simp [ind, Set.indicator]
  rw [show ind p Λ j = fun x => ind p Λ 1 (0 + j • x) by ext; simp [ind]]
  exact ⟨S.aff_mem m 0 h, (S.norm_aff 0 m (one_mem _) 0 h).trans (by simp)⟩

theorem ind_pos (d : S.SimpleFractionsDense) (h : j ≠ 0) : 0 < ‖S.fr 0 1 (ind p S.Λ j)‖ := by
  rw [(S.ind_spec S.compact h).2]
  refine mul_pos (norm_pos_iff.2 (by simp [h])) (norm_pos_iff.2 fun z => ?_)
  obtain ⟨Ψ, m, l⟩ := d (.single ⟨1, fun _ => one_pos⟩) _ one_half_pos
  rw [S.of_balls _ m fun a _ => tendsto_const_nhds.congr fun N => ?_] at l
  · have := M.norm_le_iff.1 l ⟨1, fun _ => one_pos⟩
    norm_num [M.single_apply] at this
  have n := pow_ne_zero N S.m_ne
  have := S.norm_aff 0 (S.ball_mem a N) (one_mem _) a n
  rw [show (fun x => (S.ball a N).indicator 1 (a + S.m ^ N • x)) = ind p S.Λ 1 from
    funext fun x => (Set.indicator_image (f := 1) (S.affine a n).injective).trans (by simp [ind, Set.indicator])] at this
  exact Eq.symm (by simpa [S.m_ne] using (congrArg norm z).symm.trans this)

namespace Lvl
variable {S 𝒰} (L : Lvl S 𝒰)

def steps : Submodule ℂ_[p] (G → ℂ_[p]) where
  carrier := {f | f ∈ 𝒰 ∧ S.Step f ∧ ∀ a b, a - b ∈ L.Λ → f (S.v a) = f (S.v b)}
  zero_mem' := ⟨zero_mem _, fun Ψ _ => (S.D.mul_const 0 _).trans (by simp), by simp⟩
  add_mem' h k := ⟨add_mem h.1 k.1, fun Ψ m => by
    rw [(S.isFin 0 m).add_mul (L.hol _ h.1) (L.hol _ k.1), h.2.1 _ m, k.2.1 _ m, ← map_add, ← add_mul]; rfl,
    fun a b m => by simp [h.2.2 a b m, k.2.2 a b m]⟩
  smul_mem' c _ h := ⟨𝒰.smul_mem h.1 c, fun Ψ m => ((S.isFin 0 m).mul_mul (ReciprocityFractions.cmem c) (L.hol _ h.1)).trans (by
    rw [S.D.mul_const, h.2.1 _ m, ← map_smul, ← smul_mul_assoc]; rfl), fun a b m => by simp [h.2.2 a b m]⟩

def fn (s : Finset V) (ν : V → ℂ_[p]) : V → ℂ_[p] := ∑ a ∈ s, ν a • fun x => ind p L.Λ 1 (x - a)

theorem fn_mem : L.fn s ν ∈ locallyConstantCompactSupport p V := sum_mem fun a _ => Submodule.smul_mem _ _ <| by
  simpa [neg_add_eq_sub] using S.aff_mem (S.ind_spec L.compact one_ne_zero).1 (-a) one_ne_zero

theorem mul_fn (h : f ∈ L.steps) : S.D.mul f (S.fr 0 1 (L.fn s ν)) = S.fr 0 1 (L.fn s (f ∘ S.v * ν)) := by
  rw [h.2.1 _ L.fn_mem, fn, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => funext fun x => ?_)
  by_cases m : x - a ∈ L.Λ
  · simp [ind, m, h.2.2 _ _ m]
  · simp [ind, m]

theorem exists_fn (m : Ψ ∈ locallyConstantCompactSupport p V) (h : ∀ a b, a - b ∈ L.Λ → Ψ a = Ψ b) : ∃ s : Finset V, (∀ a ∈ s, Ψ a ≠ 0) ∧ L.fn s Ψ = Ψ := by
  classical
  have F : ((↑) '' Ψ.support : Set (V ⧸ L.Λ.1)).Finite := (m.2.image QuotientAddGroup.continuous_mk).finite_of_discrete.subset (Set.image_mono subset_closure)
  have E (x : V) (c : V ⧸ L.Λ.1) : x - c.out ∈ L.Λ ↔ x = c := (QuotientAddGroup.eq_iff_sub_mem (N := L.Λ.1)).symm.trans (by simp)
  have e (x : V) : Ψ (x : V ⧸ L.Λ.1).out = Ψ x := (h _ _ ((E _ _).2 rfl)).symm
  refine ⟨F.toFinset.map ⟨_, Quotient.out_injective⟩, Finset.forall_mem_map.2 fun c m => ?_, funext fun x => ?_⟩
  · obtain ⟨x, k, rfl⟩ := F.mem_toFinset.1 m
    exact (e x).trans_ne k
  simp only [fn, Finset.sum_map, Finset.sum_apply, Pi.smul_apply, ind, one_smul, Function.Embedding.coeFn_mk, E, smul_eq_mul, mul_boole]
  rw [Finset.sum_ite_eq, e, ite_eq_left_iff]
  exact fun n => by_contra fun z => n (F.mem_toFinset.2 ⟨x, Ne.symm z, rfl⟩)

structure Fit (j : ℕ) (Δ : G → ℂ_[p]) : Prop where
  ne : j ≠ 0
  mem : Δ ∈ L.R
  zero : Δ 0 = j ^ Fintype.card ι
  off : ∀ a, j • a ∈ L.Λ → a ∉ L.Λ → Δ (S.v a) = 0

theorem exists_compatible_level (h : j ≠ 0) : ∃ Δ, L.Fit j Δ := (L.existsVanishingOnTorsion j h).imp fun _ k => ⟨h, k.1, k.2.1, k.2.2⟩

variable {L} in
def Fit.conv (_ : L.Fit j Δ) (s : Finset V) (ν : V → ℂ_[p]) (x : G) : ℂ_[p] := (∑ a ∈ s, ν a * Δ (x - S.v a)) / j ^ Fintype.card ι

variable {L} in
theorem Fit.pos (h : L.Fit j Δ) : 0 < ‖(j : ℂ_[p]) ^ Fintype.card ι‖ := norm_pos_iff.2 (by simp [h.ne])

variable {L} in
theorem Fit.conv_mem (h : L.Fit j Δ) (s ν) : h.conv s ν ∈ L.steps := by
  convert L.steps.smul_mem ((j : ℂ_[p]) ^ Fintype.card ι)⁻¹ (sum_mem fun a (_ : a ∈ s) => L.steps.smul_mem (ν a) (L.good _ (L.flip _ (L.flip _ h.mem 0) a)))
  ext; simp [conv, div_eq_inv_mul]

variable {L} in
theorem Fit.conv_ind (h : L.Fit j Δ) (k : ∀ a ∈ s, j • a ∈ L.Λ) (ν) : h.conv s ν ∘ S.v * ind p L.Λ j = L.fn s ν := by
  ext x
  simp only [conv, fn, Pi.mul_apply, Function.comp, Finset.sum_div, Finset.sum_mul, Finset.sum_apply, ← map_sub]
  refine Finset.sum_congr rfl fun a m => ?_
  have : j • x ∈ L.Λ ↔ j • (x - a) ∈ L.Λ := by rw [smul_sub, sub_eq_add_neg, add_mem_cancel_right (neg_mem (k a m))]
  simp only [ind, Pi.smul_apply, this, one_smul]
  generalize x - a = y
  by_cases m : y ∈ L.Λ
  · simp [m, nsmul_mem m, (L.good _ h.mem).2.2 y 0 (by simpa), h.zero, h.ne]
  · simp +contextual [m, h.off y _ m]

theorem norm_le (h : ∀ f ∈ L.R, ‖∑ a ∈ s, ν a * f (S.v a) - ∑ a ∈ s', ν' a * f (S.v a)‖ ≤ r) :
    ‖S.fr 0 1 (L.fn s ν) - S.fr 0 1 (L.fn s' ν')‖ ≤ r * ‖S.fr 0 1 (ind p L.Λ 1)‖ := by
  obtain ⟨N, a, b⟩ := ((S.absorb s.finite_toSet.isCompact L.Λ.mem_nhds_zero).and (S.absorb s'.finite_toSet.isCompact L.Λ.mem_nhds_zero)).exists
  obtain ⟨Δ, F⟩ := L.exists_compatible_level (pow_ne_zero N S.m_ne)
  generalize S.m ^ N = j at *
  have m := sub_mem (F.conv_mem s ν) (F.conv_mem s' ν')
  have I := S.ind_spec L.compact F.ne
  rw [← map_sub, ← F.conv_ind a, ← F.conv_ind b, ← sub_mul, ← Pi.sub_comp, ← m.2.1 _ I.1]
  refine (Disc.norm_mul_le (L.hol _ m.1) (L.max _ m.1 (r / ‖(j : ℂ_[p]) ^ Fintype.card ι‖) fun x => ?_) _).trans_eq ?_
  · rw [Pi.sub_apply, Fit.conv, Fit.conv, ← sub_div, norm_div]
    gcongr
    exact (h _ (L.flip _ F.mem x) :)
  · rw [I.2, ← mul_assoc, div_mul_cancel₀ _ F.pos.ne']

theorem t_lt (i x) : ‖L.t i x‖ < 1 :=
  (mem_radical_iff ⟨_, L.int _ (L.par i).1⟩ x).1 ((mem_radical_iff _ 0).2 (by simp [(L.par i).2]))

theorem sum_le (d : 0 < ‖S.fr 0 1 (ind p L.Λ 1)‖) (r0 : 0 < r) (h : ‖S.fr 0 1 (L.fn s ν)‖ ≤ r * ‖S.fr 0 1 (ind p L.Λ 1)‖) :
    ∀ f ∈ L.R, ‖∑ a ∈ s, ν a * f (S.v a)‖ ≤ r := by
  let θ (a : ι × s) := L.t a.1 (S.v a.2)
  have T := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg θ) ((pi_norm_lt_iff one_pos).2 fun _ => L.t_lt _ _)
  obtain ⟨N, k⟩ := (s.eventually_all.2 fun a _ => (T.mul_const ‖ν a‖).eventually_le_const (u := r) (by simpa)).exists
  induction N generalizing ν with
  | zero => exact fun f m => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0.le fun a i =>
      mul_comm (ν a) _ ▸ Symb.mul_le (Symb.le_one (L.int f m) _) (by simpa using k a i)
  | succ N ih =>
    have A (i) := @ih (L.t i ∘ S.v * ν) (by
      rw [← L.mul_fn (L.good _ (L.par i).1)]; exact (Symb.norm_mul_int (L.int _ (L.par i).1) _).trans h) fun a m => le_trans (by
        rw [pow_succ, mul_assoc, Pi.mul_apply, norm_mul]; gcongr; exact norm_le_pi_norm θ (i, ⟨a, m⟩)) (k a m)
    have B (f) (m : f ∈ L.R) : ‖∑ a ∈ s, ν a * f (S.v a) - (∑ a ∈ s, ν a) * f 0‖ ≤ r := by
      obtain ⟨g, m, e⟩ := L.span f m
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_sub, e, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0.le fun i _ => 
        le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun _ _ => by simp; ring)) (A i _ (m i))
    have C := (le_iff (L.norm_le (s := s) (ν := ν) (r := r) (s' := {0}) (ν' := fun _ => ∑ a ∈ s, ν a) (by simpa using B))).1 h
    simp only [fn, Finset.sum_singleton, sub_zero, map_smul, norm_smul] at C
    intro f m
    simpa [mul_comm (f 0)] using Ser.add_le' (B f m) (Symb.mul_le (Symb.le_one (L.int f m) 0) (le_of_mul_le_mul_right C d))

variable {L} (F : L.Fit j Δ) (d : 0 < ‖S.fr 0 1 (ind p L.Λ j)‖)
include F d

theorem Fit.sum_le (r0 : 0 < r) (h : ‖S.fr 0 1 (L.fn s ν)‖ ≤ r * ‖S.fr 0 1 (ind p L.Λ j)‖) :
    ∀ f ∈ L.R, ‖∑ a ∈ s, ν a * f (S.v a)‖ ≤ r * ‖(j : ℂ_[p]) ^ Fintype.card ι‖ := by
  rw [(S.ind_spec L.compact F.ne).2] at h d
  exact L.sum_le (pos_of_mul_pos_right d F.pos.le) (mul_pos r0 F.pos) (by rwa [mul_assoc])

theorem Fit.conv_int (h : ‖S.fr 0 1 (L.fn s ν)‖ ≤ ‖S.fr 0 1 (ind p L.Λ j)‖) : F.conv s ν ∈ S.D.int :=
  mem_int.2 ⟨L.hol _ (F.conv_mem s ν).1, L.max _ (F.conv_mem s ν).1 _ fun x => by
    rw [conv, norm_div, div_le_iff₀ F.pos]
    exact (F.sum_le d one_pos (h.trans_eq (one_mul _).symm) _ (L.flip _ F.mem x) :)⟩

theorem Fit.close (m : f ∈ S.D.int) (ε0 : 0 < ε)
    (h : ‖S.D.mul f (S.fr 0 1 (ind p L.Λ j)) - S.fr 0 1 (L.fn s ν)‖ ≤ ε * ‖S.fr 0 1 (ind p L.Λ j)‖) :
    ‖S.fr 0 1 (L.fn s ν) - S.D.mul (F.conv s ν) (S.fr 0 1 (ind p L.Λ j))‖ ≤ ε * ‖S.fr 0 1 (ind p L.Λ j)‖ := by
  have I := S.ind_spec L.compact F.ne
  obtain ⟨u, hu, e⟩ := L.exists_fn I.1 fun a b m => by
    simp only [ind, show j • a = j • b + j • (a - b) by module, add_mem_cancel_right (nsmul_mem m j)]
  conv_lhs => rw [← e, L.mul_fn (F.conv_mem s ν)]
  rw [I.2, ← mul_assoc]
  refine L.norm_le fun g hg => ?_
  have F' : L.Fit j fun x => Δ (S.v 0 - x) := ⟨F.ne, L.flip _ F.mem 0, by simp [F.zero], fun a => by simpa using F.off (-a)⟩
  have E := L.mul_fn (s := u) (ν := ind p L.Λ j) (L.good g hg)
  rw [e] at E
  have i := F'.conv_int d ((congrArg norm E).symm.trans_le (Symb.norm_mul_int (L.int g hg) _))
  have i' := sub_mem (L.int g hg) i
  have := Symb.norm_mul_sub i' h
  rw [← Symb.mul_mul i' m, mul_comm _ f, Symb.mul_mul m i', Symb.sub_mul' (L.int g hg) i, E, (F'.conv_mem _ _).2.1 _ I.1,
    F'.conv_ind (by simpa [ind] using hu), sub_self, show S.D.mul f 0 = 0 from (Symb.mulL m).map_zero, zero_sub, norm_neg,
    L.mul_fn (sub_mem (L.good g hg) (F'.conv_mem _ _))] at this
  refine le_of_eq_of_le (congrArg _ ?_) (F.sum_le d ε0 this 1 L.one)
  simp only [Pi.mul_apply, Function.comp, Pi.sub_apply, Pi.one_apply, mul_one, sub_mul, Finset.sum_sub_distrib, conv, Finset.sum_div,
    Finset.sum_mul, map_zero, zero_sub, neg_sub]
  rw [Finset.sum_comm]
  exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

end Lvl

theorem periodic (m : Ψ ∈ locallyConstantCompactSupport p V) : ∀ᶠ t in 𝓝 0, ∀ a, Ψ a ≠ 0 → Ψ (t + a) = Ψ a :=
  (m.2.eventually_forall_of_forall_eventually (x₀ := (0 : V)) (P := fun t a => Ψ (t + a) = Ψ a) fun a _ =>
    (((m.1.comp_continuous continuous_add).sub (m.1.comp_continuous continuous_snd)).eventually_eq (0, a)).mono fun _ h => by
      simpa [sub_eq_zero] using h).mono fun _ h a n => h a (subset_closure n)

theorem onto (d : S.SimpleFractionsDense) (H : ∀ j : ℕ, j ≠ 0 → ∃ L : Lvl S 𝒰, ∀ a, j • a ∈ L.Λ ↔ a ∈ S.Λ) (m : f ∈ S.D.int) :
    S.D.Approx {g | g ∈ 𝒰 ∧ g ∈ S.D.int} f := fun ρ l ε ε0 => by
  have A {Ψ} (m : Ψ ∈ locallyConstantCompactSupport p V) {i} (n : i ≠ 0) : ∃ (L : Lvl S 𝒰) (j Δ : _) (s : Finset V), L.Fit j Δ ∧ ind p L.Λ j = ind p S.Λ i ∧
      (∀ a ∈ s, Ψ a ≠ 0) ∧ L.fn s Ψ = Ψ := by
    obtain ⟨N, h⟩ := (S.absorb S.compact (periodic m)).exists
    have n' := pow_ne_zero N S.m_ne
    obtain ⟨L, e⟩ := H _ n'
    have (a b : V) (m : a - b ∈ L.Λ) (z : Ψ b ≠ 0) : Ψ a = Ψ b := by
      obtain ⟨c, hc⟩ := (S.homeo _ n').surjective (a - b)
      dsimp only at hc
      simpa [hc] using h c ((e c).1 (hc ▸ m)) b z
    obtain ⟨s, k⟩ := L.exists_fn m fun a b m => by
      have := And.intro (this a b m) (this b a (sub_mem_comm_iff.1 m))
      by_cases z : Ψ b = 0
      exacts [by_contra fun n => n (this.2 (z ▸ n)).symm, this.1 z]
    obtain ⟨Δ, F⟩ := L.exists_compatible_level (mul_ne_zero n' n)
    exact ⟨L, _, Δ, s, F, by ext; simp only [ind, mul_smul, e], k⟩
  obtain ⟨α, δ, δ0, D⟩ := detect S.D l ε0
  obtain ⟨Ψ, hΨ, c⟩ := d α δ δ0
  obtain ⟨N, hN⟩ := (S.absorb hΨ.2 S.Λ.mem_nhds_zero).exists
  have n := pow_ne_zero N S.m_ne
  generalize S.m ^ N = i at n hN
  have I := (S.ind_spec S.compact n).1
  have pos := S.ind_pos d n
  obtain ⟨g, hg, B, hB, e⟩ : ∃ g ∈ S.D.hol, ∃ B, (∀ x, ‖g x‖ ≤ B) ∧ S.D.mul g (S.fr 0 1 (ind p S.Λ i)) = S.fr 0 1 Ψ := by
    obtain ⟨L, j, Δ, s, F, e, z, k⟩ := A hΨ n
    refine ⟨_, L.hol _ (F.conv_mem s Ψ).1, (∑ a ∈ s, ‖Ψ a‖ * 1) / ‖(j : ℂ_[p]) ^ Fintype.card ι‖, fun x => ?_, ?_⟩
    · rw [Lvl.Fit.conv, norm_div]
      gcongr
      exact norm_sum_le_of_le _ fun _ _ => norm_mul_le_of_le le_rfl (Symb.le_one (L.int _ F.mem) _)
    rw [(F.conv_mem s Ψ).2.1 _ I, ← e, F.conv_ind fun a m => ?_, k]
    simpa [ind, show i • a ∈ S.Λ from hN a (subset_closure (z a m))] using congrFun e a
  have B0 := (norm_nonneg _).trans (hB 0)
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt δ0 (B * ‖S.fr 0 1 (ind p S.Λ i)‖)
  obtain ⟨Φ, hΦ, c'⟩ := d (S.D.mul f (S.fr 0 1 (ind p S.Λ i))) _ (mul_pos (lt_min η0 one_pos) pos)
  obtain ⟨L, j, Δ, s, F, E, -, k⟩ := A hΦ n
  rw [← E] at c' pos hη e I
  rw [← k] at c'
  have i := F.conv_int pos ((le_iff (c'.trans (mul_le_of_le_one_left pos.le (min_le_right _ _)))).1 (Symb.norm_mul_int m _))
  have i' := sub_mem m i
  refine ⟨_, ⟨(F.conv_mem s Φ).1, i⟩, D _ i' ((le_iff (Symb.norm_mul_sub i' c)).2 ?_)⟩
  rw [← e, ← (S.isFin 0 I).mul_mul (mem_hol i') hg, mul_comm, (S.isFin 0 I).mul_mul hg (mem_hol i'), Symb.sub_mul' m i]
  refine (Disc.norm_mul_le hg hB _).trans (le_trans ?_ hη.le)
  have := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le c' (F.close pos m (lt_min η0 one_pos) c'))
  rw [sub_add_sub_cancel] at this
  rw [mul_assoc, mul_comm _ η]
  gcongr
  exact this.trans (by gcongr; exact min_le_left _ _)

end Frame
end ArtinSoluble.Z.K.ResidueDiscCover
