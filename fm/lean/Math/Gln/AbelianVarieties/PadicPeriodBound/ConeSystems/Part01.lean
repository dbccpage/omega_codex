import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.LongChainFlat
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedDistance

open Fintype Finset
open scoped NNReal
noncomputable section
namespace PeriodBoundConeSystems.EG
open AbcFoundations HCone Classical HeightLimitLattices HeightLimitLattices.Nm PeriodBoundGradedLattices.Ar
variable {F : Type} [Field F] {Ω : Type} [Fintype Ω] {w : ℕ} (ν : UniformizingLabelling Ω w) (W : LeveledPartitionPartyModel F)

theorem inf_iff {ι α : Type} (s : Finset ι) (V : ι → Setoid α) (a b) : (s.inf V) a b ↔ ∀ i ∈ s, V i a b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ h => absurd h (by simp), fun _ => trivial⟩
  | insert i s _ ih => rw [Finset.inf_insert, Setoid.inf_iff_and, ih]; simp
theorem wp_ext {ι ι' : Type} [Fintype ι] [Fintype ι'] {n : ι → ℕ} {n' : ι' → ℕ} {V V'}
    (h : ∀ m, 0 < m → ∀ a b, (∀ i, m ≤ n i → V i a b) ↔ ∀ i, m ≤ n' i → V' i a b) : wp n V univ = wp n' V' univ := by
  funext t
  unfold wp
  split_ifs with a
  · rfl
  · refine Setoid.ext fun x y => ?_
    rw [inf_iff, inf_iff]
    simpa only [mem_filter, mem_univ, true_and, ← Nat.ceil_le] using h ⌈t⌉₊ (Nat.ceil_pos.2 (not_le.1 a)) x y
def TP (Fl : ℕ → Setoid Ω) (I : ℕ) : LeveledPartitionParty Name :=
  wp (fun n : Fin I => I - 1 - n) (fun n => vr ν.e ((Fl (n + 1)).comap Prod.fst)) univ
omit [Fintype Ω] in
theorem coneSystems_lemma2 (Fl I) : (TP ν Fl I).Plus := ⟨_, wp_on _ fun _ _ => partitionVariable_on _ _⟩
omit [Fintype Ω] in
theorem coneSystems_lemma1 (Fl : ℕ → Setoid Ω) (I) (g : Equiv.Perm Ω) (h : ∀ m ≤ I, ∀ a b, Fl m (g.symm a) (g.symm b) ↔ Fl m a b) :
    W.mv (ν.π g) (W.F (TP ν Fl I)) = W.F (TP ν Fl I) := by
  have key : ∀ ω, (ν.e (rs ν.I ((ν.π g).1.symm ω))).1 = g.symm (ν.e (rs ν.I ω)).1 := fun ω => by
    have := congrArg Prod.fst (ν.hπ g ((ν.π g).1.symm ω))
    rw [Equiv.apply_symm_apply] at this
    rw [this]; simp
  rw [W.mv_F _ (coneSystems_lemma2 ν Fl I)]
  refine congrArg _ (funext fun t => ?_)
  simp only [LeveledPartitionParty.move, TP, wp]
  split_ifs
  · exact le_antisymm (fun _ _ x => (ν.π g).1.symm.injective x) bot_le
  · refine Setoid.ext fun x y => ?_
    refine (inf_iff _ _ _ _).trans (Iff.trans ?_ (inf_iff _ _ _ _).symm)
    refine forall₂_congr fun i _ => ?_
    change Fl _ (ν.e _).1 (ν.e _).1 ↔ Fl _ (ν.e _).1 (ν.e _).1
    rw [key, key, h _ i.2]

structure Dg (Fl : ℕ → Setoid Ω) (I : ℕ) {K : Type} {Γ : K → Type} (z : Ω → Fin I → ∀ k, Γ k) : Prop where
  unif : Unif z
  flag : ∀ m ≤ I, ∀ a b, Fl m a b ↔ ∀ n : Fin I, n.1 < m → z a n = z b n
def Is {I : ℕ} {K : Type} {Γ : K → Type} (z : Ω → Fin I → ∀ k, Γ k) (J : Set (Fin I × K)) (Y : Setoid Ω) : Prop :=
  ∀ a b, Y a b ↔ ∀ i ∈ J, z a i.1 i.2 = z b i.1 i.2
variable {Fl : ℕ → Setoid Ω} {I : ℕ} {K : Type} [Fintype K] {Γ : K → Type} [∀ k, Fintype (Γ k)] {z : Ω → Fin I → ∀ k, Γ k}
abbrev vz (z : Ω → Fin I → ∀ k, Γ k) (i : Fin I × K) : Var Name :=
  vr ν.e (Setoid.ker fun ω : Ω × Fin w.factorial => z ω.1 i.1 i.2)
theorem Dg.core (h : Dg Fl I z) : ∃ Ψ : (Fin I × K → ℝ≥0) → W.M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧
    (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧
    (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ i : Fin I × K, Real.log (card (Γ i.2)) * ((a i : ℝ) - b i) ^ 2) ∧
    (∀ J Y, Is z J Y → Ψ (J.indicator 1) = W.F (ν.par Y)) ∧
    (∀ n : _ → ℕ, Ψ (fun i => n i) = W.F (wp n (vz ν z) univ)) ∧
    Ψ (fun i => (I - 1 - i.1 : ℕ)) = W.F (TP ν Fl I) := by
  have u : Unif fun (ω : Ω × Fin w.factorial) (i : Fin I × K) => z ω.1 i.1 i.2 :=
    ((Nm.unif_fst _).compP h.unif).compP (unif_equiv
      ⟨fun x (i : Fin I × K) => x i.1 i.2, fun x n k => x (n, k), fun _ => rfl, fun _ => rfl⟩)
  obtain ⟨Ψ, ad, sm, ds, ind⟩ := flatV ν.e W (fun (i : Fin I × K) (ω : Ω × Fin w.factorial) => z ω.1 i.1 i.2) u
  have ind' : ∀ J Y, Is z J Y → Ψ (J.indicator 1) = W.F (ν.par Y) := fun J Y H => (ind J).trans (by
    unfold UniformizingLabelling.par
    congr 3
    exact Setoid.ext fun a b => (funext_iff.trans Subtype.forall).trans (H a.1 b.1).symm)
  have wt : ∀ n : _ → ℕ, Ψ (fun i => n i) = W.F (wp n (vz ν z) univ) := fun n =>
    wp_flat ν.e W _ u n Ψ ad sm fun i => by
      refine (congrArg Ψ ?_).trans (ind' {i} (Setoid.ker fun ω => z ω i.1 i.2) fun a b => by simp [Setoid.ker_def])
      funext x
      simp [Set.indicator_apply, Pi.single_apply]
  refine ⟨Ψ, ad, sm, ds, ind', wt, (wt _).trans (congrArg _ (wp_ext fun m hm a b => ⟨fun x n hn => ?_, fun x i hi => ?_⟩))⟩
  · exact (h.flag _ n.2 _ _).2 fun n' l => funext fun k => x (n', k) (by dsimp only; omega)
  · exact congrFun ((h.flag _ i.1.2 _ _).1 (x i.1 hi) i.1 (Nat.lt_succ_self _)) i.2
def sd (Γ : K → Type) [∀ k, Fintype (Γ k)] (J J' : Set (Fin I × K)) : ℝ :=
  ∑ i : Fin I × K, if i ∈ J ↔ i ∈ J' then 0 else Real.log (card (Γ i.2))
theorem Dg.flat (h : Dg Fl I z) {J J' Y Y'} (a : Is z J Y) (a' : Is z J' Y') :
    dist (W.F (ν.par Y)) (W.F (ν.par Y')) ^ 2 = sd Γ J J' ∧ (∀ n, 0 < n →
      PeriodBoundGradedLattices.dG (PeriodBoundGradedLattices.chn (W.F (TP ν Fl I)) n) (2 * n) (W.F (ν.par Y)) (W.F (ν.par Y')) = dist (W.F (ν.par Y)) (W.F (ν.par Y'))) ∧
    ∀ Y'', Disjoint J J' → Is z (J ∪ J') Y'' → W.F (ν.par Y'') = W.F (ν.par Y) ⊞₂ W.F (ν.par Y') := by
  obtain ⟨Ψ, ad, sm, ds, ind, -, tp⟩ := h.core ν W
  rw [← ind _ _ a, ← ind _ _ a', ← tp]
  refine ⟨(ds _ _).trans (sum_congr rfl fun i _ => ?_), fun n hn => PeriodBoundGradedLattices.Gd.flat _ _ _ n hn fun t => ?_, fun Y'' d x => ?_⟩
  · by_cases p : i ∈ J <;> by_cases p' : i ∈ J' <;> simp [p, p']
  · rw [← sm, ← ad, ← ad, ← sq_eq_sq₀ dist_nonneg dist_nonneg, ds, ds]
    simp
  · rw [← ind _ _ x, ← ad, Set.indicator_union_of_disjoint d]; rfl
theorem Dg.nrm (h : Dg Fl I z) : nrm (W.F (TP ν Fl I)) ^ 2 ≤ I ^ 3 * ∑ k, Real.log (card (Γ k)) := by
  obtain ⟨Ψ, -, sm, ds, -, -, tp⟩ := h.core ν W
  have z0 : Ψ 0 = 0 := by simpa using sm 0 0
  rw [← tp, HCone.nrm, ← z0, ds, sum_prod_type]
  refine (sum_le_sum (g := fun _ => (I : ℝ) ^ 2 * ∑ k, Real.log (card (Γ k))) fun n _ => ?_).trans_eq (by simp; ring)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_comm, Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (by dsimp only; omega)) 2) (Real.log_natCast_nonneg _)
omit [Fintype K] [∀ k, Fintype (Γ k)] in
theorem Dg.lev (h : Dg Fl I z) (J : Set (Fin I × K)) {m} (hm : 0 < m) (a b) :
    (∀ i : Fin I × K, m ≤ (if i ∈ J then 1 else 0) + (I - 1 - i.1) → z a i.1 i.2 = z b i.1 i.2) ↔
      ∀ n : Fin I, n.1 + m = I → Fl n a b ∧ ∀ k, (n, k) ∈ J → z a n k = z b n k := by
  refine ⟨fun x n e => ⟨(h.flag _ n.2.le _ _).2 fun n' l => funext fun k => x (n', k) (by dsimp only; omega),
    fun k p => x (n, k) (by rw [if_pos p]; dsimp only; omega)⟩, fun x i l => ?_⟩
  have := i.1.2
  have b1 : m ≤ I := by split_ifs at l <;> omega
  obtain ⟨p, q⟩ := x ⟨I - m, by omega⟩ (by dsimp only; omega)
  by_cases c : i.1.1 < I - m
  · exact congrFun ((h.flag _ (by dsimp only; omega) _ _).1 p i.1 c) i.2
  · have e : (⟨I - m, by omega⟩ : Fin I) = i.1 := Fin.ext (by split_ifs at l <;> dsimp only <;> omega)
    rw [e] at q
    exact q i.2 (by by_contra c'; rw [if_neg c'] at l; omega)
theorem Dg.near {K' : Type} [Fintype K'] {Γ' : K' → Type} [∀ k, Fintype (Γ' k)] {z' : Ω → Fin I → ∀ k, Γ' k}
    (h : Dg Fl I z) (h' : Dg Fl I z') {J J' Y Y'} (a : Is z J Y) (a' : Is z' J' Y')
    (e : ∀ (n : Fin I) a b, Fl n a b → ((∀ k, (n, k) ∈ J → z a n k = z b n k) ↔ ∀ k, (n, k) ∈ J' → z' a n k = z' b n k)) :
    W.F (ν.par Y) ⊞₂ W.F (TP ν Fl I) = W.F (ν.par Y') ⊞₂ W.F (TP ν Fl I) := by
  obtain ⟨Ψ, ad, -, -, ind, wt, tp⟩ := h.core ν W
  obtain ⟨Ψ', ad', -, -, ind', wt', tp'⟩ := h'.core ν W
  conv_lhs => rw [← ind _ _ a, ← tp, ← ad]
  conv_rhs => rw [← ind' _ _ a', ← tp', ← ad']
  refine ((congrArg Ψ ?_).trans (wt fun i => (if i ∈ J then 1 else 0) + (I - 1 - i.1))).trans
    (Eq.trans (congrArg _ (wp_ext fun m hm x y => ?_)) ((congrArg Ψ' ?_).trans (wt' fun i => (if i ∈ J' then 1 else 0) + (I - 1 - i.1))).symm)
  · funext i; simp [Set.indicator_apply]
  · exact (h.lev J hm _ _).trans (Iff.trans (forall₂_congr fun n _ => and_congr_right (e n _ _)) (h'.lev J' hm _ _).symm)
  · funext i; simp [Set.indicator_apply]
theorem near_le : ∃ m : ℝ, 0 ≤ m ∧ ∀ (F : Type) [Field F] (W : LeveledPartitionPartyModel F) (x : LeveledPartitionParty Name) (y y' : W.M.F) (n : ℕ), x.Plus → 0 < n →
    y ⊞₂ W.F x = y' ⊞₂ W.F x → PeriodBoundGradedLattices.dG (PeriodBoundGradedLattices.chn (W.F x) n) (2 * n) y y' ≤ 2 * (nrm (W.F x) ^ 2 / n * m + 1) := by
  obtain ⟨m, m0, hm⟩ := dist_clip_le_norm_sq_div
  refine ⟨m, m0, fun F _ W x y y' n p hn e => (PeriodBoundGradedLattices.Gd.near _ _ _ _ hn).trans ?_⟩
  rw [e, dist_self, show mass (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one]
  have := hm F W (W.F x) n ⟨1, _, p, (one_smul _ _).symm⟩ (by exact_mod_cast hn)
  rw [NNReal.coe_natCast] at this
  linarith

end PeriodBoundConeSystems.EG
