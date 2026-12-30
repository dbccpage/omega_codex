import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariants.Basic
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariants.SemilinearMaps
noncomputable section
namespace ArtinAllFields.Zeta.DerivedInvariants
open Ch Fix
set_option backward.isDefEq.respectTransparency false
variable {A M M' T T' P : Type} [CommRing A] {q k : ℕ} {e n : ℤ} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc A q) M]
  [AddCommGroup M'] [DifferentialGrading M'] [Module (Cyc A q) M'] [AddCommGroup T] [DifferentialGrading T] [Module A T] [AddCommGroup T'] [DifferentialGrading T'] [Module A T']
  [AddCommGroup P] [DifferentialGrading P] [Module A P] {red : M → T} {red' : M' → T'} {F F' : M →ₗ[Cyc A q] M'} {κ : T → T} {κ' : T' → T'}

theorem Lin.one {f : P → M} (h : Lin (algebraMap A (Cyc A q)) e f) (l : ℕ) (eq : e = n + l := by omega) : Lin (.id A) n fun x => one A q l (f x) :=
  ⟨fun _ _ => funext fun k => by by_cases e : k = l <;> simp [e, h.add], fun _ _ => funext fun k => by by_cases e : k = l <;> simp [e, h.smul],
    fun _ _ m => one_mem (cast (h.deg m))⟩

theorem null_of_exact (hT : IsDifferentialGraded A T) (hP : IsDifferentialGraded A P) [Module.Projective A P] (ex : ∀ m ≥ e, ExactAt T m) {g : P →ₗ[A] T} (hg : IsHom e g) :
    Htpy A e g (0 : P →ₗ[A] T) := by
  have neg {n} {x : P} (m : x ∈ DifferentialGrading.X n) (l : n < 0) : x = 0 := by simpa [hP.neg n l] using m
  obtain ⟨H, a, b⟩ := hP.exists_nullHtpy (lin_d hT).map (fun n => if n < 0 then ⊥ else hT.piece (n + e)) (fun n z m c => by
      split_ifs at m
      · exact ⟨0, zero_mem _, (map_zero _).trans m.symm⟩
      rw [if_neg (by omega), add_right_comm]; exact hT.exists_homog m (ex (n + e) (by omega) z m c)) g
    (fun n x m => by split_ifs with l; exacts [by simp [neg m l], hg.deg m]) hg.comm
  refine ⟨H, fun n x m => ?_, fun x => (sub_zero _).trans (b x)⟩
  by_cases l : n < 0; · simp [neg m l]
  have := a n x m; rwa [if_neg (by omega), add_right_comm, add_assoc] at this

open Finset in
theorem expand (h : IsDifferentialGraded (Cyc A q) M) (c : IsCyc A q) {J : Type} [Fintype J] {n : J → ℤ} (hT : IsDifferentialGraded A T) (hP : IsDifferentialGraded A P) [Module.Projective A P]
    {i : J → T →ₗ[A] Fix A q M} (hi : ∀ j, IsHom (n j) (i j)) {φ : J → M →ₛₗ[(Cyc.aug A q).toRingHom] T} (hφ : ∀ j, IsHom (-n j) (φ j))
    {H : M →+ M} (deg : Deg 1 H) (lin : ∀ (a : A) x, H (algebraMap A (Cyc A q) a • x) = algebraMap A (Cyc A q) a • H x)
    (split : ∀ x, x - ∑ j, i j (φ j x) 0 = d (H x) + H (d x)) {B : ℕ} (ex : ∀ j, ∀ m ≥ e - n j + B, ExactAt T m)
    {f : P →ₗ[A] Fix A q M} (hf : IsHom e f) : ∃ g : ℕ → J → P →ₗ[A] T, (∀ (k : ℕ) j, IsHom (e - n j + k) (g k j)) ∧
      Htpy A e f fun x => ∑ k ∈ Finset.range B, ∑ j, act k (i j (g k j x)) := by
  have zero (k : ℕ) (u : P → M) (hu : Lin (algebraMap A (Cyc A q)) (e + k) u) (du : ∀ x, d (u x) = u (d x)) :
      ∃ (g : J → P →ₗ[A] T) (K : P → Fix A q M), (∀ j, IsHom (e - n j + k) (g j) ∧ (B ≤ k → g j = 0)) ∧ Lin (.id A) (e + k + 1) K ∧
        ∀ x, (∑ j, i j (g j x) + (d (K x) + K (d x))) 0 = u x := by
    have (j : J) : ∃ g : P →ₗ[A] T, (IsHom (e - n j + k) g ∧ (B ≤ k → g = 0)) ∧ Htpy A (e - n j + k) (fun x => φ j (u x)) g := by
      have l : Lin (.id A) (e - n j + k) _ := ((Lin.of _ (hφ j).deg).comp hu (n := e - n j + k)).ring (Cyc.aug A q).commutes
      have hl : IsHom _ l.map := ⟨l.deg, fun x => ((hφ j).comm _).trans (congrArg (φ j) (du x))⟩
      by_cases le : B ≤ k
      · exact ⟨0, ⟨.zero, fun _ => rfl⟩, null_of_exact hT hP (fun m _ => ex j m (by omega)) hl⟩
      · exact ⟨l.map, ⟨hl, (absurd · le)⟩, .refl _⟩
    choose g hg t ht eq using this
    have l : Lin (algebraMap A (Cyc A q)) (e + k + 1) fun x => H (u x) := ⟨by simp [hu.add], fun _ _ => by rw [hu.smul, lin], deg.comp hu.deg⟩
    refine ⟨g, _, hg, .plus (l.one 0) (.sum univ fun j => (Lin.of _ (hi j).deg).comp (.of _ (ht j))), fun x => ?_⟩
    have := split (u x)
    simp only [sub_eq_iff_eq_add] at eq this
    refine .trans ?_ this.symm
    simp only [eq, map_add, map_sum, (hi _).comm, add_ap, sum_ap, d_zero, one_ap, if_true, du, sum_add_distrib]; abel
  have pw (k : ℕ) : Deg 0 ⇑(sgn (Cyc A q) M ^ k) ∧ ∀ x, d ((sgn (Cyc A q) M ^ k) x) = (sgn (Cyc A q) M ^ k) ((-1 : ℤ) ^ k • d x) := by
    induction k with
    | zero => simp [Deg]
    | succ k ih => rw [pow_succ]; exact ⟨fun _ _ m => ih.1 (sgn_mem h m), by simp [ih.2, pow_succ, sgn_d h]⟩
  have inv (k : ℕ) : sgn (Cyc A q) M ^ k * sgn (Cyc A q) M ^ k = 1 := pow_mul_pow_eq_one k (LinearMap.ext (sgn_sgn h))
  have D : Lin (.id A) (-1) (d : Fix A q M → _) := ⟨map_add _, d_smul h, fun _ _ => d_mem h⟩
  obtain ⟨r, r0, hr, step⟩ := exists_seq (fun k (f : P → Fix A q M) => Lin (.id A) e f ∧ (∀ x, d (f x) = f (d x)) ∧ ∀ x, ∀ l < k, f x l = 0)
    (fun k f f' => ∃ (g : J → P →ₗ[A] T) (K : P → Fix A q M), (∀ j, IsHom (e - n j + k) (g j) ∧ (B ≤ k → g j = 0)) ∧ Lin (.id A) (e + 1) K ∧
      (∀ x, ∀ l < k, K x l = 0) ∧ ∀ x, f x - f' x = ∑ j, act k (i j (g j x)) + (d (K x) + K (d x))) (x := f) ⟨.of f hf.deg, hf.comm, by simp⟩
    fun k f ⟨lf, df, low⟩ => by
      obtain ⟨g, K, hg, hK, eq⟩ := zero k (fun x => (sgn (Cyc A q) M ^ k) (f x k))
        ⟨by simp [lf.add], fun _ _ => by rw [lf.smul, smul_ap, map_smul]; rfl, fun _ _ m => cast ((pw k).1 (mem_iff.1 (lf.deg m) k))⟩
        fun x => by rw [← df, d_low (low x), (pw k).2]
      have a := isHom_act h c k
      have l : Lin (.id A) (e + k) fun x => ∑ j, i j (g j x) + (d (K x) + K (d x)) :=
        .plus (.sum _ fun j => (Lin.of _ (hi j).deg).comp (.of _ (hg j).1.deg)) (.plus (D.comp hK) (hK.right hP))
      refine ⟨_, ⟨lf.sub ((Lin.of _ a.deg).comp l), fun x => ?_, fun x l lt => ?_⟩, g, _, hg, (Lin.of _ a.deg).comp hK,
        fun _ _ => act_lt, fun x => by simp [a.comm]⟩
      · simp [df, a.comm, (hi _).comm, (hg _).1.comm, dd h c, hP.dd, hK.zero]
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
      · rw [sub_ap, act_lt lt, low x l lt, sub_self]
      · rw [sub_ap, act_self, eq, ← Module.End.mul_apply, inv]; exact sub_self _
  choose g K hg hK low eq using step
  obtain ⟨L, hL, lim⟩ : ∃ L : P → Fix A q M, Lin (.id A) (e + 1) L ∧ ∀ x N l, l < N → L x l = (∑ k ∈ range N, K k x) l :=
    have s (l : ℕ) := Lin.sum (range (l + 1)) hK
    ⟨fun x l => (∑ k ∈ range (l + 1), K k x) l, ⟨fun x y => funext fun l => congrFun ((s l).add x y) l,
      fun a x => funext fun l => congrFun ((s l).smul a x) l, fun _ _ m => mem_iff.2 fun l => mem_iff.1 ((s l).deg m) l⟩, fun x N l lt => by
      simp only [sum_ap]; exact sum_subset (range_mono lt) fun k _ m => low k x l (by simpa using m)⟩
  refine ⟨g, fun k j => (hg k j).1, hL.map, hL.deg, fun x => funext fun l => ?_⟩
  have := sum_range_sub' (r · x) (B + l + 1)
  simp only [eq, sum_add_distrib] at this
  rw [← map_sum (d (M := Fix A q M)), ← sum_subset (range_mono (show B ≤ B + l + 1 by omega)) fun k _ m => sum_eq_zero fun j _ => by
    simp [(hg k j).2 (by simpa using m)]] at this
  replace := congrFun this l
  rw [sub_ap, (hr (B + l + 1)).2.2 x l (by omega), sub_zero, r0, add_ap, add_ap, d_ap, ← lim _ _ _ (by omega), ← lim _ _ _ (by omega),
    ← lim _ _ _ (by omega)] at this
  exact sub_eq_of_eq_add' this.symm

end ArtinAllFields.Zeta.DerivedInvariants
