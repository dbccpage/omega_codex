import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.LangTheorem
section

open PadicHodge Ideal

namespace PerfectRingCohomology
universe u v
namespace T
variable (p : ℕ) [Fact p.Prime]
structure Serre : Prop where
  sub : ∀ (N : Type u) (N' : Type v) [AddCommGroup N] [Module (Ainf p) N] [AddCommGroup N']
    [Module (Ainf p) N'] (f : N →ₗ[Ainf p] N'), (∀ y : N', (p : Ainf p) • y = 0) →
    (∃ k, ∀ y : N', tm (pb p) ^ k • y = 0) →
    (∀ x : Fl p, nF x < 1 → ∀ y, f y = 0 → tm x • y = 0) → IsAlmostFinitelyGenerated p (Ainf p) N' → IsAlmostFinitelyGenerated p (Ainf p) N
  quot : ∀ (N : Type u) (N' : Type v) [AddCommGroup N] [Module (Ainf p) N] [AddCommGroup N']
    [Module (Ainf p) N'] (f : N →ₗ[Ainf p] N'),
    (∀ x : Fl p, nF x < 1 → ∀ z, ∃ y, f y = tm x • z) → IsAlmostFinitelyGenerated p (Ainf p) N → IsAlmostFinitelyGenerated p (Ainf p) N'
def PhiMod : Prop := ∀ (C : ℕ → Type u) [∀ n, AddCommGroup (C n)] [∀ n, Module (Ainf p) (C n)]
  (d : ∀ n, C n →ₗ[Ainf p] C (n + 1)) (φ : ∀ n, C n →+ C n), PhiModuleComplex d φ →
  (∀ i, IsAlmostFinitelyGenerated p (Ainf p) (CohomologyModT d (tm (pb p)) i)) → ∀ i, ∃ (r : ℕ) (y : Fin r → C i),
    (∀ k, φ i (y k) = y k ∧ d i (y k) = 0) ∧
    (∀ z, φ i z = z → d i z = 0 → ∃ a : Fin r → ℤ, z - ∑ k, a k • y k ∈ FrobeniusFixedBoundaries d φ i) ∧
    (∀ a : Fin r → Ainf p, ∑ k, a k • y k ∈ Bd d i ⊔ tS (tm (pb p)) _ → ∀ k, a k ∈ J0 p) ∧
    ∀ x : Fl p, nF x < 1 → ∀ z ∈ CocyclesModT d (tm (pb p)) i, ∃ a : Fin r → Ainf p,
      tm x • z - ∑ k, a k • y k ∈ Bd d i ⊔ tS (tm (pb p)) _
end T
def T.SerreExt (p : ℕ) [Fact p.Prime] : Prop := ∀ (N : Type u) (N' : Type v) (N'' : Type*)
  [AddCommGroup N] [Module (Ainf p) N] [AddCommGroup N'] [Module (Ainf p) N'] [AddCommGroup N'']
  [Module (Ainf p) N''] (f : N →ₗ[Ainf p] N') (g : N' →ₗ[Ainf p] N''),
  (∀ y : N'', (p : Ainf p) • y = 0) → (∃ k, ∀ y : N'', tm (pb p) ^ k • y = 0) →
  (∀ x : Fl p, nF x < 1 → ∀ z, g z = 0 → ∃ y, f y = tm x • z) → IsAlmostFinitelyGenerated p (Ainf p) N → IsAlmostFinitelyGenerated p (Ainf p) N'' → IsAlmostFinitelyGenerated p (Ainf p) N'
end PerfectRingCohomology
end
section

open PadicHodge Finset

namespace PerfectRingCohomology.PhiModuleAlgebra
noncomputable section
universe u v
variable {p : ℕ} [Fact p.Prime]

theorem split2 {x : Fl p} (h : nF x < 1) : ∃ y z : Fl p, nF y < 1 ∧ nF z < 1 ∧ x = y * z := by
  have h1 : 1 < p := (Fact.out : p.Prime).one_lt
  have h2 : nF (rt 1 x) < 1 := by
    have := tiltNorm_tiltRoot_pow 1 x
    by_contra h3
    rw [le_antisymm (tiltNorm_le_one₃ _) (not_lt.1 h3), one_pow] at this
    exact h.ne this.symm
  refine ⟨rt 1 x, rt 1 x ^ (p - 1), h2, ?_, ?_⟩
  · rw [tiltNorm_pow₃]; exact pow_lt_one₀ (tiltNorm_nonneg₄ _) h2 (by omega)
  · rw [← pow_succ', Nat.sub_add_cancel h1.le]; simpa using (tiltRoot_pow₂ 1 x).symm

theorem ex_big {I : Set (Fl p)} (h0 : I.Nonempty) {y : Fl p} (hy : nF y < 1) : ∃ a ∈ I, ∀ z ∈ I, a ∣ y * z := by
  by_contra h
  push Not at h
  obtain ⟨a0, h0⟩ := h0
  obtain ⟨a, ha, h1⟩ := h a0 h0
  have a0' : 0 < nF a := tiltNorm_pos (by rintro rfl; simp at h1)
  have : ∀ n : ℕ, ∃ z ∈ I, nF a ≤ nF y ^ n * nF z := fun n => by
    induction n with
    | zero => exact ⟨a, ha, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz, e⟩ := ih
      obtain ⟨z', hz', e'⟩ := h z hz
      rw [tilt_dvd_iff_nF_le, tiltNorm_mul₂, not_le] at e'
      exact ⟨z', hz', e.trans (by
        rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left e'.le (pow_nonneg (tiltNorm_nonneg₄ _) _))⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one a0' hy
  obtain ⟨z, -, e⟩ := this n
  exact (e.trans (mul_le_of_le_one_right (pow_nonneg (tiltNorm_nonneg₄ _) _) (tiltNorm_le_one₃ z))).not_gt hn

section
variable {R : Type} [CommRing R] (τ : Fl p →* R) {M : Type u} {N : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
theorem key0 (h : ∀ c : R, ∃ z, ∀ n : N, c • n = τ z • n) (g : M →ₗ[R] N) (s : Finset N) :
    ∀ T : Submodule R M, (∀ u ∈ T, g u ∈ Submodule.span R (s : Set N)) → ∀ x, nF x < 1 →
      ∃ M₀ : Submodule R M, M₀.FG ∧ ∀ u ∈ T, ∃ u₀ ∈ M₀, g (τ x • u) = g u₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun T hT x _ => ⟨⊥, Submodule.fg_bot, fun u hu => ⟨0, zero_mem _, by
      have := hT u hu
      simp at this; simp [this]⟩⟩
  | insert a s _ ih =>
    intro T hT x hx
    obtain ⟨y, y', h1, h2, rfl⟩ := split2 hx
    have hI : ∀ u ∈ T, ∃ z, g u - τ z • a ∈ Submodule.span R (s : Set N) := fun u hu => by
      have := hT u hu
      rw [coe_insert, Submodule.mem_span_insert] at this
      obtain ⟨c, w, hw, e⟩ := this
      obtain ⟨z, hz⟩ := h c
      exact ⟨z, by rwa [e, hz, add_sub_cancel_left]⟩
    obtain ⟨z₀, ⟨u₀, t₀, e₀⟩, b⟩ := ex_big (I := {z | ∃ u ∈ T, g u - τ z • a ∈ Submodule.span R (s : Set N)})
      ((hI 0 (zero_mem _)).imp fun z hz => ⟨0, zero_mem _, hz⟩) h2
    obtain ⟨M₁, f1, m1⟩ := ih (T ⊓ (Submodule.span R (s : Set N)).comap g) (fun u hu => hu.2) y h1
    refine ⟨M₁ ⊔ Submodule.span R {u₀}, f1.sup (Submodule.fg_span_singleton _), fun u hu => ?_⟩
    obtain ⟨z, hz⟩ := hI u hu
    obtain ⟨e, he⟩ := b z ⟨u, hu, hz⟩
    have he' := congrArg τ he
    rw [map_mul, map_mul] at he'
    obtain ⟨u₁, m2, e2⟩ := m1 (τ y' • u - τ e • u₀) ⟨sub_mem (T.smul_mem _ hu) (T.smul_mem _ t₀), by
      have := sub_mem (Submodule.smul_mem _ (τ y') hz) (Submodule.smul_mem _ (τ e) e₀)
      rw [smul_sub, smul_sub, smul_smul, smul_smul, he', mul_comm, sub_sub_sub_cancel_right] at this
      simpa using this⟩
    refine ⟨u₁ + (τ y * τ e) • u₀, add_mem (Submodule.mem_sup_left m2) (Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))), ?_⟩
    rw [map_add, ← e2, ← map_add, map_mul]
    congr 1
    module
theorem key (h : ∀ c : R, ∃ z, ∀ n : N, c • n = τ z • n) (g : M →ₗ[R] N) {S : Submodule R N} (hS : S.FG)
    (hg : ∀ u, g u ∈ S) {x} (hx : nF x < 1) :
    ∃ M₀ : Submodule R M, M₀.FG ∧ ∀ u, ∃ u₀ ∈ M₀, g (τ x • u) = g u₀ := by
  obtain ⟨s, rfl⟩ := hS
  exact (key0 τ h g s ⊤ (fun u _ => hg u) x hx).imp fun _ h => ⟨h.1, fun u => h.2 u trivial⟩
end

theorem smul_c0 {N : Type u} [AddCommGroup N] [Module (Ainf p) N] (h : ∀ y : N, (p : Ainf p) • y = 0)
    (c : Ainf p) (y : N) : c • y = tm (c0 c) • y := by
  obtain ⟨w, hw⟩ := (p_dvd_iff (c - tm (c0 c))).2 (by rw [map_sub, coeffZero_teichmuller, sub_self])
  rw [← sub_eq_zero, ← sub_smul, hw, mul_smul, h]

theorem serre : T.Serre.{u, v} p where
  sub N N' _ _ _ _ f hp _ hf a x hx := by
    obtain ⟨x1, x', h1, h', rfl⟩ := split2 hx
    obtain ⟨x2, x3, h2, h3, rfl⟩ := split2 h'
    obtain ⟨S, s1, s2⟩ := a x1 h1
    obtain ⟨M₀, m1, m2⟩ := key (WittVector.teichmuller p) (fun c => ⟨_, smul_c0 hp c⟩)
      (tm x1 • f) s1 (fun u => s2 (f u)) h2
    refine ⟨M₀, m1, fun u => ?_⟩
    obtain ⟨u₀, m3, e⟩ := m2 u
    have := hf x3 h3 (tm x1 • (tm x2 • u - u₀)) (by rw [map_smul, map_sub, smul_sub]; exact sub_eq_zero.2 e)
    rw [show algebraMap (Ainf p) (Ainf p) (tm (x1 * (x2 * x3))) • u = (tm x3 * tm x1) • u₀ by
      simp only [map_mul, Algebra.algebraMap_self, RingHom.id_apply]
      rw [← sub_eq_zero, ← this]; module]
    exact M₀.smul_mem _ m3
  quot N N' _ _ _ _ f hf a x hx := by
    obtain ⟨x1, x2, h1, h2, rfl⟩ := split2 hx
    obtain ⟨S, s1, s2⟩ := a x1 h1
    refine ⟨S.map f, s1.map f, fun z => ?_⟩
    obtain ⟨y, hy⟩ := hf x2 h2 z
    exact ⟨_, s2 y, by rw [map_smul, hy, smul_smul, tiltTeichmuller_mul]; rfl⟩

theorem serreExt : T.SerreExt p := fun N N' N'' _ _ _ _ _ _ f g hp _ ex a a'' x hx => by
  obtain ⟨x1, x', h1, h', rfl⟩ := split2 hx
  obtain ⟨x2, x'', h2, h'', rfl⟩ := split2 h'
  obtain ⟨x3, x4, h3, h4, rfl⟩ := split2 h''
  obtain ⟨S, s1, s2⟩ := a'' x1 h1
  obtain ⟨S', s3, s4⟩ := a x4 h4
  obtain ⟨M₀, m1, m2⟩ := key (WittVector.teichmuller p) (fun c => ⟨_, smul_c0 hp c⟩)
    (tm x1 • g) s1 (fun u => s2 (g u)) h2
  refine ⟨M₀ ⊔ S'.map f, m1.sup (s3.map f), fun u => ?_⟩
  obtain ⟨u₀, m3, e⟩ := m2 u
  obtain ⟨y, hy⟩ := ex x3 h3 (tm x1 • (tm x2 • u - u₀)) (by
    rw [map_smul, map_sub, smul_sub]; exact sub_eq_zero.2 e)
  rw [show algebraMap (Ainf p) (Ainf p) (tm (x1 * (x2 * (x3 * x4)))) • u =
      (tm x4 * tm x3 * tm x1) • u₀ + f (tm x4 • y) by
    simp only [map_mul, Algebra.algebraMap_self, RingHom.id_apply, map_smul, hy]; module]
  exact add_mem (Submodule.mem_sup_left (M₀.smul_mem _ m3)) (Submodule.mem_sup_right ⟨_, s4 y, rfl⟩)

section
variable {R : Type} [CommRing R] (t : R)
def AdicSeriesConverge (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ a : ℕ → M, ∃ L, ∀ n, ∃ y, L - ∑ i ∈ range n, t ^ i • a i = t ^ n • y
def IsAdicallySeparated (M : Type u) [AddCommGroup M] [Module R M] : Prop := ∀ x : M, (∀ n : ℕ, ∃ y, x = t ^ n • y) → x = 0
variable {t} {M : Type u} {N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
theorem mem_pow (n : ℕ) (x : M) : x ∈ (Ideal.span {t} ^ n • ⊤ : Submodule R M) ↔ ∃ y, x = t ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]
theorem complete_of_isAdicComplete (h : IsAdicComplete (Ideal.span {t}) M) : AdicSeriesConverge t M := fun a => by
  obtain ⟨L, hL⟩ := h.toIsPrecomplete.prec (f := fun n => ∑ i ∈ range n, t ^ i • a i) fun {m n} hmn => by
    rw [SModEq.comm, SModEq.sub_mem, ← sum_Ico_eq_sub _ hmn]
    refine sum_mem fun i hi => (mem_pow _ _).2 ⟨t ^ (i - m) • a i, ?_⟩
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (mem_Ico.1 hi).1]
  exact ⟨L, fun n => (mem_pow _ _).1 (SModEq.sub_mem.1 (hL n).symm)⟩
theorem hs_of (h : IsAdicComplete (Ideal.span {t}) M) : IsAdicallySeparated t M := fun x hx =>
  h.toIsHausdorff.haus x fun n => SModEq.zero.2 ((mem_pow _ _).2 (hx n))
theorem complete_prod₂ (h : AdicSeriesConverge t M) (h' : AdicSeriesConverge t N) : AdicSeriesConverge t (M × N) := fun a => by
  obtain ⟨L, hL⟩ := h fun i => (a i).1
  obtain ⟨L', hL'⟩ := h' fun i => (a i).2
  refine ⟨(L, L'), fun n => ?_⟩
  obtain ⟨y, hy⟩ := hL n
  obtain ⟨y', hy'⟩ := hL' n
  exact ⟨(y, y'), Prod.ext (by simpa [Prod.fst_sum] using hy) (by simpa [Prod.snd_sum] using hy')⟩
theorem complete_pi {ι : Type} (h : AdicSeriesConverge t M) : AdicSeriesConverge t (ι → M) := fun a => by
  choose L hL using fun j => h fun i => a i j
  choose y hy using hL
  exact ⟨L, fun n => ⟨fun j => y j n, funext fun j => by simpa using hy j n⟩⟩
theorem complete_nakayama (hM : AdicSeriesConverge t M) (hN : IsAdicallySeparated t N) (f : M →ₗ[R] N) {T : Set N}
    (h : ∀ z ∈ T, ∃ m, ∃ z' ∈ T, z = f m + t • z') {z} (hz : z ∈ T) : ∃ m, f m = z := by
  choose! m z' h1 h2 using h
  have a : ∀ n, z'^[n] z ∈ T ∧ z = f (∑ i ∈ range n, t ^ i • m (z'^[i] z)) + t ^ n • z'^[n] z := fun n => by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨h1 _ ih.1, ?_⟩
      rw [sum_range_succ, map_add, map_smul, add_assoc, pow_succ, mul_smul, ← smul_add, ← h2 _ ih.1]
      exact ih.2
  obtain ⟨L, hL⟩ := hM fun i => m (z'^[i] z)
  refine ⟨L, sub_eq_zero.1 (hN _ fun n => ?_)⟩
  obtain ⟨y, hy⟩ := hL n
  refine ⟨f y - z'^[n] z, ?_⟩
  rw [smul_sub, ← map_smul, ← hy, map_sub, sub_sub, ← (a n).2]
end
end
end PerfectRingCohomology.PhiModuleAlgebra
end
section

open Finset
open scoped TensorProduct

namespace PerfectRingCohomology.PhiModuleAlgebra
noncomputable section
universe u
variable {p : ℕ} [Fact p.Prime] {L : ℕ → ℕ → Type u} [∀ i n, AddCommGroup (L i n)]
  [∀ i n, Module ℤ_[p] (L i n)] (T : Tow p L) (i : ℕ)

theorem konig (Y : ∀ n, Set (L i n)) (h0 : ∀ n, (Y n).Nonempty)
    (h1 : ∀ n m (h : m ≤ n), ∀ y ∈ Y n, T.r i h y ∈ Y m) : ∃ x : T.lim i, ∀ n, x.1 n ∈ Y n := by
  classical
  let _ : ∀ n, TopologicalSpace (L i n) := fun _ => ⊥
  have : ∀ n, DiscreteTopology (L i n) := fun _ => ⟨rfl⟩
  have := T.fin i
  let F : ℕ → Set (∀ n, L i n) := fun N => ⋂ n ≤ N, {x | x n ∈ Y n} ∩ ⋂ m, ⋂ h : m ≤ n, {x | T.r i h (x n) = x m}
  have cl : ∀ N, IsClosed (F N) := fun N => isClosed_iInter fun n => isClosed_iInter fun _ =>
    ((isClosed_discrete _).preimage (continuous_apply n)).inter (isClosed_iInter fun m => isClosed_iInter fun h =>
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun N x hx => by
      simp only [F, Set.mem_iInter] at hx ⊢
      exact fun n hn => hx n (by omega))
    (fun N => by
      obtain ⟨y, hy⟩ := h0 N
      refine ⟨fun n => if h : n ≤ N then T.r i h y else 0, ?_⟩
      simp only [F, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact fun n hn => ⟨by rw [dif_pos hn]; exact h1 _ _ _ _ hy, fun m h => by
        rw [dif_pos hn, dif_pos (h.trans hn), T.r_r]⟩) (cl 0).isCompact cl
  simp only [F, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
  exact ⟨⟨x, fun n m h => (hx n n le_rfl).2 m h⟩, fun n => (hx n n le_rfl).1⟩

theorem lim_ker (n) (x : T.lim i) (h : T.pr i n x = 0) : ∃ y, x = (p : ℤ_[p]) ^ n • y := by
  obtain ⟨y, hy⟩ := konig T i (fun m => {y | (p : ℤ_[p]) ^ n • y = x.1 m}) (fun m => by
    obtain ⟨y, hy⟩ := (T.ex1 i n m (x.1 (n + m))).1 ((x.2 _ _ _).trans h)
    exact ⟨y, by rw [Set.mem_ofPred_eq, ← T.r_s i n m (Nat.le_add_left m n), hy, x.2]⟩)
    fun k m h y hy => by rw [Set.mem_ofPred_eq, ← map_smul, hy, x.2]
  exact ⟨y, Subtype.ext (funext fun m => (hy m).symm)⟩

theorem lim_im (n) (z : L i n) (h : ∀ m, ∃ w, T.r i (Nat.le_add_right n m) w = z) : ∃ x, T.pr i n x = z := by
  obtain ⟨y, hy⟩ := konig T i
    (fun m => {y | ∃ w, T.r i (Nat.le_add_right n m) w = z ∧ T.r i (Nat.le_add_left m n) w = y})
    (fun m => (h m).elim fun w hw => ⟨_, w, hw, rfl⟩) fun k m h y ⟨w, h1, h2⟩ =>
      ⟨T.r i (by omega) w, by rw [T.r_r, h1], by rw [← h2, T.r_r, T.r_r]⟩
  obtain ⟨w, h1, h2⟩ := hy n
  exact ⟨y, h2.symm.trans h1⟩

theorem padicInt_isAdicComplete_span : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := (PadicHodge.G.coef_padicInt₂ (p := p)).2

theorem lim_fin : Module.Finite ℤ_[p] (T.lim i) := by
  have := T.fin i 1
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (L i 1)
  let y := fun k => Function.invFun (T.pr i 1) (e.symm k)
  refine Module.Finite.of_surjective (Fintype.linearCombination ℤ_[p] y) fun z =>
    complete_nakayama (complete_pi (complete_of_isAdicComplete padicInt_isAdicComplete_span)) (fun x hx => Subtype.ext (funext fun n => ?_)) _ (T := Set.univ)
      (fun z _ => ?_) trivial
  · obtain ⟨y, rfl⟩ := hx n
    exact T.kill i n _
  · obtain ⟨w, hw⟩ := lim_ker T i 1 (z - y (e (T.pr i 1 z))) (by
      rw [map_sub, sub_eq_zero]; simp only [y, Equiv.symm_apply_apply]
      exact (Function.invFun_eq ⟨z, rfl⟩).symm)
    exact ⟨Pi.single (e (T.pr i 1 z)) 1, w, trivial, by simpa [sub_eq_iff_eq_add'] using hw⟩

theorem tor_bd (Λ : Type u) [AddCommGroup Λ] [Module ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] :
    ∃ c, ∀ (n : ℕ) (x : Λ), (p : ℤ_[p]) ^ n • x = 0 → (p : ℤ_[p]) ^ c • x = 0 := by
  have mono : Monotone fun n : ℕ => LinearMap.ker (LinearMap.lsmul ℤ_[p] Λ (p ^ n)) :=
    monotone_nat_of_le_succ fun n x hx => by
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hx ⊢
      rw [pow_succ', mul_smul, hx, smul_zero]
  obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨_, mono⟩
  exact ⟨c, fun n x hx => (hc (c + n) (by omega)).ge (mono (Nat.le_add_left n c) hx)⟩

section
variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] {M : Type} [AddCommGroup M]
  [Module ℤ_[p] M]
theorem eq_zero_of_smul_eq_zero_of_no_p_torsion {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (h : ∀ y : M, (p : ℤ_[p]) • y = 0 → y = 0)
    {a : ℤ_[p]} (ha : a ≠ 0) (y : M) (hy : a • y = 0) : y = 0 := by
  rw [PadicInt.unitCoeff_spec ha, mul_smul, (Units.isUnit _).smul_eq_zero] at hy
  generalize a.valuation = k at hy
  induction k with
  | zero => simpa using hy
  | succ k ih => exact ih (h _ (by rwa [smul_smul, ← pow_succ']))
theorem cp_tensorProduct (h : AdicSeriesConverge (p : ℤ_[p]) M) : AdicSeriesConverge (p : ℤ_[p]) (Λ ⊗[ℤ_[p]] M) := fun a => by
  obtain ⟨r, y, hy⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := Λ)
  let g : (Fin r → M) →ₗ[ℤ_[p]] Λ ⊗[ℤ_[p]] M := ∑ k, TensorProduct.mk _ _ _ (y k) ∘ₗ LinearMap.proj k
  have hg : ∀ x, ∃ m, g m = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul l m =>
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hy ▸ Submodule.mem_top (x := l))
      exact ⟨fun k => c k • m, by simp [g, TensorProduct.sum_tmul, TensorProduct.smul_tmul']⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  choose b hb using fun n => hg (a n)
  obtain ⟨X, hX⟩ := complete_pi h b
  refine ⟨g X, fun n => (hX n).elim fun w hw => ⟨g w, ?_⟩⟩
  simpa only [map_sub, map_sum, map_smul, hb] using congrArg g hw
theorem hs_tensorProduct_of_torsionFree (tf : ∀ y : M, (p : ℤ_[p]) • y = 0 → y = 0) (h : IsAdicallySeparated (p : ℤ_[p]) M) :
    IsAdicallySeparated (p : ℤ_[p]) (Λ ⊗[ℤ_[p]] M) := fun x hx => by
  obtain ⟨c, hc⟩ := tor_bd (p := p) Λ
  let f := LinearMap.lsmul ℤ_[p] Λ (p ^ c)
  have : Module.IsTorsionFree ℤ_[p] (LinearMap.range f) := Module.IsTorsionFree.of_smul_eq_zero fun a y hy =>
    or_iff_not_imp_left.2 fun ha => eq_zero_of_smul_eq_zero_of_no_p_torsion (fun ⟨_, w, rfl⟩ hw => Subtype.ext (hc (c + 1) w (by
      rw [pow_succ', mul_smul]; exact congrArg Subtype.val hw))) ha y hy
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := M) (Module.Free.chooseBasis ℤ_[p] (LinearMap.range f))
  let q := e.toLinearMap ∘ₗ f.rangeRestrict.rTensor M
  have h1 : q x = 0 := Finsupp.ext fun k => h _ fun n => (hx n).elim fun y hy => ⟨q y k, by rw [hy, map_smul]; rfl⟩
  obtain ⟨y, rfl⟩ := hx c
  have h2 : q y = 0 := Finsupp.ext fun k => eq_zero_of_smul_eq_zero_of_no_p_torsion tf (pow_ne_zero c (NeZero.ne (p : ℤ_[p]))) _
    (by rw [map_smul] at h1; exact DFunLike.congr_fun h1 k)
  have h3 := congrArg ((LinearMap.range f).subtype.rTensor M) (e.map_eq_zero_iff.1 h2)
  rw [← LinearMap.rTensor_comp_apply, map_zero, show (LinearMap.range f).subtype ∘ₗ f.rangeRestrict =
    (p : ℤ_[p]) ^ c • LinearMap.id from rfl, LinearMap.rTensor_smul, LinearMap.rTensor_id] at h3
  exact h3
end

theorem proL : PerfectRingCohomology.T.TowerLimitFiniteness₂.{u} p := fun L _ _ T i => by
  have := lim_fin T i
  have d : ∀ n, ∃ (N : ℕ) (h : n ≤ N), ∀ z, ∃ x, T.pr i n x = T.r i h z := fun n => by
    have := T.fin i n
    have := Fintype.ofFinite (L i n)
    have : ∀ z : L i n, ∃ m, (∃ w, T.r i (Nat.le_add_right n m) w = z) → ∃ x, T.pr i n x = z := fun z => by
      by_cases h : ∀ m, ∃ w, T.r i (Nat.le_add_right n m) w = z
      · exact ⟨0, fun _ => lim_im T i n z h⟩
      · exact (not_forall.1 h).imp fun _ a b => (a b).elim
    choose m hm using this
    exact ⟨n + univ.sup m, Nat.le_add_right _ _, fun z => hm _
      ⟨T.r i (Nat.add_le_add_left (le_sup (mem_univ _)) n) z, T.r_r ..⟩⟩
  refine ⟨this, lim_ker T i, ?_, d, fun M _ _ tf cp => ?_⟩
  · have := lim_fin T (i + 1)
    obtain ⟨c, hc⟩ := tor_bd (p := p) (T.lim (i + 1))
    refine ⟨c, fun n z => lim_im T i n _ fun m => (T.ex2 i n m _).1 ?_⟩
    have := hc n ⟨fun m => T.δ i n m z, fun _ _ h => T.r_δ i n h z⟩ (Subtype.ext (funext fun m => by
      change (p : ℤ_[p]) ^ n • T.δ i n m z = 0
      rw [← map_smul, T.kill, map_zero]))
    rw [map_smul]; exact congrFun (congrArg Subtype.val this) m
  have fl : Module.Flat ℤ_[p] M := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (eq_bot_iff.2 fun y ⟨a, ha⟩ => eq_zero_of_smul_eq_zero_of_no_p_torsion tf (nonZeroDivisors.ne_zero a.2) y ha)
  have k : ∀ n (x : T.lim i ⊗[ℤ_[p]] M), (T.pr i n).rTensor M x = 0 ↔ ∃ y, x = (p : ℤ_[p]) ^ n • y := fun n x => by
    have := Module.Flat.rTensor_exact M (f := (p : ℤ_[p]) ^ n • LinearMap.id) (g := T.pr i n) fun y =>
      ⟨fun h => (lim_ker T i n y h).imp fun _ => Eq.symm, fun ⟨w, h⟩ => h ▸ T.kill i n (w.1 n)⟩
    rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at this
    exact (this x).trans (exists_congr fun _ => eq_comm)
  refine ⟨fun n x => (k n x).1, fun z hz => ?_⟩
  have ex : ∀ n, ∃ x, (T.pr i n).rTensor M x = z n := fun n => by
    obtain ⟨N, h, hN⟩ := d n
    rw [← hz N n h]
    induction z N using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul l m => exact (hN l).elim fun x hx => ⟨x ⊗ₜ m, by simp [hx]⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  choose x hx using ex
  choose a ha using fun n => (k n (x (n + 1) - x n)).1 (by
    rw [map_sub, hx n, ← hz (n + 1) n (Nat.le_succ n), ← hx, ← LinearMap.rTensor_comp_apply, sub_eq_zero]
    congr 2
    exact LinearMap.ext fun y => (y.2 _ _ _).symm)
  obtain ⟨X, hX⟩ := cp_tensorProduct (Λ := T.lim i) (complete_of_isAdicComplete cp) a
  refine ⟨X + x 0, fun n => ?_, fun y hy => ?_⟩
  · have := (k n _).2 (hX n)
    simp only [← ha, sum_range_sub] at this
    rwa [show X - (x n - x 0) = X + x 0 - x n by abel, map_sub, hx, sub_eq_zero] at this
  · refine sub_eq_zero.1 (hs_tensorProduct_of_torsionFree tf (hs_of cp) _ fun n => (k n _).1 ?_)
    have := (k n _).2 (hX n)
    simp only [← ha, sum_range_sub] at this
    rw [show X - (x n - x 0) = X + x 0 - x n by abel, map_sub, hx, sub_eq_zero] at this
    rw [map_sub, hy, this, sub_self]
end
end PerfectRingCohomology.PhiModuleAlgebra
end
section

open PadicHodge Finset
open scoped TensorProduct

namespace PerfectRingCohomology.PhiModuleAlgebra
noncomputable section
universe u
variable {p : ℕ} [Fact p.Prime] {M C N : Type u} [AddCommGroup M] [Module (Fl p) M] [AddCommGroup C]
  [Module (Fl p) C] [AddCommGroup N] [Module (Fl p) N]
structure Tri (e : M →ₗ[Fl p] C) (d : C →ₗ[Fl p] N) (ψ : M →+ M) (φ : C →+ C) : Prop where
  de : ∀ m, d (e m) = 0
  tfC : ∀ y : C, pb p • y = 0 → y = 0
  tfN : ∀ y : N, pb p • y = 0 → y = 0
  cp : AdicSeriesConverge (pb p) M
  hs : IsAdicallySeparated (pb p) C
  sψ : Function.Surjective ψ
  iφ : Function.Injective φ
  lin : ∀ (a : Fl p) y, φ (a • y) = a ^ p • φ y
  comm : ∀ m, φ (e m) = e (ψ m)
  stab : ∀ z, d z = 0 → d (φ z) = 0
  fix : ∀ k y, φ y = pb p ^ (k * (p - 1)) • y → ∃ z, y = pb p ^ k • z
  onto : ∀ k m, ∃ j y, ψ y - pb p ^ ((k + j) * (p - 1)) • y = pb p ^ (j * p) • m
  almostFinitelyGenerated : ∀ x : Fl p, nF x < 1 → ∃ S : Submodule (Fl p) C, S.FG ∧ ∀ z, d z = 0 →
    ∃ s ∈ S, ∃ m c, x • z = s + e m + pb p • c
variable {e : M →ₗ[Fl p] C} {d : C →ₗ[Fl p] N} {ψ : M →+ M} {φ : C →+ C}

theorem eq_zero_of_pFlat_pow_smul_eq_zero (h : ∀ y : C, pb p • y = 0 → y = 0) (k : ℕ) (y : C) (hy : pb p ^ k • y = 0) : y = 0 := by
  induction k with
  | zero => simpa using hy
  | succ k ih => exact ih (h _ (by rwa [smul_smul, ← pow_succ']))
theorem tiltNorm_root_lt_one {x : Fl p} (h : nF x < 1) (n : ℕ) : nF (rt n x) < 1 := by
  by_contra h3
  have := tiltNorm_tiltRoot_pow n x
  rw [le_antisymm (tiltNorm_le_one₃ _) (not_lt.1 h3), one_pow] at this
  exact h.ne this.symm
theorem tiltRoot_ne_zero {x : Fl p} (h : x ≠ 0) (n : ℕ) : rt n x ≠ 0 := fun e => h (by
  rw [← tiltRoot_pow₂ n x, e, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
theorem nF_pb_lt_one : nF (pb p) < 1 := by rw [tiltNorm_pFlat₄]; exact norm_p_lt
theorem keyF {M N : Type*} [AddCommGroup M] [Module (Fl p) M] [AddCommGroup N] [Module (Fl p) N]
    (g : M →ₗ[Fl p] N) {S : Submodule (Fl p) N} (hS : S.FG) (hg : ∀ u, g u ∈ S) {x : Fl p} (hx : nF x < 1) :
    ∃ M₀ : Submodule (Fl p) M, M₀.FG ∧ ∀ u, ∃ u₀ ∈ M₀, g (x • u) = g u₀ :=
  key (MonoidHom.id _) (fun c => ⟨c, fun _ => rfl⟩) g hS hg hx

namespace Tri
variable (T : Tri e d ψ φ)
include T
theorem fg : ∃ (u : Fl p) (S : Submodule (Fl p) (LinearMap.ker d)), u ≠ 0 ∧ S.FG ∧
    ∀ z : LinearMap.ker d, ∃ s ∈ S, ∃ m, u • z.1 = s.1 + e m := by
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq := tiltNorm_root_lt_one (nF_pb_lt_one (p := p)) 2
  have q1 := tiltRoot_pow₂ 2 (pb p)
  have q0 := tiltRoot_ne_zero (pFlat_ne_zero₇ (p := p)) 2
  generalize rt 2 (pb p) = q at *
  obtain ⟨n, hn⟩ : ∃ n, p ^ 2 = n + 4 := ⟨p ^ 2 - 4, (Nat.sub_add_cancel (by nlinarith)).symm⟩
  rw [hn] at q1
  obtain ⟨S, s1, s2⟩ := T.almostFinitelyGenerated q hq
  let B := LinearMap.range e ⊔ LinearMap.range (LinearMap.lsmul (Fl p) C (pb p))
  obtain ⟨S', s3, s4⟩ := keyF (q • (B.mkQ ∘ₗ (LinearMap.ker d).subtype)) (s1.map B.mkQ) (fun z => by
    obtain ⟨s, hs, m, c, h⟩ := s2 z.1 z.2
    refine ⟨s, hs, ((Submodule.Quotient.eq B).2 (show q • z.1 - s ∈ B from ?_)).symm⟩
    rw [h, add_assoc, add_sub_cancel_left]
    exact Submodule.add_mem_sup ⟨m, rfl⟩ ⟨c, rfl⟩) hq
  obtain ⟨r, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.1 s3
  let f := ((LinearMap.ker d).subtype ∘ₗ Fintype.linearCombination (Fl p) y).coprod e
  have a : ∀ z : LinearMap.ker d, ∃ (m : _) (c : LinearMap.ker d), q ^ 2 • z.1 = f m + pb p • c.1 := fun z => by
    obtain ⟨s, hs, h⟩ := s4 z
    obtain ⟨_, ⟨m, rfl⟩, _, ⟨c, rfl⟩, h'⟩ := Submodule.mem_sup.1
      ((Submodule.Quotient.eq B).1 (show B.mkQ (q • q • z.1) = B.mkQ (q • s.1) from h))
    rw [← hy, ← Fintype.range_linearCombination] at hs
    obtain ⟨a, rfl⟩ := hs
    rw [LinearMap.lsmul_apply] at h'
    refine ⟨(q • a, m), ⟨c, T.tfN _ ?_⟩, ?_⟩
    · have := congrArg d h'
      simpa [T.de] using this
    · simp only [f, LinearMap.coprod_apply, map_smul, LinearMap.comp_apply, Submodule.subtype_apply]
      rw [add_assoc, h', pow_two, mul_smul, add_sub_cancel]
  refine ⟨q ^ 2, S', pow_ne_zero _ q0, s3, fun z => ?_⟩
  obtain ⟨⟨a, m⟩, h⟩ := complete_nakayama (complete_prod₂ (complete_pi (complete_of_isAdicComplete tilt_isAdicComplete_span_pb)) T.cp) T.hs f
    (T := Set.range fun z : LinearMap.ker d => q ^ 2 • z.1) (by
      rintro _ ⟨z, rfl⟩
      obtain ⟨m, c, h⟩ := a z
      obtain ⟨m', c', h'⟩ := a c
      refine ⟨m + q ^ (n + 2) • m', _, ⟨q ^ n • c', rfl⟩, ?_⟩
      have : pb p • c.1 = q ^ (n + 2) • q ^ 2 • c.1 := by rw [smul_smul, ← pow_add, q1]
      simp only [map_add, map_smul, Submodule.coe_smul]
      rw [h, this, h']
      module) ⟨z, rfl⟩
  exact ⟨Fintype.linearCombination (Fl p) y a, by
    rw [← hy, ← Fintype.range_linearCombination]; exact ⟨a, rfl⟩, m, h.symm⟩

theorem sat {z} (h : φ z ∈ LinearMap.range e) : z ∈ LinearMap.range e := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m, rfl⟩ := T.sψ m
  exact ⟨m, T.iφ (by rw [T.comm, h])⟩
theorem φB {z} (h : z ∈ LinearMap.range e) : φ z ∈ LinearMap.range e := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨_, (T.comm m).symm⟩

theorem tor {z} (hz : d z = 0) {k : ℕ} (h : pb p ^ k • z ∈ LinearMap.range e) {x : Fl p} (hx : nF x < 1) :
    x • z ∈ LinearMap.range e := by
  obtain ⟨u, S, u0, s1, s2⟩ := T.fg
  let B := LinearMap.range e
  let W : Submodule (Fl p) C :=
    { carrier := {z | d z = 0 ∧ ∃ k : ℕ, pb p ^ k • z ∈ B}
      zero_mem' := ⟨map_zero _, 0, by simp⟩
      add_mem' := fun {a b} ⟨a1, i, a2⟩ ⟨b1, j, b2⟩ => ⟨by rw [map_add, a1, b1, add_zero], i + j, by
        rw [smul_add]
        exact add_mem (by rw [add_comm, pow_add, mul_smul]; exact B.smul_mem _ a2)
          (by rw [pow_add, mul_smul]; exact B.smul_mem _ b2)⟩
      smul_mem' := fun c a ⟨a1, i, a2⟩ => ⟨by rw [map_smul, a1, smul_zero], i, by
        rw [smul_comm]; exact B.smul_mem _ a2⟩ }
  obtain ⟨S', s3, s4⟩ := keyF (u • (B.mkQ ∘ₗ W.subtype)) (s1.map (B.mkQ ∘ₗ (LinearMap.ker d).subtype))
    (fun z => by
      obtain ⟨s, hs, m, h⟩ := s2 ⟨z.1, z.2.1⟩
      refine ⟨s, hs, ((Submodule.Quotient.eq B).2 (show u • z.1 - s ∈ B from ?_)).symm⟩
      exact ⟨m, by rw [h, add_sub_cancel_left]⟩) nF_pb_lt_one
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ s ∈ S', pb p ^ K • s.1 ∈ B := by
    obtain ⟨r, y, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 s3
    choose k hk using fun i => (y i).2.2
    refine ⟨∑ i, k i, fun s hs => ?_⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hs
    rw [Submodule.coe_sum, smul_sum]
    refine sum_mem fun i _ => ?_
    rw [Submodule.coe_smul, smul_comm, ← add_sum_erase _ _ (mem_univ i), add_comm, pow_add, mul_smul]
    exact B.smul_mem _ (B.smul_mem _ (hk i))
  have a : ∀ n, ∀ z ∈ W, rt n (pb p ^ K * (u * pb p)) • z ∈ B := fun n => by
    induction n with
    | zero =>
      intro z hz
      obtain ⟨s, hs, h⟩ := s4 ⟨z, hz⟩
      have := B.smul_mem (pb p ^ K)
        ((Submodule.Quotient.eq B).1 (show B.mkQ (u • pb p • z) = B.mkQ (u • s.1) from h))
      have := add_mem this (B.smul_mem u (hK s hs))
      rw [tiltRoot_zero]
      convert this using 1
      module
    | succ n ih =>
      rintro z ⟨z1, k, z2⟩
      refine T.sat ?_
      rw [T.lin, tiltRoot_succ_pow]
      exact ih _ ⟨T.stab z z1, k * p, by rw [pow_mul, ← T.lin]; exact T.φB z2⟩
  have b0 : pb p ^ K * (u * pb p) ≠ 0 := mul_ne_zero (pow_ne_zero _ pFlat_ne_zero₇) (mul_ne_zero u0 pFlat_ne_zero₇)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos b0) hx
  obtain ⟨c, rfl⟩ : rt n (pb p ^ K * (u * pb p)) ∣ x := by
    rw [tilt_dvd_iff_nF_le, ← pow_le_pow_iff_left₀ (tiltNorm_nonneg₄ _) (tiltNorm_nonneg₄ _)
      (pow_ne_zero n (Fact.out : p.Prime).ne_zero), tiltNorm_tiltRoot_pow]
    exact (pow_le_pow_of_le_one (tiltNorm_nonneg₄ _) hx.le (self_le_prime_pow n)).trans hn.le
  rw [mul_comm, mul_smul]
  exact B.smul_mem _ (a n z ⟨hz, k, h⟩)

theorem F_pow (k j : ℕ) (c : C) : φ (pb p ^ j • c) - pb p ^ ((k + j) * (p - 1)) • pb p ^ j • c =
    pb p ^ (j * p) • (φ c - pb p ^ (k * (p - 1)) • c) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  rw [T.lin, ← pow_mul, smul_sub, smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 3
  rw [show p - 1 = q by omega, hq]; ring

theorem lift {k : ℕ} {c : C} (h : φ c - pb p ^ (k * (p - 1)) • c ∈ LinearMap.range e) :
    ∃ j y, φ y = y ∧ pb p ^ j • c - pb p ^ (k + j) • y ∈ LinearMap.range e := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨j, m', h⟩ := T.onto k m
  obtain ⟨y, hy⟩ := T.fix (k + j) (pb p ^ j • c - e m') (by
    have := congrArg e h
    rw [map_sub, map_smul, map_smul, hm, ← T.F_pow, ← T.comm] at this
    rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, this])
  refine ⟨j, y, sub_eq_zero.1 (eq_zero_of_pFlat_pow_smul_eq_zero T.tfC ((k + j) * p) _ ?_), m', by rw [← hy, sub_sub_cancel]⟩
  have := T.F_pow 0 (k + j) y
  rw [zero_mul, pow_zero, one_smul, zero_add, ← hy] at this
  have h1 := congrArg e h
  rw [map_sub, map_smul, map_smul, hm, ← T.F_pow, ← T.comm] at h1
  rw [← this, map_sub, smul_sub, sub_sub_sub_comm, h1, sub_self]
end Tri
end
end PerfectRingCohomology.PhiModuleAlgebra
end
section

open PadicHodge Finset
open scoped TensorProduct

namespace PerfectRingCohomology.PhiModuleAlgebra
noncomputable section
universe u
variable {p : ℕ} [Fact p.Prime] {M C N : Type u} [AddCommGroup M] [Module (Fl p) M] [AddCommGroup C]
  [Module (Fl p) C] [AddCommGroup N] [Module (Fl p) N]
  {e : M →ₗ[Fl p] C} {d : C →ₗ[Fl p] N} {ψ : M →+ M} {φ : C →+ C}
def Tri.φZ (T : Tri e d ψ φ) : LinearMap.ker d →ₛₗ[frobenius (Fl p) p] LinearMap.ker d where
  toFun z := ⟨φ z.1, T.stab _ z.2⟩
  map_add' _ _ := Subtype.ext (map_add φ _ _)
  map_smul' a z := Subtype.ext (T.lin a z.1)
variable (p) in
def φK : Cfl p →ₛₗ[frobenius (Fl p) p] Cfl p where
  toFun := frobenius (Cfl p) p
  map_add' := map_add _
  map_smul' a z := by simp [Algebra.smul_def, frobenius_def, mul_pow]
theorem algebraMap_pFlat_ne_zero : algebraMap (Fl p) (Cfl p) (pb p) ≠ 0 := by simpa using pFlat_ne_zero₇

theorem Tri.coord (T : Tri e d ψ φ) : ∃ (r : ℕ) (κ : LinearMap.ker d →ₗ[Fl p] Fin r → Cfl p),
    (∀ z, κ z = 0 ↔ ∃ k : ℕ, pb p ^ k • z.1 ∈ LinearMap.range e) ∧ (∀ v, ∃ (k : ℕ) (z : _), κ z = pb p ^ k • v) ∧
    ∀ z l, κ (T.φZ z) l = κ z l ^ p := by
  have := LarsenPink.TameInertiaTriangularForm.closed_C (fl1 (p := p))
  let B := (LinearMap.range e).comap (LinearMap.ker d).subtype
  let φH := B.mapQ B T.φZ fun z hz => T.φB hz
  let j := TensorProduct.mk (Fl p) (Cfl p) (LinearMap.ker d ⧸ B) 1
  let Φ := TensorProduct.map (φK p) φH
  let κ := j ∘ₗ B.mkQ
  have h0 : ∀ z, κ z = 0 ↔ ∃ k : ℕ, pb p ^ k • z.1 ∈ LinearMap.range e := fun z => by
    refine (IsLocalizedModule.eq_zero_iff (nonZeroDivisors (Fl p)) j).trans ⟨fun ⟨s, hs⟩ => ?_, fun ⟨k, hk⟩ =>
      ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k pFlat_ne_zero₇)⟩, (Submodule.Quotient.mk_eq_zero B).2 hk⟩⟩
    obtain ⟨k, c, hc⟩ := exists_dvd_pFlat_pow₂ (nonZeroDivisors.ne_zero s.2)
    exact ⟨k, by
      rw [hc, mul_comm, mul_smul]; exact Submodule.smul_mem _ _ ((Submodule.Quotient.mk_eq_zero B).1 hs)⟩
  have h1 : ∀ v, ∃ (k : ℕ) (z : _), κ z = pb p ^ k • v := fun v => by
    obtain ⟨⟨h, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors (Fl p)) j v
    obtain ⟨z, rfl⟩ := B.mkQ_surjective h
    obtain ⟨k, c, hc⟩ := exists_dvd_pFlat_pow₂ (nonZeroDivisors.ne_zero s.2)
    exact ⟨k, c • z, by rw [map_smul, hc, mul_comm, mul_smul]; exact congrArg _ hs.symm⟩
  have h2 : ∀ z, κ (T.φZ z) = Φ (κ z) := fun z => by
    change _ = φK p 1 ⊗ₜ _
    rw [show φK p 1 = 1 from map_one (frobenius _ p)]; rfl
  have hl : ∀ (a : Cfl p) v, Φ.toAddMonoidHom (a • v) = a ^ p • Φ.toAddMonoidHom v := fun a v => by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact congrArg (· ⊗ₜ φH y) (mul_pow a x p)
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  have can : ∀ (k : ℕ) (v : Cfl p ⊗[Fl p] (LinearMap.ker d ⧸ B)), pb p ^ k • v = 0 → v = 0 := fun k v h => by
    rw [← algebraMap_smul (Cfl p), map_pow] at h
    exact ((pow_ne_zero k algebraMap_pFlat_ne_zero).isUnit.smul_eq_zero).1 h
  have fin : Module.Finite (Cfl p) (Cfl p ⊗[Fl p] (LinearMap.ker d ⧸ B)) := by
    obtain ⟨u, _, u0, ⟨s, rfl⟩, s2⟩ := T.fg
    refine ⟨Submodule.fg_def.2 ⟨κ '' s, s.finite_toSet.image _, eq_top_iff.2 fun v _ => ?_⟩⟩
    obtain ⟨k, z, hz⟩ := h1 v
    obtain ⟨w, hw, m, h⟩ := s2 z
    have e1 : κ (u • z - w) = 0 := (h0 _).2 ⟨0, m, by simp [h]⟩
    rw [map_sub, map_smul, hz, sub_eq_zero, smul_smul, ← algebraMap_smul (Cfl p)] at e1
    refine (Submodule.smul_mem_iff _ (show algebraMap (Fl p) (Cfl p) (u * pb p ^ k) ≠ 0 by
      simpa using ⟨u0, fun h => (pFlat_ne_zero₇ h).elim⟩)).1 ?_
    rw [e1]
    exact Submodule.span_subset_span (Fl p) (Cfl p) _ (Submodule.apply_mem_span_image_of_mem_span κ hw)
  obtain ⟨⟨r, b, -, hb⟩, -⟩ := lang hl fun v hv => by
    obtain ⟨k, z, hz⟩ := h1 v
    obtain ⟨m, hm⟩ := (h0 (T.φZ z)).1 (by rw [h2, hz, map_smulₛₗ, show Φ v = 0 from hv, smul_zero])
    have : pb p ^ m • z.1 ∈ LinearMap.range e := T.sat (by
      obtain ⟨q, hq⟩ : ∃ q, m * p = q + m := ⟨m * p - m, (Nat.sub_add_cancel
        (Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos)).symm⟩
      rw [T.lin, ← pow_mul, hq, pow_add, mul_smul]; exact Submodule.smul_mem _ _ hm)
    exact can k v (hz ▸ (h0 z).2 ⟨m, this⟩)
  refine ⟨r, (b.equivFun.toLinearMap.restrictScalars (Fl p)) ∘ₗ κ, fun z => ?_, fun v => ?_, fun z l => ?_⟩
  · rw [← h0]; exact b.equivFun.map_eq_zero_iff
  · obtain ⟨k, z, hz⟩ := h1 (b.equivFun.symm v)
    exact ⟨k, z, by rw [LinearMap.comp_apply, hz, map_smul]; exact congrArg _ (b.equivFun.apply_symm_apply v)⟩
  · change b.repr (κ _) l = _
    rw [h2]; exact hb (κ z) l

theorem int_of_bd {α : Cfl p} {b : Fl p} (b0 : b ≠ 0)
    (h : ∀ n, IsLocalization.IsInteger (Fl p) (b • α ^ p ^ n)) : IsLocalization.IsInteger (Fl p) α := by
  have := valRing (fl1 (p := p))
  rcases ValuationRing.isInteger_or_isInteger (Fl p) α with h1 | ⟨a, ha⟩
  · exact h1
  by_cases h0 : α = 0
  · exact ⟨0, by simp [h0]⟩
  have hu : IsUnit a := by
    rw [integerTilt_isUnit_iff_tiltNorm_eq_one]
    by_contra h1
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos b0) (lt_of_le_of_ne (tiltNorm_le_one₃ a) h1)
    obtain ⟨c, hc⟩ := h n
    have : a ^ p ^ n ∣ b := ⟨c, IsFractionRing.injective _ (Cfl p) (by
      rw [map_mul, map_pow, ha, hc, Algebra.smul_def, mul_left_comm, ← mul_pow, inv_mul_cancel₀ h0]; simp)⟩
    rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃] at this
    exact (this.trans (pow_le_pow_of_le_one (tiltNorm_nonneg₄ _) (tiltNorm_le_one₃ _) (self_le_prime_pow n))).not_gt hn
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have := congrArg (algebraMap _ (Cfl p)) hc
  rw [map_mul, map_one, ha] at this
  exact ⟨c, ((inv_mul_eq_one₀ h0).1 this).symm⟩

theorem Tri.core (T : Tri e d ψ φ) : ∃ (r : ℕ) (y : Fin r → C), (∀ l, φ (y l) = y l ∧ d (y l) = 0) ∧
    (∀ (a : Fin r → Fl p) (k : ℕ), pb p ^ k • ∑ l, a l • y l ∈ LinearMap.range e → a = 0) ∧
    (∀ z, d z = 0 → ∃ (a : Fin r → Fl p) (k : ℕ), pb p ^ k • (z - ∑ l, a l • y l) ∈ LinearMap.range e) ∧
    (∀ z, d z = 0 → φ z = z → ∃ (a : Fin r → ℤ) (k : ℕ), pb p ^ k • (z - ∑ l, a l • y l) ∈ LinearMap.range e) ∧
    ∀ k z, d z = 0 → ∃ j w, d w = 0 ∧
      φ w - pb p ^ ((k + j) * (p - 1)) • w - pb p ^ (j * p) • z ∈ LinearMap.range e := by
  have := LarsenPink.TameInertiaTriangularForm.closed_C (fl1 (p := p))
  obtain ⟨r, κ, h0, h1, h2⟩ := T.coord
  have pp : ∀ k, k * (p - 1) + k = k * p := fun k => by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have hF : ∀ k (w : LinearMap.ker d) (v : Fin r → Cfl p), κ w = pb p ^ k • v → ∀ l,
      κ (T.φZ w - pb p ^ (k * (p - 1)) • w) l = pb p ^ (k * p) • (v l ^ p - v l) := fun k w v h l => by
    rw [map_sub, map_smul, Pi.sub_apply, h2, h, smul_smul, ← pow_add, pp, smul_sub, Pi.smul_apply,
      Pi.smul_apply, smul_pow, pow_mul]
  have up : ∀ {k : ℕ} {z : C}, pb p ^ k • z ∈ LinearMap.range e → pb p ^ (k * p) • z ∈ LinearMap.range e :=
    fun {k z} h => by rw [← pp, pow_add, mul_smul]; exact Submodule.smul_mem _ _ h
  have ey : ∀ l : Fin r, ∃ y : LinearMap.ker d, φ y.1 = y.1 ∧ κ y = Pi.single l 1 := fun l => by
    obtain ⟨k, z, hz⟩ := h1 (Pi.single l 1)
    obtain ⟨m, hm⟩ := (h0 _).1 (funext fun l' => (hF k z _ hz l').trans (by
      by_cases h : l' = l <;> simp [h, (Fact.out : p.Prime).ne_zero]))
    obtain ⟨j, y, y1, y2⟩ := T.lift (k := k + m) (c := pb p ^ m • z.1) (by rw [T.F_pow]; exact up hm)
    have y3 : d y = 0 := eq_zero_of_pFlat_pow_smul_eq_zero T.tfN (k + m + j) _ (by
      obtain ⟨n, hn⟩ := y2
      simpa [T.de] using congrArg d hn)
    refine ⟨⟨y, y3⟩, y1, ?_⟩
    have := (h0 (pb p ^ j • pb p ^ m • z - pb p ^ (k + m + j) • ⟨y, y3⟩)).2 ⟨0, by simpa using y2⟩
    rw [map_sub, map_smul, map_smul, map_smul, hz, smul_smul, smul_smul, ← pow_add, ← pow_add,
      show j + m + k = k + m + j by ring, ← smul_sub, ← algebraMap_smul (Cfl p), map_pow] at this
    exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ algebraMap_pFlat_ne_zero))).symm
  choose y y1 y2 using ey
  have hs : ∀ (a : Fin r → Fl p) l, κ (∑ l, a l • y l) l = algebraMap _ _ (a l) := fun a l => by
    simp [y2, Finset.sum_apply, Pi.single_apply, Algebra.algebraMap_eq_smul_one]
  have hg : ∀ (z : LinearMap.ker d) (a : Fin r → Fl p), (∀ l, κ z l = algebraMap _ _ (a l)) →
      ∃ k : ℕ, pb p ^ k • (z.1 - ∑ l, a l • (y l).1) ∈ LinearMap.range e := fun z a h => by
    simpa using (h0 (z - ∑ l, a l • y l)).1 (funext fun l => by rw [map_sub, Pi.sub_apply, hs, h]; simp)
  refine ⟨r, fun l => y l, fun l => ⟨y1 l, (y l).2⟩, fun a k h => funext fun l => ?_, fun z hz => ?_,
    fun z hz hφ => ?_, fun k z hz => ?_⟩
  · have := congrFun ((h0 (∑ l, a l • y l)).2 ⟨k, by simpa using h⟩) l
    rw [hs] at this
    simpa using this
  · obtain ⟨u, S, u0, s1, s2⟩ := T.fg
    obtain ⟨n, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 s1
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Fl p))
      fun x : Fin n × Fin r => κ (s x.1) x.2
    have bd : ∀ z l, IsLocalization.IsInteger (Fl p) ((b.1 * u) • κ z l) := fun z l => by
      obtain ⟨w, hw, m, h⟩ := s2 z
      have e1 : κ (u • z - w) = 0 := (h0 _).2 ⟨0, m, by simp [h]⟩
      rw [map_sub, map_smul, sub_eq_zero] at e1
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw
      rw [mul_smul, ← Pi.smul_apply u, e1, map_sum, Finset.sum_apply, smul_sum]
      refine Subring.sum_mem (algebraMap (Fl p) (Cfl p)).range fun i _ => ?_
      rw [map_smul, Pi.smul_apply, smul_comm]
      exact IsLocalization.isInteger_smul (hb (i, l))
    have it : ∀ n z l, κ (T.φZ^[n] z) l = κ z l ^ p ^ n := fun n z l => by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', h2, ih, ← pow_mul, pow_succ]
    choose a ha using fun l => int_of_bd (α := κ ⟨z, hz⟩ l) (mul_ne_zero (nonZeroDivisors.ne_zero b.2) u0)
      fun n => by rw [← it]; exact bd _ _
    exact ⟨a, hg ⟨z, hz⟩ a fun l => (ha l).symm⟩
  · choose a ha using fun l => int_of_pow (p := p) (a := κ ⟨z, hz⟩ l) (by
      rw [← h2]; exact congrArg (κ · l) (Subtype.ext hφ))
    obtain ⟨k, hk⟩ := hg ⟨z, hz⟩ (fun l => a l) fun l => by rw [ha, map_intCast]
    exact ⟨a, k, by simpa only [Int.cast_smul_eq_zsmul] using hk⟩
  · choose α hα using fun l => ex_as p (κ ⟨z, hz⟩ l / algebraMap (Fl p) _ (pb p) ^ (k * p))
    obtain ⟨j, w, hw⟩ := h1 α
    obtain ⟨m, hm⟩ := (h0 (T.φZ (pb p ^ k • w) - pb p ^ ((k + j) * (p - 1)) • pb p ^ k • w -
      pb p ^ (j * p) • ⟨z, hz⟩)).1 (funext fun l => by
        rw [map_sub, Pi.sub_apply, hF (k + j) _ α (by rw [map_smul, hw, smul_smul, pow_add]), hα, map_smul,
          Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, map_pow, map_pow, add_mul, pow_add]
        have := algebraMap_pFlat_ne_zero (p := p)
        field_simp
        simp)
    refine ⟨j + m, pb p ^ m • pb p ^ k • w.1, by simp, ?_⟩
    rw [← add_assoc, T.F_pow, add_comm j, add_mul m, pow_add, mul_smul, ← smul_sub]
    exact up hm
end
end PerfectRingCohomology.PhiModuleAlgebra
end
section

open PadicHodge Finset

namespace PerfectRingCohomology.PhiModuleAlgebra
noncomputable section
universe u
variable {p : ℕ} [Fact p.Prime]
@[reducible] def tiltModuleOfPTorsion {N : Type u} [AddCommGroup N] [Module (Ainf p) N] (h : ∀ y : N, (p : Ainf p) • y = 0) :
    Module (Fl p) N where
  smul x y := tm x • y
  one_smul y := (congrArg (· • y) (map_one (WittVector.teichmuller p))).trans (one_smul _ y)
  mul_smul a b y := show tm (a * b) • y = tm a • tm b • y by rw [tiltTeichmuller_mul, mul_smul]
  smul_zero a := smul_zero (tm a)
  smul_add a := smul_add (tm a)
  add_smul a b y := show tm (a + b) • y = tm a • y + tm b • y by
    rw [← add_smul, smul_c0 h (tm a + tm b), map_add, coeffZero_teichmuller, coeffZero_teichmuller]
  zero_smul y := (congrArg (· • y) (WittVector.teichmuller_zero p)).trans (zero_smul (Ainf p) y)

variable {C : ℕ → Type u} [∀ n, AddCommGroup (C n)] [∀ n, Module (Ainf p) (C n)] [∀ n, Module (Fl p) (C n)]
def pd {R : Type} [CommRing R] [∀ n, Module R (C n)] (d : ∀ n, C n →ₗ[R] C (n + 1)) : ∀ n, C (n - 1) →ₗ[R] C n
  | 0 => 0
  | n + 1 => d n
variable {d : ∀ n, C n →ₗ[Ainf p] C (n + 1)} {d' : ∀ n, C n →ₗ[Fl p] C (n + 1)} {φ : ∀ n, C n →+ C n}

theorem mem_Bd (hd : ∀ n y, d' n y = d n y) (i) (z) : z ∈ Bd d i ↔ z ∈ LinearMap.range (pd d' i) := by
  cases i with
  | zero => simp [Bd, pd]
  | succ i => exact exists_congr fun y => by rw [← hd]; rfl
theorem mem_boundary_sup_smul_iff (h : ∀ n (x : Fl p) (y : C n), x • y = tm x • y) (hd : ∀ n y, d' n y = d n y) (i) (z) :
    z ∈ Bd d i ⊔ tS (tm (pb p)) _ ↔ ∃ m c, z = pd d' i m + pb p • c := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨b, hb, _, ⟨c, rfl⟩, rfl⟩
    obtain ⟨m, rfl⟩ := (mem_Bd hd i b).1 hb
    exact ⟨m, c, by rw [h]; rfl⟩
  · rintro ⟨m, c, rfl⟩
    exact ⟨_, (mem_Bd hd i _).2 ⟨m, rfl⟩, _, ⟨c, rfl⟩, by rw [h]; rfl⟩

theorem tri (h : ∀ n (x : Fl p) (y : C n), x • y = tm x • y) (hd : ∀ n y, d' n y = d n y) (X : PhiModuleComplex d φ) (i)
    (a : IsAlmostFinitelyGenerated p (Ainf p) (CohomologyModT d (tm (pb p)) i)) : Tri (pd d' i) (d' i) (φ (i - 1)) (φ i) where
  de m := by
    cases i with
    | zero => exact map_zero _
    | succ i => exact (hd _ _).trans ((congrArg _ (hd _ _)).trans (X.dd _ _))
  tfC y := by rw [h]; exact X.tf _ y
  tfN y := by rw [h]; exact X.tf _ y
  cp := by simpa only [AdicSeriesConverge, h, tiltTeichmuller_pow] using complete_of_isAdicComplete (X.cpl _)
  hs := by simpa only [IsAdicallySeparated, h, tiltTeichmuller_pow] using hs_of (X.cpl _)
  sψ := (X.bij _).2
  iφ := (X.bij _).1
  lin a y := by rw [h, h, X.lin]; simp [φA, WittVector.map_teichmuller, frobenius_def]
  comm m := by
    cases i with
    | zero => exact map_zero _
    | succ i => exact (congrArg _ (hd _ _)).trans ((X.comm _ _).trans (hd _ _).symm)
  stab z hz := by rw [hd] at hz ⊢; rw [← X.comm, hz, map_zero]
  fix := by simpa only [h, tiltTeichmuller_pow] using X.fix i
  onto := by simpa only [h, tiltTeichmuller_pow] using X.onto (i - 1)
  almostFinitelyGenerated x hx := by
    obtain ⟨S, s1, s2⟩ := a x hx
    obtain ⟨r, y, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 s1
    choose w hw using fun k => Submodule.mkQ_surjective _ (y k)
    refine ⟨Submodule.span _ (Set.range fun k => (w k).1), Submodule.fg_span (Set.finite_range _), fun z hz => ?_⟩
    have hz' : z ∈ CocyclesModT d (tm (pb p)) i := ⟨0, by rw [← hd, hz, map_zero]⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (s2 (Submodule.mkQ _ ⟨z, hz'⟩))
    simp only [← hw, ← map_smul, ← map_sum] at ha
    obtain ⟨m, c, e⟩ := (mem_boundary_sup_smul_iff h hd i (tm x • z - ∑ k, a k • (w k).1)).1 (by
      simpa [Submodule.submoduleOf] using (Submodule.Quotient.eq _).1 ha.symm)
    refine ⟨∑ k, c0 (a k) • (w k).1, sum_mem fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, rfl⟩), m, c, ?_⟩
    rw [add_assoc, ← e, h]
    simp only [h, ← smul_c0 (X.pz i), add_sub_cancel]

omit [∀ n, Module (Ainf p) (C n)] in
theorem inj_P {d : ∀ n, C n →ₗ[Fl p] C (n + 1)} (T : ∀ i, Tri (pd d i) (d i) (φ (i - 1)) (φ i)) (i) {z : C i}
    (hz : φ i z = z) {k : ℕ} (h : pb p ^ k • z ∈ LinearMap.range (pd d i)) : z ∈ FrobeniusFixedBoundaries d φ i := by
  cases i with
  | zero => obtain ⟨c, hc⟩ := h; exact eq_zero_of_pFlat_pow_smul_eq_zero (T 0).tfC k z hc.symm
  | succ i =>
    obtain ⟨c, hc⟩ : ∃ c, d i c = pb p ^ k • z := h
    have cm : ∀ y, φ (i + 1) (d i y) = d i (φ i y) := (T (i + 1)).comm
    obtain ⟨-, -, -, -, -, -, o⟩ := (T i).core
    obtain ⟨j, w, w1, w2⟩ := o k (φ i c - pb p ^ (k * (p - 1)) • c) (by
      have := (T (i + 1)).F_pow 0 k z
      rw [zero_add, hz, zero_mul, pow_zero, one_smul, sub_self, smul_zero] at this
      rw [map_sub, map_smul, ← cm, hc, this])
    obtain ⟨j', y, y1, m, y2⟩ := (T i).lift (k := k + j) (c := pb p ^ j • c - w) (by
      have := neg_mem w2
      rw [← (T i).F_pow] at this
      convert this using 1
      rw [map_sub, smul_sub]; abel)
    refine ⟨y, y1, sub_eq_zero.1 (eq_zero_of_pFlat_pow_smul_eq_zero (T i).tfN (k + j + j') _ ?_)⟩
    have := congrArg (d i) y2
    rw [(T i).de, map_sub, map_smul, map_smul, map_sub, map_smul, w1, hc, sub_zero, smul_smul, smul_smul,
      ← pow_add, ← pow_add, eq_comm, sub_eq_zero] at this
    rw [smul_sub, ← this, show j' + j + k = k + j + j' by ring, sub_self]

theorem phiMod : T.PhiMod.{u} p := fun C _ _ d φ X a i => by
  let _ : ∀ n, Module (Fl p) (C n) := fun n => tiltModuleOfPTorsion (X.pz n)
  have h : ∀ n (x : Fl p) (y : C n), x • y = tm x • y := fun _ _ _ => rfl
  let d' : ∀ n, C n →ₗ[Fl p] C (n + 1) := fun n => ⟨(d n).toAddHom, fun x y => (d n).map_smul (tm x) y⟩
  have hd : ∀ n y, d' n y = d n y := fun _ _ => rfl
  have T := fun i => tri h hd X i (a i)
  obtain ⟨r, y, y1, y2, y3, y4, -⟩ := (T i).core
  refine ⟨r, y, y1, fun z h1 h2 => ?_, fun a ha l => ?_, fun x hx z hz => ?_⟩
  · obtain ⟨a, k, e⟩ := y4 z h2 h1
    have := inj_P T i (by simp [h1, y1]) e
    refine ⟨a, ?_⟩
    cases i <;> exact this
  · obtain ⟨m, c, e⟩ := (mem_boundary_sup_smul_iff h hd i _).1 ha
    simp only [smul_c0 (X.pz i) (a _), ← h] at e
    obtain ⟨b, k, hb⟩ := y3 c ((T i).tfN _ (by
      have := congrArg (d' i) e
      simpa [(T i).de, y1] using this.symm))
    have := y2 (fun l => c0 (a l) - pb p * b l) k (by
      have := add_mem (Submodule.smul_mem _ (pb p) hb) (Submodule.smul_mem _ (pb p ^ k) ⟨m, rfl⟩)
      convert this using 1
      simp only [sub_smul, sum_sub_distrib, e, mul_smul, ← smul_sum]
      module)
    exact (mem_J _).2 ⟨b l, sub_eq_zero.1 (congrFun this l)⟩
  · obtain ⟨x1, x2, h1, h2, rfl⟩ := split2 hx
    obtain ⟨w, hw⟩ := hz
    change pb p • w = d' i z at hw
    obtain ⟨c, hc⟩ : ∃ c, d' i c = x2 • w := (T (i + 1)).tor (z := w) (k := 1) ((T (i + 1)).tfN _ (by
      rw [← map_smul, hw]; exact (T (i + 1)).de z)) ⟨z, by rw [pow_one, hw]; rfl⟩ h2
    have e : d' i (x2 • z - pb p • c) = 0 := by rw [map_sub, map_smul, map_smul, hc, ← hw, smul_comm, sub_self]
    obtain ⟨b, k, hb⟩ := y3 _ e
    obtain ⟨m, hm⟩ := (T i).tor (by rw [map_sub, e]; simp [y1]) hb h1
    refine ⟨fun l => tm (x1 * b l), (mem_boundary_sup_smul_iff h hd i _).2 ⟨m, x1 • c, ?_⟩⟩
    simp only [← h, hm, mul_smul, ← smul_sum]
    module
end
end PerfectRingCohomology.PhiModuleAlgebra
end
