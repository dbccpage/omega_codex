import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.PureInjectiveRetraction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Polynomial
namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubExtForm

theorem mem_pow_smul_top {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (a : R) (n : ℕ) (x : W) :
    x ∈ (Ideal.span {a} ^ n • ⊤ : Submodule R W) ↔ ∃ y, x = a ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]

theorem complete_ker {O W : Type} [CommRing O] [AddCommGroup W] [Module O W] (a : O)
    (tf : ∀ w : W, a • w = 0 → w = 0) [IsAdicComplete (Ideal.span {a}) W] (f : W →ₗ[O] W) :
    IsAdicComplete (Ideal.span {a}) (LinearMap.ker f) := by
  have tfn : ∀ (n : ℕ) (w : W), a ^ n • w = 0 → w = 0 := by
    intro n
    induction n with
    | zero => intro w h; simpa using h
    | succ k ih => intro w h; exact tf w (ih _ (by rwa [smul_smul, ← pow_succ]))
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    apply Subtype.ext
    refine IsHausdorff.haus (I := Ideal.span {a}) inferInstance _ fun n => ?_
    obtain ⟨y, hy⟩ := (mem_pow_smul_top a n _).1 (SModEq.sub_mem.1 (hx n))
    rw [SModEq.sub_mem, mem_pow_smul_top]
    exact ⟨y.1, by simpa using congrArg Subtype.val hy⟩
  · intro g hg
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {a}) inferInstance (f := fun n => (g n : W))
      (fun {k n} hle => by
        obtain ⟨y, hy⟩ := (mem_pow_smul_top a k _).1 (SModEq.sub_mem.1 (hg hle))
        rw [SModEq.sub_mem, mem_pow_smul_top]
        exact ⟨y.1, by simpa using congrArg Subtype.val hy⟩)
    have hL' : ∀ n, ∃ y, (g n : W) - L = a ^ n • y := fun n => (mem_pow_smul_top a n _).1 (SModEq.sub_mem.1 (hL n))
    have hker : L ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      refine IsHausdorff.haus (I := Ideal.span {a}) inferInstance _ fun n => ?_
      obtain ⟨y, hy⟩ := hL' n
      rw [SModEq.sub_mem, mem_pow_smul_top]
      refine ⟨-(f y), ?_⟩
      have h := congrArg f hy
      rw [map_sub, LinearMap.mem_ker.1 (g n).2, map_smul, zero_sub] at h
      rw [smul_neg, ← h, neg_neg, sub_zero]
    refine ⟨⟨L, hker⟩, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hL' n
    rw [SModEq.sub_mem, mem_pow_smul_top]
    have hyk : y ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      apply tfn n
      rw [← map_smul, ← hy, map_sub, LinearMap.mem_ker.1 (g n).2, LinearMap.mem_ker.1 hker, sub_zero]
    exact ⟨⟨y, hyk⟩, Subtype.ext hy⟩

section
variable {O V W : Type} [CommRing O] [AddCommGroup V] [Module O V] [Module O[X] V] [IsScalarTower O O[X] V]
  [AddCommGroup W] [Module O W] [Module O[X] W] [IsScalarTower O O[X] W]

noncomputable def build (m : ℕ) (l : V →ₗ[O] W) : V →ₗ[O] W where
  toFun t := ∑ j ∈ Finset.range (m + 1), (.X ^ j : O[X]) • l ((.X ^ (m - j) : O[X]) • t)
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm (Polynomial.X ^ (m - j) : O[X]) c x, map_smul, smul_comm (Polynomial.X ^ j : O[X]) c]

theorem build_apply (m : ℕ) (l : V →ₗ[O] W) (t : V) :
    build m l t = ∑ j ∈ Finset.range (m + 1), (.X ^ j : O[X]) • l ((.X ^ (m - j) : O[X]) • t) := rfl

theorem build_X {m : ℕ} (hV : ∀ v : V, (.X ^ (m + 1) : O[X]) • v = 0) (hW : ∀ w : W, (.X ^ (m + 1) : O[X]) • w = 0)
    (l : V →ₗ[O] W) (t : V) : build m l ((.X : O[X]) • t) = (.X : O[X]) • build m l t := by
  rw [build_apply, build_apply, Finset.smul_sum, Finset.sum_range_succ', Finset.sum_range_succ _ m]
  simp only [pow_zero, one_smul, Nat.sub_zero, smul_smul, ← pow_succ, ← pow_succ']
  rw [hV, map_zero, hW, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : m - (j + 1) + 1 = m - j := by have := Finset.mem_range.1 hj; omega
  rw [this]

theorem build_smul {m : ℕ} (hV : ∀ v : V, (.X ^ (m + 1) : O[X]) • v = 0) (hW : ∀ w : W, (.X ^ (m + 1) : O[X]) • w = 0)
    (l : V →ₗ[O] W) (r : O[X]) (t : V) : build m l (r • t) = r • build m l t := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul,
      show (Polynomial.C c : O[X]) = algebraMap O O[X] c from rfl, algebraMap_smul, algebraMap_smul, map_smul]
    congr 1
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, mul_smul, build_X hV hW, ih]
end

theorem exists_extend {O V W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (a : O)
    [AddCommGroup V] [Module O V] [Module O[X] V] [IsScalarTower O O[X] V]
    [AddCommGroup W] [Module O W] [Module O[X] W] [IsScalarTower O O[X] W]
    (tf : ∀ w : W, a • w = 0 → w = 0) [IsAdicComplete (Ideal.span {a}) W] {m : ℕ}
    (hV : ∀ v : V, (.X ^ (m + 1) : O[X]) • v = 0)
    (flat : ∀ w : W, (.X ^ m : O[X]) • w = 0 ↔ ∃ b, w = (.X : O[X]) • b)
    {M : Submodule O[X] V} (sat : ∀ v, a • v ∈ M → v ∈ M) (Z : M →ₗ[O[X]] W) :
    ∃ Z' : V →ₗ[O[X]] W, ∀ t : M, Z' t = Z t := by
  classical
  have hW : ∀ w : W, (.X ^ (m + 1) : O[X]) • w = 0 := fun w => by
    rw [pow_succ, mul_smul]; exact (flat _).2 ⟨w, rfl⟩
  have kerX : ∀ i ≤ m, ∀ w : W, (.X ^ (m + 1 - i) : O[X]) • w = 0 → ∃ b, w = (.X ^ i : O[X]) • b := by
    intro i
    induction i with
    | zero => intro _ w _; exact ⟨w, by simp⟩
    | succ k ih =>
      intro hk w hw
      obtain ⟨b, rfl⟩ := ih (by omega) w (by
        rw [show m + 1 - k = 1 + (m + 1 - (k + 1)) by omega, pow_add, mul_smul, hw, smul_zero])
      rw [smul_smul, ← pow_add, show m + 1 - (k + 1) + k = m by omega] at hw
      obtain ⟨c, rfl⟩ := (flat b).1 hw
      exact ⟨c, by rw [smul_smul, pow_succ]⟩
  let Xm : W →ₗ[O] W := ((LinearMap.lsmul O[X] W) (.X ^ m)).restrictScalars O
  have hXm : ∀ w, Xm w = (.X ^ m : O[X]) • w := fun _ => rfl
  have := complete_ker a tf Xm
  obtain ⟨ρ, hρ⟩ := exists_extend_of_sat (O := O) (V := W) (W := LinearMap.ker Xm) a
    (fun w h => Subtype.ext (tf _ (congrArg Subtype.val h))) (M := LinearMap.ker Xm)
    (fun v h => by
      rw [LinearMap.mem_ker, map_smul] at h
      exact LinearMap.mem_ker.2 (tf _ h)) LinearMap.id
  let X1 : W →ₗ[O] W := ((LinearMap.lsmul O[X] W) .X).restrictScalars O
  have hX1 : ∀ w, X1 w = (.X : O[X]) • w := fun _ => rfl
  have hsec : ∀ w : LinearMap.ker X1, ∃ b, (w : W) = Xm b := fun w => by
    obtain ⟨b, hb⟩ := kerX m le_rfl w.1 (by
      rw [Nat.add_sub_cancel_left, pow_one]; exact (hX1 _).symm.trans (LinearMap.mem_ker.1 w.2))
    exact ⟨b, hb⟩
  choose bb hbb using hsec
  let e : W →ₗ[O] W := LinearMap.id - (LinearMap.ker Xm).subtype ∘ₗ ρ
  have he0 : ∀ w, Xm w = 0 → e w = 0 := fun w h => by
    have := hρ ⟨w, h⟩
    simp [e, this]
  have hem : ∀ w, Xm (e w) = Xm w := fun w => by
    simp [e, LinearMap.mem_ker.1 (ρ w).2]
  have ewd : ∀ b c, Xm b = Xm c → e b = e c := fun b c h => by
    rw [← sub_eq_zero, ← map_sub]; exact he0 _ (by rw [map_sub, h, sub_self])
  let σ : LinearMap.ker X1 →ₗ[O] W :=
    { toFun := fun w => e (bb w)
      map_add' := fun x y => by
        rw [← map_add]; apply ewd; rw [map_add, ← hbb, ← hbb, ← hbb]; rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]; apply ewd; rw [map_smul, ← hbb, ← hbb]; rfl }
  obtain ⟨θ, hθ⟩ := exists_extend_of_sat (O := O) (V := W) a tf (M := LinearMap.ker X1)
    (fun v h => by
      rw [LinearMap.mem_ker, map_smul] at h
      exact LinearMap.mem_ker.2 (tf _ h)) σ
  have hθm : ∀ w, X1 w = 0 → Xm (θ w) = w := fun w h => by
    rw [hθ ⟨w, h⟩]; exact (hem _).trans (hbb ⟨w, h⟩).symm
  let Φ : Module.End O[X] W := { build m θ with map_smul' := fun r t => build_smul hW hW θ r t }
  have hΦ : ∀ w, Φ w = build m θ w := fun _ => rfl
  have fix1 : ∀ w, (.X : O[X]) • w = 0 → Φ w = w := fun w h => by
    rw [hΦ, build_apply, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, Finset.sum_eq_zero, zero_add]
    · exact hθm w h
    · intro j hj
      have : m - j = (m - j - 1) + 1 := by have := Finset.mem_range.1 hj; omega
      rw [this, pow_succ, mul_smul, h, smul_zero, map_zero, smul_zero]
  have hnil : ∀ k, ∀ w, (.X ^ k : O[X]) • w = 0 → ((1 - Φ) ^ k) w = 0 := by
    intro k
    induction k with
    | zero => intro w h; simpa using h
    | succ j ih =>
      intro w h
      rw [pow_succ, Module.End.mul_apply]
      apply ih
      rw [← map_smul, LinearMap.sub_apply, Module.End.one_apply, fix1, sub_self]
      rw [smul_smul, ← pow_succ']; exact h
  obtain ⟨u, hu⟩ : IsUnit Φ := by
    have hn : IsNilpotent (1 - Φ) := ⟨m + 1, LinearMap.ext fun w => hnil _ w (hW w)⟩
    simpa using hn.isUnit_one_sub
  let Ψ : Module.End O[X] W := ↑u⁻¹
  have hΨ : ∀ w, Φ (Ψ w) = w := fun w => by
    rw [← Module.End.mul_apply, ← hu, Units.mul_inv, Module.End.one_apply]
  obtain ⟨l, hl⟩ := exists_extend_of_sat (O := O) (V := V) a tf (M := M.restrictScalars O) sat
    (θ ∘ₗ (Ψ ∘ₗ Z).restrictScalars O)
  refine ⟨{ build m l with map_smul' := fun r t => build_smul hV hW l r t }, fun t => ?_⟩
  show build m l t = Z t
  rw [← hΨ (Z t), hΦ, build_apply, build_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h := hl ((.X ^ (m - j) : O[X]) • t)
  rw [← map_smul, ← map_smul]
  exact h

theorem complete_restrict {O W : Type} [CommRing O] [AddCommGroup W] [Module O W] [Module O[X] W]
    [IsScalarTower O O[X] W] (a : O) [IsAdicComplete (Ideal.span {Polynomial.C a}) W] :
    IsAdicComplete (Ideal.span {a}) W := by
  have key : ∀ (n : ℕ) (x : W), x ∈ (Ideal.span {a} ^ n • ⊤ : Submodule O W) ↔
      x ∈ (Ideal.span {Polynomial.C a} ^ n • ⊤ : Submodule O[X] W) := fun n x => by
    rw [mem_pow_smul_top, mem_pow_smul_top]
    simp only [show (Polynomial.C a : O[X]) = algebraMap O O[X] a from rfl, ← map_pow, algebraMap_smul]
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    refine IsHausdorff.haus (I := Ideal.span {Polynomial.C a}) inferInstance _ fun n => ?_
    rw [SModEq.sub_mem, ← key]; exact SModEq.sub_mem.1 (hx n)
  · intro g hg
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {Polynomial.C a}) inferInstance (f := g)
      (fun {k n} hle => by rw [SModEq.sub_mem, ← key]; exact SModEq.sub_mem.1 (hg hle))
    exact ⟨L, fun n => by rw [SModEq.sub_mem, key]; exact SModEq.sub_mem.1 (hL n)⟩

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubExtForm
