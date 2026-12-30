import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

namespace Abel.PairingLemmas

section Lattice
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
private theorem symplectic_int_closure {G : Set W} (h : ∀ x ∈ G, ∀ y ∈ G, ∃ n : ℤ, sy x y = n) :
    ∀ x ∈ AddSubgroup.closure G, ∀ y ∈ AddSubgroup.closure G, ∃ n : ℤ, sy x y = n := by
  have right : ∀ x ∈ G, ∀ y ∈ AddSubgroup.closure G, ∃ n : ℤ, sy x y = n := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact h x hx y hy
    | zero => exact ⟨0, by simp [sy]⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm⟩ := hy
      obtain ⟨n, hn⟩ := hz
      exact ⟨m + n, by simp only [sy, inner_add_right, add_im] at hm hn ⊢; push_cast; rw [hm, hn]⟩
    | neg y _ hy =>
      obtain ⟨m, hm⟩ := hy
      exact ⟨-m, by simp only [sy, inner_neg_right, neg_im] at hm ⊢; push_cast; rw [hm]⟩
  intro x hx y hy
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact right x hx y hy
  | zero => exact ⟨0, by simp [sy]⟩
  | add x z _ _ hx hz =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hz
    exact ⟨m + n, by simp only [sy, inner_add_left, add_im] at hm hn ⊢; push_cast; rw [hm, hn]⟩
  | neg x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨-m, by simp only [sy, inner_neg_left, neg_im] at hm ⊢; push_cast; rw [hm]⟩

private theorem discreteTopology_of_symplectic_integral {L : AddSubgroup W} (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, sy x y = n)
    (hnd : ∀ x, (∀ y ∈ L, sy x y = 0) → x = 0) : DiscreteTopology L := by
  have := FiniteDimensional.complexToReal W
  obtain ⟨b, hbL, hspan, hli⟩ := exists_linearIndependent ℝ (L : Set W)
  have hfin : b.Finite := hli.setFinite
  have hcont : ∀ v : W, Continuous fun w : W => |sy w v| := fun v =>
    continuous_abs.comp (Complex.continuous_im.comp (continuous_id.inner continuous_const))
  have hU : IsOpen (⋂ v ∈ b, {w : W | |sy w v| < 1}) :=
    hfin.isOpen_biInter fun v _ => isOpen_lt (hcont v) continuous_const
  apply discreteTopology_of_isOpen_singleton_zero
  have heq : ({0} : Set L) = Subtype.val ⁻¹' (⋂ v ∈ b, {w : W | |sy w v| < 1}) := by
    ext ⟨l, hl⟩
    simp only [mem_singleton_iff, mem_preimage, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h v _
      have hl0 : l = 0 := congrArg Subtype.val h
      subst hl0
      simp [sy]
    · intro h
      have h0 : ∀ v ∈ b, sy l v = 0 := fun v hv => by
        obtain ⟨n, hn⟩ := hint l hl v (hbL hv)
        have h1 := h v hv
        rw [hn] at h1 ⊢
        have h2 : |n| < 1 := by exact_mod_cast h1
        have h3 : n = 0 := Int.abs_lt_one_iff.mp h2
        simp [h3]
      have hsp : ∀ y ∈ Submodule.span ℝ b, sy l y = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem v hv => exact h0 v hv
        | zero => simp [sy]
        | add y z _ _ hy hz => simp only [sy, inner_add_right, add_im] at hy hz ⊢; rw [hy, hz, add_zero]
        | smul r y _ hy =>
          rw [show r • y = (r : ℂ) • y from (RCLike.real_smul_eq_coe_smul (K := ℂ) r y)]
          simp only [sy, inner_smul_right] at hy ⊢
          rw [Complex.im_ofReal_mul, hy, mul_zero]
      have hl0 := hnd l fun y hy => hsp y (hspan ▸ Submodule.subset_span hy)
      exact Subtype.ext hl0
  rw [heq]
  exact hU.preimage continuous_subtype_val

end Lattice

variable {S : Surf} {g : ℕ} {φ : Fin g → S.C → ℂ}

private def formOf (φ : Fin g → S.C → ℂ) (x : EuclideanSpace ℂ (Fin g)) : S.C → ℂ := fun P => ∑ j, conj (x j) * φ j P

private theorem del_zero (q : ℤ) : S.del q (fun _ => 0) = fun _ => 0 := by
  funext P
  simpa using S.del_const_mul (q := q) (a := fun _ => (0 : ℂ)) (P := P) 0

private theorem delBar_zero (p : ℤ) : S.delBar₂ p (fun _ => 0) = fun _ => 0 := by
  funext P
  simpa using S.delBar_const_mul (p := p) (a := fun _ => (0 : ℂ)) (P := P) 0

private theorem intble_mul {a b : S.C → ℂ} (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) : S.AreaIntegrable fun P => a P * b P :=
  Surf.areaIntegrable_of_surfaceContDiffAt fun P => by simpa using ((ha P).mul (hb P)).surfaceContDiffAt_of_smoothAt 0

private theorem cl_of_hol {a : S.C → ℂ} (ha : ∀ P, S.HolAt 1 a P) :
    S.IsClosedForm a (fun _ => 0) ∧ S.IsClosedForm (fun _ => 0) (fun P => conj (a P)) := by
  have h0 : S.delBar₂ 1 a = fun _ => 0 := funext fun P => (ha P).delBar_eq_zero_of_holAt
  have h1 : S.del 1 (fun P => conj (a P)) = fun _ => 0 := funext fun P => by
    rw [Surf.del_conj, (ha P).delBar_eq_zero_of_holAt, map_zero]
  refine ⟨⟨fun P => (ha P).smoothAt, fun P => Surf.SmoothAt.zero, ?_⟩,
    ⟨fun P => Surf.SmoothAt.zero, fun P => (ha P).smoothAt.conj, ?_⟩⟩
  · rw [h0, del_zero]
  · rw [h1, delBar_zero]

private theorem cl_add_mul {a b a' b' : S.C → ℂ} (h : S.IsClosedForm a b) (h' : S.IsClosedForm a' b') (r : ℂ) :
    S.IsClosedForm (fun P => a P + r * a' P) (fun P => b P + r * b' P) := by
  refine ⟨fun P => (h.1 P).add ((h'.1 P).const_mul r), fun P => (h.2.1 P).add ((h'.2.1 P).const_mul r),
    funext fun P => ?_⟩
  rw [Surf.delBar_add ((h.1 P).surfaceContDiffAt_of_smoothAt 1) (((h'.1 P).const_mul r).surfaceContDiffAt_of_smoothAt 1),
    Surf.del_add ((h.2.1 P).surfaceContDiffAt_of_smoothAt 1) (((h'.2.1 P).const_mul r).surfaceContDiffAt_of_smoothAt 1), Surf.delBar_const_mul,
    Surf.del_const_mul, congrFun h.2.2 P, congrFun h'.2.2 P]

private theorem int_sum_mul_conj (hb : S.IsBasis φ) (c : Fin g → ℂ) (k : Fin g) :
    (S.int fun P => (∑ j, c j * φ j P) * conj (φ k P)) = c k := by
  have hi : ∀ j ∈ Finset.univ, S.AreaIntegrable fun P => c j * (φ j P * conj (φ k P)) := fun j _ =>
    (intble_mul (fun P => (hb.hol j P).smoothAt) (fun P => (hb.hol k P).smoothAt.conj)).const_mul _
  simp only [Finset.sum_mul, mul_assoc]
  rw [Surf.int_sum _ _ hi]
  simp only [Surf.int_const_mul, hb.on, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem int_del_mul_conj [UptoEnergy] (hb : S.IsBasis φ) {u : S.C → ℂ} (hu : S.IsSmoothEverywhere 0 0 u) (k : Fin g) :
    (S.int fun P => S.del 0 u P * conj (φ k P)) = 0 := by
  have h := S.int_mul_del (q := 1) (a := fun P => conj (φ k P)) (b := u)
    (fun P => (hb.hol k P).smoothAt.conj.surfaceContDiffAt_of_smoothAt 1) (fun P => by simpa using (hu P).surfaceContDiffAt_of_smoothAt 1)
  simp only [sub_self, Surf.del_conj, (hb.hol k _).delBar_eq_zero_of_holAt, map_zero, zero_mul, Surf.int_zero,
    neg_zero] at h
  rw [← h]
  congr 1
  funext P
  ring

private theorem exact_of_orth [UptoEnergy] (hS : Solvable) (hb : S.IsBasis φ) {a b : S.C → ℂ} (hab : S.IsClosedForm a b)
    (ha : ∀ k, (S.int fun P => a P * conj (φ k P)) = 0) (hb' : ∀ k, (S.int fun P => φ k P * b P) = 0) :
    ∃ u, S.IsSmoothEverywhere 0 0 u ∧ S.del 0 u = a ∧ S.delBar₂ 0 u = b := by
  obtain ⟨hsa, hsb, hcl⟩ := hab
  obtain ⟨u, hu, hub⟩ := (hS S).2 b hsb fun c hc => by
    obtain ⟨v, rfl⟩ := hb.all c hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Surf.int_sum _ _ fun j _ => (intble_mul (fun P => (hb.hol j P).smoothAt) hsb).const_mul _]
    simp [Surf.int_const_mul, hb']
  have hC : ∀ P, S.HolAt 1 (fun Q => a Q - S.del 0 u Q) P := fun P =>
    Surf.holAt_of_delBar_eq_zero (((hsa P).sub (hu P).del).surfaceContDiffAt_of_smoothAt 1) (Eventually.of_forall fun Q => by
      have e := Surf.delBar_add (p := 1) (a := a) (b := fun R => -1 * S.del 0 u R) (P := Q)
        ((hsa Q).surfaceContDiffAt_of_smoothAt 1) (((hu Q).del.const_mul (-1)).surfaceContDiffAt_of_smoothAt 1)
      rw [Surf.delBar_const_mul] at e
      have e2 : (fun R => a R + -1 * S.del 0 u R) = fun R => a R - S.del 0 u R := funext fun R => by ring
      rw [e2] at e
      rw [e, congrFun hcl Q, ← hub, Surf.del_delBar_eq_laplacian ((hu Q).surfaceContDiffAt_of_smoothAt 2)]
      simp [Surf.lap])
  obtain ⟨w, hw⟩ := hb.all _ hC
  have hw' : ∀ P, a P - S.del 0 u P = ∑ j, w j * φ j P := fun P => by
    simpa [Finset.sum_apply] using congrFun hw P
  have hw0 : ∀ k, w k = 0 := fun k => by
    rw [← int_sum_mul_conj hb w k]
    simp only [← hw', sub_mul]
    rw [Surf.int_sub (intble_mul hsa fun P => (hb.hol k P).smoothAt.conj)
      (intble_mul (fun P => (hu P).del) fun P => (hb.hol k P).smoothAt.conj), ha, int_del_mul_conj hb hu,
      sub_zero]
  refine ⟨u, hu, funext fun P => ?_, hub⟩
  have := hw' P
  simp only [hw0, zero_mul, Finset.sum_const_zero] at this
  exact (sub_eq_zero.mp this).symm

section Joins
variable {P Q : S.C} {I : (S.C → ℂ) → (S.C → ℂ) → ℂ}

private theorem join_lin (hJ : JoinLaws) (hI : S.Joins P Q I) (r : ℂ) {a b a' b' : S.C → ℂ}
    (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) (ha' : S.IsSmoothEverywhere 1 0 a') (hb' : S.IsSmoothEverywhere 0 1 b') :
    I (fun R => r * a R + a' R) (fun R => r * b R + b' R) = r * I a b + I a' b' :=
  ((hJ S).2 P Q I hI).2.1 a b a' b' r ha hb ha' hb'

private theorem join_zero (hJ : JoinLaws) (hI : S.Joins P Q I) : I (fun _ => 0) (fun _ => 0) = 0 := by
  have h := join_lin hJ hI 1 (a := fun _ => 0) (b := fun _ => 0) (a' := fun _ => 0) (b' := fun _ => 0)
    (fun _ => Surf.SmoothAt.zero) (fun _ => Surf.SmoothAt.zero) (fun _ => Surf.SmoothAt.zero)
    (fun _ => Surf.SmoothAt.zero)
  simp only [mul_zero, add_zero, one_mul] at h
  linear_combination -h

private theorem join_sum (hJ : JoinLaws) (hb : S.IsBasis φ) (hI : S.Joins P Q I) (c : Fin g → ℂ) (s : Finset (Fin g)) :
    I (fun R => ∑ j ∈ s, c j * φ j R) (fun _ => 0) = ∑ j ∈ s, c j * I (φ j) (fun _ => 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using join_zero hJ hI
  | insert i s hi ih =>
    have h := join_lin hJ hI (c i) (a := φ i) (b := fun _ => 0) (a' := fun R => ∑ j ∈ s, c j * φ j R)
      (b' := fun _ => 0) (fun R => (hb.hol i R).smoothAt) (fun _ => Surf.SmoothAt.zero)
      (fun R => Surf.SmoothAt.sum _ _ fun j _ => ((hb.hol j R).smoothAt.const_mul (c j)))
      (fun _ => Surf.SmoothAt.zero)
    simp only [mul_zero, add_zero] at h
    simp only [Finset.sum_insert hi]
    rw [h, ih]

private theorem join_formOf (hJ : JoinLaws) (hb : S.IsBasis φ) (hI : S.Joins P Q I) (x : EuclideanSpace ℂ (Fin g)) :
    I (formOf φ x) (fun _ => 0) = ⟪x, S.vecOf φ I⟫_ℂ := by
  rw [show formOf φ x = fun R => ∑ j ∈ Finset.univ, conj (x j) * φ j R from rfl, join_sum hJ hb hI,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply']
  rfl

private theorem join_harm (hJ : JoinLaws) (hI : S.Joins P Q I) {a : S.C → ℂ} (ha : ∀ R, S.HolAt 1 a R) :
    I a (fun R => -conj (a R)) = I a (fun _ => 0) - conj (I a (fun _ => 0)) := by
  have h := join_lin hJ hI (-1) (a := fun _ => 0) (b := fun R => conj (a R)) (a' := a) (b' := fun _ => 0)
    (fun _ => Surf.SmoothAt.zero) (fun R => (ha R).smoothAt.conj) (fun R => (ha R).smoothAt)
    (fun _ => Surf.SmoothAt.zero)
  have hc := ((hJ S).2 P Q I hI).2.2.1 a (fun _ => 0)
  simp only [map_zero] at hc
  simp only [mul_zero, zero_add, add_zero, neg_one_mul] at h
  rw [h, hc]
  ring

end Joins

private theorem exists_int_symplectic_periods [UptoEnergy] (hJ : JoinLaws) (hW : WeakLaws) (hT : Thom) (hS : Solvable) (hb : S.IsBasis φ)
    {P : S.C} {I : (S.C → ℂ) → (S.C → ℂ) → ℂ} (hI : S.Joins P P I)
    {Q : S.C} {J : (S.C → ℂ) → (S.C → ℂ) → ℂ} (hJ' : S.Joins Q Q J) :
    ∃ n : ℤ, sy (S.vecOf φ I) (S.vecOf φ J) = n := by
  obtain ⟨f, β, hwk, hT'⟩ := hT S P P I hI
  rw [sub_self] at hwk
  obtain ⟨hfs, hf0, rfl⟩ := ((hW S).1 0 f β hwk).2.2.1 rfl
  have hcl := ((hW S).2 f hfs hf0).2
  set x := S.vecOf φ I
  set H := formOf φ x
  have hH : ∀ R, S.HolAt 1 H R := fun R => Surf.HolAt.sum _ _ fun j _ => (hb.hol j R).const_mul _
  have hxk : ∀ k, I (φ k) (fun _ => 0) = x k := fun k => rfl
  have e1 : ∀ k, (S.int fun R => (S.delBar₂ 0 f / f) R * φ k R) = π * x k := fun k => by
    have := hT' (φ k) (fun _ => 0) (cl_of_hol (hb.hol k)).1
    simpa [Surf.int_zero, hxk] using this
  have e2 : ∀ k, (S.int fun R => (S.del 0 f / f) R * conj (φ k R)) = -(π * conj (x k)) := fun k => by
    have := hT' (fun _ => 0) (fun R => conj (φ k R)) (cl_of_hol (hb.hol k)).2
    have hc := ((hJ S).2 P P I hI).2.2.1 (φ k) (fun _ => 0)
    simp only [map_zero] at hc
    rw [hc, hxk] at this
    simp only [mul_zero, Surf.int_zero, zero_sub] at this
    linear_combination -this
  have hHc : ∀ k, (S.int fun R => H R * conj (φ k R)) = conj (x k) := int_sum_mul_conj hb _
  have hsH := fun R => (hH R).smoothAt
  have hsc := fun k R => (hb.hol k R).smoothAt.conj
  have hcl' := cl_add_mul hcl (cl_of_hol hH).1 π
  have hcl'' := cl_add_mul hcl' (cl_of_hol hH).2 (-π)
  simp only [mul_zero, add_zero] at hcl''
  obtain ⟨u, hu, hua, hub⟩ := exact_of_orth hS hb hcl'' (fun k => by
      simp only [add_mul, mul_assoc]
      rw [Surf.int_add (intble_mul hcl.1 (hsc k)) ((intble_mul hsH (hsc k)).const_mul _), Surf.int_const_mul,
        e2, hHc]
      ring)
    (fun k => by
      have e3 : (S.int fun R => φ k R * conj (H R)) = x k := by
        have := congrArg conj (hHc k)
        rw [← Surf.int_conj] at this
        simp only [map_mul, Complex.conj_conj] at this
        rw [← this]
        congr 1
        funext R
        ring
      have e4 : (S.int fun R => φ k R * (S.delBar₂ 0 f / f) R) = π * x k := by
        rw [← e1 k]
        congr 1
        funext R
        ring
      simp only [mul_add, mul_left_comm (φ k _) (-(π : ℂ))]
      rw [Surf.int_add (intble_mul (fun R => (hb.hol k R).smoothAt) hcl.2.1)
        ((intble_mul (fun R => (hb.hol k R).smoothAt) fun R => (hsH R).conj).const_mul _), Surf.int_const_mul,
        e3, e4]
      ring)
  have hJu := (((hJ S).2 Q Q J hJ').2.2.2 u hu).1
  rw [sub_self, hua, hub] at hJu
  have hlin := join_lin hJ hJ' π (a := H) (b := fun R => -conj (H R)) (a' := S.del 0 f / f)
    (b' := S.delBar₂ 0 f / f) hsH (fun R => ((hsH R).conj.const_mul (-1)).congr
      (Eventually.of_forall fun _ => by simp)) hcl.1 hcl.2.1
  have hfun : (fun R => (S.del 0 f / f) R + π * H R) = fun R => π * H R + (S.del 0 f / f) R :=
    funext fun R => add_comm _ _
  have hfun' : (fun R => (S.delBar₂ 0 f / f) R + -π * conj (H R)) =
      fun R => π * -conj (H R) + (S.delBar₂ 0 f / f) R := funext fun R => by ring
  rw [hfun, hfun', hlin, join_harm hJ hJ' hH, join_formOf hJ hb hJ', Complex.sub_conj] at hJu
  have hexp := (((hJ S).2 Q Q J hJ').2.2.2 f hfs).2 hf0
  rw [div_self (hf0 Q)] at hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨-n, ?_⟩
  have key : (n : ℂ) * (2 * π * Complex.I) = -(π * (2 * (sy x (S.vecOf φ J) : ℂ) * Complex.I)) := by
    rw [← hn]
    simp only [sy]
    push_cast at hJu ⊢
    linear_combination hJu
  have := congrArg Complex.im key
  simp at this
  have hπ := Real.pi_pos
  push_cast
  nlinarith [this]

private theorem eq_zero_of_symplectic_periods_eq_zero [UptoEnergy] (hJ : JoinLaws) (hE : Exact) (hb : S.IsBasis φ) (x : EuclideanSpace ℂ (Fin g))
    (h : ∀ P I, S.Joins P P I → sy x (S.vecOf φ I) = 0) : x = 0 := by
  set H := formOf φ x
  have hH : ∀ R, S.HolAt 1 H R := fun R => Surf.HolAt.sum _ _ fun j _ => (hb.hol j R).const_mul _
  have hcl := cl_add_mul (cl_of_hol hH).1 (cl_of_hol hH).2 (-1)
  simp only [mul_zero, add_zero, zero_add, neg_one_mul] at hcl
  obtain ⟨u, hu, hua, -⟩ := ((hE S) _ _ hcl).1 fun P I hI => by
    rw [join_harm hJ hI hH, join_formOf hJ hb hI, Complex.sub_conj]
    have h0 := h P I hI
    simp only [sy] at h0
    simp [h0]
  have hk : ∀ k, conj (x k) = 0 := fun k => by
    rw [← int_sum_mul_conj hb (fun j => conj (x j)) k]
    have := int_del_mul_conj hb hu k
    rw [hua] at this
    exact this
  ext k
  simpa using hk k

end Abel.PairingLemmas

open Abel.PairingLemmas in
theorem Abel.pairing_proof [UptoEnergy] : JoinLaws → Exact → WeakLaws → Thom → Solvable → Pairing := by
  intro hJ hE hW hT hS S g φ hb
  have hint : ∀ x ∈ S.lattice φ, ∀ y ∈ S.lattice φ, ∃ n : ℤ, sy x y = n := by
    refine symplectic_int_closure ?_
    rintro _ ⟨P, I, hI, rfl⟩ _ ⟨Q, J, hJ', rfl⟩
    exact exists_int_symplectic_periods hJ hW hT hS hb hI hJ'
  have hnd : ∀ x, (∀ y ∈ S.lattice φ, sy x y = 0) → x = 0 := fun x h =>
    eq_zero_of_symplectic_periods_eq_zero hJ hE hb x fun P I hI => h _ (AddSubgroup.subset_closure ⟨P, I, hI, rfl⟩)
  exact ⟨hint, hnd, discreteTopology_of_symplectic_integral hint hnd⟩

end AbcNumberFields.Torelli
