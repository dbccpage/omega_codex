import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def groupRingDotLinear {h n r : ℕ} (u : Fin r → levelGroupRing p h n) :
    (Fin r → levelGroupRing p h n) →ₗ[levelGroupRing p h n] levelGroupRing p h n where
  toFun z := groupRingDot₂ p u z
  map_add' z z' := by simp only [groupRingDot₂, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' x z := by
    simp only [groupRingDot₂, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem b_dot_single {h n r : ℕ} (u : Fin r → levelGroupRing p h n) (i : Fin r) :
    groupRingDot₂ p u (Pi.single i 1) = u i := by
  classical
  simp [groupRingDot₂, Pi.single_apply]

theorem b_pi_expand {h n r : ℕ} (z : Fin r → levelGroupRing p h n) :
    z = ∑ i, z i • Pi.single i (1 : levelGroupRing p h n) := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

section Rows
variable {h n : ℕ}

theorem b_of_add (a b : levelQuotientGroup₂ p h n) : groupRingOf p (a + b) = groupRingOf p a * groupRingOf p b := by
  simp [groupRingOf, AddMonoidAlgebra.single_mul_single]

theorem b_of_zero : groupRingOf p (0 : levelQuotientGroup₂ p h n) = 1 := rfl

theorem b_coeff_of_mul (a : levelQuotientGroup₂ p h n) (r : levelGroupRing p h n) (t : levelQuotientGroup₂ p h n) :
    (groupRingOf p a * r).coeff t = r.coeff (-a + t) := by
  simp [groupRingOf, AddMonoidAlgebra.coeff_single_mul_apply]

theorem b_coeff_of (a t : levelQuotientGroup₂ p h n) :
    (groupRingOf p a).coeff t = if a = t then 1 else 0 := by
  classical
  simp [groupRingOf, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

variable [Fintype (levelQuotientGroup₂ p h n)]

theorem b_expand (r : levelGroupRing p h n) : r = ∑ q, r.coeff q • groupRingOf p q := by
  classical
  ext t
  simp [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', b_coeff_of]

theorem b_aug_eq (t : levelGroupRing p h n) : groupRingAug p t = ∑ q, t.coeff q := by
  unfold groupRingAug
  exact Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem b_aug_add (x y : levelGroupRing p h n) : groupRingAug p (x + y) = groupRingAug p x + groupRingAug p y := by
  simp only [b_aug_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_add_distrib]

theorem b_aug_sub (x y : levelGroupRing p h n) : groupRingAug p (x - y) = groupRingAug p x - groupRingAug p y := by
  simp only [b_aug_eq, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, Finset.sum_sub_distrib]

theorem b_aug_smul (a : ℤ_[p]) (x : levelGroupRing p h n) : groupRingAug p (a • x) = a * groupRingAug p x := by
  simp only [b_aug_eq, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum]

theorem b_aug_of (a : levelQuotientGroup₂ p h n) : groupRingAug p (groupRingOf p a) = 1 := by
  classical
  simp only [b_aug_eq, b_coeff_of, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem b_aug_of_mul (a : levelQuotientGroup₂ p h n) (y : levelGroupRing p h n) :
    groupRingAug p (groupRingOf p a * y) = groupRingAug p y := by
  simp only [b_aug_eq, b_coeff_of_mul]
  exact Fintype.sum_equiv (Equiv.addLeft (-a)) _ _ (fun q => rfl)

def groupRingAugAddHom : levelGroupRing p h n →+ ℤ_[p] where
  toFun := groupRingAug p
  map_zero' := by simp [b_aug_eq]
  map_add' := b_aug_add p

theorem b_aug_sum {ι : Type} (s : Finset ι) (f : ι → levelGroupRing p h n) :
    groupRingAug p (∑ i ∈ s, f i) = ∑ i ∈ s, groupRingAug p (f i) :=
  map_sum (groupRingAugAddHom p) f s

theorem b_aug_mul (x y : levelGroupRing p h n) : groupRingAug p (x * y) = groupRingAug p x * groupRingAug p y := by
  conv_lhs => rw [b_expand p x]
  conv_rhs => rw [b_expand p x]
  rw [Finset.sum_mul, b_aug_sum, b_aug_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc, b_aug_smul, b_aug_of_mul, b_aug_smul, b_aug_of, mul_one]

end Rows

section Ext
variable {h n : ℕ} [Fintype (levelQuotientGroup₂ p h n)]
variable {M : Type} [AddCommGroup M] [Module (levelGroupRing p h n) M] [Module ℤ_[p] M]
  [IsScalarTower ℤ_[p] (levelGroupRing p h n) M]

theorem b_smul_comm (a : ℤ_[p]) (x : levelGroupRing p h n) (m : M) : x • (a • m) = a • (x • m) := by
  rw [← algebraMap_smul (levelGroupRing p h n) a m, ← algebraMap_smul (levelGroupRing p h n) a (x • m), smul_smul,
    smul_smul, mul_comm]

def linearExtensionViaProjection (pr : M → M) (hpra : ∀ m m', pr (m + m') = pr m + pr m')
    (hprs : ∀ (a : ℤ_[p]) m, pr (a • m) = a • pr m) (Zs : Submodule (levelGroupRing p h n) M)
    (hprZ : ∀ m, pr m ∈ Zs) (f : M → levelGroupRing p h n)
    (hfa : ∀ z ∈ Zs, ∀ z' ∈ Zs, f (z + z') = f z + f z')
    (hfs : ∀ (s : levelGroupRing p h n), ∀ z ∈ Zs, f (s • z) = s * f z) : M →ₗ[ℤ_[p]] levelGroupRing p h n where
  toFun m := ∑ q, (f (pr (groupRingOf p (-q) • m))).coeff 0 • groupRingOf p q
  map_add' m m' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_add, hpra, hfa _ (hprZ _) _ (hprZ _), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      add_smul]
  map_smul' a m := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [b_smul_comm, hprs, ← algebraMap_smul (levelGroupRing p h n) a (pr (groupRingOf p (-q) • m)),
      hfs _ _ (hprZ _), ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_smul]

theorem b_G0_of (pr : M → M) (hpra : ∀ m m', pr (m + m') = pr m + pr m')
    (hprs : ∀ (a : ℤ_[p]) m, pr (a • m) = a • pr m) (Zs : Submodule (levelGroupRing p h n) M)
    (hprZ : ∀ m, pr m ∈ Zs) (f : M → levelGroupRing p h n)
    (hfa : ∀ z ∈ Zs, ∀ z' ∈ Zs, f (z + z') = f z + f z')
    (hfs : ∀ (s : levelGroupRing p h n), ∀ z ∈ Zs, f (s • z) = s * f z) (t : levelQuotientGroup₂ p h n) (m : M) :
    linearExtensionViaProjection p pr hpra hprs Zs hprZ f hfa hfs (groupRingOf p t • m) =
      groupRingOf p t * linearExtensionViaProjection p pr hpra hprs Zs hprZ f hfa hfs m := by
  show ∑ q, (f (pr (groupRingOf p (-q) • groupRingOf p t • m))).coeff 0 • groupRingOf p q =
    groupRingOf p t * ∑ q, (f (pr (groupRingOf p (-q) • m))).coeff 0 • groupRingOf p q
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft (-t)) _ _ (fun q => ?_)
  show _ = groupRingOf p t * ((f (pr (groupRingOf p (-(-t + q)) • m))).coeff 0 • groupRingOf p (-t + q))
  have e1 : groupRingOf p (-q) • groupRingOf p t • m = groupRingOf p (-(-t + q)) • m := by
    rw [smul_smul, ← b_of_add]
    congr 2
    abel
  have e2 : groupRingOf p q = groupRingOf p t * groupRingOf p (-t + q) := by
    rw [← b_of_add]
    congr 1
    abel
  rw [e1, e2, mul_smul_comm]

theorem b_G0_smul (pr : M → M) (hpra : ∀ m m', pr (m + m') = pr m + pr m')
    (hprs : ∀ (a : ℤ_[p]) m, pr (a • m) = a • pr m) (Zs : Submodule (levelGroupRing p h n) M)
    (hprZ : ∀ m, pr m ∈ Zs) (f : M → levelGroupRing p h n)
    (hfa : ∀ z ∈ Zs, ∀ z' ∈ Zs, f (z + z') = f z + f z')
    (hfs : ∀ (s : levelGroupRing p h n), ∀ z ∈ Zs, f (s • z) = s * f z) (s : levelGroupRing p h n) (m : M) :
    linearExtensionViaProjection p pr hpra hprs Zs hprZ f hfa hfs (s • m) =
      s * linearExtensionViaProjection p pr hpra hprs Zs hprZ f hfa hfs m := by
  conv_lhs => rw [b_expand p s]
  conv_rhs => rw [b_expand p s]
  rw [Finset.sum_smul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_assoc, map_smul, b_G0_of, smul_mul_assoc]

theorem b_ext (Zs : Submodule (levelGroupRing p h n) M) (pr : M → M)
    (hpra : ∀ m m', pr (m + m') = pr m + pr m') (hprs : ∀ (a : ℤ_[p]) m, pr (a • m) = a • pr m)
    (hprZ : ∀ m, pr m ∈ Zs) (hprid : ∀ z ∈ Zs, pr z = z) (f : M → levelGroupRing p h n)
    (hfa : ∀ z ∈ Zs, ∀ z' ∈ Zs, f (z + z') = f z + f z')
    (hfs : ∀ (s : levelGroupRing p h n), ∀ z ∈ Zs, f (s • z) = s * f z) :
    ∃ G : M →ₗ[levelGroupRing p h n] levelGroupRing p h n, ∀ z ∈ Zs, G z = f z := by
  refine ⟨{ toFun := linearExtensionViaProjection p pr hpra hprs Zs hprZ f hfa hfs
            map_add' := map_add _
            map_smul' := fun s m => by
              rw [RingHom.id_apply, smul_eq_mul]
              exact b_G0_smul p pr hpra hprs Zs hprZ f hfa hfs s m }, fun z hz => ?_⟩
  show ∑ q, (f (pr (groupRingOf p (-q) • z))).coeff 0 • groupRingOf p q = f z
  conv_rhs => rw [b_expand p (f z)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hprid _ (Zs.smul_mem _ hz), hfs _ _ hz, b_coeff_of_mul, neg_neg, add_zero]

end Ext

theorem exists_row_and_annihilator_eq_multiples {h n r : ℕ} (ρ : Fin r → levelGroupRing p h n) (hρ0 : ∀ i, groupRingAug p (ρ i) = 0)
    (hρ : ∀ s : levelGroupRing p h n, groupRingAug p s = 0 → ∃ u : Fin r → levelGroupRing p h n, groupRingDot₂ p u ρ = s) :
    (∀ f : (Fin r → levelGroupRing p h n) → levelGroupRing p h n,
      (∀ z z', groupRingDot₂ p ρ z = 0 → groupRingDot₂ p ρ z' = 0 → f (z + z') = f z + f z') →
      (∀ (s : levelGroupRing p h n) z, groupRingDot₂ p ρ z = 0 → f (s • z) = s * f z) →
      ∃ U : Fin r → levelGroupRing p h n, ∀ z, groupRingDot₂ p ρ z = 0 → f z = groupRingDot₂ p U z) ∧
    (∀ w : Fin r → levelGroupRing p h n, (∀ z, groupRingDot₂ p ρ z = 0 → groupRingDot₂ p w z = 0) →
      ∃ y : levelGroupRing p h n, ∀ i, w i = y * ρ i) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have partial_divisor_sum_add : ∀ u v v' : Fin r → levelGroupRing p h n, groupRingDot₂ p u (v + v') = groupRingDot₂ p u v + groupRingDot₂ p u v' :=
    fun u v v' => map_add (groupRingDotLinear p u) v v'
  have hd_sub : ∀ u v v' : Fin r → levelGroupRing p h n, groupRingDot₂ p u (v - v') = groupRingDot₂ p u v - groupRingDot₂ p u v' :=
    fun u v v' => map_sub (groupRingDotLinear p u) v v'
  have hd_smul : ∀ (u : Fin r → levelGroupRing p h n) (x : levelGroupRing p h n) v, groupRingDot₂ p u (x • v) = x * groupRingDot₂ p u v :=
    fun u x v => map_smul (groupRingDotLinear p u) x v
  have hd_zsmul : ∀ (u : Fin r → levelGroupRing p h n) (a : ℤ_[p]) v, groupRingDot₂ p u (a • v) = a • groupRingDot₂ p u v := by
    intro u a v
    rw [← algebraMap_smul (levelGroupRing p h n) a v, hd_smul, Algebra.smul_def]
  have haug1 : groupRingAug p (1 : levelGroupRing p h n) = 1 := b_aug_of p 0
  have hw : ∀ q : levelQuotientGroup₂ p h n, ∃ w : Fin r → levelGroupRing p h n, groupRingDot₂ p ρ w = groupRingOf p q - 1 := by
    intro q
    obtain ⟨u, hu⟩ := hρ (groupRingOf p q - 1) (by rw [b_aug_sub, b_aug_of, haug1, sub_self])
    refine ⟨u, ?_⟩
    rw [← hu]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  choose w hwq using hw
  let s : levelGroupRing p h n → (Fin r → levelGroupRing p h n) := fun t => ∑ q, t.coeff q • w q
  have hLs : ∀ t, groupRingDot₂ p ρ (s t) = t - groupRingAug p t • 1 := by
    intro t
    have h1 : groupRingDot₂ p ρ (s t) = ∑ q, t.coeff q • (groupRingOf p q - 1) := by
      simp only [s, groupRingDot₂, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.smul_sum, ← hwq q, groupRingDot₂]
    rw [h1, b_aug_eq, Finset.sum_smul]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← b_expand p t]
  have hs_add : ∀ t t', s (t + t') = s t + s t' := by
    intro t t'
    simp only [s, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  have hs_smul : ∀ (a : ℤ_[p]) t, s (a • t) = a • s t := by
    intro a t
    simp only [s, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum]
  have hs0 : s 0 = 0 := by simp [s]
  have haugL : ∀ v, groupRingAug p (groupRingDot₂ p ρ v) = 0 := by
    intro v
    simp only [groupRingDot₂, b_aug_sum, b_aug_mul, hρ0, zero_mul, Finset.sum_const_zero]
  let Zs := LinearMap.ker (groupRingDotLinear p ρ)
  let pr : (Fin r → levelGroupRing p h n) → (Fin r → levelGroupRing p h n) := fun v => v - s (groupRingDot₂ p ρ v)
  have hpra : ∀ v v', pr (v + v') = pr v + pr v' := by
    intro v v'
    show v + v' - s (groupRingDot₂ p ρ (v + v')) = (v - s (groupRingDot₂ p ρ v)) + (v' - s (groupRingDot₂ p ρ v'))
    rw [partial_divisor_sum_add, hs_add]
    abel
  have hprs : ∀ (a : ℤ_[p]) v, pr (a • v) = a • pr v := by
    intro a v
    show a • v - s (groupRingDot₂ p ρ (a • v)) = a • (v - s (groupRingDot₂ p ρ v))
    rw [hd_zsmul, hs_smul, smul_sub]
  have hprZ0 : ∀ v, groupRingDot₂ p ρ (pr v) = 0 := by
    intro v
    show groupRingDot₂ p ρ (v - s (groupRingDot₂ p ρ v)) = 0
    rw [hd_sub, hLs, haugL, zero_smul, sub_zero, sub_self]
  have hprZ : ∀ v, pr v ∈ Zs := fun v => LinearMap.mem_ker.2 (hprZ0 v)
  have hprid : ∀ z ∈ Zs, pr z = z := by
    intro z hz
    have h0 : groupRingDot₂ p ρ z = 0 := LinearMap.mem_ker.1 hz
    show z - s (groupRingDot₂ p ρ z) = z
    rw [h0, hs0, sub_zero]
  refine ⟨fun f hfa hfs => ?_, fun w0 hw0 => ?_⟩
  · obtain ⟨G, hG⟩ := b_ext p Zs pr hpra hprs hprZ hprid f
      (fun z hz z' hz' => hfa z z' (LinearMap.mem_ker.1 hz) (LinearMap.mem_ker.1 hz'))
      (fun x z hz => hfs x z (LinearMap.mem_ker.1 hz))
    refine ⟨fun i => G (Pi.single i 1), fun z hz => ?_⟩
    rw [← hG z (LinearMap.mem_ker.2 hz)]
    conv_lhs => rw [b_pi_expand p z]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, groupRingDot₂]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · let J : Submodule (levelGroupRing p h n) (levelGroupRing p h n) :=
      { carrier := {t | groupRingAug p t = 0}
        add_mem' := fun {a b} ha hb => by
          show groupRingAug p (a + b) = 0
          rw [b_aug_add, show groupRingAug p a = 0 from ha, show groupRingAug p b = 0 from hb, add_zero]
        zero_mem' := by
          show groupRingAug p (0 : levelGroupRing p h n) = 0
          exact map_zero (groupRingAugAddHom (h := h) (n := n) p)
        smul_mem' := fun c x hx => by
          show groupRingAug p (c * x) = 0
          rw [b_aug_mul, show groupRingAug p x = 0 from hx, mul_zero] }
    have hJ : ∀ t, t ∈ J ↔ groupRingAug p t = 0 := fun t => Iff.rfl
    let pr2 : levelGroupRing p h n → levelGroupRing p h n := fun t => t - groupRingAug p t • (1 : levelGroupRing p h n)
    let f2 : levelGroupRing p h n → levelGroupRing p h n := fun t => groupRingDot₂ p w0 (s t)
    have hpr2a : ∀ t t', pr2 (t + t') = pr2 t + pr2 t' := by
      intro t t'
      show t + t' - groupRingAug p (t + t') • (1 : levelGroupRing p h n) =
        (t - groupRingAug p t • (1 : levelGroupRing p h n)) + (t' - groupRingAug p t' • (1 : levelGroupRing p h n))
      rw [b_aug_add, add_smul]
      abel
    have hpr2s : ∀ (a : ℤ_[p]) t, pr2 (a • t) = a • pr2 t := by
      intro a t
      show a • t - groupRingAug p (a • t) • (1 : levelGroupRing p h n) = a • (t - groupRingAug p t • (1 : levelGroupRing p h n))
      rw [b_aug_smul, mul_smul, smul_sub]
    have hpr2J : ∀ t, pr2 t ∈ J := by
      intro t
      rw [hJ]
      show groupRingAug p (t - groupRingAug p t • (1 : levelGroupRing p h n)) = 0
      rw [b_aug_sub, b_aug_smul, haug1, mul_one, sub_self]
    have hpr2id : ∀ t ∈ J, pr2 t = t := by
      intro t ht
      show t - groupRingAug p t • (1 : levelGroupRing p h n) = t
      rw [(hJ t).1 ht, zero_smul, sub_zero]
    have hf2a : ∀ t ∈ J, ∀ t' ∈ J, f2 (t + t') = f2 t + f2 t' := by
      intro t _ t' _
      show groupRingDot₂ p w0 (s (t + t')) = groupRingDot₂ p w0 (s t) + groupRingDot₂ p w0 (s t')
      rw [hs_add, partial_divisor_sum_add]
    have hf2s : ∀ (x : levelGroupRing p h n), ∀ t ∈ J, f2 (x • t) = x * f2 t := by
      intro x t ht
      have ht' : groupRingAug p t = 0 := (hJ t).1 ht
      have hxt : groupRingAug p (x • t) = 0 := by rw [smul_eq_mul, b_aug_mul, ht', mul_zero]
      have h1 : groupRingDot₂ p ρ (s (x • t) - x • s t) = 0 := by
        rw [hd_sub, hd_smul, hLs, hLs, hxt, ht', zero_smul, sub_zero, sub_zero, smul_eq_mul,
          sub_self]
      have h2 := hw0 _ h1
      rw [hd_sub, hd_smul, sub_eq_zero] at h2
      exact h2
    obtain ⟨G2, hG2⟩ := b_ext p J pr2 hpr2a hpr2s hpr2J hpr2id f2 hf2a hf2s
    have hJt : ∀ t ∈ J, f2 t = t * G2 1 := by
      intro t ht
      rw [← hG2 t ht]
      conv_lhs => rw [← mul_one t]
      rw [← smul_eq_mul, map_smul, smul_eq_mul]
    refine ⟨G2 1, fun i => ?_⟩
    have hv : groupRingDot₂ p w0 (Pi.single i 1) =
        groupRingDot₂ p w0 (pr (Pi.single i 1)) + f2 (groupRingDot₂ p ρ (Pi.single i 1)) := by
      show _ = groupRingDot₂ p w0 (Pi.single i 1 - s (groupRingDot₂ p ρ (Pi.single i 1))) +
        groupRingDot₂ p w0 (s (groupRingDot₂ p ρ (Pi.single i 1)))
      rw [hd_sub]
      abel
    rw [hw0 _ (hprZ0 _), zero_add, hJt _ ((hJ _).2 (haugL _)), b_dot_single,
      b_dot_single] at hv
    rw [hv, mul_comm]

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
