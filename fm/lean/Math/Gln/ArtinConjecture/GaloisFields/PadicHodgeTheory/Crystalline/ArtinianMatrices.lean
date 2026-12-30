import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Crystalline.TensorDualQuotient
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.StableSubspaces.SuccessiveExtensions

set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge PadicHodge.W PadicHodge.G
open ArtinGalois.DeRhamFamilies (Tri Stable restr)

namespace ArtinGaloisProofs.CrystallineTensorDual
noncomputable section

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {R : Type} [CommRing R] [Algebra (Qp p) R]

def CoordinatewiseContinuousOn (H : Subgroup (Γ p)) (F : Γ p → R) : Prop :=
  ∀ φ : R →ₗ[Qp p] Qp p, ContinuousOn (fun g => φ (F g)) H

theorem co_const (x : R) : CoordinatewiseContinuousOn H fun _ => x := fun _ => continuousOn_const

theorem co_congr {F G : Γ p → R} (h : CoordinatewiseContinuousOn H F) (e : ∀ g ∈ H, G g = F g) : CoordinatewiseContinuousOn H G :=
  fun φ => (h φ).congr fun g hg => congrArg φ (e g hg)

theorem co_sum {ι : Type} (s : Finset ι) {F : ι → Γ p → R} (h : ∀ i ∈ s, CoordinatewiseContinuousOn H (F i)) : CoordinatewiseContinuousOn H fun g => ∑ i ∈ s, F i g :=
  fun φ => (continuousOn_finsetSum s fun i hi => h i hi φ).congr fun g _ => map_sum φ (fun i => F i g) s

theorem co_mul [Module.Finite (Qp p) R] {F G : Γ p → R} (hF : CoordinatewiseContinuousOn H F) (hG : CoordinatewiseContinuousOn H G) :
    CoordinatewiseContinuousOn H fun g => F g * G g := by
  intro φ
  let b := Module.finBasis (Qp p) R
  refine (continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ =>
    ((hF (b.coord i)).mul (hG (b.coord j))).mul (continuousOn_const (c := φ (b i * b j)))).congr fun g _ => ?_
  show φ (F g * G g) = _
  conv_lhs => rw [← b.sum_repr (F g), ← b.sum_repr (G g)]
  simp only [Finset.sum_mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Module.Basis.coord_apply,
    mul_assoc, Pi.mul_apply]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem co_prod [Module.Finite (Qp p) R] {ι : Type} (s : Finset ι) {F : ι → Γ p → R} (h : ∀ i ∈ s, CoordinatewiseContinuousOn H (F i)) :
    CoordinatewiseContinuousOn H fun g => ∏ i ∈ s, F i g := by
  classical
  induction s using Finset.induction with
  | empty => simpa using co_const (H := H) (1 : R)
  | @insert a s ha ih =>
    simpa [Finset.prod_insert ha] using co_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem co_inv {F : Γ p → R} (h : CoordinatewiseContinuousOn H F) : CoordinatewiseContinuousOn H fun g => F g⁻¹ :=
  fun φ => (h φ).comp continuous_inv.continuousOn fun _ hg => H.inv_mem hg

theorem co_char {μ : Γ p → (Qp p)ˣ} (h : IsChar H μ) : CoordinatewiseContinuousOn H fun g => algebraMap (Qp p) R (μ g : Qp p) :=
  fun φ => (h.2.mul (continuousOn_const (c := φ 1))).congr fun g _ => by
    show φ (algebraMap (Qp p) R (μ g : Qp p)) = (μ g : Qp p) * φ 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]

theorem co_det [Module.Finite (Qp p) R] {n : ℕ} {M : Γ p → Matrix (Fin n) (Fin n) R} (h : ∀ i j, CoordinatewiseContinuousOn H fun g => M g i j) :
    CoordinatewiseContinuousOn H fun g => (M g).det := by
  refine co_congr (co_sum Finset.univ fun (σ : Equiv.Perm (Fin n)) _ =>
    co_mul (co_const (((Equiv.Perm.sign σ : ℤ) : R))) (co_prod Finset.univ fun i _ => h (σ i) i)) fun g _ => ?_
  exact Matrix.det_apply' _

section Rep
variable {n : ℕ} {M : Γ p → Matrix (Fin n) (Fin n) R}

theorem ofMatrix_ext {X Y : Matrix (Fin n) (Fin n) R}
    (h : ∀ v : Fin n → R, X.mulVec v = Y.mulVec v) : X = Y :=
  Matrix.ext fun i j => by simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i

theorem mat_one (h : IsRep H (ofMatrix M)) : M 1 = 1 :=
  ofMatrix_ext fun v => (LinearMap.congr_fun h.one v).trans (Matrix.one_mulVec v).symm

theorem mat_mul (h : IsRep H (ofMatrix M)) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) : M (a * b) = M a * M b :=
  ofMatrix_ext fun v => (LinearMap.congr_fun (h.mul a ha b hb) v).trans (show (M a).mulVec ((M b).mulVec v) = _ from Matrix.mulVec_mulVec v (M a) (M b))

theorem mat_co (h : IsRep H (ofMatrix M)) (i j : Fin n) : CoordinatewiseContinuousOn H fun g => M g i j := fun φ =>
  (h.cont (φ ∘ₗ LinearMap.proj i) (Pi.single j 1)).congr fun g _ => by
    show φ (M g i j) = φ ((M g).mulVec (Pi.single j 1) i)
    rw [Matrix.mulVec_single_one]
    rfl

theorem rep_mat [Module.Finite (Qp p) R] (h1 : M 1 = 1) (hm : ∀ a ∈ H, ∀ b ∈ H, M (a * b) = M a * M b)
    (hc : ∀ i j, CoordinatewiseContinuousOn H fun g => M g i j) : IsRep H (ofMatrix M) := by
  refine ⟨LinearMap.ext fun v => ?_, fun a ha b hb => LinearMap.ext fun v => ?_, fun φ v => ?_⟩
  · show (M 1).mulVec v = v
    rw [h1, Matrix.one_mulVec]
  · show (M (a * b)).mulVec v = (M a).mulVec ((M b).mulVec v)
    rw [hm a ha b hb, Matrix.mulVec_mulVec]
  · refine (continuousOn_finsetSum Finset.univ fun i _ =>
      (co_sum Finset.univ fun j _ => co_mul (hc i j) (co_const (v j))) (φ ∘ₗ LinearMap.single (Qp p) (fun _ : Fin n => R) i)).congr
        fun g _ => ?_
    show φ ((M g).mulVec v) = _
    conv_lhs => rw [← Finset.univ_sum_single ((M g).mulVec v), map_sum]
    rfl

theorem crys_det [Module.Finite (Qp p) R] (ho : IsOpen (H : Set (Γ p))) (h : IsCrys H (ofMatrix M)) :
    IsCrys H (fun g => LinearMap.mulLeft (Qp p) (M g).det) := by
  classical
  let T : ∀ k, Γ p → Module.End (Qp p) ((Fin k → Fin n) → R) := fun k =>
    ofMatrix fun g => Matrix.of fun i j => ∏ s, M g (i s) (j s)
  have hT : ∀ k, IsCrys H (T k) := by
    intro k
    induction k with
    | zero =>
      refine crys_congr (crys_triv ho) fun g _ => LinearMap.ext fun w => funext fun i => ?_
      show w i = ∑ j, (∏ s, M g (i s) (j s)) * w j
      rw [Fintype.sum_subsingleton _ i]
      simp
    | succ k ih =>
      let Bl : (Fin n → R) →ₗ[Qp p] ((Fin k → Fin n) → R) →ₗ[Qp p] (Fin (k + 1) → Fin n) → R :=
        LinearMap.mk₂ (Qp p) (fun u w i => u (i 0) * w (Fin.tail i))
          (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => smul_mul_assoc _ _ _)
          (fun _ _ _ => funext fun _ => mul_add _ _ _) (fun _ _ _ => funext fun _ => mul_smul_comm _ _ _)
      refine crys_bilin h ih Bl ?_ fun g _ u w => funext fun i => ?_
      · refine eq_top_iff.2 fun v _ => ?_
        rw [← Finset.univ_sum_single v]
        refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(Pi.single (i 0) (v i) : Fin n → R), (Pi.single (Fin.tail i) 1 : (Fin k → Fin n) → R), ?_⟩
        funext j
        show (Pi.single (i 0) (v i) : Fin n → R) (j 0) * (Pi.single (Fin.tail i) 1 : (Fin k → Fin n) → R) (Fin.tail j) = _
        by_cases e : j = i
        · subst e; simp
        · rw [Pi.single_eq_of_ne e]
          by_cases e0 : j 0 = i 0
          · have ne : Fin.tail j ≠ Fin.tail i := fun e' => e
              (by rw [← Fin.cons_self_tail j, ← Fin.cons_self_tail i, e0, e'])
            rw [Pi.single_eq_of_ne ne, mul_zero]
          · rw [Pi.single_eq_of_ne e0, zero_mul]
      · show ∑ j, (∏ s, M g (i s) (j s)) * (u (j 0) * w (Fin.tail j)) =
          (∑ a, M g (i 0) a * u a) * ∑ t, (∏ s, M g (Fin.tail i s) (t s)) * w t
        rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => Fin n).sum_comp]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          show Fin.tail ((Fin.consEquiv fun _ => Fin n) x) = x.2 from Fin.tail_cons _ _, Fin.tail]
        ring
  let π : ((Fin n → Fin n) → R) →ₗ[Qp p] R :=
    { toFun := fun w => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * w σ
      map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum] }
  refine crys_quot (hT n) π (fun x => ⟨(Pi.single id x : (Fin n → Fin n) → R), ?_⟩) fun g _ w => ?_
  · show ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * (Pi.single id x : (Fin n → Fin n) → R) σ = x
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp
    · intro σ _ hσ
      rw [Pi.single_eq_of_ne (fun e : (σ : Fin n → Fin n) = id => hσ (Equiv.ext (congrFun e))), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · show ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∑ j, (∏ s, M g (σ s) (j s)) * w j =
      (M g).det * ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * w σ
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul]
    have e1 : ∀ j : Fin n → Fin n, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ s, M g (σ s) (j s) =
        ((M g).submatrix id j).det := fun j => (Matrix.det_apply' ((M g).submatrix id j)).symm
    simp only [e1]
    refine (Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)) Equiv.coe_fn_injective _ _
      (fun j hj => ?_) fun σ => ?_).symm
    · obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 fun inj : Function.Injective j =>
        hj ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.1 inj), rfl⟩
      rw [Matrix.det_zero_of_column_eq ne (fun k => by simp [e]), zero_mul]
    · rw [Matrix.det_permute']
      ring

theorem tri_res [Module.Finite (Qp p) R] {r : R →ₐ[Qp p] Qp p} {K : ℕ} (hK : RingHom.ker r ^ K = ⊥)
    {χ : Fin n → Γ p → (Qp p)ˣ} (red : ∀ g ∈ H, ∀ i j, r (M g i j) = if i = j then (χ i g : Qp p) else 0) :
    ∃ (k : ℕ) (η : Fin k → Γ p → (Qp p)ˣ), Tri H (ofMatrix M) η ∧ ∀ j, ∃ i, η j = χ i := by
  classical
  let m : Ideal R := RingHom.ker r
  let G : ℕ → ℕ → Submodule (Qp p) (Fin n → R) := fun s k =>
    { carrier := {v | ∀ i : Fin n, v i ∈ if (i : ℕ) < k then m ^ s else m ^ (s + 1)}
      zero_mem' := fun i => Ideal.zero_mem _
      add_mem' := fun h k i => Ideal.add_mem _ (h i) (k i)
      smul_mem' := fun c v h i => by
        rw [Pi.smul_apply, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (h i) }
  have hup : ∀ g ∈ H, ∀ s k, ∀ v ∈ G s k, ∀ i, (M g).mulVec v i - (χ i g : Qp p) • v i ∈ m ^ (s + 1) := by
    intro g hg s k v hv i
    have e : (M g).mulVec v i - (χ i g : Qp p) • v i =
        ∑ j, (M g i j - algebraMap (Qp p) R (if i = j then (χ i g : Qp p) else 0)) * v j := by
      simp only [sub_mul, Finset.sum_sub_distrib, apply_ite (algebraMap (Qp p) R), map_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Algebra.smul_def]
      rfl
    rw [e]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [pow_succ']
    refine Ideal.mul_mem_mul ?_ ?_
    · rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, red g hg, sub_self]
    · have := hv j
      split_ifs at this
      · exact this
      · exact Ideal.pow_le_pow_right (Nat.le_succ s) this
  have hs : ∀ s k, k ≤ n → (∀ W ≤ G s 0, Stable H (ofMatrix M) W → ArtinGaloisProofs.s4m.HasTriangularSpanningFamily H (ofMatrix M) χ W) →
      ∀ W ≤ G s k, Stable H (ofMatrix M) W → ArtinGaloisProofs.s4m.HasTriangularSpanningFamily H (ofMatrix M) χ W := by
    intro s k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih =>
      intro hk h0
      refine ArtinGaloisProofs.s4m.tri_step (ih (Nat.le_of_succ_le hk) h0) ⟨⟨k, hk⟩, fun g hg v hv i => ?_⟩
      have h1 := hup g hg s (k + 1) v hv i
      have h2 : (ofMatrix M g v - (χ ⟨k, hk⟩ g : Qp p) • v) i = ((M g).mulVec v i - (χ i g : Qp p) • v i) +
          algebraMap (Qp p) R ((χ i g : Qp p) - χ ⟨k, hk⟩ g) * v i := by
        rw [← Algebra.smul_def, sub_smul]
        show (M g).mulVec v i - _ = _
        rw [Pi.smul_apply]; abel
      rw [h2]
      have h3 := hv i
      rcases lt_trichotomy (i : ℕ) k with hik | hik | hik
      · rw [if_pos hik]
        rw [if_pos (by omega)] at h3
        exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ s) h1) (Ideal.mul_mem_left _ _ h3)
      · rw [if_neg (by omega), show (⟨k, hk⟩ : Fin n) = i from Fin.ext hik.symm, sub_self, map_zero, zero_mul, add_zero]
        exact h1
      · rw [if_neg (by omega)] at h3 ⊢
        exact Ideal.add_mem _ h1 (Ideal.mul_mem_left _ _ h3)
  have hd : ∀ d s, s + d = K → ∀ W ≤ G s 0, Stable H (ofMatrix M) W → ArtinGaloisProofs.s4m.HasTriangularSpanningFamily H (ofMatrix M) χ W := by
    intro d
    induction d with
    | zero =>
      intro s e W hW _
      have : W = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => funext fun i => by
        have := hW hv i
        rw [if_neg (Nat.not_lt_zero _), show s = K by omega, pow_succ, hK, Ideal.bot_mul, Submodule.mem_bot] at this
        exact this
      exact ⟨0, Fin.elim0, linearIndependent_empty_type, by simp [this, Set.range_eq_empty], fun j => j.elim0⟩
    | succ d ih =>
      intro s e W hW
      refine hs (s + 1) n le_rfl (ih (s + 1) (by omega)) W (hW.trans fun v hv i => ?_)
      have := hv i
      rw [if_neg (Nat.not_lt_zero _)] at this
      rwa [if_pos i.isLt]
  have hT := hs 0 n le_rfl (hd K 0 (zero_add K)) ⊤ (fun v _ i => by
    rw [if_pos i.isLt, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top) (fun _ _ _ _ => trivial)
  obtain ⟨k, η, ⟨b, hb⟩, hη⟩ := hT.tri (fun _ _ _ _ => trivial)
  refine ⟨k, η, ⟨b.map Submodule.topEquiv, fun g hg => ?_⟩, hη⟩
  have e : LinearMap.toMatrix (b.map Submodule.topEquiv) (b.map Submodule.topEquiv) (ofMatrix M g) =
      LinearMap.toMatrix b b (restr (⊤ : Submodule (Qp p) (Fin n → R)) (ofMatrix M) g) := by
    ext i j
    simp [LinearMap.toMatrix_apply, restr]
    rfl
  rw [e]
  exact hb g hg

end Rep
end
end ArtinGaloisProofs.CrystallineTensorDual
