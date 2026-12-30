import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.HomotopyIdentity
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality
open ArtinGaloisProofs.CapProductCycle
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def RelativeCochainOfChain {n m : ℕ} (z : X.SimplexChains m) : X.VertexCochain n := fun a y ξ => (-1 : ℂ) ^ (m + Fintype.card X.ι + 1) *
  ∑ p ∈ z.support, prj X (n + 1) (m + 1) (QuotientGroup.mk p.1) (QuotientGroup.mk a) (pad X (Nat.succ_pos n) y)
    (pad X (Nat.succ_pos m) p.2) (z p) ξ

lemma prj_congr (r b : ℕ) (q₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {y y' : ℕ → X.H} (x : ℕ → X.H) (v : X.δ → ℂ)
    (hy : ∀ l < r, y l = y' l) : prj X r b q₀ q y x v = prj X r b q₀ q y' x v := by
  funext ξ
  refine finsum_congr fun g => ?_
  simp only [spreadCoefficient, SJ_congr_of_eq_on_initial X r b q hy fun _ _ => rfl]

variable (hS : X.Std) {n m : ℕ} (hd : n + m + 1 = Fintype.card X.ι) (z : X.SimplexChains m)
include hS hd

lemma prj_face (q₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (y x : ℕ → X.H) (v : X.δ → ℂ) (ξ : X.δ) (hy : ∀ l < n + 2, y l ∈ X.cone)
    (hx : ∀ l, x l ∈ X.cone) :
    ∑ k ∈ Finset.range (n + 2), (-1 : ℂ) ^ k * prj X (n + 1) (m + 1) q₀ q (fun l => y (sk k l)) x v ξ =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (n + 2 + j) * prj X (n + 2) m q₀ q y (fun l => x (sk j l)) v ξ := by
  simp only [prj]
  rw [← finsum_lin _ _ _ fun k _ => (finite_support_wgt X hS _ _ (by omega) q₀ q (fun l => y (sk k l)) x
      (fun l hl => hy _ (by simp only [sk]; split_ifs <;> omega)) fun l _ => hx l).subset (Function.support_mul_subset_left _ _),
    ← finsum_lin _ _ _ fun j _ => (finite_support_wgt X hS _ _ (by omega) q₀ q y (fun l => x (sk j l)) hy
      fun l _ => hx _).subset (Function.support_mul_subset_left _ _)]
  refine finsum_congr fun g => ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  unfold spreadCoefficient
  split_ifs with hg
  · exact SJ_alternating_face_sum_eq X q (n + 2) m y (fun i => X.act g (x i)) (by omega) hy
  · simp

variable (hz : X.Cycle true z)
include hz

theorem relativeCochainOfChain_equivariant (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) (y : Fin (n + 1) → X.H) (hy : ∀ i, y i ∈ X.cone) :
    RelativeCochainOfChain (n := n) X z (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ true g *ᵥ RelativeCochainOfChain (n := n) X z a y := by
  funext ξ
  have e : ∀ p ∈ z.support, prj X (n + 1) (m + 1) (QuotientGroup.mk p.1) (QuotientGroup.mk (iK K N g * a * u))
      (pad X (Nat.succ_pos n) fun i => X.act g (y i)) (pad X (Nat.succ_pos m) p.2) (z p) =
      X.ρ true g *ᵥ prj X (n + 1) (m + 1) (QuotientGroup.mk p.1) (QuotientGroup.mk a) (pad X (Nat.succ_pos n) y)
        (pad X (Nat.succ_pos m) p.2) (z p) := fun p hp => by
    have h1 : pad X (Nat.succ_pos n) (fun i => X.act g (y i)) = fun k => X.act g (pad X (Nat.succ_pos n) y k) :=
      funext fun k => by simp only [pad]; split_ifs <;> rfl
    rw [h1, mk_act X g a hu]
    exact prj_eqv X hS (n + 1) (m + 1) (by omega) g _ _ _ _ _ (fun l _ => pad_cone X _ hy l) fun l _ => pad_cone X _ (hz.1 p hp) l
  unfold RelativeCochainOfChain
  rw [Finset.sum_congr rfl fun p hp => congrFun (e p hp) ξ]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun p _ => by ring

theorem relCocycle_of_small {c : ℝ} (hsm : ∀ p ∈ z.support, IsSmallForPoints X c (QuotientGroup.mk p.1) (m + 1) (pad X (Nat.succ_pos m) p.2)) :
    ArtinGalois.Z4CPO.RelCo X c (RelativeCochainOfChain (n := n) X z) where
  eqv g a u hu y hy := relativeCochainOfChain_equivariant X hS hd z hz g a hu y hy
  relativeCocycle a y hy := by
    funext ξ
    set Y := pad X (Nat.succ_pos (n + 1)) y
    have hY : ∀ l, Y l ∈ X.cone := pad_cone X _ hy
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RelativeCochainOfChain, Pi.zero_apply]
    have hrw : ∀ (k : Fin (n + 2)) (p : FiniteAdelicGeneralLinear₂ K N × (Fin (m + 1) → X.H)),
        prj X (n + 1) (m + 1) (QuotientGroup.mk p.1) (QuotientGroup.mk a) (pad X (Nat.succ_pos n) (y ∘ k.succAbove))
          (pad X (Nat.succ_pos m) p.2) (z p) ξ =
        prj X (n + 1) (m + 1) (QuotientGroup.mk p.1) (QuotientGroup.mk a) (fun l => Y (sk k l))
          (pad X (Nat.succ_pos m) p.2) (z p) ξ := fun k p => by
      refine congrFun (prj_congr X _ _ _ _ _ _ fun l hl => ?_) ξ
      rw [pad, dif_pos hl, Function.comp_apply, ← pad_val X (Nat.succ_pos (n + 1)) y, sk_val]
    simp only [hrw]
    rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (m + Fintype.card X.ι + 1) *
      ∑ p ∈ z.support, prj X (n + 1) (m + 1) (QuotientGroup.mk p.1) (QuotientGroup.mk a) (fun l => Y (sk k l))
        (pad X (Nat.succ_pos m) p.2) (z p) ξ)) (n + 2)]
    simp only [mul_left_comm _ ((-1 : ℂ) ^ (m + Fintype.card X.ι + 1)), ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun p hp => prj_face X hS hd _ _ Y _ (z p) ξ (fun l _ => hY l)
      (pad_cone X _ (hz.1 p hp))]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
      refine finsum_eq_zero_of_forall_eq_zero fun g => ?_
      unfold spreadCoefficient
      rw [SJ_zero_right_eq_zero X _ (by omega) _ _ _ fun l _ => hY l]
      simp only [ite_self, zero_mul]
    · have h := hz.2 (fun a' w => testElement X (n + 2) m (QuotientGroup.mk a) Y ξ (QuotientGroup.mk a') (pad X hm w)) hm
        fun g a' u hu w hw => by
          rw [mk_act X g a' hu, show pad X hm (fun i => X.act g (w i)) = fun k => X.act g (pad X hm w k) from
            funext fun k => by simp only [pad]; split_ifs <;> rfl]
          exact tst_equivariant X hS (n + 2) m (by omega) g _ _ Y _ ξ (fun l _ => hY l) fun l _ => pad_cone X _ hw l
      refine Eq.trans ?_ ((congrArg ((-1 : ℂ) ^ (n + 2) * ·) h).trans (mul_zero _))
      simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tst_dotProduct_eq_prj X hS (n + 2) m (by omega) _ _ Y _ ξ (z p) (fun l _ => hY l)
        fun l _ => pad_cone X _ (y := p.2 ∘ j.succAbove) (fun i => hz.1 p hp _) l, pow_add, mul_assoc]
      refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
      simp only [prj]
      refine finsum_congr fun g => congrArg (· * _) ?_
      simp only [spreadCoefficient]
      split_ifs
      · refine SJ_congr_of_eq_on_initial X _ _ _ (fun _ _ => rfl) fun l hl => congrArg (X.act g) ?_
        rw [pad, pad, dif_pos hl, dif_pos (by simp only [sk]; split_ifs <;> omega), Function.comp_apply]
        refine congrArg p.2 (Fin.ext ?_)
        first | exact (sk_val j ⟨l, hl⟩).symm | exact sk_val j ⟨l, hl⟩
      · rfl
  rel a y hy hsh := by
    funext ξ
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => finsum_eq_zero_of_forall_eq_zero fun g => ?_)
    obtain ⟨⟨C, hC, hC', hcar, hns⟩, -⟩ := hsm p hp
    unfold spreadCoefficient
    split_ifs with hg
    swap; · exact zero_mul _
    by_contra hne
    have hne := left_ne_zero_of_mul hne
    set Y := pad X (Nat.succ_pos n) y
    set u := fun l => X.act g⁻¹ (Y l)
    have hu : ∀ l < n + 1, u l ∈ X.cone := fun l _ => ArtinGaloisProofs.z6quo.act_cone X _ (pad_cone X _ hy l)
    have e : ComponentAveragedIntersection X (n + 1) (m + 1) (QuotientGroup.mk p.1) u (pad X (Nat.succ_pos m) p.2) ≠ 0 := fun e => hne (by
      rw [← SJ_act_invariant X hS g _ _ _ u _ fun l _ => pad_cone X _ (hz.1 p hp) l, hg] at e
      rw [← e]
      exact SJ_congr_of_eq_on_initial X _ _ _ (fun l _ => by simp only [u]; rw [← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one])
        fun _ _ => rfl)
    obtain ⟨w, hw, hn⟩ := meets_not_short X hC' hns hu
      (hcar _ _ (by omega) u _ hu (fun l hl => ⟨l, hl, rfl⟩) e)
    have hw' : X.act g w ∈ convexHull ℝ (Set.range y) := by
      have h := Set.mem_image_of_mem (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g) hw
      rw [LinearMap.image_convexHull, ← Set.range_comp] at h
      rw [← ArtinGaloisProofs.z6quo.coneActionLinear_apply]
      refine convexHull_mono ?_ h
      rintro _ ⟨l, rfl⟩
      refine ⟨l, ?_⟩
      simp only [Function.comp_apply, ArtinGaloisProofs.z6quo.coneActionLinear_apply, u, Y, ← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel,
        ArtinGaloisProofs.z6quo.act_one, pad_val]
    have h := hsh _ hw'
    rw [← hg] at h
    exact hn ((short_T_iff X hS c g (w, QuotientGroup.mk p.1)).1 h)

theorem homEq_cap_of_small {c : ℝ} {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ} (hF : X.IsFund (oX X) c ch)
    (hsm : ∀ p ∈ z.support, IsSmallForPoints X c (QuotientGroup.mk p.1) (m + 1) (pad X (Nat.succ_pos m) p.2)) :
    ArtinGalois.Z4CPO.HomEq X z (X.cap hd ch (RelativeCochainOfChain (n := n) X z)) := by
  intro G hG hcoc
  have hch := fun σ hσ => (hF.1 σ hσ).1
  have hmd : m < Fintype.card X.ι := by omega
  have hR : ((X.cap hd ch (RelativeCochainOfChain (n := n) X z)).sum fun p v => G p.1 p.2 ⬝ᵥ v) =
      ∑ p ∈ z.support, (-1 : ℂ) ^ (m + (Fintype.card X.ι) + 1) * ChainValueAtComponent X ch (QuotientGroup.mk p.1) fun u =>
        diag (fun r b => ComponentAveragedIntersection X r b (QuotientGroup.mk p.1)) (ev X G p.1 (z p)) (Fintype.card X.ι) m u (pad X (Nat.succ_pos m) p.2) := by
    rw [Setup.cap, Finsupp.sum_sum_index (fun p => dotProduct_zero _) (fun p => dotProduct_add _)]
    simp only [Finsupp.sum_single_index, dotProduct_zero, dotProduct_smul, smul_eq_mul]
    simp only [Finsupp.sum, ChainValueAtComponent, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    set A := (X.tag σ).out
    set B := fun b : Fin (m + 1) => (σ ⟨n + b.val, by omega⟩).1
    set Y := pad X (Nat.succ_pos n) fun i : Fin (n + 1) => (σ ⟨i.val, by omega⟩).1
    have hA : (QuotientGroup.mk A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = X.tag σ := QuotientGroup.out_eq' _
    have hFz : RelativeCochainOfChain (n := n) X z A (fun i : Fin (n + 1) => (σ ⟨i.val, by omega⟩).1) =
        (-1 : ℂ) ^ (m + Fintype.card X.ι + 1) • ∑ p ∈ z.support, prj X (n + 1) (m + 1) (QuotientGroup.mk p.1) (X.tag σ) Y
          (pad X (Nat.succ_pos m) p.2) (z p) := by
      funext ξ
      simp only [RelativeCochainOfChain, hA, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rfl
    rw [hFz, dotProduct_smul, dotProduct_sum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_left_comm]
    refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
    set w := pad X (Nat.succ_pos m) p.2
    rw [dotProduct]
    simp only [prj]
    rw [← finsum_lin _ _ _ fun η _ => (finite_support_wgt X hS (n + 1) (m + 1) (by omega) _ _ Y w
      (fun l _ => pad_cone X _ (fun i => hch σ hσ _) l) fun l _ => pad_cone X _ (hz.1 p hp) l).subset
        (Function.support_mul_subset_left _ _)]
    refine finsum_congr fun g => ?_
    unfold spreadCoefficient
    split_ifs with hg
    swap; · simp
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * p.1)
    have hA' : A = iK K N g * p.1 * (h : FiniteAdelicGeneralLinear₂ K N) := by
      simp only [A]; rw [← hg]; exact hh
    have hB : B = fun b : Fin (m + 1) => X.act g (moved X g σ (n + b.val)) := funext fun b => by
      have := b.isLt
      simp only [B, moved, seq, ← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one]
      rw [dif_pos]
    have hsj : ComponentAveragedIntersection X (n + 1) (m + 1) (X.tag σ) Y (fun i => X.act g (w i)) =
        ComponentAveragedIntersection X (n + 1) (m + 1) (QuotientGroup.mk p.1) (moved X g σ) w := by
      rw [← SJ_act_invariant X hS g _ _ (QuotientGroup.mk p.1) (moved X g σ) w fun l _ => pad_cone X _ (hz.1 p hp) l, hg]
      refine SJ_congr_of_eq_on_initial X _ _ _ (fun l hl => ?_) fun _ _ => rfl
      simp only [moved, seq, ← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one, Y, pad]
      rw [dif_pos hl, dif_pos (by omega)]
    have hGv : G A B ⬝ᵥ (X.ρ true g *ᵥ z p) = ev X G p.1 (z p) (gl n m (moved X g σ) w) := by
      rw [hA', hB, hG g p.1 h h.2 _ fun b => moved_cone X g (hch σ hσ) _ (by have := b.isLt; omega), dotProduct_comm]
      refine (dot_rho X g (z p) _).trans ((dotProduct_comm _ _).trans ?_)
      refine congrArg (fun f => G p.1 f ⬝ᵥ z p) (funext fun b => ?_)
      simp only [gl]
      rw [if_pos (by have := b.isLt; omega)]
    simp only [diag, show Fintype.card X.ι - m = n + 1 by omega, show Fintype.card X.ι - 1 - m = n by omega]
    rw [hsj, ← hGv, dotProduct]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ => by ring
  rw [hR]
  have hpad : ∀ p : FiniteAdelicGeneralLinear₂ K N × (Fin (m + 1) → X.H), ∀ v, ev X G p.1 v (pad X (Nat.succ_pos m) p.2) = G p.1 p.2 ⬝ᵥ v :=
    fun p v => by simp only [ev, pad_val]
  have hb : ∑ p ∈ z.support, ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j *
      (hom X ch G p.1 (fun k => pad X (Nat.succ_pos m) p.2 (sk j k)) ⬝ᵥ z p) = 0 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => ?_
      simp [hom_dot X hS hch G hmd, ChainValueAtComponent]
    · have hloc : ∀ a (w w' : ℕ → X.H), (∀ l < m, w l = w' l) → hom X ch G a w = hom X ch G a w' := fun a w w' hw => by
        funext ξ
        refine congrArg (ChainValueAtComponent X ch _) (funext fun u => Finset.sum_congr rfl fun i hi => ?_)
        have := Finset.mem_range.1 hi
        simp only [prism, SJ_congr_of_eq_on_initial X _ (i + 1) _ (fun _ _ => rfl) (fun l hl => hw l (by omega))]
        refine congrArg (fun f => _ * G a f ξ) (funext fun k => ?_)
        simp only [gl]; split_ifs
        · rfl
        · exact hw _ (by have := k.isLt; omega)
      refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (hz.2 (fun a w => hom X ch G a (pad X hm w)) hm
        fun g a u hu w hw => by
          rw [show pad X hm (fun i => X.act g (w i)) = fun k => X.act g (pad X hm w k) from
            funext fun k => by simp only [pad]; split_ifs <;> rfl]
          exact hom_eqv X hS hch G hmd hG g a hu _ (pad_cone X _ hw))
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hloc p.1 _ (pad X hm (p.2 ∘ j.succAbove)) fun l hl => ?_]
      have hsk : sk j.val l < m + 1 := by simp only [sk]; split_ifs <;> omega
      simp only [pad, hl, hsk, dite_true, Function.comp_apply]
      refine congrArg p.2 (Fin.ext ?_)
      first | exact (sk_val j ⟨l, hl⟩).symm | exact sk_val j ⟨l, hl⟩
  have hsq : ∀ k : ℕ, (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := fun k => by rw [← mul_pow]; simp
  refine (Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (?_ : ∑ p ∈ z.support, (G p.1 p.2 ⬝ᵥ z p -
    (-1 : ℂ) ^ ((Fintype.card X.ι) + 1) * ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j *
      (hom X ch G p.1 (fun k => pad X (Nat.succ_pos m) p.2 (sk j k)) ⬝ᵥ z p)) = _)).symm
  · rw [add_assoc m (Fintype.card X.ι) 1, pow_add, mul_comm ((-1 : ℂ) ^ m), mul_assoc,
      main_id X hS hch G hmd hF p.1 _ (pad_cone X _ (hz.1 p hp)) (hsm p hp) (z p) hcoc, mul_sub, ← mul_assoc,
      hsq, one_mul, hpad]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hb, mul_zero, sub_zero]
    rfl

omit hd hz in
theorem exists_forall_support_small_pad : ∃ κ > 0, ∀ c ≤ κ, ∀ p ∈ z.support,
    IsSmallForPoints X c (QuotientGroup.mk p.1) (m + 1) (pad X (Nat.succ_pos m) p.2) := by
  choose κ hκ hsm using fun p : FiniteAdelicGeneralLinear₂ K N × (Fin (m + 1) → X.H) =>
    exists_small_of_le X (QuotientGroup.mk p.1) (m + 1) (pad X (Nat.succ_pos m) p.2)
  obtain h | h := z.support.eq_empty_or_nonempty
  · exact ⟨1, one_pos, fun c _ p hp => absurd hp (h ▸ Finset.notMem_empty p)⟩
  · exact ⟨z.support.inf' h κ, (Finset.lt_inf'_iff h).2 fun p _ => hκ p,
      fun c hc p hp => hsm p c (hc.trans (Finset.inf'_le _ hp))⟩

end ArtinGaloisProofs.IntersectionSignPoincareDuality

theorem ArtinGaloisProofs.IntersectionSignPoincareDuality.combinatorialPoincareDuality_of_fund (hFC : ArtinGalois.Z.FundChain) : ArtinGalois.Z4CPO.CombinatorialPoincareDuality := by
  unfold ArtinGalois.Z4CPO.CombinatorialPoincareDuality
  intro K _ _ N X hm' hS z hz c₀ hc₀
  obtain ⟨a, ha, hf⟩ := hFC K N X (ArtinGaloisProofs.IntersectionSignPoincareDuality.oX X) hS
  obtain ⟨κ, hκ, hsm⟩ := ArtinGaloisProofs.IntersectionSignPoincareDuality.exists_forall_support_small_pad X hS z
  obtain ⟨c, hc, h1⟩ := exists_between (lt_min (lt_min ha hc₀) hκ)
  obtain ⟨ch, hF⟩ := hf c hc (h1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hs := hsm c (h1.le.trans (min_le_right _ _))
  exact ⟨_, c, ch, ArtinGaloisProofs.IntersectionSignPoincareDuality.RelativeCochainOfChain X z, hc, h1.trans_le ((min_le_left _ _).trans (min_le_right _ _)), hF,
    ArtinGaloisProofs.IntersectionSignPoincareDuality.relCocycle_of_small X hS hm' z hz hs, ArtinGaloisProofs.IntersectionSignPoincareDuality.homEq_cap_of_small X hS hm' z hz hF hs⟩
