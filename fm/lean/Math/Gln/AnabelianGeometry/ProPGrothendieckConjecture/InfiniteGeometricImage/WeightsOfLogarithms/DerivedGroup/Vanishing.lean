import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.WordAnnihilators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.AdditiveFunctions

noncomputable section
namespace ProPGrothendieck.SO.F
open Module Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.P MulAut
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup U)
theorem fd_gl : ∃ L : MulAut Y.Q → End ℂ_[p] (fdG Y), ∀ k ∈ fdM Y, ∀ f, (L k f).1 = lg k f := fd_L fd_gc fun k m f ⟨W, w, h⟩ => ⟨W, w, w.lg k m f h⟩
include cr
theorem fd_rw {d : MulAut Y.Q →₀ ℂ_[p]} (h : ∀ k ∈ d.support, k ∈ fdM Y) (f) : lw d (fdR (⁅U, U⁆ : Subgroup Y.Q) f) = fdR (⁅U, U⁆ : Subgroup Y.Q) (lw d f) := by
  rw [lw, lw, Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun k m => by rw [map_smul, log_restrict_comm (apply_mem_commutator_iff cr) (h k m)]
theorem fd_hg {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) : l ∈ fdG Y := mem_derivedGroup_functions_of ⟨h.1, U, 2, cr, (matrixLog_ho h).2⟩
theorem exists_finite_dual_basis_forms : ∃ (I : Type) (_ : Fintype I) (z : I → U) (b : I → Y.Q → ℂ_[p]), (∀ i, IsZeroExtendedHom U (b i)) ∧ ∀ l, IsZeroExtendedHom U l → l = ∑ i, l (z i) • b i := by
  obtain ⟨h, z, l, -, b⟩ := C.exists_surface_generators_dual_basis Y cr.1
  exact ⟨_, inferInstance, z, fun i => zC p ∘ l i, fun i => C.isForm_padicComplex_comp (b.1 i).1, fun m o => funext fun y => by simpa [mul_comm, -Fintype.sum_sum_type] using b.2 m o y⟩
theorem fd_ho {k} (m : k ∈ fdM Y) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) : IsZeroExtendedHom U (lg k l) := by
  obtain ⟨I, _, z, b, b1, b2⟩ := exists_finite_dual_basis_forms cr
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range b)
  have s l (h : IsZeroExtendedHom U l) : l ∈ Submodule.span ℂ_[p] (Set.range b) := (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (b2 l h).symm⟩
  exact C.Ho_of_mem_span (Submodule.span_mono (Set.range_subset_iff.2 b1) (fd_cl (Submodule.closed_of_finiteDimensional _) (fd_gc (fd_hg cr h)) m fun n => sub_mem (s _ (C.isForm_comp_of_isOpenInvariant h (pow_mem m n).1 (C.Ke_of_Cr cr (pow_mem m n).1))) (s l h)))
set_option maxHeartbeats 800000 in
theorem fd_fin {s} (ms : s ∈ fdM Y) {e : ℂ_[p]} {φ : ℂ_[p] →+ ℂ_[p]} (φe : φ e = 1) {D} (dm : D ≤ fdM Y) (ps : Pos s φ U D) {x} (hx : IsZeroExtendedHom U x) (sx : lg s x = -e • x) (n : ℕ) :
    ∃ (I : Type) (_ : Finite I) (F : I → fdG Y), ∀ d : MulAut Y.Q →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ D) → (∀ i, lw d (F i) = 0) → (∀ i, lw d (lg s (F i)) = 0) ∧ (∀ l, IsZeroExtendedHom U l → lw d l = 0) ∧ ∀ P : ℕ → Set (Y.Q → ℂ_[p]), P 0 = ∅ → (∀ j, P j ⊆ fdV U) →
      (∀ j, ∀ v ∈ P (j + 1), ∀ (I : Type) [Fintype I] (b : I → ℂ_[p]) (z : I → U), ∑ i, b i * x (z i) = 0 → ∑ i, b i • lg (conj (z i).1) v ∈ insert 0 (P j)) → ∀ v ∈ P n, lw d v = 0 := by
  classical
  obtain ⟨I, _, z, ℓ, b1, b2⟩ := exists_finite_dual_basis_forms cr
  obtain ⟨L', e'⟩ := fd_gl (Y := Y)
  obtain ⟨L, eL⟩ := fd_L ((derivedGroup_functions_le cr).trans fd_gc) (log_mem_additiveFunctions cr)
  have ln (A : End ℂ_[p] (fdG Y)) l (h : IsZeroExtendedHom U l) : (A ⟨l, fd_hg cr h⟩).1 = ∑ i, l (z i) • (A ⟨_, fd_hg cr (b1 i)⟩).1 := by
    rw [show (⟨l, fd_hg cr h⟩ : fdG Y) = ∑ i, l (z i) • ⟨_, fd_hg cr (b1 i)⟩ from Subtype.ext (by simpa using b2 l h)]; simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
  let ι := Fintype.linearCombination ℂ_[p] fun i => L (conj (z i).1)
  have ia b v : (ι b v).1 = ∑ i, b i • lg (conj (z i).1) v.1 := by simp [ι, Fintype.linearCombination_apply, eL _ (fd_in Y _)]
  have k0 (u : U) : L (conj u.1) = ι (ℓ · u) := LinearMap.ext fun v => Subtype.ext (funext fun y => (fd_key cr v.2 y).elim fun l o => by
    rw [eL _ (fd_in Y _), ia, (o.2 u u.2).1, congrFun (b2 l o.1) u]; simp [fun i => (o.2 _ (z i).2).1, mul_comm])
  have k1 g (m : g ∈ fdM Y) b : L g * ι b - ι b * L g = ι (-(Matrix.of fun i j => lg g (ℓ i) (z j)).mulVecLin b) := by
    have (j : I) : L g * L (conj (z j).1) - L (conj (z j).1) * L g = -ι fun i => lg g (ℓ i) (z j) := neg_eq_iff_eq_neg.1 (LinearMap.ext fun v => Subtype.ext (funext fun y => (fd_key cr v.2 y).elim fun l o => by
      have := congrFun (ln (L' g) l o.1) (z j)
      rw [e' g m, ← (o.2 _ (z j).2).2 g m] at this
      simpa [ia, eL _ (fd_in Y _), eL g m, e' g m, br, fun i => (o.2 _ (z i).2).1, mul_comm] using this))
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_eq_sum, map_neg, map_sum, ← Finset.sum_neg_distrib, Fintype.linearCombination_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, this, op_smul_eq_smul, map_smul, smul_neg]; rfl
  have k2 (d : MulAut Y.Q →₀ ℂ_[p]) (h : ∀ k ∈ d.support, k ∈ fdM Y) (o : ∀ i, lw d (ℓ i) = 0) b : Commute (Finsupp.linearCombination ℂ_[p] L d) (ι b) := sub_eq_zero.1 (by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k m => by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, k1 k (h k m), ← map_smul], ← map_sum, ← map_zero ι]
    refine congrArg _ (funext fun i => ?_)
    have (j : I) : ∑ k ∈ d.support, d k * lg k (ℓ i) (z j) = 0 := by simpa [lw, Finsupp.sum] using congrFun (o i) (z j)
    simp only [Matrix.mulVecLin_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib, ← mul_assoc]
    rw [Finset.sum_comm]; simp [← Finset.sum_mul, this])
  have hc b b' : Commute (ι b) (ι b') := Commute.sum_left _ _ _ fun i _ => .smul_left (by
    simpa using k2 (.single (conj (z i).1) 1) (by simp [fd_in]) (fun j => by
      have : ((pb (conj (z i).1) - 1) ^ (1 : ℕ)) (ℓ j) = 0 := (funext fun y => sub_eq_zero.2 (show ℓ j (_ * y * _) = _ from (em (y ∈ U)).elim (fun m => add_right_cancel (b := ℓ j (z i)) (by
        rw [← (b1 j).2.2 _ (mul_mem (mul_mem (z i).2 m) (inv_mem (z i).2)) _ (z i).2, inv_mul_cancel_right, (b1 j).2.2 _ (z i).2 y m, add_comm]; rfl))
        fun m => ((b1 j).2.1 _ (mt (apply_mem_iff_mem_subgroup cr _ (fd_in Y _) y).1 m)).trans ((b1 j).2.1 y m).symm))
      simpa [lw] using (fd_log this).trans (by simpa using this)) b') _
  have f1 : FiniteDimensional ℂ_[p] (fdZ ι ⊤ 1) := .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun q : I × I => ⁅(z q.1).1, (z q.2).1⁆) ∘ₗ (fdV U).subtype ∘ₗ (fdZ ι ⊤ 1).subtype) ((injective_iff_map_eq_zero _).2 fun v o =>
    Subtype.ext (Subtype.ext (fd_bi cr (z := z) (fun l h t => (b2 l h).trans (by simp [t])) v.1.2 (fun u m => by
      rw [← eL _ (fd_in Y _), k0 ⟨u, m⟩]; exact congrArg Subtype.val (show ι _ v.1 = 0 from fd_z.1 v.2 _ trivial)) fun a b => congrFun o (a, b))))
  obtain ⟨T, t1, _, t2, t3⟩ := fd_alg hc (τ := -_) (k1 s ms) (x := Fintype.linearCombination ℂ_[p] fun i => x (z i)) (e := e) (fun b => by
    have (j : I) : ∑ i, x (z i) * lg s (ℓ i) (z j) = -(e * x (z j)) := by simpa [e' s ms, sx] using (congrFun (ln (L' s) x hx) (z j)).symm
    simp only [Fintype.linearCombination_apply, LinearMap.neg_apply, Matrix.mulVecLin_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, mul_comm _ (x _), Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]; simp only [← Finset.sum_mul, this]; simp [mul_comm]) φe (fun v => v.2.2.2.imp fun j h => by
    induction j generalizing v with
    | zero => exact Subtype.ext h
    | succ j ih => exact fd_z.2 fun b _ => ih _ (ia b v ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (fd_cl (isClosed_differenceFiltration j) (fd_gc (derivedGroup_functions_le cr v.2)) (fd_in Y _) fun n => mem_differenceFiltration_succ.1 h _ (pow_mem (Subgroup.mem_map_of_mem _ (z i).2) n)))) f1 n
  let β := finBasis ℂ_[p] T
  refine ⟨_, inferInstance, Sum.elim (fun i => ⟨_, fd_hg cr (b1 i)⟩) fun i => ⟨_, derivedGroup_functions_le cr (β i).1.2⟩, fun d h o => ?_⟩
  have h' k m := dm (h k m)
  have ho l (t : IsZeroExtendedHom U l) : lw d l = 0 := by
    have := ln (Finsupp.linearCombination ℂ_[p] L' d) l t
    simpa [linearCombination_log_apply e' h', show ∀ i, lw d (ℓ i) = 0 from fun i => o (.inl i)] using this
  have hz := t3 _ (k2 d h' fun i => o (.inl i)) (fun j => ?_) fun v m => LinearMap.congr_fun (β.ext (f₁ := Finsupp.linearCombination ℂ_[p] L d ∘ₗ T.subtype) (f₂ := 0) fun i => Subtype.ext ((linearCombination_log_apply eL h' _).trans (o (.inr i)))) ⟨v, m⟩
  · have hz v m := (linearCombination_log_apply eL h' v).symm.trans (congrArg Subtype.val (hz v m))
    refine ⟨Sum.forall.2 ⟨fun i => ho _ (fd_ho cr ms (b1 i)), fun i => eL s ms _ ▸ hz _ (t1 (t2 _ (β i).2))⟩, ho, fun P p0 p1 p2 v m => hz ⟨v, p1 n m⟩ ?_⟩
    have (j : ℕ) (v : fdV U) (m : v.1 ∈ insert 0 (P j)) : v ∈ fdZ ι (Fintype.linearCombination ℂ_[p] fun i => x (z i)).ker j := by
      induction j generalizing v with
      | zero => exact Subtype.ext (by simpa [p0] using m)
      | succ j ih => exact m.elim (fun m => (Subtype.ext m : v = 0) ▸ zero_mem _) fun m => fd_z.2 fun b t => ih _ (ia b v ▸ p2 j _ m I b z t)
    exact this n _ (.inr m)
  have := finiteDimensional_wordAnnihilator f1 j
  let γ := finBasis ℂ_[p] (fdZ ι ⊤ j)
  choose c f g1 g2 g3 using fun i => (γ i).1.2.1
  obtain ⟨Λ, l1, l2⟩ := ps (Finset.univ.sup c)
  choose! B hB using l2
  refine ⟨Λ, ∑ k ∈ d.support, d k • (B k).sum fun q a => a • (ℓ · q), l1, fun v m => LinearMap.congr_fun (γ.ext (f₁ := _ ∘ₗ Submodule.subtype _) (f₂ := _ ∘ₗ Submodule.subtype _) fun i => ?_) ⟨v, m⟩⟩
  have q1 : Λ.foldr (fun κ A => A * L s - L s * A - κ • A) (Finsupp.linearCombination ℂ_[p] L d) = ∑ k ∈ d.support, d k • Λ.foldr (fun κ A => A * L s - L s * A - κ • A) (L k) := by
    clear l1 hB
    induction Λ with
    | nil => rfl
    | cons κ Λ ih => simp only [List.foldr_cons, ih, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm κ]
  have r0 k (m : k ∈ fdM Y) (v : fdV U) f (t : fdR (⁅U, U⁆ : Subgroup Y.Q) f = v.1) : (L k v).1 = fdR (⁅U, U⁆ : Subgroup Y.Q) (lg k f) := by rw [eL k m, ← t, log_restrict_comm (apply_mem_commutator_iff cr) m]
  have q2 k (m : k ∈ fdM Y) : ∀ (v : fdV U) f, fdR (⁅U, U⁆ : Subgroup Y.Q) f = v.1 → (Λ.foldr (fun κ A => A * L s - L s * A - κ • A) (L k) v).1 = fdR (⁅U, U⁆ : Subgroup Y.Q) (Λ.foldr (fun κ A => br A (lg s) - κ • A) (lg k) f) := by
    clear l1 hB q1
    induction Λ with
    | nil => exact r0 k m
    | cons κ Λ ih => exact fun v f t => (congrArg₂ (· - κ • ·) (fd_rel ih (r0 s ms) v f t) (ih v f t)).trans (by rw [← map_smul, ← map_sub]; rfl)
  simp only [LinearMap.comp_apply, q1, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.sum, ← k0]
  refine Finset.sum_congr rfl fun k m => congrArg _ (Subtype.ext ?_)
  rw [Submodule.subtype_apply, q2 k (h' k m) _ _ (g3 i), hB k (h k m) _ (g1 i).1 (fun y t => g2 i ▸ Set.indicator_of_notMem t _) (logarithmCondition_mono (g1 i) le_rfl (Finset.le_sup (Finset.mem_univ i))).2, Finsupp.sum, map_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul _ _ _).trans (congrArg _ (r0 _ (fd_in Y _) _ _ (g3 i)).symm)
end ProPGrothendieck.SO.F
