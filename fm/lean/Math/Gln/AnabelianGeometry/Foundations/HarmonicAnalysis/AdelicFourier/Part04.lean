import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part05
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.MatrixPoissonSummation
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {I : Type} [Fintype I]
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka}

theorem differential_annihilator_iff_mem (W : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) {E : B.HDiv ka K} {x : P ka K → K} :
    (∀ a ∈ PadicSections.K.RrA E, om (fun V => a V * x V) = 0) ↔ x ∈ PadicSections.K.RrA (K0 - E) := by
  have w := W.2.2.2.2.2.1
  refine ⟨fun h V t ht => ?_, fun h a ha => (w K0).2 le_rfl _ fun V t ht => ?_⟩
  · by_contra q
    have h0 := B.Voc_unif_ne_zero V ht
    have q := not_le.1 q
    have x0 : 0 < V.1.valuation (x V) := lt_of_le_of_lt zero_le q
    have x1 : x V ≠ 0 := fun e => by simp [e] at x0
    have q1 := ht.2 (t ^ (-((K0 - E) V)) / x V) (by rw [map_div₀, map_zpow₀, div_lt_one₀ x0]; exact q)
    rw [map_div₀, map_zpow₀] at q1
    have := (w (K0 + Finsupp.single V 1)).1 (fun a ha => by
      have a1 : om (a - Pi.single V (a V)) = 0 := (w K0).2 le_rfl _ fun V' t' ht' => by
        by_cases e : V' = V
        · subst e; simp
        · simpa [e] using ha V' t' ht'
      have a2 := h (Pi.single V (a V / x V)) fun V' t' ht' => by
        by_cases e : V' = V
        · subst e
          rw [le_antisymm (ht.2 t' ht'.1) (ht'.2 t ht.1), Pi.single_eq_same, map_div₀]
          have := ha V' t ht
          have e1 : V'.1.valuation t ^ (-(K0 + Finsupp.single V' 1 : B.HDiv ka K) V') =
              V'.1.valuation t ^ (-E V' - 1) * V'.1.valuation t ^ (-((K0 - E) V')) := by
            rw [← zpow_add₀ h0]; congr 1; simp; ring
          calc _ ≤ (V'.1.valuation t ^ (-E V' - 1) * V'.1.valuation t ^ (-((K0 - E) V'))) / V'.1.valuation (x V') := by
                rw [← e1]; gcongr
            _ ≤ V'.1.valuation t ^ (-E V' - 1) * V'.1.valuation t := by rw [mul_div_assoc]; gcongr
            _ = _ := by rw [← zpow_add_one₀ h0, sub_add_cancel]
        · simp [e]
      have e : (fun V' => (Pi.single V (a V / x V) : P ka K → K) V' * x V') = Pi.single V (a V) := by
        funext V'
        by_cases e : V' = V
        · subst e; simp [x1]
        · simp [e]
      rwa [map_sub, ← e, a2, sub_zero] at a1) V
    simp at this
  · rw [map_mul]
    refine (mul_le_mul' (ha V t ht) (h V t ht)).trans_eq ?_
    rw [← zpow_add₀ (B.Voc_unif_ne_zero V ht)]
    congr 1; simp; ring

theorem adelicLattice_dual_iff (W : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) {E : B.HDiv ka K} {x : PlaceIndexedVector ka K I} :
    (∀ u, InV E u → om (fun V => ∑ i, u i V * x i V) = 0) ↔ InV (K0 - E) x := by
  refine ⟨fun h i => (differential_annihilator_iff_mem W).1 fun a ha => ?_, fun h u hu => ?_⟩
  · have := h (Pi.single i a) fun j => by
      by_cases e : j = i
      · subst e; simpa using ha
      · simp [e]
    convert this using 3 with V
    rw [Finset.sum_eq_single i (fun j _ e => by simp [e]) (by simp)]
    simp
  · have : (fun V => ∑ i, u i V * x i V) = ∑ i, fun V => u i V * x i V := by funext V; simp
    rw [this, map_sum]
    exact Finset.sum_eq_zero fun i _ => (differential_annihilator_iff_mem W).2 (h i) _ (hu i)

theorem fourierTransform_indicator_inV (W : FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om) (ψ : AddChar ka Om) (E : B.HDiv ka K) :
    FT om ψ gen (fun y : PlaceIndexedVector ka K I => if InV E y then (1 : Om) else 0) fun x =>
      if InV (K0 - E) x then (Nat.card ka : Om) ^ ((Fintype.card I : ℤ) * (E.deg + 1 - gen)) else 0 := by
  have z : InV E (0 : PlaceIndexedVector ka K I) := fun _ => Submodule.zero_mem _
  refine ⟨E, E, {0}, le_rfl, fun y h => by simpa using h, fun y u hu => if_congr (forall_congr' fun i => ?_) rfl rfl,
    by simpa using z, fun y hy => ⟨0, by simpa using hy, fun r hr => by simpa using hr.1⟩, fun x _ => if_congr (adelicLattice_dual_iff W).symm ?_ rfl⟩
  · exact Submodule.add_mem_iff_left _ (hu i)
  · have : om (fun _ => 0) = 0 := map_zero om
    simp [z, pr, this]

theorem dv_inv_val_eq_transpose (g : Fam ka K k) : (fun V => (dv g V)⁻¹.val) = fun V => (g V).valᵀ := by
  funext V
  have : (g V)⁻¹.val.transpose.det ≠ 0 := by
    rw [det_transpose]; exact GeneralLinearGroup.det_ne_zero _
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [dv, gl, dif_pos this]
  change (g V).valᵀ * (g V)⁻¹.valᵀ = 1
  rw [← transpose_mul, Units.inv_mul, transpose_one]

theorem finsum_ite_const_eq_mul_card {X : Type} {p : X → Prop} (h : {x | p x}.Finite) (c : Om) :
    ∑ᶠ x, (if p x then c else 0) = c * Nat.card {x // p x} := by
  rw [finsum_eq_sum_of_support_subset (s := h.toFinset) _ fun x hx => by
    by_contra q
    simp at q
    simp [q] at hx, Finset.sum_congr rfl fun x hx => if_pos (c := p x) (h.mem_toFinset.1 hx), Finset.sum_const, nsmul_eq_mul, mul_comm,
    ← Nat.card_eq_card_finite_toFinset h]
  rfl

def RationalPlusLatticeSubgroup (g : P ka K → Matrix I I K) (E : B.HDiv ka K) : AddSubgroup (PlaceIndexedVector ka K I) where
  carrier := {u | ∃ y, InV E (AdelicMulVecMap g (u - cV y))}
  zero_mem' := ⟨0, by
    rw [show (0 : PlaceIndexedVector ka K I) - cV 0 = 0 from sub_self _, map_zero]
    exact fun _ => Submodule.zero_mem _⟩
  add_mem' := fun {u v : PlaceIndexedVector ka K I} ⟨(y : I → K), a⟩ ⟨(z : I → K), b⟩ => ⟨y + z, by
    rw [show u + v - cV (y + z) = (u - cV y) + (v - cV z) from add_sub_add_comm u v (cV y) (cV z), map_add]
    exact fun i => Submodule.add_mem _ (a i) (b i)⟩
  neg_mem' := fun {u} ⟨y, a⟩ => ⟨-y, by
    rw [show -u - cV (-y) = -(u - cV y) from (neg_sub' u (cV y)).symm, map_neg]
    exact fun i => Submodule.neg_mem _ (a i)⟩

theorem pr_eq_adelicDotProductMap (ψ : AddChar ka Om) (x u : PlaceIndexedVector ka K I) : pr om ψ x u = ψ (om (AdelicDotProductMap x u)) := by
  simp only [pr, mul_comm (x _ _)]
  rfl

theorem riemann_roch_vector_holds (f2 : F2) (po : AdelicPoissonSummation₂) : RiemannRochForAdelicFamily := by
  intro ka K Om _ _ _ _ gen K0 om ψ k fr g d E a b
  have ⟨_, hK, _, _, W, hψ⟩ := fr
  have q0 : (Nat.card ka : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨D, hd, hD⟩ := isDeg_inv b
  have f1 := adelicFourier_mean_holds ka K Om gen K0 om ψ 0 fr (Fin k)
  replace f2 := f2 ka K Om gen K0 om ψ 0 fr (Fin k)
  have m1 : ∀ u, mv (fun V => (g V)⁻¹.val) (mv (fun V => (g V).val) u) = u := adelic_mulVec_mulVec_of_mul_eq_one fun V => by rw [Units.inv_mul]; ext i j; simp [one_apply]
  have m2 : ∀ u, mv (fun V => (g V).val) (mv (fun V => (g V)⁻¹.val) u) = u := adelic_mulVec_mulVec_of_mul_eq_one fun V => by rw [Units.mul_inv]; ext i j; simp [one_apply]
  have ft := adelicFourier_auxiliary_holds ka K Om gen K0 om ψ 0 fr (Fin k) _ _ (fun V => (g V)⁻¹.val) (fun V => (g V).val) D (fourierTransform_indicator_inV W ψ E)
    (fun V => by rw [Units.inv_mul]; ext i j; simp [one_apply]) (fun i => ⟨fun j => matrix_entry_mem_RrAA hK (adelic_inv a) i j, fun j => matrix_entry_mem_RrAA hK a i j⟩)
    fun V t ht => by convert hD V t ht using 2; congr
  obtain ⟨-, -, h2, h3⟩ := (po ka K Om gen K0 om ψ 0 fr (Fin k) _).2 _ ft
  obtain ⟨D₁, D₂, -, -, s1, s2, -⟩ := ft
  have z : ∀ (M : P ka K → Matrix (Fin k) (Fin k) K) F, InV F (mv M 0) := fun M F i => by
    rw [show mv M 0 = 0 from (AdelicMulVecMap M).map_zero]; exact Submodule.zero_mem _
  have n1 : {y | InV E (mv (fun V => (g V)⁻¹.val) (cV y))}.Finite := h2.subset fun y hy => Or.inl (by simpa using hy)
  have n2 : {y | InV (K0 - E) (mv (fun V => (g V).valᵀ) (cV y))}.Finite := h2.subset fun y hy =>
    Or.inr (by rw [if_pos (c := InV _ _) hy]; exact mul_ne_zero (zpow_ne_zero _ q0) (zpow_ne_zero _ q0))
  have du : ∀ y, InV (K0 - E) (mv (fun V => (g V).valᵀ) (cV y)) ↔
      ∀ u, InV E u → om (AdelicDotProductMap (cV y) (mv (fun V => (g V).val) u)) = 0 := fun y => by
    simp only [adelicDotProductMap_mulVec_eq_transpose, adelicLattice_dual_iff W]
  unfold h0
  rw [dv_inv_val_eq_transpose]
  refine ⟨Nat.card_ne_zero.2 ⟨⟨⟨0, z _ _⟩⟩, n1⟩, ?_, fun h u₀ h₀ => ?_, fun h => ?_⟩
  · simp only [mul_ite, mul_zero] at h3
    rw [finsum_ite_const_eq_mul_card n1, finsum_ite_const_eq_mul_card n2, one_mul, ← zpow_add₀ q0, hd, Fintype.card_fin, neg_add_eq_sub] at h3
    apply Rat.cast_injective (α := Om)
    rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
    exact h3
  · let H := RationalPlusLatticeSubgroup (fun V => (g V)⁻¹.val) E
    have c0 : ∀ u : PlaceIndexedVector ka K (Fin k), u - cV 0 = u := fun u => sub_zero u
    let f : PlaceIndexedVector ka K (Fin k) → PlaceIndexedVector ka K (Fin k) → Om := fun x u => if u + x ∈ H then 1 else 0
    have sh : ∀ x u, ∀ w ∈ H, f x (u + w) = f x u := fun x u w hw =>
      if_congr (by rw [add_right_comm, H.add_mem_cancel_right hw]) rfl rfl
    have sm : ∀ x, IsInvariantModDivisorAndRational (f x) := fun x => ⟨D₂, fun u y a _ ha => by
      have := s2 0 a ha
      simp only [zero_add, z, if_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at this
      rw [sh _ _ _ ⟨0, by rw [c0]; exact this⟩, sh _ _ _ ⟨y, by rw [sub_self]; exact z _ _⟩]⟩
    have key : ∀ x, f x 0 = av (f x) := fun x => by
      rw [(f2.2 _ (sm x)).2, finsum_eq_single _ 0 fun y hy => ?_]
      · congr 1
        funext u
        have : om (fun _ => 0) = 0 := map_zero om
        simp [pr, cV, this]
      have : ¬ InV (K0 - E) (mv (fun V => (g V).valᵀ) (cV (-y))) := fun q =>
        hy (neg_eq_zero.1 (congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 h).1.elim ⟨-y, q⟩ ⟨0, z _ _⟩)))
      rw [du] at this
      push Not at this
      obtain ⟨u, hu, q⟩ := this
      obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
      set r := om (AdelicDotProductMap (cV (-y)) (mv (fun V => (g V).val) u)) with hr
      let w := AdelicMulVecMap (fun V => (g V).val) ((c / r) • u)
      have w1 : InV E (mv (fun V => (g V)⁻¹.val) w) := by
        rw [show mv _ w = _ from m1 _]
        exact fun i => Submodule.smul_mem _ _ (hu i)
      have w2 : AdV w := fun i => Submodule.subset_span (Set.mem_iUnion.2 ⟨D₁, s1 w (by simp only [w1]; simp) i⟩)
      have w3 : om (AdelicDotProductMap (cV (-y)) w) = c := by
        simp only [w, map_smul]
        exact div_mul_cancel₀ c q
      have sF := ((f1 _ (sm x)).2.2.2.1 _ 0 (f2.1 (-y)).1).2.1
      have s0 : IsInvariantModDivisorAndRational (0 : PlaceIndexedVector ka K (Fin k) → Om) := ⟨0, fun _ _ _ _ _ => rfl⟩
      have e1 := (f1 _ sF).2.2.2.2.1 w w2
      have e2 := ((f1 _ sF).2.2.2.1 _ (ψ c) s0).2.2
      rw [(f1 _ s0).2.2.1 0 fun _ _ => rfl, add_zero, add_zero] at e2
      have e3 : (fun u => (f x * pr om ψ (cV (-y))) (u + w)) = ψ c • (f x * pr om ψ (cV (-y))) := by
        funext v
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pr_eq_adelicDotProductMap, map_add, AddChar.map_add_eq_mul, w3]
        rw [sh _ _ _ ⟨0, by rw [c0]; exact w1⟩]
        ring
      rw [e3, e2] at e1
      by_contra n
      exact hc ((mul_eq_right₀ n).1 e1)
    have e := (f1 _ (sm 0)).2.2.2.2.1 u₀ h₀
    rw [show (fun u => f 0 (u + u₀)) = f u₀ from funext fun u => by simp only [f, add_zero], ← key, ← key] at e
    simp only [f, zero_add, zero_mem, if_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at e
    exact e
  · refine (Nat.card_eq_one_iff_exists).2 ⟨⟨0, z _ _⟩, fun ⟨y, hy⟩ => Subtype.ext ?_⟩
    by_contra n
    have e := (f2.1 y).2
    rw [if_neg n, (f1 _ (f2.1 y).1).2.2.1 1 fun u hu => ?_] at e
    · exact one_ne_zero e
    obtain ⟨s, hs⟩ := h u hu
    have := (du y).1 hy _ hs
    rw [m2, map_sub, map_sub, show om (AdelicDotProductMap (cV y) (cV s)) = 0 from W.2.2.2.2.1 (∑ i, s i * y i), sub_zero] at this
    rw [pr_eq_adelicDotProductMap, this, AddChar.map_zero_eq_one]
end PadicSections.G.FunctionFieldLanglands.B2
