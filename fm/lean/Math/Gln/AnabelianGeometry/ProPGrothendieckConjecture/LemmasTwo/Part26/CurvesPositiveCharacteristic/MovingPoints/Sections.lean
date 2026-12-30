import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.Residue

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res PowerSeries Finsupp Matrix AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
theorem exists_maximal_minor_det_ne_zero {L R : Type} [Field L] {n : ℕ} (A : R → Fin n → L) (h : ∀ l : Fin n → L, (∀ ρ, ∑ a, l a * A ρ a = 0) → l = 0) : ∃ s : Fin n → R, (of fun b => A (s b)).det ≠ 0 := by
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' L A
  have t : ⊤ ≤ Submodule.span L (Set.range (A ∘ a)) := sp ▸ top_le_iff.2 (by_contra fun o => by
    obtain ⟨f, f0, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 o)
    have := h (fun i => f fun j => if i = j then 1 else 0) fun ρ => by
      simpa only [f.pi_apply_eq_sum_univ (A ρ), smul_eq_mul, mul_comm] using LinearMap.mem_ker.1 (k (Submodule.subset_span ⟨ρ, rfl⟩))
    exact f0 (LinearMap.ext fun x => by simp [f.pi_apply_eq_sum_univ x, congrFun this]))
  let e := (Module.Basis.mk li t).indexEquiv (Pi.basisFun L (Fin n))
  exact ⟨a ∘ e.symm, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (li.comp e.symm e.symm.injective))).ne_zero⟩
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {V : Place k Y.F}
theorem ge_smul {n : ℤ} {a : Y.F} (c : k) (h : OrderAtPlaceBound V n a) : OrderAtPlaceBound V n (c • a) := by
  rw [Algebra.smul_def, ← zero_add n]
  exact mul_eq_zero_or_add_le_ord_mul₂ (.inr (ord_const V c).ge) h
theorem ord_det_ge_sum_add_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) Y.F} {N P : Fin n → ℤ} (h : ∀ b a, OrderAtPlaceBound V (N b + P a) (A b a)) : OrderAtPlaceBound V (∑ b, N b + ∑ a, P a) A.det := by
  rw [det_apply']
  refine ord_sum_ge V _ _ fun σ _ => ?_
  rw [← zero_add (_ + _), ← Equiv.sum_comp σ N, ← Finset.sum_add_distrib]
  refine mul_eq_zero_or_add_le_ord_mul₂ (sd_0.1 (intCast_mem _ _)) ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => exact .inr (ord_one V).ge
  | insert a s o ih => rw [Finset.sum_insert o, Finset.prod_insert o]; exact mul_eq_zero_or_add_le_ord_mul₂ (h _ _) ih
theorem ord_det_ge_sum_add_one {n : ℕ} {A : Matrix (Fin n) (Fin n) Y.F} {N : Fin n → ℤ} (h : ∀ b a, OrderAtPlaceBound V (N b) (A b a)) {c : Fin n → k} {j} (c0 : c j ≠ 0) (l : ∀ b, OrderAtPlaceBound V (N b + 1) (∑ a, c a • A b a)) : OrderAtPlaceBound V (∑ b, N b + 1) A.det := by
  have := ge_smul (c j)⁻¹ (ord_det_ge_sum_add_sum (V := V) (A := A.updateCol j fun b => ∑ a, algebraMap k Y.F (c a) • A b a) (N := N) (P := fun a => if a = j then 1 else 0) fun b a => by
    rw [updateCol_apply]
    split_ifs
    · simpa only [algebraMap_smul] using l b
    · exact (add_zero (N b)).symm ▸ h b a)
  rw [det_updateCol_sum] at this
  simpa only [algebraMap_smul, inv_smul_smul₀ c0, Finset.sum_ite_eq', Finset.mem_univ, if_true] using this
theorem dm_le_deg_add_one (E : Dv k Y.F) : dm k (LL E) ≤ (deg E).toNat + 1 := by
  rcases (dm k (LL E)).eq_zero_or_pos with o | o
  · omega
  obtain ⟨f, f0, h⟩ := (riemannRochDim_pos_iff E).1 o
  have := dim_riemannRochSpace_le_deg_add_one (D := E + dv k f) fun V => by have := h V; rw [Finsupp.add_apply, principalDivisor_apply₂, Finsupp.zero_apply]; omega
  rw [riemannRochDim_add_principalDivisor _ f0, deg_add, deg_principal_divisor_eq_zero₃] at this
  omega
theorem deg_finset_sum {I : Type} (s : Finset I) (E : I → Dv k Y.F) : deg (∑ i ∈ s, E i) = ∑ i ∈ s, deg (E i) := by
  induction s using Finset.induction_on with
  | empty => exact deg_zero
  | insert a s o ih => rw [Finset.sum_insert o, Finset.sum_insert o, deg_add, ih]
theorem ncard_extra_zeros_le_deg {E : Dv k Y.F} {f : Y.F} (f0 : f ≠ 0) (h : ∀ V, OrderAtPlaceBound V (-E V) f) {S : Set (Place k Y.F)} (l : ∀ V ∈ S, OrderAtPlaceBound V (-E V + 1) f) : S.Finite ∧ (S.ncard : ℤ) ≤ deg E := by
  have s : S ⊆ (E + dv k f).support := fun V m => by have := (l V m).resolve_left f0; rw [Finset.mem_coe, mem_support_iff, Finsupp.add_apply, principalDivisor_apply₂]; omega
  refine ⟨(Finset.finite_toSet _).subset s, ?_⟩
  have a := Set.ncard_le_ncard s
  have b := Finset.card_nsmul_le_sum (E + dv k f).support (E + dv k f) 1 fun V m => by
    have := (h V).resolve_left f0
    rw [mem_support_iff] at m
    rw [Finsupp.add_apply, principalDivisor_apply₂] at m ⊢
    omega
  rw [show ∑ x ∈ _, _ = deg (E + dv k f) from rfl, deg_add, deg_principal_divisor_eq_zero₃, nsmul_one] at b
  rw [Set.ncard_coe_finset] at a
  omega
variable {r : ℕ} (M : Place k Y.F → Matrix (Fin r) (Fin r) Y.F)
def matrixSectionSpace (E : Dv k Y.F) : Submodule k (Fin r → Y.F) where
  carrier := {v | ∀ V i, OrderAtPlaceBound V (-E V) ((M V *ᵥ v) i)}
  add_mem' a b V i := by rw [mulVec_add]; exact ord_add_ge V (a V i) (b V i)
  zero_mem' V i := .inl (by simp)
  smul_mem' c _ a V i := by rw [mulVec_smul]; exact ge_smul c (a V i)
theorem exists_divisor_bound_matrixSectionSpace (h : IsBundleWithSection M) : ∃ K : Dv k Y.F, ∀ E, ∀ v ∈ matrixSectionSpace M E, ∀ i V, OrderAtPlaceBound V (-(E + K) V) (v i) := by
  refine ⟨.ofSupportFinite (fun V => ((∑ z : Fin r × Fin r, (-ord V ((M V)⁻¹ z.1 z.2)).toNat : ℕ) : ℤ)) (h.2.subset fun V m o => m ?_), fun E v m i V => ?_⟩
  · simp only [o, inv_one, one_apply, apply_ite (ord V), ord_one, ord_zero]
    simp
  rw [show v = (M V)⁻¹ *ᵥ (M V *ᵥ v) by rw [mulVec_mulVec, nonsing_inv_mul _ (h.1 V).isUnit, one_mulVec]]
  refine ord_sum_ge V Finset.univ (fun j => (M V)⁻¹ i j * (M V *ᵥ v) j) fun j _ => sd_up (mul_eq_zero_or_add_le_ord_mul₂ (.inr le_rfl) (m V j)) ?_
  have := Finset.single_le_sum (f := fun z : Fin r × Fin r => (-ord V ((M V)⁻¹ z.1 z.2)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))
  rw [Finsupp.add_apply, ofSupportFinite_coe]
  simp only at this ⊢
  omega
omit [IsAlgClosed k] in
theorem pushforwardDivisor_one_apply {T : Fn k} {g : ℕ} (m : Fin g → CurveMapWithPlaces k Y.F T.F) (τ) (Q) : PushforwardPlaceDivisor m 1 τ Q = ∑ _j : {j // (m j).π τ = Q}, (1 : ℕ) := by
  simp [PushforwardPlaceDivisor, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]
theorem singleMinorStatement_of_curvePullback (hs : HS) (pb : CurvePullbackStatement) (lf : LF) : SingleMinorStatement := by
  intro p _ k _ _ _ Y d x dx r M e bn
  obtain ⟨K, hK⟩ := exists_divisor_bound_matrixSectionSpace M bn
  obtain ⟨⟨t, ht⟩, ⟨K', hK'⟩, -⟩ := hs p k Y d x dx
  obtain ⟨γ, hγ, -⟩ := rrs k Y.F
  choose u hu using exists_isUnif_thm (k := k) (F := Y.F)
  refine ⟨r * ((e + deg K).toNat + 1) * (e + deg K).toNat, fun T g m c τ₀ inj dc nb => ?_⟩
  have := finiteDimensional_riemannRochSpace₂ (c + K)
  let φ : matrixSectionSpace M c →ₗ[k] Fin r → RiemannRochSubmodule₅ (c + K) := .pi fun i => ((LinearMap.proj i).comp (matrixSectionSpace M c).subtype).codRestrict _ fun v => (mem_riemannRochSpace _ _).2 (mem_riemannRochSpace_iff_forall_ord_ge.2 (hK c v v.2 i))
  have φi : Function.Injective φ := fun a b o => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun o i))
  have := FiniteDimensional.of_injective φ φi
  have fr := LinearMap.finrank_le_finrank_of_injective φi
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul] at fr
  replace fr := fr.trans (Nat.mul_le_mul_left r (dm_le_deg_add_one (c + K)))
  let v := Module.finBasis k (matrixSectionSpace M c)
  obtain ⟨s, hs⟩ := exists_maximal_minor_det_ne_zero (fun (z : Fin g × Fin r) a => (m z.1).ψ ((v a).1 z.2)) fun l h => by_contra fun l0 => nb (by
    obtain ⟨a₁, n₁⟩ := Function.ne_iff.1 l0
    obtain ⟨a₀, -, mx⟩ := Finset.exists_max_image Finset.univ (fun a => τ₀.1.valuation (l a)) ⟨a₁, Finset.mem_univ _⟩
    have n₀ : l a₀ ≠ 0 := fun o => n₁ (by simpa [o] using mx a₁ (Finset.mem_univ _))
    choose l' hl using fun a => exists_value_thm τ₀ (g := l a / l a₀) (by
      rw [← τ₀.1.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (mx a (Finset.mem_univ _)) zero_le)
    refine ⟨(∑ a, l' a • v a).1, fun o => ?_, fun Q i => ?_⟩
    · simpa [div_self n₀, Fintype.linearIndependent_iff.1 v.linearIndependent l' (Subtype.ext o) a₀] using hl a₀
    have := (lf p k Y d x dx γ t K' hγ ht hK' T _ {j // (m j).π τ₀ = Q} (fun j => m j) (fun _ => 1) (fun a => l a / l a₀) l' (fun a => (M Q *ᵥ v a) i) τ₀ Q (u Q) (c Q) (inj.comp Subtype.val_injective) (fun j => j.2) (hu Q)
      (fun a => ⟨hl a, (v a).2 Q i⟩) fun j q o => by
        obtain rfl : q = 0 := by omega
        simp only [CoefficientAlongGraph, coeff_zero_eq_constantCoeff, ht.1, mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i' _ => ?_
        rw [← mul_zero ((m j).ψ (M Q i i') / l a₀), ← h (j, i'), Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring).2.1
    rw [Finsupp.sub_apply, neg_sub, pushforwardDivisor_one_apply]
    simpa only [Submodule.coe_sum, Submodule.coe_smul, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply] using this)
  have P := fun j => (pb k Y T).2 (m j) u hu
  choose E hE dE using fun j => (P j).2.2.2 (c + K)
  have q : ∀ j τ a (z : ℕ), OrderAtPlaceBound ((m j).π τ) (-(c + K) ((m j).π τ) + z) a → OrderAtPlaceBound τ (-E j τ + z) ((m j).ψ a) := fun j τ a z o => o.imp (fun o => by rw [o, map_zero]) fun o => by
    obtain ⟨a1, a2⟩ := (P j).2.2.1 τ a
    rw [a2, hE]
    nlinarith
  have A : ∀ τ b a, OrderAtPlaceBound τ (-E (s b).1 τ) ((m (s b).1).ψ ((v a).1 (s b).2)) := fun τ b a => by simpa using q _ τ _ 0 (by simpa using hK c _ (v a).2 _ _)
  obtain ⟨a1, a2⟩ := ncard_extra_zeros_le_deg (E := ∑ b, E (s b).1) hs (fun τ => sd_up (ord_det_ge_sum_add_sum (P := 0) (N := fun b => -E (s b).1 τ) fun b a => sd_up (A τ b a) (by simp)) (by simp [Finsupp.finsetSum_apply]))
    (S := {τ | Bd M (c - PushforwardPlaceDivisor m 1 τ)}) fun τ ⟨w, w0, hw⟩ => by
      let w' : matrixSectionSpace M c := ⟨w, fun Q i => sd_up (hw Q i) (by rw [Finsupp.sub_apply, pushforwardDivisor_one_apply]; omega)⟩
      obtain ⟨j, o⟩ := Finsupp.ne_iff.1 ((map_ne_zero_iff _ v.repr.injective).2 fun o => w0 (congrArg Subtype.val (o : w' = 0)))
      rw [Finsupp.finsetSum_apply, ← Finset.sum_neg_distrib]
      refine ord_det_ge_sum_add_one (A τ) o fun b => ?_
      have := q (s b).1 τ _ 1 (sd_up (hK _ w hw (s b).2 _) (by
        have := Fintype.card_pos_iff.2 (⟨⟨(s b).1, rfl⟩⟩ : Nonempty {j // (m j).π τ = (m (s b).1).π τ})
        simp only [Finsupp.add_apply, Finsupp.sub_apply, pushforwardDivisor_one_apply, Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega))
      rw [show w = _ from congrArg Subtype.val (v.sum_repr w').symm] at this
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, of_apply, Nat.cast_one] using this
  refine ⟨a1, Int.ofNat_le.1 (a2.trans ?_)⟩
  rw [deg_add, dc] at fr dE
  rw [deg_finset_sum]
  refine (Finset.sum_le_card_nsmul _ _ (((e + deg K).toNat * ∑ i, (m i).dg : ℕ) : ℤ) fun b _ => ?_).trans ?_
  · rw [dE, mul_comm, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (Int.self_le_toNat _) (Int.natCast_nonneg _)).trans (by exact_mod_cast Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun i => (m i).dg) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)))
  rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]
  exact_mod_cast Nat.mul_le_mul_right _ fr
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
