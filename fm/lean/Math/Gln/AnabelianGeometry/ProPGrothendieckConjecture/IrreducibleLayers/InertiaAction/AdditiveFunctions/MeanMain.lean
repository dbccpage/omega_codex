import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.AdditiveFunctions.Mean

noncomputable section
namespace ProPGrothendieck.IR.J2
open Module
theorem momentDistributionExists_of (tr : TripodTreeStatement) (dk : DK) : MomentDistributionExists₂ := by
  classical
  intro p _ Y δ z j
  obtain ⟨Φ, hΦ⟩ := exists_linear_primitive_of_differences (Y := Y) tr
  obtain ⟨m, hm⟩ := exists_linear_mean_of_finite_index (G := Y.T) (C := ℂ_[p])
  have si {N : OpenNormalSubgroup Y.T} {f : Y.T → ℂ_[p]} (a : ∀ n ∈ N, ∀ y, f (n * y) = f y) (i k : Fin 2) : ∀ n ∈ N, ∀ y, Pi.single (M := fun _ => Y.T → ℂ_[p]) i f k (n * y) = Pi.single (M := fun _ => Y.T → ℂ_[p]) i f k y :=
    fun n m y => by by_cases e : k = i <;> simp [e, a n m]
  have ex {N : OpenNormalSubgroup Y.T} {f : Y.T → ℂ_[p]} (a : ∀ n ∈ N, ∀ y, f (n * y) = f y) (i : Fin 2) : Zn N (Φ (Pi.single i f)) ∧
      ∀ k y, Φ (Pi.single i f) (y * Y.x k.castSucc) = Φ (Pi.single i f) y + Pi.single (M := fun _ => Y.T → ℂ_[p]) i f k y := by
    obtain ⟨F, b⟩ := (tr p Y N _ (si a i)).1.exists
    rwa [hΦ N F _ b.1 b.2]
  have sh {N : OpenNormalSubgroup Y.T} {f : Y.T → ℂ_[p]} (a : ∀ n ∈ N, ∀ y, f (n * y) = f y) (i : Fin 2) (q) : Φ (Pi.single i fun y => f (q * y)) = fun x => Φ (Pi.single i f) (q * x) - Φ (Pi.single i f) q :=
    hΦ N _ _ (Zn_translate_sub (ex a i).1 q) fun k y => by
      simp only [← mul_assoc, (ex a i).2]
      by_cases e : k = i <;> simp [e]; ring
  let Q₀ : (Y.T → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ∑ i : Fin 2, LinearMap.proj (Y.x i.castSucc) ∘ₗ (TripodInducedOperator δ ^ j) ∘ₗ Φ ∘ₗ LinearMap.single ℂ_[p] (fun _ => Y.T → ℂ_[p]) i
  have q0 (f) : Q₀ f = ∑ i : Fin 2, (TripodInducedOperator δ ^ j) (Φ (Pi.single i f)) (Y.x i.castSucc) := LinearMap.sum_apply _ _ _
  let Q : AbsoluteGrothendieck.SecondMomentDistributions.Dist p Y.T := m ∘ₗ (LinearMap.pi fun g => Q₀ ∘ₗ LinearMap.funLeft _ _ fun y => g⁻¹ * y * g) ∘ₗ LocallyConstant.coeFnₗ _
  have iv {V : Subgroup Y.T} {f : Y.T → ℂ_[p]} (a : ∀ v ∈ V, ∀ y, f (v * y * v⁻¹) = f y) : ∀ v ∈ V, ∀ g, (Q₀ fun y => f ((g * v)⁻¹ * y * (g * v))) = Q₀ fun y => f (g⁻¹ * y * g) :=
    fun v k g => congrArg Q₀ (funext fun y => by rw [← a v k]; congr 1; group)
  have hQ (V : Subgroup Y.T) [Fintype (Y.T ⧸ V)] (f : LocallyConstant Y.T ℂ_[p]) (a : ∀ v ∈ V, ∀ y, f (v * y * v⁻¹) = f y) :
      V.index * Q f = ∑ q : Y.T ⧸ V, Q₀ fun y => f (q.out⁻¹ * y * q.out) := hm V (fun g => Q₀ fun y => f (g⁻¹ * y * g)) (iv a)
  have cj {N : OpenNormalSubgroup Y.T} {f : Y.T → ℂ_[p]} (a : ∀ n ∈ N, ∀ y, f (n * y) = f y) (g g') : ∀ n ∈ N, ∀ y, f (g * (n * y) * g') = f (g * y * g') :=
    fun n k y => by rw [← a _ (N.isNormal'.conj_mem n k g) (g * y * g')]; congr 1; group
  refine ⟨Q, fun g f f' e => ?_, fun V ψ o ⟨c0, c1, c2⟩ => ?_, fun N V b f b0 H a => ?_⟩
  · obtain ⟨N, a⟩ := exists_openNormal_invariant_of_locallyConstant f
    have := CuspidalExtension.finite_quotient_openNormalSubgroup N
    have := Fintype.ofFinite (Y.T ⧸ N.toSubgroup)
    have k {f : Y.T → ℂ_[p]} (a : ∀ n ∈ N, ∀ y, f (n * y) = f y) : ∀ v ∈ N.toSubgroup, ∀ y, f (v * y * v⁻¹) = f y := fun v k y => by
      rw [← a _ (mul_mem k (N.isNormal'.conj_mem _ (inv_mem k) y)) y]; congr 1; group
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Subgroup.index_ne_zero_of_finite (H := N.toSubgroup))) ?_
    rw [hQ _ f (k a), hQ _ f' (k fun n b y => by rw [e, e, cj a _ _ n b]), ← sum_quotient_out_mul_right (h := fun g => Q₀ fun y => f (g⁻¹ * y * g)) N.toSubgroup (iv (k a)) g⁻¹]
    exact Finset.sum_congr rfl fun q _ => congrArg Q₀ (funext fun y => by rw [e]; congr 1; group)
  · obtain ⟨N, a⟩ := exists_openNormal_invariant_of_locallyConstant ψ
    have := V.quotient_finite_of_isOpen o
    have := Fintype.ofFinite (Y.T ⧸ V)
    have n1 (n) (k : n ∈ N) : ψ n = 1 := by simpa [c1] using a n k 1
    have c3 (v) (k : v ∈ V) (y) : ψ (v * y) = ψ v * ψ y := by
      by_cases e : y ∈ V
      · exact c2 v k y e
      · rw [c0 y e, c0 _ (mt (V.mul_mem_cancel_left k).1 e), mul_zero]
    have zn {F} (h : F ∈ SubgroupCharacterCocycles V ψ) : Zn N F := ⟨(continuous_cocycle_of_mem_Zv h).1, (continuous_cocycle_of_mem_Zv h).2.1, fun n k y => by
      rw [(continuous_cocycle_of_mem_Zv h).2.2 n (by_contra fun e => one_ne_zero ((n1 n k).symm.trans (c0 n e))), n1 n k, one_mul]⟩
    have st : ∀ F ∈ SubgroupCharacterCocycles V ψ, TripodInducedOperator δ F ∈ SubgroupCharacterCocycles V ψ := fun F h => by
      obtain ⟨-, u, w, -⟩ := dk p Y δ z N F (zn h)
      refine Submodule.subset_span ⟨u.1, u.2.1, fun v k y => ?_⟩
      have := w v y
      rw [show (fun x => F (v * x) - F v) = ψ v • F from funext fun x => by simp [(continuous_cocycle_of_mem_Zv h).2.2 v k], map_smul] at this
      exact eq_add_of_sub_eq' this.symm
    have ar (g) : ∀ n ∈ N, ∀ y, ψ (n * y * g) = ψ (y * g) := fun n k y => by rw [mul_assoc, a n k]
    have e1 (g) := ex (f := fun y => ψ (y * g)) (ar g)
    have s1 (g) := sh (f := fun y => ψ (y * g)) (ar g)
    let E (s : (Y.T ⧸ V) × Fin 2) : SubgroupCharacterCocycles V ψ := ⟨Φ (Pi.single s.2 fun y => ψ (y * s.1.out)), Submodule.subset_span ⟨(e1 _ _).1.1, (e1 _ _).1.2.1, fun v k y => by
      have := congrFun (s1 s.1.out s.2 v) y
      rw [show (fun y => ψ (v * y * s.1.out)) = ψ v • fun y => ψ (y * s.1.out) from funext fun x => by simp [mul_assoc, c3 v k], Pi.single_smul, map_smul] at this
      exact eq_add_of_sub_eq' this.symm⟩⟩
    let l (s : (Y.T ⧸ V) × Fin 2) : Dual ℂ_[p] (SubgroupCharacterCocycles V ψ) := (LinearMap.proj (R := ℂ_[p]) (φ := fun _ => ℂ_[p]) (s.1.out⁻¹ * Y.x s.2.castSucc) - LinearMap.proj (R := ℂ_[p]) (φ := fun _ => ℂ_[p]) s.1.out⁻¹ : (Y.T → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) ∘ₗ (SubgroupCharacterCocycles V ψ).subtype
    have hl (s F) : l s F = F.1 (s.1.out⁻¹ * Y.x s.2.castSucc) - F.1 s.1.out⁻¹ := rfl
    have id (F : SubgroupCharacterCocycles V ψ) : ∑ s, l s F • E s = F := by
      refine Subtype.ext ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul, E, ← map_smul, ← map_sum]
      refine hΦ N _ _ (zn F.2) fun i y => ?_
      have k : y * ((y⁻¹ : Y.T) : Y.T ⧸ V).out ∈ V := by simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((y⁻¹ : Y.T) : Y.T ⧸ V)).symm
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (((y⁻¹ : Y.T) : Y.T ⧸ V), i) _ (by simp)]
      · have u := (continuous_cocycle_of_mem_Zv F.2).2.2 _ k
        have u1 := u (((y⁻¹ : Y.T) : Y.T ⧸ V).out⁻¹ * Y.x i.castSucc)
        have u2 := u ((y⁻¹ : Y.T) : Y.T ⧸ V).out⁻¹
        rw [← mul_assoc] at u1
        rw [mul_inv_cancel_right] at u1 u2
        simp only [hl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        linear_combination u1 - u2
      · rintro ⟨q, i'⟩ - e
        by_cases e' : i = i'
        · subst e'
          have : y * q.out ∉ V := fun k => e (by rw [← QuotientGroup.out_eq' q, QuotientGroup.eq.2 (show y⁻¹⁻¹ * q.out ∈ V by rwa [inv_inv])])
          simp [c0 _ this]
        · simp [e']
    have fi : Module.Finite ℂ_[p] (SubgroupCharacterCocycles V ψ) := ⟨⟨Finset.univ.image E, eq_top_iff.2 fun F _ => id F ▸ sum_mem fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩⟩
    refine ⟨(TripodInducedOperator δ).restrict st, fi, fun _ => rfl, ?_⟩
    rw [hQ V ψ fun v k y => by
      by_cases e : y ∈ V
      · rw [mul_assoc, c3 v k, c3 y e, mul_left_comm, ← c3 v k, mul_inv_cancel, c1, mul_one]
      · rw [c0 y e, c0 _ fun u => e ((V.mul_mem_cancel_left k).1 ((V.mul_mem_cancel_right (inv_mem k)).1 u))],
      show (TripodInducedOperator δ).restrict st ^ j = ∑ s, (l s).smulRight (((TripodInducedOperator δ).restrict st ^ j) (E s)) from LinearMap.ext fun F => by
        simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul, ← map_sum, id], map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => (q0 _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [LinearMap.trace_smulRight, hl, End.pow_restrict, s1 q.out i q.out⁻¹, (additive_derivative_pow_and_translate dk z j (e1 q.out i).1).2]
    rfl
  · have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
    have := Fintype.ofFinite (Y.T ⧸ V.toSubgroup)
    rw [hQ _ f fun v k y => (a y).2.2 v k]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg b0 j) fun q _ => ?_
    rw [q0]
    have k0 := cj (f := f) (fun n k y => (a y).2.1 n k) q.out⁻¹ q.out
    have k := ex (f := fun y => f (q.out⁻¹ * y * q.out)) k0
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg b0 j) fun i _ => norm_Dt_pow_le_pow dk z b0 H (k i).1 (fun y => ?_) j _
    refine mem_closedBall_zero_iff.1 ((tr p Y N _ (si (f := fun y => f (q.out⁻¹ * y * q.out)) k0 i)).2 _ (k i).1 (k i).2 (IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] one_pos).toAddSubgroup Metric.isClosed_closedBall (fun i' y => mem_closedBall_zero_iff.2 ?_) y)
    by_cases e : i' = i <;> simp [e, (a _).1]
end ProPGrothendieck.IR.J2
