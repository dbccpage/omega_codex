import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.GroupStatement

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {Φ M : Type} [Group Φ] [TopologicalSpace Φ] [AddCommGroup M] [TopologicalSpace M]

theorem d2_out (W : Subgroup Φ) (y : Φ) : ∃ w ∈ W, (y : Φ ⧸ W).out = y * w := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W y
  exact ⟨w, w.2, hw⟩

omit [TopologicalSpace Φ] [TopologicalSpace M] in
theorem d2_cor (W : Subgroup Φ) [Fintype (Φ ⧸ W)] (β : Φ → M) (r : Φ)
    (h : ∀ y : Φ, ∀ w ∈ W, β ((y * w)⁻¹ * r * (y * w)) = β (y⁻¹ * r * y)) :
    cor ⊤ W β r = ∑ q : Φ ⧸ W, β (q.out⁻¹ * r * q.out) := by
  unfold cor
  rw [← finsum_eq_sum_of_fintype]
  let e : (⊤ : Subgroup Φ) ⧸ W.subgroupOf ⊤ → Φ ⧸ W := fun q => ((q.out : Φ) : Φ ⧸ W)
  refine finsum_eq_of_bijective e ⟨fun q q' hq => ?_, fun q => ?_⟩ fun q => ?_
  · rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (QuotientGroup.eq (s := W).1 hq)
  · refine ⟨((⟨q.out, Subgroup.mem_top _⟩ : (⊤ : Subgroup Φ)) : _ ⧸ W.subgroupOf ⊤), ?_⟩
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (W.subgroupOf ⊤) ⟨q.out, Subgroup.mem_top _⟩
    show ((Quotient.out _ : (⊤ : Subgroup Φ)) : Φ ⧸ W) = q
    rw [hw]
    conv_rhs => rw [← q.out_eq']
    exact (QuotientGroup.eq.2 (by simpa using Subgroup.mem_subgroupOf.1 w.2)).symm
  · obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W (q.out : Φ)
    show _ = β ((Quotient.out ((q.out : Φ) : Φ ⧸ W))⁻¹ * r * Quotient.out ((q.out : Φ) : Φ ⧸ W))
    rw [hw, h _ _ w.2]

theorem d2_tr (W : Subgroup Φ) [Fintype (Φ ⧸ W)] (χ : Φ → M) (hχ : IsContinuousHomOn W χ) {g : ℕ} (x : ProPSurfaceGroupDuality.Gen g 0 → Φ)
    (hx : ∀ y : Φ, y⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * y ∈ W) : ∑ q : Φ ⧸ W, χ (q.out⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q.out) = 0 := by
  have mem : ∀ (y : Φ) (q : Φ ⧸ W), (y • q).out⁻¹ * y * q.out ∈ W := fun y q => by
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  let t : Φ →* Multiplicative M := MonoidHom.mk'
    (fun y => Multiplicative.ofAdd (∑ q : Φ ⧸ W, χ ((y • q).out⁻¹ * y * q.out))) fun y z => by
      rw [← ofAdd_add, ← Equiv.sum_comp (MulAction.toPerm z) fun q : Φ ⧸ W => χ ((y • q).out⁻¹ * y * q.out),
        ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
      rw [MulAction.toPerm_apply, ← hχ.2 _ (mem y _) _ (mem z q), mul_smul]
      congr 1
      group
  have h1 : ∑ q : Φ ⧸ W, χ ((ProPSurfaceGroupDuality.surfaceRelator₄ x • q).out⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q.out) = 0 := as_hom_rel x t
  rw [← h1]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : ProPSurfaceGroupDuality.surfaceRelator₄ x • q = q := by
    conv_lhs => rw [← q.out_eq']
    conv_rhs => rw [← q.out_eq']
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    exact (QuotientGroup.eq.2 (by simpa [mul_assoc] using hx q.out)).symm
  rw [this]

theorem d2_van [IsTopologicalGroup Φ] [T2Space M] (R : Subgroup Φ) (r : Φ)
    (hR : (Subgroup.normalClosure {r}).topologicalClosure = R) (β : Φ → M) (hβ : Inv R ⊤ β) (h0 : β r = 0) :
    ∀ y ∈ R, β y = 0 := by
  have hn : R.Normal := hR ▸ Subgroup.is_normal_topologicalClosure _
  have hc : IsClosed (R : Set Φ) := hR ▸ Subgroup.isClosed_topologicalClosure _
  let K : Subgroup Φ :=
    { carrier := {y | y ∈ R ∧ β y = 0}
      one_mem' := ⟨R.one_mem, isContinuousHomOn_map_one hβ.1⟩
      mul_mem' := fun {a b} ha hb => ⟨R.mul_mem ha.1 hb.1, by rw [hβ.1.2 _ ha.1 _ hb.1, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun {a} ha => ⟨R.inv_mem ha.1, by rw [isContinuousHomOn_map_inv hβ.1 ha.1, ha.2, neg_zero]⟩ }
  have : K.Normal := ⟨fun a ha y => ⟨hn.conj_mem _ ha.1 y, by rw [hβ.2 y (Subgroup.mem_top _) _ ha.1, ha.2]⟩⟩
  have hK : IsClosed (K : Set Φ) := hβ.1.1.preimage_isClosed_of_isClosed hc isClosed_singleton
  have hr : r ∈ R := hR ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
  have : R ≤ K := hR ▸ Subgroup.topologicalClosure_minimal _
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ⟨hr, h0⟩)) hK
  exact fun y hy => (this hy).2

omit [TopologicalSpace Φ] in
theorem d2_z {R : Type} [CommRing R] (z l l' : Φ → R) (hl : ∀ a b : Φ, l (a * b) = l a + l b)
    (hl' : ∀ a b : Φ, l' (a * b) = l' a + l' b) (hz : ∀ a b : Φ, z (a * b) = z a + z b + l a * l' b) {g : ℕ}
    (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) : z (ProPSurfaceGroupDuality.surfaceRelator₄ x) =
      ∑ i : Fin g, (l (x (ProPSurfaceGroupDuality.ga i)) * l' (x (ProPSurfaceGroupDuality.gb i)) - l (x (ProPSurfaceGroupDuality.gb i)) * l' (x (ProPSurfaceGroupDuality.ga i))) := by
  have l1 : l 1 = 0 := by have := hl 1 1; rw [mul_one] at this; linear_combination -this
  have l1' : l' 1 = 0 := by have := hl' 1 1; rw [mul_one] at this; linear_combination -this
  have z1 : z 1 = 0 := by have := hz 1 1; rw [mul_one, l1] at this; linear_combination -this
  have li : ∀ a, l a⁻¹ = -l a := fun a => by
    have := hl a a⁻¹; rw [mul_inv_cancel, l1] at this; linear_combination -this
  have li' : ∀ a, l' a⁻¹ = -l' a := fun a => by
    have := hl' a a⁻¹; rw [mul_inv_cancel, l1'] at this; linear_combination -this
  have zi : ∀ a, z a⁻¹ = -z a + l a * l' a := fun a => by
    have := hz a a⁻¹; rw [mul_inv_cancel, z1, li'] at this; linear_combination -this
  have key : ∀ (n : ℕ) (a b : Fin n → Φ), z (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod =
      ∑ i, (l (a i) * l' (b i) - l (b i) * l' (a i)) := by
    intro n
    induction n with
    | zero => intro a b; simp [z1]
    | succ n ih =>
      intro a b
      rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, hz, ih]
      simp only [hz, hl, li, li', zi]
      ring
  unfold ProPSurfaceGroupDuality.surfaceRelator₄
  rw [List.ofFn_zero, List.prod_nil, mul_one]
  exact key g _ _

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
