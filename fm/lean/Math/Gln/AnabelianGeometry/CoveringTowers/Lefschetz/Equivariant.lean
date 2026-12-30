import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Homology

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Lefschetz

variable {E K V : Type} [Group E] [TopologicalSpace E] [Field K] [AddCommGroup V] [Module K V]
  [TopologicalSpace V] {W : Subgroup E} {χ : W →* K} {D N : Subgroup E} {f : E → V} {x : E}

variable (χ D f) in
structure IsEquivariant : Prop where
  continuousOn : ContinuousOn f D
  map_mul : ∀ x ∈ D, ∀ y ∈ D, f (x * y) = f x + f y
  map_conj : ∀ w : W, ∀ x ∈ D, f (w * x * (w : E)⁻¹) = χ w • f x

omit [TopologicalSpace E] in
theorem conj_mem_map_ker (w : W) (hx : x ∈ χ.ker.map W.subtype) :
    w * x * (w : E)⁻¹ ∈ χ.ker.map W.subtype := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact ⟨_, χ.normal_ker.conj_mem x hx w, rfl⟩

namespace IsEquivariant

theorem mono (h : IsEquivariant χ D f) (hN : N ≤ D) : IsEquivariant χ N f :=
  ⟨h.continuousOn.mono hN, fun x hx y hy => h.map_mul x (hN hx) y (hN hy),
    fun w x hx => h.map_conj w x (hN hx)⟩

theorem map_pow (h : IsEquivariant χ D f) (hx : x ∈ D) (n : ℕ) : f (x ^ n) = (n : K) • f x := by
  induction n with
  | zero => simpa using h.map_mul 1 D.one_mem 1 D.one_mem
  | succ n ih => rw [pow_succ, h.map_mul _ (pow_mem hx n) _ hx, ih, Nat.cast_succ, add_smul, one_smul]

theorem map_commutator (h : IsEquivariant χ D f) (w : W) (hx : x ∈ D) (hw : w * x * (w : E)⁻¹ ∈ D) :
    f (w * x * (w : E)⁻¹ * x⁻¹) = (χ w - 1) • f x := by
  rw [sub_smul, one_smul, eq_sub_iff_add_eq, ← h.map_mul _ (mul_mem hw (inv_mem hx)) _ hx,
    inv_mul_cancel_right, h.map_conj w x hx]

variable [IsTopologicalGroup E] [ContinuousConstSMul K V]

theorem exists_extension_of_derived (h : IsEquivariant χ (derived W 1) f) (hχ : χ ≠ 1) :
    ∃ c : E → V, IsEquivariant χ (χ.ker.map W.subtype) c ∧ ∀ x ∈ derived W 1, c x = f x := by
  obtain ⟨t, ht⟩ : ∃ t, χ t ≠ 1 := DFunLike.ne_iff.1 hχ
  have hconj (w : W) {x} (hx : x ∈ derived W 1) : w * x * (w : E)⁻¹ ∈ derived W 1 :=
    conj_mem_derived (fun y hy => (w * ⟨y, hy⟩ * w⁻¹).2) hx
  let c (x : E) := (χ t - 1)⁻¹ • f (t * x * (t : E)⁻¹ * x⁻¹)
  have hc (x y : W) : c (x * y) = c x + χ x • c y := by
    have hy := commutator_mem_derived t.2 y.2
    simp only [c]
    rw [smul_comm (χ x), ← smul_add, ← h.map_conj x _ hy,
      ← h.map_mul _ (commutator_mem_derived t.2 x.2) _ (hconj x hy)]
    simp [mul_assoc]
  refine ⟨c, ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · exact (h.continuousOn.comp (f := fun x => t * x * (t : E)⁻¹ * x⁻¹) (by fun_prop)
      fun x hx => commutator_mem_derived t.2 (Subgroup.map_subtype_le _ hx)).const_smul _
  · rintro _ ⟨x, hx : χ x = 1, rfl⟩ _ ⟨y, -, rfl⟩
    simpa [hx] using hc x y
  · rintro w _ ⟨x, hx, rfl⟩
    have := hc (w * x * w⁻¹) w
    rw [χ.normal_ker.conj_mem x hx w, add_comm] at this
    simpa [hc w x] using this.symm
  · simp only [c]
    rw [h.map_commutator t hx (hconj t hx), inv_smul_smul₀ (sub_ne_zero.2 ht)]

end IsEquivariant

theorem exists_isEquivariant_of_eigenvector [IsTopologicalGroup E] {p : ℕ} [Fact p.Prime] [N.Normal]
    {χ : W →* PadicAlgCl p} (hN : IsOpenIn N (χ.ker.map W.subtype))
    (hm : N.relIndex (χ.ker.map W.subtype) ≠ 0) {f : firstCohomology p N}
    (hf : ∀ w : W, firstCohomologyMap p N w f = χ w • f) :
    ∃ F : E → PadicAlgCl p, IsEquivariant χ (χ.ker.map W.subtype) F ∧ ∀ n : N, F n = f.1 n := by
  obtain ⟨f, rfl⟩ := firstCohomology.exists_restrict_eq hN hm (f := f) <| by
    rintro _ ⟨w, hw : χ w = 1, rfl⟩
    exact (hf w).trans (by rw [hw, one_smul])
  obtain ⟨F, hF⟩ : ∃ F : E → PadicAlgCl p, ∀ x, f.1 x = F x.1 :=
    ⟨_, fun x => (Subtype.val_injective.extend_apply f.1 0 x).symm⟩
  have hpow {x} (hx : x ∈ χ.ker.map W.subtype) (n : ℕ) : F (x ^ n) = n • F x := by
    simpa only [hF, Subgroup.coe_pow] using firstCohomology.apply_pow f ⟨x, hx⟩ n
  refine ⟨F, ⟨continuousOn_iff_continuous_domRestrict.2 (f.2.1.congr hF), fun x hx y hy => ?_,
    fun w x hx => nsmul_right_injective hm ?_⟩, fun n => (hF ⟨n, hN.le n.2⟩).symm⟩
  · simpa only [hF, Subgroup.coe_mul] using f.2.2 ⟨x, hx⟩ ⟨y, hy⟩
  · beta_reduce
    rw [smul_comm, ← hpow hx, ← hpow (conj_mem_map_ker w hx), conj_pow]
    simpa [firstCohomologyMap_apply, firstCohomology.restrict_apply, hF] using
      congr(($(hf w)).1 ⟨_, N.pow_relIndex_mem hx⟩)

end MainClauses.AnabelianReciprocity.Tower.Lefschetz
