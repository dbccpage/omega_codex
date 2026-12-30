import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
noncomputable section
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Loc.IwahoriSchwartzHecke
variable {Λ : Type} [CommRing Λ]

theorem lin_apply {X : Type} (L : (X →₀ Λ) →ₗ[Λ] Λ) (f : X →₀ Λ) : L f = ∑ᶠ x, f x * L (Finsupp.single x 1) := by
  rw [finsum_eq_sum_of_support_subset (s := f.support) _ fun x hx => by simpa using left_ne_zero_of_mul hx]
  conv_lhs => rw [← f.sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single_one]

section group
variable {G : Type} [Group G] {J J' J'' : Subgroup G}

theorem mk_eq {x y : G} : (x : G ⧸ J) = y ↔ ∃ b ∈ J, x = y * b := by
  rw [eq_comm, QuotientGroup.eq]
  exact ⟨fun h => ⟨_, h, by group⟩, by rintro ⟨b, hb, rfl⟩; simpa using hb⟩

theorem mem_orbit {g y : G} : (y : G ⧸ J') ∈ MulAction.orbit J (g : G ⧸ J') ↔ ∃ a ∈ J, ∃ b ∈ J', y = a * g * b :=
  ⟨fun ⟨a, h⟩ => ⟨a, a.2, mk_eq.1 h.symm⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, (mk_eq.2 h).symm⟩⟩

theorem hecke_single_apply₂ {g : G} (fin : (MulAction.orbit J (g : G ⧸ J')).Finite) (x y : G) :
    hk Λ J J' g (Finsupp.single (x : G ⧸ J) 1) y = if ∃ a ∈ J, ∃ b ∈ J', y = x * (a * g * b) then 1 else 0 := by
  rw [hecke_single₂, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.sum_apply']
  have e : ∀ z : G ⧸ J', x • z = y ↔ z = ((x⁻¹ * y : G) : G ⧸ J') := fun z => smul_eq_iff_eq_inv_smul x
  simp only [Finsupp.single_apply, e, Finset.sum_ite_eq', Set.Finite.mem_toFinset, mem_orbit, inv_mul_eq_iff_eq_mul]

theorem hecke_comp_hecke {g g' : G} (f1 : (MulAction.orbit J (g : G ⧸ J')).Finite) (f2 : (MulAction.orbit J' (g' : G ⧸ J'')).Finite)
    (f3 : (MulAction.orbit J ((g * g' : G) : G ⧸ J'')).Finite) (h1 : ∀ b ∈ J', ∃ a ∈ J, ∃ c ∈ J'', g * b * g' = a * (g * g') * c)
    (h2 : ∀ a ∈ J, ∀ b ∈ J', ∀ c ∈ J'', g * g' = a * g * b * g' * c → g⁻¹ * a * g ∈ J') :
    hk Λ J' J'' g' ∘ₗ hk Λ J J' g = hk Λ J J'' (g * g') := by
  ext x z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
  refine (lin_apply (Finsupp.lapply (z : G ⧸ J'') ∘ₗ hk Λ J' J'' g') (hk Λ J J' g (Finsupp.single (x : G ⧸ J) 1))).trans ?_
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply]
  rw [hecke_single_apply₂ f3]
  split_ifs with h
  · obtain ⟨a, ha, c, hc, rfl⟩ := h
    rw [finsum_eq_single _ ((x * a * g : G) : G ⧸ J')]
    · rw [hecke_single_apply₂ f1, hecke_single_apply₂ f2, if_pos ⟨a, ha, 1, one_mem _, by group⟩, if_pos ⟨1, one_mem _, c, hc, by group⟩, one_mul]
    · intro y hy
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      rw [hecke_single_apply₂ f1, hecke_single_apply₂ f2, ite_zero_mul_ite_zero, if_neg]
      rintro ⟨⟨a', ha', b, hb, rfl⟩, b', hb', c', hc', e⟩
      have := h2 _ (mul_mem (inv_mem ha) ha') _ (mul_mem hb hb') _ (mul_mem hc' (inv_mem hc))
        (calc g * g' = a⁻¹ * x⁻¹ * (x * (a * (g * g') * c)) * c⁻¹ := by group
          _ = _ := by rw [e]; group)
      exact hy (mk_eq.2 ⟨_, mul_mem this hb, by group⟩)
  · refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hecke_single_apply₂ f1, hecke_single_apply₂ f2, ite_zero_mul_ite_zero, if_neg]
    rintro ⟨⟨a', ha', b, hb, rfl⟩, b', hb', c', hc', rfl⟩
    obtain ⟨a, ha, c, hc, e⟩ := h1 _ (mul_mem hb hb')
    refine h ⟨_, mul_mem ha' ha, _, mul_mem hc hc', ?_⟩
    calc _ = x * a' * (g * (b * b') * g') * c' := by group
      _ = _ := by rw [e]; group
end group

variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {U U' : Subgroup Fˣ} {g n n' : GL ι F}

theorem diag_val (t : ι → Fˣ) : (diag t).val = Matrix.diagonal fun i => (t i : F) := rfl
theorem perm_val (w : Equiv.Perm ι) (i j : ι) : (perm w : GL ι F).val i j = if i = w j then 1 else 0 := rfl

theorem mul_diag_apply (t : ι → Fˣ) (g : GL ι F) (i j : ι) : (g * diag t).val i j = g.val i j * t j := by
  rw [Units.val_mul, diag_val, Matrix.mul_diagonal]

theorem conj_apply (t : ι → Fˣ) (g : GL ι F) (i j : ι) : (diag t * g * (diag t)⁻¹).val i j = (t i : F) / t j * g.val i j := by
  rw [← map_inv, mul_diag_apply, Units.val_mul, diag_val, Matrix.diagonal_mul, Pi.inv_apply, Units.val_inv_eq_inv_val]; ring

theorem perm_conj_apply (w : Equiv.Perm ι) (g : GL ι F) (i j : ι) :
    ((perm w)⁻¹ * g * perm w : GL ι F).val i j = g.val (w i) (w j) := by
  rw [← map_inv]
  simp only [Units.val_mul, Matrix.mul_apply, perm_val, Equiv.Perm.eq_inv_iff_eq]
  simp

theorem diag_mul_perm (t : ι → Fˣ) (w : Equiv.Perm ι) : diag t * perm w = perm w * diag (t ∘ w) := by
  ext i j
  simp only [Units.val_mul, diag_val, Matrix.diagonal_mul, Matrix.mul_diagonal, perm_val]
  split_ifs with h <;> simp [h]

theorem perm_mul_diag (t : ι → Fˣ) (w : Equiv.Perm ι) : perm w * diag t = diag (t ∘ w.symm) * perm w := by
  rw [diag_mul_perm]; simp [Function.comp_assoc]

theorem tri_diag {A B : Matrix ι ι F} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (i : ι) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i]
  intro j hj
  rcases hj.lt_or_gt with h | h
  · rw [hA h, zero_mul]
  · rw [hB h, mul_zero]

theorem unip_tri (hn : n ∈ unip ι F) : n.val.BlockTriangular id := fun i j h => hn.1 i j h

theorem unip_one : (1 : GL ι F) ∈ unip ι F := ⟨fun _ _ h => Matrix.one_apply_ne h.ne', fun i => Matrix.one_apply_eq i⟩

theorem unip_mul (hn : n ∈ unip ι F) (hn' : n' ∈ unip ι F) : n * n' ∈ unip ι F :=
  ⟨fun _ _ h => (unip_tri hn).mul (unip_tri hn') h, fun i => by
    rw [Units.val_mul, tri_diag (unip_tri hn) (unip_tri hn'), hn.2, hn'.2, one_mul]⟩

theorem unip_inv (hn : n ∈ unip ι F) : n⁻¹ ∈ unip ι F := by
  have h : n⁻¹.val.BlockTriangular id := by
    let _ := n.invertible
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular (unip_tri hn)
  refine ⟨fun _ _ hij => h hij, fun i => ?_⟩
  have := tri_diag (unip_tri hn) h i
  rwa [Units.mul_inv, hn.2, one_mul, Matrix.one_apply_eq, eq_comm] at this

theorem unip_conj (t : ι → Fˣ) (hn : n ∈ unip ι F) : diag t * n * (diag t)⁻¹ ∈ unip ι F :=
  ⟨fun i j h => by rw [conj_apply, hn.1 i j h, mul_zero], fun i => by rw [conj_apply, hn.2]; simp⟩

theorem unip_conj' (t : ι → Fˣ) (hn : n ∈ unip ι F) : (diag t)⁻¹ * n * diag t ∈ unip ι F := by
  simpa using unip_conj t⁻¹ hn

theorem unipotent_mem_iwahori (hn : n ∈ unip ι F) (h : ∀ i j, i < j → ‖n.val i j‖ ≤ 1) : n ∈ iwahoriSubgroupWithDiagonal ι U := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j hij => by simp [hn.1 i j hij], fun i => ⟨1, one_mem _, hn.2 i⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij
  · simp [hn.2]
  · simp [hn.1 i j hij]

theorem diag_mem_iwahori_of_isTame (hU : IsTame U) {t : ι → Fˣ} (h : ∀ i, t i ∈ U) : diag t ∈ iwahoriSubgroupWithDiagonal ι U := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j hij => by simp [diag_val, hij.ne'], fun i => ⟨_, h i, by simp [diag_val]⟩⟩
  by_cases e : i = j <;> simp [diag_val, e, hU.norm_eq _ (h _)]

theorem exists_mul_diag (hU : IsTame U) (U' : Subgroup Fˣ) (hg : g ∈ iwahoriSubgroupWithDiagonal ι U) :
    ∃ c ∈ iwahoriSubgroupWithDiagonal ι U', ∃ t : ι → Fˣ, (∀ i, t i ∈ U) ∧ (∀ i, c.val i i = 1) ∧ g = c * diag t := by
  obtain ⟨h1, h2, h3⟩ := (mem_iwahori_iff₇ hU).1 hg
  choose t ht e using h3
  have hn : ∀ i j, ‖(g * diag t⁻¹).val i j‖ = ‖g.val i j‖ := fun i j => by
    rw [mul_diag_apply, norm_mul, Pi.inv_apply, hU.norm_eq _ (inv_mem (ht j)), mul_one]
  have hd : ∀ i, (g * diag t⁻¹).val i i = 1 := fun i => by rw [mul_diag_apply, e]; simp
  exact ⟨g * diag t⁻¹, Subgroup.subset_closure ⟨fun i j => (hn i j).trans_le (h1 i j), fun i j h => (hn i j).trans_lt (h2 i j h),
    fun i => ⟨1, one_mem _, hd i⟩⟩, t, ht, hd, by simp⟩

theorem conj_mem_iff (hU : IsTame U) (hU' : IsTame U') (w : Equiv.Perm ι) (h : g ∈ iwahoriSubgroupWithDiagonal ι U) (h' : (perm w)⁻¹ * g * perm w ∈ iwahoriSubgroupWithDiagonal ι U) :
    (perm w)⁻¹ * g * perm w ∈ iwahoriSubgroupWithDiagonal ι U' ↔ g ∈ iwahoriSubgroupWithDiagonal ι U' := by
  rw [mem_iwahori_iff₇ hU] at h h'
  rw [mem_iwahori_iff₇ hU', mem_iwahori_iff₇ hU']
  refine ⟨fun k => ⟨h.1, h.2.1, fun i => ?_⟩, fun k => ⟨h'.1, h'.2.1, fun i => ?_⟩⟩
  · simpa only [perm_conj_apply, Equiv.apply_symm_apply] using k.2.2 (w.symm i)
  · rw [perm_conj_apply]; exact k.2.2 _

theorem fin (hU : IsTame U) (hU' : IsTame U') (x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U') : (MulAction.orbit (iwahoriSubgroupWithDiagonal ι U) x).Finite :=
  finite_orbit hU' (iwahori_le_maxCompact hU) le_rfl x

theorem iwahori_mono (h : U' ≤ U) : iwahoriSubgroupWithDiagonal ι U' ≤ iwahoriSubgroupWithDiagonal ι U :=
  Subgroup.closure_mono fun _ k => ⟨k.1, k.2.1, fun i => let ⟨u, hu, e⟩ := k.2.2 i; ⟨u, h hu, e⟩⟩

theorem hecke_perm_comp_hecke_one (hU : IsTame U) (hU' : IsTame U') (h : U' ≤ U ∨ U ≤ U') (w : Equiv.Perm ι) :
    hk Λ (iwahoriSubgroupWithDiagonal ι U') (iwahoriSubgroupWithDiagonal ι U') (perm w) ∘ₗ hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U') 1 = hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U') (perm w) := by
  rw [hecke_comp_hecke (fin hU hU' _) (fin hU' hU' _) (fin hU hU' _), one_mul]
  · intro b hb
    obtain ⟨c, hc, t, ht, -, rfl⟩ := exists_mul_diag hU' U hb
    exact ⟨c, hc, diag (t ∘ w), diag_mem_iwahori_of_isTame hU' fun i => ht _, by simp only [one_mul, mul_assoc, diag_mul_perm]⟩
  · intro a ha b hb c hc e
    rw [inv_one, one_mul, mul_one]
    rcases h with h | h
    · have k : (perm w)⁻¹ * (a * b) * perm w ∈ iwahoriSubgroupWithDiagonal ι U' := by
        have : (perm w)⁻¹ * (a * b) * perm w = (perm w)⁻¹ * (a * 1 * b * perm w * c) * c⁻¹ := by group
        rw [this, ← e]; simpa using hc
      exact (mul_mem_cancel_right hb).1 ((conj_mem_iff hU hU' w (mul_mem ha (iwahori_mono h hb)) (iwahori_mono h k)).1 k)
    · exact iwahori_mono h ha

theorem hecke_one_comp_hecke_perm (hU : IsTame U) (hU' : IsTame U') (h : U' ≤ U ∨ U ≤ U') (w : Equiv.Perm ι) :
    hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U') 1 ∘ₗ hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U) (perm w) = hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U') (perm w) := by
  rw [hecke_comp_hecke (fin hU hU _) (fin hU hU' _) (fin hU hU' _), mul_one]
  · intro b hb
    obtain ⟨c, hc, t, ht, -, e⟩ := exists_mul_diag hU U' (inv_mem hb)
    refine ⟨diag (t⁻¹ ∘ w.symm), diag_mem_iwahori_of_isTame hU fun i => U.inv_mem (ht _), c⁻¹, inv_mem hc, ?_⟩
    rw [mul_one, mul_one, ← perm_mul_diag, inv_eq_iff_eq_inv.1 e, map_inv]; group
  · intro a ha b hb c hc e
    have k : (perm w)⁻¹ * a * perm w = c⁻¹ * b⁻¹ :=
      calc _ = (perm w)⁻¹ * (a * perm w * b * 1 * c) * c⁻¹ * b⁻¹ := by group
        _ = _ := by rw [← e]; group
    rcases h with h | h
    · rw [k]; exact mul_mem (inv_mem (iwahori_mono h hc)) (inv_mem hb)
    · refine (conj_mem_iff hU' hU w (iwahori_mono h ha) ?_).2 ha
      rw [k]; exact mul_mem (inv_mem hc) (inv_mem (iwahori_mono h hb))
end ArtinAllFields.Loc.IwahoriSchwartzHecke
