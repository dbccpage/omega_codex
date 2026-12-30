import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles

private theorem index_range_comp_mul_card_ker {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : Y →+ Z) :
    (g.comp f).range.index * Nat.card f.ker * Nat.card g.ker =
      Nat.card (g.comp f).ker * f.range.index * g.range.index := by
  have h1 : (g.comp f).range.index = (f.range ⊔ g.ker).index * g.range.index := by
    rw [← AddMonoidHom.map_range, AddSubgroup.index_map]
  have h2 : f.range.index = f.range.relIndex g.ker * (f.range ⊔ g.ker).index := by
    rw [← AddSubgroup.relIndex_mul_index (le_sup_left : f.range ≤ f.range ⊔ g.ker),
      AddSubgroup.relIndex_sup_left]
  have h3 : Nat.card g.ker = Nat.card (f.range ⊓ g.ker : AddSubgroup Y) * f.range.relIndex g.ker := by
    rw [← AddSubgroup.relIndex_bot_left, ← AddSubgroup.relIndex_bot_left,
      ← AddSubgroup.inf_relIndex_right f.range g.ker,
      AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le inf_le_right]
  have h4 : Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card (f.range ⊓ g.ker : AddSubgroup Y) := by
    have hle : f.ker ≤ (g.comp f).ker := by
      intro x hx
      rw [AddMonoidHom.mem_ker] at hx ⊢
      simp [hx]
    rw [← AddSubgroup.map_comap_eq, ← AddSubgroup.relIndex_ker, AddMonoidHom.comap_ker,
      ← AddSubgroup.relIndex_bot_left, ← AddSubgroup.relIndex_bot_left,
      AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le hle]
  rw [h1, h2, h3, h4]; ring

private theorem finite_torsion_of_module_finite_int (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    Finite (Submodule.torsion ℤ M) :=
  Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)

private theorem index_range_eq_natAbs_det_mul_card_ker {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (f : Module.End ℤ M)
    (f' : Module.End ℤ (M ⧸ Submodule.torsion ℤ M))
    (hf : ∀ a, f' (Submodule.Quotient.mk a) = Submodule.Quotient.mk (f a))
    (hk : ∀ a, f a = 0 → a ∈ Submodule.torsion ℤ M) :
    Nat.card f.toAddMonoidHom.ker ≠ 0 ∧
    f.toAddMonoidHom.range.index = (LinearMap.det f').natAbs * Nat.card f.toAddMonoidHom.ker := by
  have := finite_torsion_of_module_finite_int M
  have hk' : ∀ a, f a ∈ Submodule.torsion ℤ M → a ∈ Submodule.torsion ℤ M := by
    rintro a ⟨k, hk1⟩
    obtain ⟨l, hl⟩ := hk (k • a) (by
      rw [Submonoid.smul_def] at hk1 ⊢
      rw [map_smul, hk1])
    exact ⟨l * k, by rw [mul_smul, hl]⟩
  have hinj : Function.Injective f' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hf, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).2 (hk' a hx)
  have fin : ∀ S : AddSubgroup M, (∀ a ∈ S, a ∈ Submodule.torsion ℤ M) → Nat.card S ≠ 0 := by
    intro S hS
    have : Finite S := Finite.of_injective (fun a : S => (⟨a.1, hS a a.2⟩ : Submodule.torsion ℤ M))
      (fun a b h => Subtype.ext (congrArg (fun z : Submodule.torsion ℤ M => z.1) h))
    exact Nat.card_pos.ne'
  refine ⟨fin _ hk, ?_⟩
  set π : M →+ M ⧸ Submodule.torsion ℤ M := (Submodule.torsion ℤ M).mkQ.toAddMonoidHom with hπ
  have e : π.comp f.toAddMonoidHom = f'.toAddMonoidHom.comp π := by
    ext a; exact (hf a).symm
  have h1 := index_range_comp_mul_card_ker f.toAddMonoidHom π
  have h2 := index_range_comp_mul_card_ker π f'.toAddMonoidHom
  have h3 : π.range.index = 1 := by
    rw [AddMonoidHom.range_eq_top.2 (Submodule.Quotient.mk_surjective _), AddSubgroup.index_top]
  have h4 : Nat.card f'.toAddMonoidHom.ker = 1 := by
    rw [(AddMonoidHom.ker_eq_bot_iff _).2 hinj]; simp
  have h5 : Nat.card (π.comp f.toAddMonoidHom).ker ≠ 0 := by
    refine fin _ fun a ha => hk' a ?_
    exact (Submodule.Quotient.mk_eq_zero _).1 ha
  have h6 : f'.toAddMonoidHom.range.index = (LinearMap.det f').natAbs := by
    have := Submodule.natAbs_det_equiv (LinearMap.range f') (LinearEquiv.ofInjective f' hinj)
    exact this.symm
  rw [← e, h3, h4, h6] at h2
  rw [h3] at h1
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h5)
  calc _ = (π.comp f.toAddMonoidHom).range.index * Nat.card π.ker * 1 * Nat.card f.toAddMonoidHom.ker := by
        rw [mul_one] at h1; rw [← h1]; ring
    _ = _ := by rw [h2]; ring


private theorem eq_natAbs_det_mul_relIndex_range_ker {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (D N : Module.End ℤ M)
    (θ' : Module.End ℤ (M ⧸ Submodule.torsion ℤ M)) (n : ℕ) (hn : 0 < n)
    (hθ : ∀ a, θ' (Submodule.Quotient.mk a) = Submodule.Quotient.mk ((D + N) a))
    (hDN : ∀ a, D (N a) = 0) (hND : ∀ a, N (D a) = 0) (hB : ∀ a, D a = 0 → N a = (n : ℤ) • a) :
    (LinearMap.range D).toAddSubgroup.relIndex (LinearMap.ker N).toAddSubgroup *
        n ^ (2 * Module.finrank ℤ (LinearMap.ker D)) =
      (LinearMap.det θ').natAbs *
        (LinearMap.range N).toAddSubgroup.relIndex (LinearMap.ker D).toAddSubgroup := by
  have hn' : (n : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')
  obtain ⟨k0, k1⟩ := index_range_eq_natAbs_det_mul_card_ker (D + N) θ' hθ (by
    intro a ha
    rw [LinearMap.add_apply] at ha
    have h1 : N ((n : ℤ) • a) = 0 := by
      have := congrArg N ha
      rwa [map_add, hND, zero_add, map_zero, hB _ (hDN a), ← map_smul] at this
    have h2 : D ((n : ℤ) • a) = 0 := by
      have : D ((n : ℤ) • a) + N ((n : ℤ) • a) = 0 := by rw [map_smul, map_smul, ← smul_add, ha, smul_zero]
      rwa [h1, add_zero] at this
    refine ⟨⟨_, mul_mem hn' hn'⟩, ?_⟩
    rw [Submonoid.smul_def, mul_smul, ← hB _ h2, h1])
  obtain ⟨t0, t1⟩ := index_range_eq_natAbs_det_mul_card_ker (M := LinearMap.ker D) ((n : ℤ) • LinearMap.id) ((n : ℤ) • LinearMap.id)
    (fun a => rfl) (fun a ha => ⟨⟨_, hn'⟩, ha⟩)
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_quotient_eq_of_le_torsion le_rfl,
    Int.natAbs_pow, Int.natAbs_natCast] at t1
  set ν : LinearMap.ker D →+ LinearMap.ker D :=
    ((n : ℤ) • (LinearMap.id : Module.End ℤ (LinearMap.ker D))).toAddMonoidHom with hν
  have hνa : ∀ b : LinearMap.ker D, (ν b : M) = N b := fun b => (hB b b.2).symm
  set A := (LinearMap.ker N).toAddSubgroup with hA
  set B := (LinearMap.ker D).toAddSubgroup with hBB
  let ψ : M →+ A × B := (D.toAddMonoidHom.codRestrict A hND).prod (N.toAddMonoidHom.codRestrict B hDN)
  let φ : A × B →+ M := A.subtype.coprod B.subtype
  have e : φ.comp ψ = (D + N).toAddMonoidHom := by ext a; rfl
  have c := index_range_comp_mul_card_ker ψ φ
  rw [e] at c
  have c1 : Nat.card ψ.ker = Nat.card ν.ker := Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, congrArg (fun z : A × B => (z.1 : M)) x.2⟩,
        Subtype.ext ((hνa _).trans (congrArg (fun z : A × B => (z.2 : M)) x.2))⟩
      invFun := fun y => ⟨y.1.1, Prod.ext (Subtype.ext y.1.2)
        (Subtype.ext ((hνa _).symm.trans (congrArg Subtype.val y.2)))⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have c2 : Nat.card φ.ker = Nat.card ν.ker := Nat.card_congr
    { toFun := fun x => ⟨x.1.2, Subtype.ext ((hνa _).trans (by
        have h : (x.1.1 : M) + x.1.2 = 0 := x.2
        have h' : N x.1.1 = 0 := x.1.1.2
        have := congrArg N h
        rwa [map_add, h', zero_add, map_zero] at this))⟩
      invFun := fun y => ⟨(⟨-y.1.1, neg_mem
        (show N y.1.1 = 0 from (hνa _).symm.trans (congrArg Subtype.val y.2))⟩, y.1),
        neg_add_cancel (y.1.1 : M)⟩
      left_inv := fun x => Subtype.ext (Prod.ext (Subtype.ext (by
        have h : (x.1.1 : M) + x.1.2 = 0 := x.2
        exact (eq_neg_of_add_eq_zero_left h).symm)) rfl)
      right_inv := fun y => rfl }
  have c3 : φ.range = B ⊔ N.toAddMonoidHom.ker := by
    ext x
    rw [AddSubgroup.mem_sup]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨b, b.2, a, a.2, add_comm _ _⟩
    · rintro ⟨b, hb, a, ha, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), add_comm _ _⟩
  have c4 : ψ.range.index = ν.range.index * (LinearMap.range D).toAddSubgroup.relIndex A := by
    have i1 : ψ.range.map (AddMonoidHom.fst A B) = (LinearMap.range D).toAddSubgroup.addSubgroupOf A := by
      ext x
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, ha⟩
        exact ⟨_, ⟨a, rfl⟩, Subtype.ext ha⟩
    have i2 : (AddMonoidHom.fst A B).ker = (AddMonoidHom.inr A B).range := by
      ext ⟨a, b⟩
      constructor
      · rintro (rfl : a = 0)
        exact ⟨b, rfl⟩
      · rintro ⟨b', h⟩
        exact (congrArg Prod.fst h).symm
    have i3 : ψ.range.comap (AddMonoidHom.inr A B) = ν.range := by
      ext b
      constructor
      · rintro ⟨a, h⟩
        exact ⟨⟨a, congrArg (fun z : A × B => (z.1 : M)) h⟩,
          Subtype.ext ((hνa _).trans (congrArg (fun z : A × B => (z.2 : M)) h))⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, Prod.ext (Subtype.ext a.2) (Subtype.ext (hνa a).symm)⟩
    have i4 := AddSubgroup.index_map ψ.range (AddMonoidHom.fst A B)
    rw [(AddMonoidHom.range_eq_top (f := AddMonoidHom.fst A B)).2 Prod.fst_surjective, AddSubgroup.index_top, mul_one, i1] at i4
    rw [← AddSubgroup.relIndex_mul_index (le_sup_left : ψ.range ≤ ψ.range ⊔ (AddMonoidHom.fst A B).ker),
      AddSubgroup.relIndex_sup_left, ← i4, i2, ← AddSubgroup.index_comap, i3]
    rfl
  have c5 : ν.range.index = φ.range.index * (LinearMap.range N).toAddSubgroup.relIndex B := by
    have i1 : ν.range = (B.map N.toAddMonoidHom).addSubgroupOf B := by
      ext b
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, a.2, (hνa a).symm⟩
      · rintro ⟨a, ha, h⟩
        exact ⟨⟨a, ha⟩, Subtype.ext ((hνa _).trans h)⟩
    have i2 : (LinearMap.range N).toAddSubgroup = N.toAddMonoidHom.range := rfl
    rw [i1, c3, ← AddSubgroup.comap_map_eq, AddSubgroup.index_comap, i2,
      AddSubgroup.relIndex_mul_relIndex _ _ _ (AddSubgroup.map_le_range _ _)
        (by rintro _ ⟨a, rfl⟩; exact hDN a)]
    rfl
  rw [c1, c2, c4, k1, t1] at c
  rw [t1] at c5
  generalize Nat.card ν.ker = t at *
  generalize Nat.card (D + N).toAddMonoidHom.ker = k at *
  generalize φ.range.index = s at *
  rw [two_mul, pow_add]
  have hp : n ^ Module.finrank ℤ (LinearMap.ker D) ≠ 0 := pow_ne_zero _ hn.ne'
  generalize n ^ Module.finrank ℤ (LinearMap.ker D) = r at *
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_mul] at c5
    exact mul_ne_zero hp t0 c5
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero k0 t0) hs))
  zify at c c5 ⊢
  linear_combination (-(r : ℤ)) * c + (|LinearMap.det θ'| * k * t) * c5

theorem herbrand_quotient_torsion : HerbrandQuotientTorsion := by
  intro M _ _ σ N σ' n hn hσ hN hσ'
  have hp : ∀ (i : ℕ) a, (σ' ^ i) (Submodule.Quotient.mk a) = Submodule.Quotient.mk ((σ ^ i) a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih => intro a; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hσ', ih]
  refine eq_natAbs_det_mul_relIndex_range_ker (σ - 1) N _ n hn ?_ ?_ ?_ ?_
  · intro a
    simp only [hN, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, hp, hσ',
      Module.End.one_apply]
    simp only [← Submodule.mkQ_apply, map_add, map_sub, map_sum]
  · intro a
    rw [← Module.End.mul_apply, hN, mul_geom_sum, hσ, sub_self, LinearMap.zero_apply]
  · intro a
    rw [← Module.End.mul_apply, hN, geom_sum_mul, hσ, sub_self, LinearMap.zero_apply]
  · intro a ha
    have h1 : σ a = a := sub_eq_zero.1 ha
    have h2 : ∀ i : ℕ, (σ ^ i) a = a := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ, Module.End.mul_apply, h1, ih]
    simp [hN, LinearMap.sum_apply, h2]

end ProPGrothendieck.MeasureValuedCocycles
