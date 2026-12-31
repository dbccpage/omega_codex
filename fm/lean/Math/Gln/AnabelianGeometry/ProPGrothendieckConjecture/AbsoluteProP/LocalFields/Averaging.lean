import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.CharacterExtensionCore

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime]
theorem o2_kill {E A : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group A] {H : Subgroup E} (c : IsCompact (H : Set E)) (f : H →* A) (l : IsLocallyConstant f) (t : ∀ x, ∃ n, f x ^ p ^ n = 1)
    (x : H) (h : x.1 ∈ ProPResidual₃ p H) : f x = 1 := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 c
  obtain ⟨v, a, b⟩ := h
  obtain rfl : v = x := Subtype.ext b
  have : Finite f.range := l.range_finite
  have g : IsPGroup p f.range := by
    rintro ⟨_, y, rfl⟩
    exact (t y).imp fun n e => Subtype.ext e
  exact Subgroup.mem_sInf.1 a f.ker ⟨inferInstance, l.isOpen_fiber 1, (Subgroup.index_ker f).symm ▸ g.exists_card_eq⟩
omit hp in
theorem o2_le {E : Type} [Group E] [TopologicalSpace E] (H : Subgroup E) : ProPResidual₃ p H ≤ H := Subgroup.map_subtype_le _
theorem proPResidual_le_cyclotomicCharacterKernel (bu : BU) {H : Subgroup (G0 p)} (c : IsClosed (H : Set (G0 p))) (h : H ≤ RootsOfUnityFixer p p) : ProPResidual₃ p H ≤ CyclotomicCharacterKernel p := by
  obtain ⟨-, cO, -, id, -⟩ := bu p _ H c
  refine le_iInf fun n => ?_
  induction n with
  | zero => exact fun g _ => (mem_fixingSubgroup_iff _).2 fun z e => by rw [show z = 1 by simpa using e]; exact map_one g
  | succ n ih =>
    refine fun g m => (mem_fixingSubgroup_iff _).2 fun z e => ?_
    lift z to (Qb p)ˣ using IsUnit.of_pow_eq_one e (pow_ne_zero _ hp.out.ne_zero)
    have e : (z ^ p) ^ p ^ n = 1 := Units.ext (by rw [← pow_mul, ← pow_succ']; exact e)
    have t : ∀ x : ProPResidual₃ p H, (x.1 • z / z) ^ p = 1 := fun x => by rw [div_pow, ← smul_pow', f3_mu (ih x.2) e, div_self']
    let f : ProPResidual₃ p H →* (Qb p)ˣ := MonoidHom.mk' (fun x => x.1 • z / z) fun x y => by
      rw [← f3_mu (h (o2_le H x.2)) (t y), smul_div', Subgroup.coe_mul, mul_smul, div_mul_div_cancel']
    exact congrArg Units.val (div_eq_one.1 (o2_kill cO.isCompact f (((f3_lc z).comp_continuous continuous_subtype_val).div (.const _)) (fun x => ⟨1, (pow_one p).symm ▸ t x⟩) ⟨g, m⟩ (id.symm ▸ m)))
theorem isOpen_rootsOfUnityFixer (n : ℕ) (hn : n ≠ 0) : IsOpen (RootsOfUnityFixer p n : Set (G0 p)) := by
  classical
  have : (RootsOfUnityFixer p n : Set (G0 p)) = ⋂ z ∈ (Polynomial.nthRoots n (1 : Qb p)).toFinset, (MulAction.stabilizer (G0 p) z : Set (G0 p)) := by
    ext g; simp [RootsOfUnityFixer, mem_fixingSubgroup_iff, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
  exact this ▸ isOpen_biInter_finset fun z _ => stabilizer_isOpen_of_isIntegral z
theorem o2_idx (tm : TM) {U H : Subgroup (G0 p)} (hU : IsOpen (U : Set (G0 p))) (h : H ≤ ProPResidual₃ p U) (c : IsClosed (H : Set (G0 p))) (C : Subgroup H) [C.Normal] (o : IsOpen (C : Set H)) (w : (WildInertia₂ p).subgroupOf H ≤ C) : ¬ p ∣ C.index := by
  intro d
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  have := C.quotient_finite_of_isOpen o
  have := QuotientGroup.discreteTopology o
  obtain ⟨x, e⟩ := exists_prime_orderOf_dvd_card' p d
  have l : IsLocallyConstant (QuotientGroup.mk' C) := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  let K := ((Subgroup.zpowers x).comap (QuotientGroup.mk' C)).map H.subtype
  have le : K ≤ H := Subgroup.map_subtype_le _
  have := tm p U hU K (le.trans h) ((((isClosed_discrete (Subgroup.zpowers x : Set (H ⧸ C))).preimage l.continuous).isCompact.image continuous_subtype_val).isClosed) _ ((QuotientGroup.mk' C).comp (Subgroup.inclusion le))
    (l.comp_continuous (continuous_subtype_val.subtype_mk _)) (by
      rintro ⟨_, y, ⟨k, a⟩, rfl⟩
      refine ⟨1, ?_⟩
      change QuotientGroup.mk' C y ^ _ = 1
      rw [← a, pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, orderOf_dvd_iff_pow_eq_one.1 e.dvd, one_zpow]) fun y m => (QuotientGroup.eq_one_iff _).2 (w m)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective C x
  have : QuotientGroup.mk' C y = 1 := DFunLike.congr_fun this ⟨y.1, y, Subgroup.mem_zpowers _, rfl⟩
  rw [this, orderOf_one] at e
  exact hp.out.one_lt.ne e
theorem o2_avg {W X : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [CompactSpace W] [CommGroup X] (N : Subgroup W) [N.Normal] (ix : ∀ (C : Subgroup W) [C.Normal], IsOpen (C : Set W) → N ≤ C → ¬ p ∣ C.index)
    (ac : W → X →* X) (η : W → X) (l : IsLocallyConstant η) (co : ∀ g h, η (g * h) = η h * ac h (η g)) (hN : ∀ g ∈ N, η g = 1) (n : ℕ) (t : ∀ g, η g ^ p ^ n = 1) :
    ∃ ψ ∈ Subgroup.closure (Set.range η), ∀ h, η h * ac h ψ = ψ := by
  let S : Subgroup W := { carrier := {g | η g = 1}
                          one_mem' := hN 1 N.one_mem
                          mul_mem' := fun {a b} (u : η a = 1) (v : η b = 1) => show η _ = 1 by rw [co, u, v, map_one, mul_one]
                          inv_mem' := fun {a} (u : η a = 1) => by simpa [u, hN 1 N.one_mem] using (co a a⁻¹).symm }
  have oS : IsOpen (S : Set W) := l.isOpen_fiber 1
  have := S.quotient_finite_of_isOpen oS
  have := S.finiteIndex_of_finite_quotient
  have i := ix S.normalCore (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (S.normalCore_isClosed (S.isClosed_of_isOpen oS))) (Subgroup.normal_le_normalCore.2 hN)
  have := Fintype.ofFinite (W ⧸ S.normalCore)
  obtain ⟨m, hm⟩ : ∃ m, ∀ x : X, x ^ p ^ n = 1 → (x ^ S.normalCore.index) ^ m = x := by
    obtain ⟨m, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime (Nat.Coprime.pow_right (n + 1) ((hp.out.coprime_iff_not_dvd.2 i).symm)) (Nat.one_lt_pow n.succ_ne_zero hp.out.one_lt)
    exact ⟨m, fun x h => by rw [← pow_mul, pow_eq_pow_mod _ (show x ^ p ^ (n + 1) = 1 by rw [pow_succ, pow_mul, h, one_pow]), e.2, pow_one]⟩
  refine ⟨(∏ c : W ⧸ S.normalCore, η c.out) ^ m, pow_mem (prod_mem fun c _ => Subgroup.subset_closure (Set.mem_range_self _)) m, fun h => ?_⟩
  rw [← hm _ (t h), map_pow, ← mul_pow, map_prod, Subgroup.index, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  congr 1
  refine Fintype.prod_equiv (Equiv.mulRight (h : W ⧸ S.normalCore)) _ _ fun c => ?_
  have : (c * h).out * (c.out * h)⁻¹ ∈ S := S.normalCore_le ((QuotientGroup.eq_one_iff _).1 (by simp))
  have e := co ((c * h).out * (c.out * h)⁻¹) (c.out * h)
  rw [inv_mul_cancel_right, show η ((c * h).out * (c.out * h)⁻¹) = 1 from this, map_one, mul_one] at e
  exact (co _ _).symm.trans e.symm
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
