import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.ProcyclicSubgroups.TorsionModuleLattice
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.ProPNormalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.LocalSymbols

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.F
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G]

theorem apply_mul_mem_closure_zpowers (c : Multiplicative ℤ_[p] →ₜ* G) (t u : ℤ_[p]) : c (ofAdd (u * t)) ∈ (zpowers (c (ofAdd t))).topologicalClosure := by
  refine (PadicInt.denseRange_natCast (p := p)).induction_on u ((isClosed_topologicalClosure _).preimage (f := fun u : ℤ_[p] => c (ofAdd (u * t))) (by fun_prop)) fun n => ?_
  rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  exact le_topologicalClosure _ (pow_mem (mem_zpowers _) n)

theorem exists_padic_powers_range_eq_closure_zpowers {x : G} (h : ∀ V : OpenNormalSubgroup G, ∃ k, x ^ p ^ k ∈ V) :
    ∃ c : Multiplicative ℤ_[p] →ₜ* G, c (ofAdd 1) = x ∧ ∀ y, y ∈ (zpowers x).topologicalClosure ↔ ∃ t, c (ofAdd t) = y := by
  have hd : Dense (Subgroup.closure {ofAdd (1 : ℤ_[p])} : Set (Multiplicative ℤ_[p])) := by
    refine Dense.mono (s₁ := Set.range fun n : ℕ => ofAdd (n : ℤ_[p])) ?_ (PadicInt.denseRange_natCast (p := p))
    rintro _ ⟨n, rfl⟩
    have h2 := (Subgroup.closure {ofAdd (1 : ℤ_[p])}).pow_mem (Subgroup.subset_closure (Set.mem_singleton _)) n
    rwa [← ofAdd_nsmul, nsmul_one] at h2
  have H (V : OpenNormalSubgroup G) : ∃ t : Multiplicative ℤ_[p] →* G ⧸ V.toSubgroup, IsLocallyConstant t ∧ t (ofAdd 1) = QuotientGroup.mk' V.toSubgroup x := by
    have : DiscreteTopology (G ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
    have := CuspidalExtension.finite_quotient_openNormalSubgroup V
    obtain ⟨_, k⟩ := h V
    obtain ⟨c, hc⟩ := exists_padicHom_apply_one_of_pow_prime_pow_eq_one (p := p) (QuotientGroup.mk' V.toSubgroup x) _ ((map_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 k))
    exact ⟨c.toMonoidHom, (IsLocallyConstant.iff_continuous _).2 c.continuous_toFun, hc⟩
  choose t h0 h1 using H
  obtain ⟨f, hf⟩ := CuspidalExtension.exists_lift_of_maps_to_finite_quotients hd t h0 (by rintro _ rfl; exact ⟨x, h1⟩)
  have e : f (ofAdd 1) = x := CuspidalExtension.eq_of_forall_openNormal_quotient_eq fun V => by rw [hf, h1]
  refine ⟨f, e, fun y => ⟨fun k => topologicalClosure_minimal _ (t := f.toMonoidHom.range) (zpowers_le.2 ⟨_, e⟩) (isCompact_range f.continuous_toFun).isClosed k, ?_⟩⟩
  rintro ⟨t, rfl⟩
  simpa [e] using apply_mul_mem_closure_zpowers f 1 t

theorem procyclic_of_chain_closure_zpowers {P : Subgroup G} (cP : IsClosed (P : Set G)) (hP : isProPSubgroup p P)
    (h : ∀ x ∈ P, ∀ y ∈ P, y ∈ (zpowers x).topologicalClosure ∨ x ∈ (zpowers y).topologicalClosure) : ∃ g, P = (zpowers g).topologicalClosure := by
  have l : ∀ g ∈ P, (zpowers g).topologicalClosure ≤ P := fun g k => topologicalClosure_minimal _ (zpowers_le.2 k) cP
  by_cases d : ∀ g ∈ P, ∃ r ∈ P, r ^ p = g
  · refine ⟨1, le_antisymm (fun x k => ?_) (l 1 (one_mem _))⟩
    have a : ∀ n, ∃ r ∈ P, r ^ p ^ n = x := fun n => by
      induction n with
      | zero => exact ⟨x, k, by simp⟩
      | succ n ih =>
        obtain ⟨r, a, rfl⟩ := ih
        obtain ⟨s, b, rfl⟩ := d r a
        exact ⟨s, b, by rw [pow_succ', pow_mul]⟩
    have : x = 1 := CuspidalExtension.eq_of_forall_openNormal_quotient_eq fun V => by
      have := CuspidalExtension.finite_quotient_openNormalSubgroup V
      let q := QuotientGroup.mk' V.toSubgroup
      have g : IsPGroup p (P.map q) := by
        rintro ⟨_, g, hg, rfl⟩
        obtain ⟨n, hn⟩ := hP g hg V
        exact ⟨n, Subtype.ext ((map_pow q g _).symm.trans ((QuotientGroup.eq_one_iff _).2 hn))⟩
      obtain ⟨n, hn⟩ := g.exists_card_eq
      obtain ⟨r, b, rfl⟩ := a n
      have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, r, b, rfl⟩ : P.map q)))
      rw [hn] at this
      exact (map_pow q _ _).trans this
    rw [this]; exact one_mem _
  push Not at d
  obtain ⟨g, k, d⟩ := d
  refine ⟨g, le_antisymm (fun y m => (h g k y m).elim id fun e => ?_) (l g k)⟩
  obtain ⟨c, rfl, hc⟩ := exists_padic_powers_range_eq_closure_zpowers (hP y m)
  obtain ⟨t, rfl⟩ := (hc g).1 e
  by_cases u : IsUnit t
  · simpa using apply_mul_mem_closure_zpowers c t u.unit⁻¹.1
  obtain ⟨s, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd t).1 (PadicInt.not_isUnit_iff.1 u)
  exact (d _ (l _ m ((hc _).2 ⟨s, rfl⟩)) (by simpa using ofAdd_pow_prime_pow_eq_ofAdd_mul c s 1)).elim

omit [Pf G] in
theorem padicInt_hom_apply_ofAdd (l : G →* Multiplicative ℤ_[p]) (cl : Continuous l) (c : Multiplicative ℤ_[p] →ₜ* G) (t : ℤ_[p]) : l (c (ofAdd t)) = ofAdd ((l (c (ofAdd 1))).toAdd * t) := by
  simpa using map_apply_ofAdd_eq_conj_of_one c (ContinuousMonoidHom.id _) l cl (l (c (ofAdd 1))).toAdd 1 (by simp) t

theorem procyclic_of_commute_of_isProPSubgroup (p2 : p ≠ 2) (χ : G →* ℤ_[p]ˣ) (cχ : Continuous χ) (T : Tr p χ.ker) (Z : ∀ c : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* G, ¬ Function.Injective c)
    (c : Multiplicative ℤ_[p] →ₜ* G) (P : Subgroup G) (c1 : c ≠ 1) (cP : IsClosed (P : Set G)) (hc : ∀ g ∈ P, ∀ t, Commute g (c t)) (hP : isProPSubgroup p P) :
    ∃ g, P = (zpowers g).topologicalClosure := by
  obtain ⟨f, cf, hf⟩ := B.exists_continuous_log_injective_on_principal_units p2
  let l := f.comp χ
  have cl : Continuous l := cf.comp cχ
  have lχ : ∀ x, (∀ V : OpenNormalSubgroup G, ∃ k, x ^ p ^ k ∈ V) → l x = 1 → χ x = 1 := fun x h e => by
    refine hf _ ?_ e
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {g | ‖(χ g : ℤ_[p]) - 1‖ < 1})
      (isOpen_lt (((Units.continuous_val.comp cχ).sub continuous_const).norm) continuous_const) (by simp)
    obtain ⟨k, hk⟩ := h V
    have r : ∀ a : ℤ_[p], ‖a - 1‖ < 1 ↔ PadicInt.toZMod a = 1 := fun a => by
      rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    have := (r _).1 (hV hk)
    rw [map_pow, Units.val_pow_eq_pow_val, map_pow, ZMod.pow_card_pow] at this
    exact (r _).2 this
  have A : ∀ a b : Multiplicative ℤ_[p] →ₜ* G, (∀ s t, Commute (a s) (b t)) → a ≠ 1 → l (a (ofAdd 1)) = 1 → l (b (ofAdd 1)) = 1 := fun a b m a1 e => by
    have la : ∀ s, l (a s) = 1 := fun s => by simpa [e] using padicInt_hom_apply_ofAdd l cl a s.toAdd
    have i := (normalisersSmall_holds p G p2 χ cχ T a a1 fun t => lχ _ (isProPSubgroup_range a _ ⟨t, rfl⟩) (la t)).1
    by_contra n
    refine Z ⟨(a.toMonoidHom.noncommCoprod b.toMonoidHom m).comp (MulEquiv.prodMultiplicative ℤ_[p] ℤ_[p]).toMonoidHom,
      show Continuous fun x : Multiplicative (ℤ_[p] × ℤ_[p]) => a (ofAdd x.toAdd.1) * b (ofAdd x.toAdd.2) by fun_prop⟩ ((injective_iff_map_eq_one _).2 fun x k => ?_)
    change a (ofAdd x.toAdd.1) * b (ofAdd x.toAdd.2) = 1 at k
    have := congrArg l k
    rw [map_mul, la, one_mul, padicInt_hom_apply_ofAdd l cl, map_one l, ofAdd_eq_one, mul_eq_zero] at this
    have t := this.resolve_left n
    rw [t, ofAdd_zero, map_one, mul_one, ← map_one a] at k
    exact toAdd.injective (Prod.ext (congrArg toAdd (i k)) t)
  have cm : ∀ g ∈ P, ∀ b : Multiplicative ℤ_[p] →ₜ* G, b (ofAdd 1) = g → ∀ s t, Commute (b s) (c t) := fun g k b e s t =>
    commute_of_mem_closure_zpowers (hc g k t) (by simpa [e] using apply_mul_mem_closure_zpowers b 1 s.toAdd)
  refine procyclic_of_chain_closure_zpowers cP hP fun x hx y hy => ?_
  by_cases e : l (c (ofAdd 1)) = 1
  · let Q := (P.subtype.noncommCoprod c.toMonoidHom fun g t => hc g g.2 t).range
    have hQ : isProPSubgroup p Q := by
      rintro _ ⟨⟨g, t⟩, rfl⟩ V
      obtain ⟨i, hi⟩ := hP g g.2 V
      obtain ⟨j, hj⟩ := isProPSubgroup_range c _ ⟨t, rfl⟩ V
      refine ⟨i + j, ((hc g g.2 t).mul_pow _).symm ▸ mul_mem ?_ ?_⟩
      · rw [pow_add, pow_mul]; exact pow_mem hi _
      · rw [add_comm, pow_add, pow_mul]; exact pow_mem hj _
    have hW : Q ≤ χ.ker := fun z k => lχ z (hQ z k) (by
      obtain ⟨⟨g, t⟩, rfl⟩ := k
      obtain ⟨b, e', -⟩ := exists_padic_powers_range_eq_closure_zpowers (hP g g.2)
      change l (g * c (ofAdd t.toAdd)) = 1
      rw [map_mul, padicInt_hom_apply_ofAdd l cl, e, ← e', A c b (fun s t => (cm g g.2 b e' t s).symm) c1 e]
      simp)
    have PQ : P ≤ Q := fun g k => ⟨(⟨g, k⟩, 1), by simp⟩
    obtain ⟨t, ht⟩ : ∃ t, c t ≠ 1 := by_contra fun n => c1 (ContinuousMonoidHom.ext fun t => by_contra fun m => n ⟨t, m⟩)
    exact mem_closure_zpowers_or_mem_closure_zpowers T hQ hW (PQ hx) (PQ hy) (.inl (commute_trans_of_isProPSubgroup T hQ hW ⟨(1, t), by simp⟩ ht (PQ hx) (PQ hy) (hc x hx t).symm (hc y hy t).symm))
  have i : ∀ g ∈ P, l g = 1 → g = 1 := fun g k o => by
    obtain ⟨b, e', -⟩ := exists_padic_powers_range_eq_closure_zpowers (hP g k)
    by_contra n
    exact e (A b c (cm g k b e') (fun z => n (by rw [← e', z]; rfl)) (e' ▸ o))
  have j : ∀ x ∈ P, ∀ y ∈ P, (l x).toAdd ∣ (l y).toAdd → y ∈ (zpowers x).topologicalClosure := fun x hx y hy ⟨u, hu⟩ => by
    obtain ⟨b, e', hb⟩ := exists_padic_powers_range_eq_closure_zpowers (hP x hx)
    have m := (hb _).2 ⟨u, rfl⟩
    refine (mul_inv_eq_one.1 (i _ (mul_mem hy (inv_mem (topologicalClosure_minimal _ (zpowers_le.2 hx) cP m))) ?_)).symm ▸ m
    rw [map_mul, map_inv, padicInt_hom_apply_ofAdd l cl, e', ← hu, ofAdd_toAdd, mul_inv_cancel]
  exact (ValuationRing.dvd_total _ _).imp (j x hx y hy) (j y hy x hx)

theorem commutingProPIsProcyclic_of (hF : ProPGrothendieck.RestrictedRamification.ClosedFieldProperties ∧ ProPGrothendieck.RestrictedRamification.LocalPowersAndCharacters ∧ ProPGrothendieck.RestrictedRamification.ReciprocityAllExponents ∧ ProPGrothendieck.RestrictedRamification.IdealsRepresentElements ∧ ProPGrothendieck.RestrictedRamification.CyclotomicKernelTransfer ∧ ProPGrothendieck.RestrictedRamification.B.KummerRootsAndCocycles) (z2 : ProPGrothendieck.RestrictedRamification.F.Z2) : ProPGrothendieck.RestrictedRamification.F.CommutingProPIsProcyclic := by
  intro p m _ K M N _ _ _ _ _ _ _ _ _ _ p2 pm m0 cs ls c P c1 cP h
  have : Pf (M ≃ₐ[K] M) := {}
  obtain ⟨χ, cχ, k⟩ := (hF.1 p m K M N p2 pm m0 cs).1
  exact procyclic_of_commute_of_isProPSubgroup p2 χ cχ (k ▸ hF.2.2.2.2.1 p m K M N p2 pm m0 cs) (z2 p m K M N p2 pm m0 cs ls) c P c1 cP (fun g k => (h g k).1) fun g k => (h g k).2
end ProPGrothendieck.RestrictedRamification.F
