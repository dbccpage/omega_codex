import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.RootOfUnityCharacters

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
section
variable {E A : Type} [Group E] [TopologicalSpace E] [CommGroup A] [MulDistribMulAction E A] {J : Subgroup E} {φ : E}
theorem c3_mul {v w : E → A} (h : Bd J φ v) (k : Bd J φ w) : Bd J φ (v * w) := by
  obtain ⟨s, a, ⟨c, z⟩, e⟩ := h
  obtain ⟨t, b, ⟨c', z'⟩, e'⟩ := k
  refine ⟨s * t, a * b, ⟨c.mul c', fun x hx y hy => ?_⟩, fun x hx => ?_⟩
  · simp only [Pi.mul_apply, z x hx y hy, z' x hx y hy, smul_mul']
    exact mul_mul_mul_comm ..
  · simp only [Pi.mul_apply, e x hx, e' x hx, tw, smul_mul', div_eq_mul_inv, mul_inv]
    ac_rfl
theorem c3_one : Bd J φ (1 : E → A) :=
  ⟨1, 1, ⟨IsLocallyConstant.const (1 : A), by simp⟩, by simp [tw]⟩
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem c3_dec (A : Type) [CommGroup A] [Finite A] (q : ℕ) (h : ∀ a : A, a ^ q = 1) : ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (r : ∀ i, A →* rootsOfUnity (n i) (Qb p))
    (s : ∀ i, rootsOfUnity (n i) (Qb p) →* A), (∀ i, n i ∣ q) ∧ ∀ a, ∏ i, s i (r i a) = a := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have iso : ∀ i, Nonempty (Multiplicative (ZMod (n i)) ≃* rootsOfUnity (n i) (Qb p)) := fun i => by
    have : NeZero (n i) := ⟨by have := hn i; omega⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (n i)
    exact ⟨mulEquivOfCyclicCardEq (by rw [hζ.card_rootsOfUnity]; simp)⟩
  let j := fun i => (iso i).some
  refine ⟨ι, inferInstance, n, fun i => (j i).toMonoidHom.comp ((Pi.evalMonoidHom _ i).comp e.toMonoidHom),
    fun i => e.symm.toMonoidHom.comp ((MonoidHom.mulSingle (fun i => Multiplicative (ZMod (n i))) i).comp (j i).symm.toMonoidHom), fun i => ?_, fun a => ?_⟩
  · have := congrFun (congrArg e (h (e.symm fun _ => Multiplicative.ofAdd 1))) i
    rw [map_pow, e.apply_symm_apply, map_one] at this
    have t := congrArg Multiplicative.toAdd this
    simpa [ZMod.natCast_eq_zero_iff] using t
  · apply e.injective
    simp [map_prod, Finset.univ_prod_mulSingle]
variable {G : Subgroup (G0 p)} {A : Type} [CommGroup A] [MulDistribMulAction G A] {q : ℕ} {J : Subgroup G}
theorem c3_ex (γ : (Qb p)ˣ) (h : ∀ x ∈ J, x • γ ^ q = γ ^ q) : ∃ c : G → rootsOfUnity q (Qb p), ∀ x ∈ J, (c x).1 = x • γ / γ := by
  classical
  refine ⟨fun x => if k : x ∈ J then ⟨x • γ / γ, ?_⟩ else 1, fun x hx => by simp [hx]⟩
  rw [mem_rootsOfUnity, div_pow, ← smul_pow', h x k, div_self']
theorem smul_pow_eq_of_kummer_cocycle {γ : (Qb p)ˣ} {c : G → rootsOfUnity q (Qb p)} (e : ∀ x ∈ J, (c x).1 = x • γ / γ) (x : G) (hx : x ∈ J) : x • γ ^ q = γ ^ q := by
  have := (c x).2
  rwa [mem_rootsOfUnity, e x hx, div_pow, ← smul_pow', div_eq_one] at this
theorem isCocycleOn_comp_kummer_cocycle (hJ : ∀ g ∈ J, g.1 ∈ RootsOfUnityFixer p q ∧ ∀ a : A, g • a = a) {γ : (Qb p)ˣ} {c : G → rootsOfUnity q (Qb p)} (e : ∀ x ∈ J, (c x).1 = x • γ / γ) (m : _ →* A) : IsCocycleOn J (m ∘ c) := by
  refine ⟨IsLocallyConstant.comp (f := fun x : J => c x) (IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective) m, fun x hx y hy => ?_⟩
  · have : (Subtype.val ∘ fun x : J => c x) = fun x : J => x.1.1 • γ / γ := funext fun x => e x x.2
    rw [this]
    exact ((f3_lc γ).comp_continuous (f := fun x : J => x.1.1) (by fun_prop)).div (.const _)
  · rw [(hJ x hx).2, Function.comp_apply, Function.comp_apply, Function.comp_apply, ← map_mul]
    refine congrArg m (Subtype.ext ?_)
    have k : x • (c y).1 = (c y).1 := f3_mu (hJ x hx).1 (c y).2
    rw [Subgroup.coe_mul, ← k, e x hx, e y hy, e _ (J.mul_mem hx hy), mul_smul, smul_div', mul_comm, div_mul_div_cancel]
theorem coboundary_of_rootsOfUnity_cocycle (hq : q ≠ 0) [hN : J.Normal] (hJ : ∀ g ∈ J, g.1 ∈ RootsOfUnityFixer p q ∧ ∀ a : A, g • a = a) {φ : G} (hφ : φ.1 ∈ RootsOfUnityFixer p q ∧ ∀ a : A, φ • a = a)
    (fu : ∀ u, IsFixedBySubgroup₅ (J.map G.subtype) u → ‖u‖ = 1 → ∃ v y, IsFixedBySubgroup₅ (J.map G.subtype) v ∧ IsFixedBySubgroup₅ (J.map G.subtype) y ∧ v ≠ 0 ∧ u = φ.1 v / v * y ^ q)
    {β : (Qb p)ˣ} (hβ : ‖β.1‖ = 1) {c : G → rootsOfUnity q (Qb p)} (e : ∀ x ∈ J, (c x).1 = x • β / β) (m : _ →* A) {w : G → A} (hw : ∀ x ∈ J, w x = m (c x)) : Bd J φ w := by
  obtain ⟨v, y, fv, fy, v0, k⟩ := fu (β ^ q).1 (by rintro _ ⟨x, hx, rfl⟩; exact congrArg Units.val (smul_pow_eq_of_kummer_cocycle e x hx)) (by simp [hβ])
  have y0 : y ≠ 0 := by rintro rfl; simp [hq] at k
  obtain ⟨γ, hγ⟩ := exists_units_pow_eq q hq (Units.mk0 v v0)
  obtain ⟨d, hd⟩ := c3_ex (J := J) (q := q) γ fun x hx => by rw [hγ]; exact Units.ext (fv _ ⟨x, hx, rfl⟩)
  refine ⟨m ∘ d, 1, isCocycleOn_comp_kummer_cocycle hJ hd m, fun x hx => ?_⟩
  have hx' : φ⁻¹ * x * φ ∈ J := hN.conj_mem' x hx φ
  rw [hw x hx, tw, hφ.2, smul_one, div_one, mul_one, Function.comp_apply, Function.comp_apply, ← map_div]
  refine congrArg m (Subtype.ext ?_)
  have k1 : φ • (d (φ⁻¹ * x * φ)).1 = (d (φ⁻¹ * x * φ)).1 := f3_mu hφ.1 (d _).2
  have k2 : (β / (φ • γ / γ * Units.mk0 y y0)) ^ q = 1 := by
    rw [div_pow, div_eq_one, mul_pow, div_pow, ← smul_pow', hγ]
    apply Units.ext
    rw [k, Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]; rfl
  have k3 : x • (β / (φ • γ / γ * Units.mk0 y y0)) = _ := f3_mu (hJ x hx).1 k2
  have k4 : x • Units.mk0 y y0 = Units.mk0 y y0 := Units.ext (fy _ ⟨x, hx, rfl⟩)
  rw [smul_div', smul_mul', smul_div', k4, div_eq_div_iff_div_eq_div, mul_div_mul_right_eq_div] at k3
  rw [Subgroup.coe_div, ← k1, e x hx, hd x hx, hd _ hx', k3, smul_div', smul_smul, smul_smul, div_div_div_comm]
  congr 3; group
theorem c3_of : L1 → CrossedMapsAreCoboundaries → UnitFrobeniusDecomposition → C3 := by
  intro l1 ku fu p hp G oG A _ _ _ n U hA nU oU hU φ α κ fb un hκ
  have hq : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hI := (l1 p).2.2.2.2 (PadicInertiaSubgroup₂ p) (by simp)
  have := hI.1
  have oU' : IsOpen (U.map G.subtype : Set (G0 p)) := oG.isOpenMap_subtype_val _ oU
  have eJ : U.map G.subtype ⊓ PadicInertiaSubgroup₂ p = ((PadicInertiaSubgroup₂ p).subgroupOf G ⊓ U).map G.subtype := by
    ext g; constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨h, hx⟩, rfl⟩
    · rintro ⟨x, ⟨h, hx⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h⟩
  have cl : IsClosed (((PadicInertiaSubgroup₂ p).subgroupOf G ⊓ U).map G.subtype : Set (G0 p)) := eJ ▸ (Subgroup.isClosed_of_isOpen _ oU').inter hI.2
  have nJ : ((PadicInertiaSubgroup₂ p).subgroupOf G ⊓ U).Normal := inferInstance
  have fu' := fun u => fu p _ oU' φ.1 u n fb
  have hJ := fun g (h : g ∈ (PadicInertiaSubgroup₂ p).subgroupOf G ⊓ U) => hU g h.2
  have hφ := hU φ (by obtain ⟨x, hx, e⟩ := fb.1; exact (Subtype.ext e : x = φ) ▸ hx)
  rw [eJ] at fu'
  generalize (PadicInertiaSubgroup₂ p).subgroupOf G ⊓ U = J at *
  generalize p ^ n = q at *
  refine ⟨fun u hu => ?_, fun g m m' hm => ?_⟩
  · obtain ⟨ι, _, N, r, s, hN, hs⟩ := c3_dec (p := p) A q hA
    have one : ∀ i, ∃ m : _ →* A, Bd J φ ((s i ∘ r i ∘ u) / m ∘ κ) := fun i => by
      obtain ⟨e, he⟩ := hN i
      have fx : ∀ x ∈ J, ∀ z : rootsOfUnity (N i) (Qb p), x.1 • z.1 = z.1 := fun x hx z => f3_mu (hJ x hx).1 (by rw [he, pow_mul, z.2, one_pow])
      let t : J.map G.subtype → J := fun g => ⟨⟨g.1, Subgroup.map_subtype_le _ g.2⟩, by obtain ⟨_, x, hx, rfl⟩ := g; exact hx⟩
      obtain ⟨γ, hγ⟩ := ku p _ cl (fun g => (r i (u (t g))).1) ⟨(hu.1.comp_continuous (f := t) (by fun_prop)).comp fun a => (r i a).1, fun x y => by
        have := hu.2 _ (t x).2 _ (t y).2
        rw [(hJ _ (t x).2).2] at this
        exact (congrArg (fun a => (r i a).1) this).trans (by rw [map_mul]; exact congrArg (_ * ·) (fx _ (t x).2 _).symm)⟩
      have hγ' : ∀ x ∈ J, (r i (u x)).1 = x • γ / γ := fun x hx => hγ ⟨x.1, x, hx, rfl⟩
      obtain ⟨β, rfl⟩ := exists_units_pow_eq e (by rintro rfl; simp [he] at hq) γ
      have f1 : ∀ x ∈ J, x • β ^ q = β ^ q := fun x hx => by rw [he, mul_comm, pow_mul]; exact smul_pow_eq_of_kummer_cocycle hγ' x hx
      obtain ⟨j, hj⟩ := un.2.2.2 (β ^ q).1 (Units.ne_zero _) (by rintro _ ⟨x, hx, rfl⟩; exact congrArg Units.val (f1 x hx))
      obtain ⟨c, hc⟩ := c3_ex β f1
      let m : rootsOfUnity q (Qb p) →* A := (s i).comp (((powMonoidHom e).comp (Subgroup.subtype _)).codRestrict _ fun z => by
        rw [mem_rootsOfUnity, MonoidHom.comp_apply, powMonoidHom_apply, ← pow_mul, mul_comm, ← he]; exact z.2)
      refine ⟨m.comp (zpowGroupHom j), coboundary_of_rootsOfUnity_cocycle hq hJ hφ fu' (β := β / α ^ j) ?_ (c := c / κ ^ j) (fun x hx => ?_) m fun x hx => ?_⟩
      · have a0 : ‖α.1‖ ≠ 0 := by simp
        rw [Units.val_pow_eq_pow_val, norm_pow, norm_pow, ← zpow_natCast ‖α.1‖, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_left_inj₀ (by positivity) (by positivity) hq] at hj
        rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, hj, div_self (zpow_ne_zero _ a0)]
      · rw [Pi.div_apply, Pi.pow_apply, Subgroup.coe_div, Subgroup.coe_zpow, hc x hx, hκ x hx, smul_div', smul_zpow', div_zpow, div_div_div_comm]
      · rw [Pi.div_apply, Pi.div_apply, map_div]
        refine congrArg (· / _) (congrArg (s i) (Subtype.ext ?_))
        exact (hγ' x hx).trans (by rw [smul_pow', ← div_pow, ← hc x hx]; rfl)
    choose m hm using one
    refine ⟨∏ i, m i, ?_⟩
    have : u / ⇑(∏ i, m i) ∘ κ = ∏ i, (s i ∘ r i ∘ u) / m i ∘ κ := funext fun x => by simp [Finset.prod_apply, hs]
    rw [this]
    exact Finset.prod_induction _ (Bd J φ) (fun _ _ => c3_mul) c3_one fun i _ => hm i
  · obtain ⟨c, hc⟩ := c3_ex (J := J) (q := q) (g • α) fun x hx => by
      have := smul_pow_eq_of_kummer_cocycle hκ _ (nJ.conj_mem' x hx g)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff, smul_pow'] at this
    refine coboundary_of_rootsOfUnity_cocycle hq hJ hφ fu' (β := g • α / α) ?_ (c := c / κ) (fun x hx => ?_) m' fun x hx => ?_
    · have : ‖(g • α).1‖ = ‖α.1‖ := (spectralNorm_eq_of_equiv g.1 α.1).symm
      rw [Units.val_div_eq_div_val, norm_div, this, div_self (by simp)]
    · rw [Pi.div_apply, Subgroup.coe_div, hc x hx, hκ x hx, smul_div', div_div_div_comm]
    · rw [Pi.div_apply, Pi.div_apply, map_div]
      refine congrArg (· / _) (hm _ _ ?_).symm
      rw [hc x hx, hκ _ (nJ.conj_mem' x hx g), smul_div', smul_smul, smul_smul]
      congr 2; group
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
