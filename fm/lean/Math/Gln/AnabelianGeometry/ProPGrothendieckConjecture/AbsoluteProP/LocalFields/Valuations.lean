import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.RootOfUnityCharacters

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup
section
variable {E A : Type} [Group E] [TopologicalSpace E] [CommGroup A] [MulDistribMulAction E A] {I : Subgroup E} {φ : E}
theorem d1_d {w : E → A} (a : A) (h : ∀ x ∈ I, w x = x • a / a) : Bd I φ w := ⟨1, a, ⟨.const _, by simp⟩, by simpa [tw] using h⟩
theorem d1_B (h : ∀ v w : E → A, Bd I φ v → Bd I φ w → Bd I φ (v / w)) : ∃ B : Subgroup (E → A), (∀ w, w ∈ B ↔ Bd I φ w) ∧ ∀ v ∈ B, ∀ (w : E → A) (a : A), (∀ x ∈ I, w x = v x * (x • a / a)) → w ∈ B := by
  let B := Subgroup.ofDiv {w : E → A | Bd I φ w} ⟨1, d1_d 1 (by simp)⟩ fun v a w b => div_eq_mul_inv v w ▸ h v w a b
  exact ⟨B, fun _ => .rfl, fun v m w a e => by simpa using B.mul_mem m (show w / v ∈ B from d1_d a fun x k => by simp [e x k])⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {G : Subgroup (G0 p)}
theorem norm_smul_unit_val (g : G) (y : (Qb p)ˣ) : ‖(g • y).1‖ = ‖y.1‖ := (spectralNorm_eq_of_equiv g.1 y.1).symm
theorem exists_norm_one_coboundary_on_inertia (ku : CrossedMapsAreCoboundaries) (c : IsClosed ((G ⊓ PadicInertiaSubgroup₂ p : Subgroup _) : Set (G0 p))) [((PadicInertiaSubgroup₂ p).subgroupOf G).Normal] {A : Type} [CommGroup A] [MulDistribMulAction G A] {n : ℕ} (t : ∀ a : A, a ^ p ^ n = 1) {φ : G} {w : G → A}
    (h : Bd ((PadicInertiaSubgroup₂ p).subgroupOf G) φ w) (f : A →* (Qb p)ˣ) (e : ∀ (g : G) a, f (g • a) = g • f a) : ∃ β : (Qb p)ˣ, ‖β.1‖ = 1 ∧ ∀ x ∈ (PadicInertiaSubgroup₂ p).subgroupOf G, f (w x) = x • β / β := by
  obtain ⟨v, a, z, h⟩ := h
  obtain ⟨y, hy⟩ := ku p _ c (fun g => f (v ⟨g.1, g.2.1⟩)) ⟨(z.1.comp f).comp_continuous (f := fun g : (G ⊓ PadicInertiaSubgroup₂ p : Subgroup _) => (⟨⟨g.1, g.2.1⟩, g.2.2⟩ : (PadicInertiaSubgroup₂ p).subgroupOf G)) (by fun_prop),
    fun x y => (congrArg f (z.2 ⟨x.1, x.2.1⟩ x.2.2 ⟨y.1, y.2.1⟩ y.2.2)).trans (by rw [map_mul, e]; rfl)⟩
  replace hy x (m : x ∈ (PadicInertiaSubgroup₂ p).subgroupOf G) : f (v x) = x • y / y := hy ⟨x.1, x.2, m⟩
  refine ⟨φ • y / y * f a, ?_, fun x m => ?_⟩
  · have : ‖(f a).1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n hp.out.ne_zero)).1 (by rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, t]; simp)
    rw [Units.val_mul, Units.val_div_eq_div_val, norm_mul, norm_div, norm_smul_unit_val, this, div_self (by simp), one_mul]
  · simp only [h x m, tw, map_mul, map_div, e, hy x m, hy _ (Normal.conj_mem' ‹_› x m φ), smul_div', smul_mul', mul_smul, smul_inv_smul]
    rw [div_div_div_comm, mul_div_mul_comm]
theorem d1_val {π : Qb p} (u : IsUniformizerOfFixedField (G ⊓ PadicInertiaSubgroup₂ p) π) {α z : (Qb p)ˣ} {q e : ℕ} {j : ℤ} (e0 : e ≠ 0) (h : ‖π‖ = ‖(α ^ q).1‖ ^ e) (f : ∀ x ∈ (PadicInertiaSubgroup₂ p).subgroupOf G, x • z = z) (n : ‖z.1‖ = ‖(α ^ j).1‖ ^ e) : (q : ℤ) ∣ j := by
  obtain ⟨k, hk⟩ := u.2.2.2 z z.ne_zero fun g m => congrArg Units.val (f ⟨g, m.1⟩ m.2)
  have a : ‖α.1‖ ≠ 1 := fun o => u.2.2.1.ne (by simp [h, o])
  rw [n, h, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, norm_zpow, norm_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul] at hk
  exact ⟨k, mul_right_cancel₀ (Nat.cast_ne_zero.2 e0) ((zpow_right_injective₀ (by simp) a hk).trans (by ring))⟩
theorem d1_of : L1 → L2 → InertiaUniformizerNormPower → L3 → CrossedMapsAreCoboundaries → C1 → C2 → C3 → C4 → C5 → D1 := by
  classical
  intro l1 l2 tr l3 ku c1 c2 c3 c4 c5 p hp G o A _ _ _ n U t nU oU fU φ w fb zw hw
  replace c2 := c2 p G o A n U t nU oU fU w zw
  replace c3 := c3 p G o A n U t nU oU fU
  replace c4 := c4 p G o A n U t nU oU fU φ fb
  replace c5 := c5 p G o A n U t nU oU fU
  obtain ⟨nI, cI⟩ := (l1 p).2.2.2.2 (PadicInertiaSubgroup₂ p) (by simp)
  have cG := G.isClosed_of_isOpen o
  have un := @exists_norm_one_coboundary_on_inertia p _ G ku (cG.inter cI) _ A _ _ n t φ
  have o' : IsOpen (U.map G.subtype : Set (G0 p)) := o.isOpenMap_subtype_val _ oU
  obtain ⟨π, -, uπ⟩ := l2 p G o
  obtain ⟨π', -, uπ'⟩ := l2 p _ o'
  replace tr := tr p G o _ (map_subtype_le U) o' _ _ uπ uπ'
  obtain ⟨ψ, fψ, -⟩ := l3 p _ o'
  have q0 : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have := NeZero.mk q0
  obtain ⟨α, hα⟩ := exists_units_pow_eq _ q0 (.mk0 π' uπ'.2.1)
  obtain rfl : (α ^ p ^ n).1 = π' := congrArg Units.val hα
  clear hα
  beta_reduce at c3 c5
  have val := @d1_val p _ G π uπ α
  have e1 : U.map G.subtype ⊓ PadicInertiaSubgroup₂ p = ((PadicInertiaSubgroup₂ p).subgroupOf G ⊓ U).map G.subtype := by
    rw [map_inf _ _ _ G.subtype_injective, subgroupOf_map_subtype, inf_assoc, inf_eq_right.2 (map_subtype_le U), inf_comm]
  rw [e1, inf_comm G, ← subgroupOf_map_subtype _ G, relIndex_map_map_of_injective _ _ G.subtype_injective] at tr
  rw [e1] at uπ'
  have : ((PadicInertiaSubgroup₂ p).subgroupOf G).Normal := inferInstance
  generalize (PadicInertiaSubgroup₂ p).subgroupOf G = I at *
  have : CompactSpace G := isCompact_iff_compactSpace.1 cG.isCompact
  have := U.quotient_finite_of_isOpen oU
  have := U.finiteIndex_of_finite_quotient
  have ix : (I ⊓ U).relIndex I ≠ 0 := by rw [inf_relIndex_left]; exact FiniteIndex.index_ne_zero
  have oJ : IsOpen ((I ⊓ U).subgroupOf I : Set I) := by rw [inf_subgroupOf_left]; exact oU.preimage continuous_subtype_val
  obtain ⟨a1, a2, a3, a4⟩ := c1 G A I (I ⊓ U) inf_le_left ix oJ
  obtain ⟨-, b2, b3, -⟩ := c1 G (Qb p)ˣ I (I ⊓ U) inf_le_left ix oJ
  have : Finite (I ⧸ (I ⊓ U).subgroupOf I) := index_ne_zero_iff_finite.1 ix
  have ex (x : G) : ∃ k : rootsOfUnity (p ^ n) (Qb p), x ∈ I ⊓ U → k.1 = x • α / α := by
    by_cases m : x ∈ I ⊓ U
    · refine ⟨⟨_, ?_⟩, fun _ => rfl⟩
      rw [mem_rootsOfUnity, div_pow, ← smul_pow', div_eq_one]
      exact Units.ext (uπ'.1 x ⟨x, m, rfl⟩)
    · exact ⟨1, (m · |>.elim)⟩
  choose κ hκ using ex
  have zκ (m : _ →* A) : IsCocycleOn (I ⊓ U) (m ∘ κ) := by
    refine ⟨.comp (f := fun x : (I ⊓ U : Subgroup G) => κ x) (.desc _ Subtype.val ?_ Subtype.val_injective) m, fun x a y b => ?_⟩
    · rw [show Subtype.val ∘ _ = _ from funext fun x : (I ⊓ U : Subgroup G) => hκ x x.2]
      exact ((f3_lc α).comp (· / α)).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
    · rw [(fU x a.2).2]
      refine (congrArg m (Subtype.ext ?_)).trans (m.map_mul _ _)
      rw [coe_mul, ← show x • (κ y).1 = _ from f3_mu (fU x a.2).1 (κ y).2, hκ _ (mul_mem a b), hκ _ a, hκ _ b, smul_div', mul_smul]
      simp
  obtain ⟨B, hB, mB⟩ := d1_B c4.2
  let C : (G → A) →* G → A := .mk' (co I (I ⊓ U)) fun u v => (a2 u v).1
  have k1 v (z : IsCocycleOn (I ⊓ U) v) g : C (tw g v) / C v ∈ B := by
    obtain ⟨a, e⟩ := (a1 v z).2 g
    exact mB _ ((hB _).2 (c4.1 _ g (a1 v z).1)) _ a fun x m => (congrArg (· / C v x) (e x m)).trans (mul_div_right_comm _ _ _)
  have k2 g u (h : Bd (I ⊓ U) g u) : C u ∈ B := by
    obtain ⟨v, a, z, e⟩ := h
    rw [show C u = C (tw g v / v * fun x => x • a / a) from (a2 _ _).2 e, map_mul, map_div]
    exact B.mul_mem (k1 v z g) ((hB _).2 (d1_d _ (a3 a _ rfl)))
  obtain ⟨c3, c3'⟩ := c3 ⟨ψ, map_subtype_le U ψ.2⟩ α κ fψ uπ' hκ
  obtain ⟨u, a, zu, hu⟩ := c2
  obtain ⟨m, hm⟩ := c3 u zu
  have k3 : w / C (m ∘ κ) ∈ B := mB _ (k2 _ _ hm) _ a fun x l => by
    rw [map_div]
    exact (congrArg (· / C (m ∘ κ) x) (hu x l)).trans (mul_div_right_comm _ _ _)
  let D : (rootsOfUnity (p ^ n) (Qb p) →* A) →* G → A := C.comp (.mk' (fun m => m ∘ κ) fun _ _ => rfl)
  have k4 : D m ∈ B := (closure_le (B.comap D)).2 (by
    rintro _ ⟨g, m, m', e, rfl⟩
    have := B.div_mem (k1 _ (zκ m) g) (k2 _ _ (c3' g m m' e))
    rw [map_div, div_div_div_cancel_left] at this
    exact mem_comap.2 (by rw [map_div]; exact this)) (c5 m fun f e => by
    obtain ⟨j, hj⟩ := ((f.comp m).codRestrict (rootsOfUnity (p ^ n) (Qb p)) fun ζ => by simp [mem_rootsOfUnity, ← map_pow f, t]).map_cyclic
    replace hj ζ : f (m ζ) = ζ.1 ^ j := congrArg Subtype.val (hj ζ)
    obtain ⟨γ, nγ, hγ⟩ := hw f e
    obtain ⟨β, nβ, hβ⟩ := un ((hB _).1 k3) f e
    have := Fintype.ofFinite (I ⧸ (I ⊓ U).subgroupOf I)
    obtain ⟨k, rfl⟩ := val (z := (∏ᶠ c : I ⧸ (I ⊓ U).subgroupOf I, c.out.1 • α ^ j) * β / γ) (j := j) ix tr (fun x l => by
      have r := b3 (α ^ j) _ rfl x l
      rw [← (b2 (f ∘ m ∘ κ) _).2 fun y l => by simp [hj, hκ y l, div_zpow, smul_zpow'], a4 _ f _ e] at r
      have s := hβ x l
      rw [Pi.div_apply, map_div, hγ x l, show f (C (m ∘ κ) x) = _ from r, div_eq_iff_eq_mul, div_mul_div_comm, div_eq_div_iff_mul_eq_mul] at s
      rw [smul_div', smul_mul', div_eq_div_iff_mul_eq_mul, mul_comm _ (x • β), ← s]
      ac_rfl) (by
      rw [finprod_eq_prod_of_fintype, Units.val_div_eq_div_val, Units.val_mul, norm_div, norm_mul, nβ, nγ, Units.coe_prod, norm_prod]
      simp only [norm_smul_unit_val, Finset.prod_const, div_one, mul_one, relIndex, index, Nat.card_eq_fintype_card, Finset.card_univ])
    ext ζ
    rw [MonoidHom.comp_apply, hj, zpow_mul, zpow_natCast, show ζ.1 ^ p ^ n = 1 from ζ.2]
    simp)
  exact (hB w).1 (by simpa [D] using B.mul_mem k3 k4)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
