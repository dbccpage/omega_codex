import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup Finset
theorem padicInt_sq_eq_one_of_pow_prime_pow_eq_one {l : ℕ} [Fact l.Prime] (n : ℕ) : ∀ {u : ℤ_[l]}, u ^ l ^ n = 1 → u ^ 2 = 1 := by
  induction n with
  | zero => intro u h; rw [pow_zero, pow_one] at h; rw [h, one_pow]
  | succ n ih =>
    intro u h
    rw [pow_succ', pow_mul] at h
    replace h := (pow_right_comm u 2 l).trans (ih h)
    by_contra n
    obtain rfl | o := (Fact.out : l.Prime).eq_two_or_odd'
    · have := congrArg (PadicInt.toZModPow 2) ((sq_eq_one_iff.1 h).resolve_left n)
      rw [map_pow, map_neg, map_one] at this
      revert this
      generalize PadicInt.toZModPow 2 u = z
      revert z
      decide
    generalize u ^ 2 = v at h n
    obtain ⟨b, hb⟩ : (l : ℤ_[l]) ∣ v - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, ← ZMod.pow_card (PadicInt.toZMod v), ← map_pow, h, sub_self]
    have d := odd_sq_dvd_geom_sum₂_sub (1 : ℤ_[l]) b o
    rw [← hb, add_sub_cancel] at d
    simp only [one_pow, mul_one] at d
    rw [(mul_eq_zero.1 ((geom_sum_mul v l).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 n), zero_sub, dvd_neg, sq] at d
    exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left PadicInt.prime_p.ne_zero).1 (d.trans (mul_one _).symm.dvd)))
theorem valuation_map_eq_one_of_comap₂ {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (d : Ω →+* Ω) {a : Ω} (h : (W.comap d).valuation a = 1) : W.valuation (d a) = 1 := by
  have a0 : a ≠ 0 := by rintro rfl; simp at h
  have m : d a⁻¹ ∈ W := ((W.comap d).valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
  rw [map_inv₀, ← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using a0))] at m
  exact le_antisymm ((W.valuation_le_one_iff _).2 (((W.comap d).valuation_le_one_iff _).1 h.le)) m
section
variable {l : ℕ} {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
theorem iterateFixesPowerRoots_sq_iff (y : Ω ≃ₐ[F] Ω) (a : Ω) : IterateFixesPowerRoots l ⇑(y ^ 2) a ↔ IterateFixesPowerRoots l y a := by
  refine ⟨fun ⟨m, m0, h⟩ => ⟨2 * m, by omega, fun n b e => ?_⟩, fun ⟨m, m0, h⟩ => ⟨m, m0, fun n b e => ?_⟩⟩
  · rw [Function.iterate_mul, ← AlgEquiv.coe_pow y 2]
    exact h n b e
  · rw [AlgEquiv.coe_pow y 2, ← Function.iterate_mul, mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed (h n b e) 2
variable [IsGalois F Ω]
theorem isClosed_setOf_algEquiv_apply_eq (z : Ω) : IsClosed {g : Ω ≃ₐ[F] Ω | g z = z} := (MulAction.stabilizer (Ω ≃ₐ[F] Ω) z).isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral z)
theorem exists_pow_prime_pow_apply_eq_of_isProLElement {y : Ω ≃ₐ[F] Ω} (h : IsProLElement₂ l y) (z : Ω) : ∃ n, (y ^ l ^ n) z = z := by
  obtain ⟨V, hV⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one (G := Ω ≃ₐ[F] Ω) ⟨isClosed_setOf_algEquiv_apply_eq z, stabilizer_isOpen_of_isIntegral z⟩ rfl
  exact (h V).imp fun _ o => hV o
omit [IsGalois F Ω] in
theorem isProLElement_sq {y : Ω ≃ₐ[F] Ω} (h : IsProLElement₂ l y) : IsProLElement₂ l (y ^ 2) := fun V => (h V).imp fun _ o => pow_right_comm y _ 2 ▸ pow_mem o 2
theorem iterateFixesPowerRoots_apply_of_conj_mem {y d : Ω ≃ₐ[F] Ω} (h : d⁻¹ * y * d⁻¹⁻¹ ∈ (zpowers y).topologicalClosure) {a : Ω} (o : IterateFixesPowerRoots l y a) : IterateFixesPowerRoots l y (d a) := by
  obtain ⟨m, m0, o⟩ := o
  refine ⟨m, m0, fun n b e => ?_⟩
  obtain ⟨b, rfl⟩ := d.surjective b
  replace o : y ^ m ∈ MulAction.stabilizer (Ω ≃ₐ[F] Ω) b := (congrFun (AlgEquiv.coe_pow y m) b).trans (o n b (d.injective ((map_pow d _ _).trans e)))
  have : ((d⁻¹ * y * d⁻¹⁻¹) ^ m) b = b := closure_minimal (t := (· ^ m) ⁻¹' {g : Ω ≃ₐ[F] Ω | g b = b}) (by
    rintro _ ⟨k, rfl⟩
    show (y ^ k) ^ m ∈ MulAction.stabilizer (Ω ≃ₐ[F] Ω) b
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact zpow_mem o k) ((isClosed_setOf_algEquiv_apply_eq b).preimage (continuous_pow m)) h
  rw [conj_pow, inv_inv] at this
  rw [← AlgEquiv.coe_pow]
  exact d.symm_apply_eq.1 this
variable [Fact l.Prime]
theorem fo_of_pr {y : Ω ≃ₐ[F] Ω} (h : IsProLElement₂ l y) : HasFiniteOrbits y := fun a =>
  let ⟨n, o⟩ := exists_pow_prime_pow_apply_eq_of_isProLElement h a
  ⟨l ^ n, pow_pos (Fact.out : l.Prime).pos n, AlgEquiv.coe_pow y _ ▸ o⟩
variable [CharZero Ω] [IsAlgClosed Ω]
omit [IsGalois F Ω] in
theorem cy_of_cyclotomicCharacter_eq_one {g : Ω ≃ₐ[F] Ω} (h : (cyclotomicCharacter Ω l).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[F] Ω) Ω) g = 1) : FixesPowerRootsOfUnity l g := fun n z e => by
  have := cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (Ω ≃ₐ[F] Ω) Ω g) z e
  rwa [show cyclotomicCharacter Ω l _ = 1 from h, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 e, pow_one] at this
theorem fixesPowerRootsOfUnity_of_mem_commutator_closure (D : Subgroup (Ω ≃ₐ[F] Ω)) {g} (h : g ∈ ⁅D, D⁆.topologicalClosure) : FixesPowerRootsOfUnity l g := fun n z e =>
  closure_minimal (t := MulAction.stabilizer (Ω ≃ₐ[F] Ω) z) (commutator_le.2 fun a _ b _ => cy_of_cyclotomicCharacter_eq_one (by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]) n z e) (isClosed_setOf_algEquiv_apply_eq z) h
theorem exists_moved_resolvent {x : Ω ≃ₐ[F] Ω} (p : IsProLElement₂ l x) (c : FixesPowerRootsOfUnity l x) {z : Ω} (h : x z ≠ z) : ∃ (a : Ω) (n : ℕ), x a ≠ a ∧ x (a ^ l ^ n) = a ^ l ^ n ∧
    ∀ g : Ω ≃ₐ[F] Ω, FixesPowerRootsOfUnity l g → Commute g x → g z = z → g a = a := by
  obtain ⟨n, o⟩ := exists_pow_prime_pow_apply_eq_of_isProLElement p z
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ n)
  let a : ℕ → Ω := fun s => ∑ r ∈ range (l ^ n), (ζ ^ s) ^ r * (x ^ r) z
  have z1 : ∀ s, (ζ ^ s) ^ l ^ n = 1 := fun s => by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have e : ∀ s, ζ ^ s * x (a s) = a s := fun s => by
    have := (sum_range_succ' (fun r => (ζ ^ s) ^ r * (x ^ r) z) (l ^ n)).symm.trans (sum_range_succ _ _)
    rw [z1, o, pow_zero, pow_zero, AlgEquiv.one_apply, add_left_inj] at this
    rw [map_sum, mul_sum]
    refine Eq.trans (sum_congr rfl fun r _ => ?_) this
    rw [map_mul, map_pow, c n _ (z1 s), pow_succ', pow_succ', AlgEquiv.mul_apply, mul_assoc]
  have t : ∑ s ∈ range (l ^ n), a s = (l ^ n : ℕ) * z := by
    rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 (NeZero.pos _)) fun r m r0 => ?_]
    · simp
    · simp only [pow_right_comm ζ _ r]
      rw [← sum_mul, (mul_eq_zero.1 ((geom_sum_mul _ _).trans (sub_eq_zero.2 (z1 r)))).resolve_right (sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt r0 (mem_range.1 m))), zero_mul]
  obtain ⟨s, hs⟩ : ∃ s, x (a s) ≠ a s := by
    by_contra! q
    refine h (mul_left_cancel₀ (NeZero.ne ((l ^ n : ℕ) : Ω)) ?_)
    rw [← t, ← map_natCast x, ← map_mul, ← t, map_sum]
    exact sum_congr rfl fun s _ => q s
  refine ⟨a s, n, hs, ?_, fun g cg cm gz => ?_⟩
  · conv_rhs => rw [← e s, mul_pow, z1, one_mul, ← map_pow]
  · rw [map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, cg n _ (z1 s), ← AlgEquiv.mul_apply, (cm.pow_right r).eq, AlgEquiv.mul_apply, gz]
end
theorem eq_zero_of_diagonally_dominant_padic {l j : ℕ} [Fact l.Prime] {M : Fin j → Fin j → ℚ_[l]} (d : ∀ i, 1 < ‖M i i‖) (o : ∀ i k, k ≠ i → ‖M i k‖ ≤ 1) {c : Fin j → ℚ_[l]} (h : ∀ i, ∑ k, c k * M i k = 0) (k : Fin j) :
    c k = 0 := by
  obtain ⟨i, -, m⟩ := exists_max_image univ (fun i => ‖c i‖) ⟨k, mem_univ k⟩
  by_contra n
  have e := h i
  rw [← add_sum_erase _ _ (mem_univ i), add_eq_zero_iff_eq_neg] at e
  have : ‖c i * M i i‖ ≤ ‖c i‖ := by
    rw [e, norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun r q => (norm_mul _ _).trans_le
      ((mul_le_of_le_one_right (norm_nonneg _) (o i r (ne_of_mem_erase q))).trans (m r (mem_univ r)))
  rw [norm_mul] at this
  exact this.not_gt (lt_mul_of_one_lt_right ((norm_pos_iff.2 n).trans_le (m k (mem_univ k))) (d i))
def unitsHomOfAdditive {Ω E : Type} [Field Ω] [AddCommGroup E] {f : Ω → E} (h : ∀ a b, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b) : Ωˣ →* Multiplicative E :=
  .mk' (fun u => .ofAdd (f u)) fun a b => h a b a.ne_zero b.ne_zero
theorem auxiliary_property_of (_ : RootFixingSubgroupProperties) (kf : KummerCharacterExists₂) (_ : CharactersAreKummer) (cp : CommutingPairRelation) (ss : ClosedProLSubgroupStatement) (rg : MultiplicativeFamilyIdentity) (ev : RigidUnitSubgroupStatement) (ch : RootFixingUnitsAwayFromPrime) (hr : RootFixingNearOne) : FrameValuationStatement := by
  intro l _ F Ω _ _ _ _ _ j D S y fr
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  obtain ⟨f, K⟩ := kf l F Ω
  obtain ⟨sD, sC, sc, sp⟩ := fr.sub
  have cS : ∀ g ∈ S, FixesPowerRootsOfUnity l g := fun g o => fixesPowerRootsOfUnity_of_mem_commutator_closure D (sC o)
  obtain ⟨g, gS, h, hS, s, s0, s1, dt⟩ := ss l F Ω f K S sc (fun g o => ⟨(sp g o).1, cS g o⟩) fr.nab
  have f1 : ∀ g : Ω ≃ₐ[F] Ω, FixesPowerRootsOfUnity l g → f g 1 = 0 := fun g c => by simpa using K.mul g 1 1 c one_ne_zero one_ne_zero
  have fn : ∀ g : Ω ≃ₐ[F] Ω, FixesPowerRootsOfUnity l g → f g (-1) = 0 := fun g c => by simpa [f1 g c] using (K.mul g (-1) (-1) c (by simp) (by simp)).symm
  have cx : ∀ i, FixesPowerRootsOfUnity l ⇑(y i ^ 2) := fun i => by
    obtain ⟨a, ha⟩ : ∃ a, f g a ≠ 0 := by
      by_contra! q
      simp [q] at dt
    obtain ⟨n, o⟩ := exists_pow_prime_pow_apply_eq_of_isProLElement (fr.mem i).2.1 a
    have e := K.cj g g (MulSemiringAction.toRingAut (Ω ≃ₐ[F] Ω) Ω (y i ^ l ^ n)) a (cS g gS) fun x => (DFunLike.congr_fun (((sp g gS).2 i).pow_right (l ^ n)).eq x).symm
    rw [show MulSemiringAction.toRingAut (Ω ≃ₐ[F] Ω) Ω (y i ^ l ^ n) a = a from o, right_eq_mul₀ ha, map_pow, map_pow, Units.val_pow_eq_pow_val] at e
    refine cy_of_cyclotomicCharacter_eq_one (Units.ext ?_)
    rw [map_pow, Units.val_pow_eq_pow_val]
    exact padicInt_sq_eq_one_of_pow_prime_pow_eq_one n (Subtype.ext e)
  have hH : ∀ i a, IterateFixesPowerRoots l (y i) a ↔ f (y i ^ 2) a = 0 := fun i a => (iterateFixesPowerRoots_sq_iff _ _).symm.trans (K.ker _ a (cx i)).symm
  let φ := fun i => unitsHomOfAdditive (fun a b => K.mul (y i ^ 2) a b (cx i))
  refine ⟨cx, cS, ?_, ?_⟩
  · have : ∀ k, ∃ a, 1 < ‖f (y k ^ 2) a‖ ∧ ∀ i, k ≠ i → ‖f (y i ^ 2) a‖ ≤ 1 := fun k => by
      have n := fr.ind k 2 two_pos
      rw [← show _ = (Subgroup.closure (y '' {k}ᶜ)).topologicalClosure from InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_topologicalClosure _⟩, IntermediateField.mem_fixingSubgroup_iff] at n
      push Not at n
      obtain ⟨z, m, n⟩ := n
      obtain ⟨a, r, a1, a2, a3⟩ := exists_moved_resolvent (isProLElement_sq (fr.mem k).2.1) (cx k) n
      refine ⟨a, not_le.1 fun o => a1 ((K.fix _ a r (cx k) a2).2 o), fun i o => ?_⟩
      have := a3 _ (cx i) (((fr.mem i).2.2.1 k).pow_pow 2 2) (m ⟨_, pow_mem (le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_image_of_mem y (show i ∈ ({k}ᶜ : Set _) from o.symm)))) 2⟩)
      exact (K.fix _ a 0 (cx i) (by simpa using this)).1 this
    choose t t1 t2 using this
    have t0 : ∀ k, t k ≠ 0 := fun k o => by
      have := t1 k
      rw [o, (K.ker _ _ (cx k)).2 ⟨1, one_pos, fun n b e => by simp [eq_zero_of_pow_eq_zero e]⟩, norm_zero] at this
      exact this.not_gt one_pos
    refine ⟨t, t0, fun c o => funext fun k => Int.cast_eq_zero.1 (eq_zero_of_diagonally_dominant_padic (M := fun i k => f (y i ^ 2) (t k)) t1 (fun i k => t2 k i) (c := fun k => c k) (fun i => ?_) k)⟩
    have := congrArg Multiplicative.toAdd (map_prod (φ i) (fun k => Units.mk0 _ (t0 k) ^ c k) univ)
    simp only [map_zpow, toAdd_prod, toAdd_zpow, zsmul_eq_mul] at this
    refine this.symm.trans (Eq.trans ?_ ((hH i _).1 (o i)))
    exact congrArg (f _) (by simp)
  have mH : ∀ u : Ωˣ, u ∈ ⨅ i, (φ i).ker ↔ ∀ i, f (y i ^ 2) u = 0 := fun u => mem_iInf
  obtain ⟨W, w⟩ := ev Ω (⨅ i, (φ i).ker) ((mH _).2 fun i => fn _ (cx i)) (fun a o => (mH _).2 fun i => by
    simpa [sq a, K.mul _ _ _ (cx i) a.ne_zero a.ne_zero] using (mH _).1 o i) fun a b n e => by
      rw [mH] at n
      push Not at n
      obtain ⟨i, n⟩ := n
      have := rg Ω ℚ_[l] {g : Ω ≃ₐ[F] Ω // FixesPowerRootsOfUnity l g ∧ Commute (y i ^ 2) g} (fun g => f g) ⟨_, cx i, .refl _⟩ ⟨g, cS g gS, ((sp g gS).2 i).symm.pow_left 2⟩ ⟨h, cS h hS, ((sp h hS).2 i).symm.pow_left 2⟩
        s a (fun g a b => K.mul _ a b g.2.1) (fun g => fn _ g.2.1) (fun g a => cp l F Ω f K _ _ a (cx i) g.2.1 g.2.2) s0 s1 dt a.ne_zero n
      rw [← eq_sub_of_add_eq' e] at this
      exact this.imp (fun o => (mH _).2 fun k => o ⟨_, cx k, ((fr.mem i).2.2.1 k).pow_pow 2 2⟩) fun o => mem_iInf.2 fun k =>
        (map_div _ _ _).trans (div_eq_one.2 (congrArg Multiplicative.ofAdd (o ⟨_, cx k, ((fr.mem i).2.2.1 k).pow_pow 2 2⟩)))
  replace w : IsGreatestUnitValuation W fun a => ∀ i, IterateFixesPowerRoots l (y i) a := by
    refine ⟨fun a o i => ?_, fun V q => w.2 fun a o => ⟨.mk0 a (by rintro rfl; simp at o), (mH _).2 fun i => (hH i a).1 (q a o i), rfl⟩⟩
    obtain ⟨u, m, rfl⟩ := w.1 a o
    exact (hH i _).2 ((mH _).1 m i)
  have w2 : ∀ V : ValuationSubring Ω, (HoldsOnValuationUnits V fun a => ∀ i, IterateFixesPowerRoots l (y i) a) → ∀ x ∈ V, x ∈ W := fun V o => w.2 o
  have ke : ∀ d ∈ D, ∀ x, d x ∈ W → x ∈ W := fun d o => w2 (W.comap d.toRingEquiv.toRingHom) fun a q i =>
    d.symm_apply_apply a ▸ iterateFixesPowerRoots_apply_of_conj_mem (d := d⁻¹) ((fr.mem i).2.2.2 _ (D.inv_mem (D.inv_mem o))) (w.1 _ (valuation_map_eq_one_of_comap₂ W _ q) i)
  have kE : ∀ d ∈ D, PreservesValuationSubring₂ W d := fun d o x => ⟨ke d o x, fun q => ke d⁻¹ (D.inv_mem o) _ ((d.symm_apply_apply x).symm ▸ q)⟩
  have l0 : (l : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have lW : ∀ n x, x ∈ W → (l : Ω) ^ n * x ∈ W := fun n x o => mul_mem (pow_mem (natCast_mem W l) n) o
  have vl : W.valuation l = 1 := by
    let V : ValuationSubring Ω :=
      { carrier := {a | ∃ N : ℕ, (l : Ω) ^ N * a ∈ W}
        mul_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by convert mul_mem a b using 1; ring⟩
        one_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by convert add_mem (lW n _ a) (lW m _ b) using 1; ring⟩
        zero_mem' := ⟨0, by simp⟩
        neg_mem' := fun ⟨m, a⟩ => ⟨m, by simpa using a⟩
        mem_or_inv_mem' := fun x => (W.mem_or_inv_mem x).imp (fun o => ⟨0, lW 0 _ o⟩) fun o => ⟨0, lW 0 _ o⟩ }
    have : (l : Ω)⁻¹ ∈ W := w2 V (fun a q i => by
      obtain ⟨m, o⟩ := (V.valuation_le_one_iff a).1 q.le
      obtain ⟨n, o'⟩ := (V.valuation_le_one_iff a⁻¹).1 (by rw [map_inv₀, q, inv_one])
      exact (iterateFixesPowerRoots_sq_iff _ _).1 (ch l Ω (y i ^ 2).toRingEquiv W (fo_of_pr (isProLElement_sq (fr.mem i).2.1)) (cx i) (fun a o => (iterateFixesPowerRoots_sq_iff _ _).2 (w.1 a o i)) a
        ⟨m + n, by convert lW n _ o using 1; ring, by convert lW m _ o' using 1; ring, by rintro rfl; simp at q⟩)) _ ⟨1, by simp [l0]⟩
    rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using l0))] at this
    exact le_antisymm ((W.valuation_le_one_iff _).2 (natCast_mem W l)) this
  refine ⟨W, w, kE, vl, fun k _ hk => ?_⟩
  have u1 : ∀ g ∈ S, ∀ u, W.valuation (u - 1) < 1 → f g u = 0 := fun g o u q =>
    (K.ker g u (cS g o)).2 ((hr l Ω g.toRingEquiv W (fo_of_pr (sp g o).1) (cS g o) (kE g (sD o))).2 vl u q)
  have uk : ∀ g ∈ S, ∀ c ∈ k, f g c = 0 := fun g o c m => (K.ker g c (cS g o)).2 ⟨1, one_pos, fun n b e => hk g o b (by
    have i : IsIntegral k b := .of_pow (pow_pos (Fact.out : l.Prime).pos n) (e ▸ isIntegral_algebraMap (x := (⟨c, m⟩ : k)))
    obtain ⟨z, rfl⟩ := minpoly.mem_range_of_degree_eq_one k b (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible i))
    exact z.2)⟩
  have key : ∀ s ∈ W, f g s * f h (1 - s) ≠ f g (1 - s) * f h s → ∀ c ∈ k, ¬ W.valuation (s - c) < 1 := fun s m n c q o => n (by
    obtain v | v := ((W.valuation_le_one_iff s).2 m).lt_or_eq
    · rw [u1 g gS (1 - s) (by simpa using v), u1 h hS (1 - s) (by simpa using v), mul_zero, zero_mul]
    have s0 : s ≠ 0 := by rintro rfl; simp at v
    have c0 : c ≠ 0 := by rintro rfl; simp [v] at o
    have : ∀ g ∈ S, f g s = 0 := fun g a => by
      have := K.mul g (c / s) s (cS g a) (div_ne_zero c0 s0) s0
      rwa [div_mul_cancel₀ _ s0, uk g a c q, u1 g a _ (by rwa [div_sub_one s0, map_div₀, v, div_one, Valuation.map_sub_swap]), zero_add, eq_comm] at this
    rw [this g gS, this h hS, mul_zero, zero_mul])
  refine (W.mem_or_inv_mem s).elim (fun m => ⟨s, m, key s m dt⟩) fun m => ⟨_, m, key _ m fun e => dt ?_⟩
  have : ∀ g ∈ S, f g s⁻¹ = -f g s ∧ f g (1 - s⁻¹) = f g (1 - s) - f g s := fun g a => by
    have b : f g s⁻¹ = -f g s := eq_neg_of_add_eq_zero_left (by rw [← K.mul g _ _ (cS g a) (inv_ne_zero s0) s0, inv_mul_cancel₀ s0, f1 g (cS g a)])
    have n : 1 - s ≠ 0 := sub_ne_zero.2 s1.symm
    refine ⟨b, ?_⟩
    rw [show 1 - s⁻¹ = -1 * ((1 - s) * s⁻¹) by field_simp; ring, K.mul g _ _ (cS g a) (by simp) (mul_ne_zero n (inv_ne_zero s0)), K.mul g _ _ (cS g a) n (inv_ne_zero s0), fn g (cS g a), b]
    ring
  rw [(this g gS).1, (this g gS).2, (this h hS).1, (this h hS).2] at e
  linear_combination -e
end ProPGrothendieck.Birational₂
