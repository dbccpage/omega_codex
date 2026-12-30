import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Finset Sum
open scoped commutatorElement IsMulCommutative

theorem isLocallyConstant_padicInt_toZModPow₂ {p : ℕ} [Fact p.Prime] (r : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) r) := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
  Eventually.mono (Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-r : ℤ))) fun y o => by
    rwa [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]

theorem continuous_and_additive_of_mem_homClassModule {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {E : P → ℤ_[p]} (h : E ∈ HomClassModule p) : Continuous E ∧ ∀ a b, E (a * b) = E a + E b := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_zero, by simp⟩
  | add _ _ _ _ h k => exact ⟨h.1.add k.1, fun a b => by simp only [Pi.add_apply, h.2, k.2]; ring⟩
  | smul c _ _ h => exact ⟨h.1.const_smul c, fun a b => by simp only [Pi.smul_apply, h.2, smul_add]⟩

section
variable {W I J T : Type} [Fintype I] [Fintype J] [Fintype T] {N : ℕ} [NeZero N]
theorem exists_locallyConstant_hom_eq_prod_pow {P : Type} [Group P] [TopologicalSpace P] [CommGroup W] (hW : ∀ w : W, w ^ N = 1) (e : J → P → ZMod N) (lc : ∀ j, IsLocallyConstant (e j)) (ad : ∀ j a b, e j (a * b) = e j a + e j b)
    (w : J → W) : ∃ t : P →* W, IsLocallyConstant t ∧ ∀ y, t y = ∏ j, w j ^ (e j y).val := by
  refine ⟨MonoidHom.mk' (fun y => ∏ j, w j ^ (e j y).val) fun a b => ?_, (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, fun _ => rfl⟩
  · simp only [← prod_mul_distrib, ad, ZMod.val_add, ← pow_eq_pow_mod _ (hW _), pow_add]
  · exact (eventually_all.2 fun j => (lc j).eventually_eq x).mono fun y o => prod_congr rfl fun j _ => by rw [o]

omit [NeZero N] in
theorem prod_pow_val_eq_of_single [CommGroup W] (hW : ∀ w : W, w ^ N = 1) {c : J → ZMod N} (w : J → W) {i : J} (a : c i = 1) (b : ∀ j ≠ i, c j = 0) : ∏ j, w j ^ (c j).val = w i := by
  rw [prod_eq_single i (fun j _ o => by simp [b j o]) (by simp), a, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (hW _), pow_one]

theorem sum_bilinear_val_smul_eq_zero [AddCommGroup W] (hW : ∀ w : W, N • w = 0) (B : I ⊕ J → J → W) (b1 : ∀ j, B (inr j) j = 0) (b2 : ∀ i j, B (inr i) j + B (inr j) i = 0) (A C : T → I ⊕ J → ZMod N)
    (h : ∀ u v, ∑ t, (A t u * C t v - C t u * A t v) = 0) : ∑ t, (∑ j, (C t (inr j)).val • ∑ i, (A t (inl i)).val • B (inl i) j + -∑ j, (A t (inr j)).val • ∑ i, (C t (inl i)).val • B (inl i) j +
      ∑ j, (C t (inr j)).val • ∑ i, (A t (inr i)).val • B (inr i) j) = 0 := by
  let _ := AddCommGroup.zmodModule hW
  have s : ∀ (c : ZMod N) (w : W), c.val • w = c • w := fun c w => by rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]
  have f : ∀ {I : Type} [Fintype I] (F : T → I → J → ZMod N) (B : I → J → W), ∑ t, ∑ j, ∑ i, F t i j • B i j = ∑ x : J × I, (∑ t, F t x.2 x.1) • B x.2 x.1 := fun F B => by
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun j _ => sum_comm.trans (by simp only [sum_smul])
  simp only [s, smul_sum, smul_smul, ← sub_eq_add_neg, ← sum_sub_distrib, ← sub_smul]
  rw [sum_add_distrib, f (fun t i j => C t (inr j) * A t (inl i) - A t (inr j) * C t (inl i)), f (fun t i j => C t (inr j) * A t (inr i)), sum_eq_zero, zero_add]
  · refine sum_ninvolution Prod.swap (fun x => ?_) (fun x o k => o ?_) (by simp) (by simp)
    · have := h (inr x.1) (inr x.2)
      rw [sum_sub_distrib, sub_eq_zero] at this
      simp only [Prod.fst_swap, Prod.snd_swap, ← this, mul_comm (C _ (inr x.2)), ← smul_add, b2, smul_zero]
    · rw [show x.2 = x.1 from congrArg Prod.fst k, b1, smul_zero]
  · intro x _
    have := h (inl x.2) (inr x.1)
    simp only [mul_comm] at this ⊢
    rw [this, zero_smul]
end

theorem mk_mem_center_quotient_commutator {G : Type} [Group G] {X L : Subgroup G} [L.Normal] (h : L = ⁅(⊤ : Subgroup G), X⁆) {x : G} (o : x ∈ X) : (x : G ⧸ L) ∈ Subgroup.center (G ⧸ L) :=
  Subgroup.mem_center_iff.2 (QuotientGroup.mk_surjective.forall.2 fun g => commutatorElement_eq_one_iff_mul_comm.1
    ((map_commutatorElement (QuotientGroup.mk' L) g x).symm.trans ((QuotientGroup.eq_one_iff _).2 (h ▸ Subgroup.commutator_mem_commutator trivial o))))

theorem exists_bilinear_commutator_of_mem_center {G H : Type} [Group G] [Group H] (f : G →* H) (K : Subgroup G) (h : ∀ g, ∀ k : K, ⁅f g, f k⁆ ∈ Subgroup.center H) :
    ∃ B : G →* K →* Subgroup.center H, ∀ g k, B g k = ⁅f g, f k⁆ := by
  have c : ∀ g (k : K) u, u * ⁅f g, f k⁆ * u⁻¹ = ⁅f g, f k⁆ := fun g k u => by rw [Subgroup.mem_center_iff.1 (h g k), mul_inv_cancel_right]
  refine ⟨MonoidHom.mk' (fun g => MonoidHom.mk' (fun k => ⟨_, h g k⟩) fun k k' => Subtype.ext ?_) fun g g' => MonoidHom.ext fun k => (Subtype.ext ?_).trans (mul_comm _ _), fun _ _ => rfl⟩
  · change ⁅f g, f (k * k')⁆ = ⁅f g, f k⁆ * ⁅f g, f k'⁆
    rw [← c g k' (f k), map_mul]; simp only [commutatorElement_def]; group
  · change ⁅f (g * g'), f k⁆ = ⁅f g', f k⁆ * ⁅f g, f k⁆
    rw [← c g' k (f g), map_mul]; simp only [commutatorElement_def]; group

theorem map_surfaceRelator₇ {G H : Type} [Group G] [Group H] (f : G →* H) {g : ℕ} (a b : Fin g → G) : f (rel a b) = rel (f ∘ a) (f ∘ b) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]

theorem q7_of (q1 : Q1) (om : ClassesAndPairing) : Q7 := by
  intro p _ P _ _ _ _ _ g a b p2 sf N₀ Λ M m n x E G _ _ z K L _ hi ⟨hM, hΛ, du, xn, en, un⟩ pg _ hK hL
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.1 pg
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have ex : ∀ (L : Subgroup G) [L.Normal] (w : Subgroup.center (G ⧸ L)), w ^ p ^ r = 1 := fun L _ ⟨w, _⟩ => Subtype.ext (by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
    exact congrArg QuotientGroup.mk (hr ▸ pow_card_eq_one' : w ^ p ^ r = 1))
  have eΛ : ∀ u, E u ∈ Λ := fun u => hΛ ▸ Submodule.subset_span ⟨u, rfl⟩
  let e : _ → P → ZMod (p ^ r) := fun u y => PadicInt.toZModPow r (E u y)
  have lc : ∀ u, IsLocallyConstant (e u) := fun u => (isLocallyConstant_padicInt_toZModPow₂ r).comp_continuous (continuous_and_additive_of_mem_homClassModule (hi.1 (eΛ u))).1
  have ad : ∀ u a b, e u (a * b) = e u a + e u b := fun u a b => by simp only [e, (continuous_and_additive_of_mem_homClassModule (hi.1 (eΛ u))).2, map_add]
  have e1 : ∀ u, e u (x u) = 1 := fun u => by simp only [e, (du u).1, map_one]
  have e0 : ∀ u v, u ≠ v → e u (x v) = 0 := fun u v o => by simp only [e, (du u).2 v o.symm, map_zero]
  obtain ⟨s, ⟨sl, sn, sx⟩, -⟩ := (un G pg).1 (z ∘ inl)
  let w : Fin n → K := fun j => ⟨z (inr j), hK ▸ Subgroup.subset_normalClosure ⟨j, rfl⟩⟩
  let κ : P → K := fun y => (List.ofFn fun j => w j ^ (e (inr j) y).val).prod
  have kf : ∀ {W : Type} [CommGroup W] (f : K →* W) y, f (κ y) = ∏ j, f (w j) ^ (e (inr j) y).val := fun f y => by
    simp only [κ, map_list_prod, List.map_ofFn, List.prod_ofFn, Function.comp_def, map_pow]
  let f : K →* Subgroup.center (G ⧸ L) := ((QuotientGroup.mk' L).comp K.subtype).codRestrict _ fun k => mk_mem_center_quotient_commutator hL k.2
  obtain ⟨t, tl, te⟩ := exists_locallyConstant_hom_eq_prod_pow (ex L) (fun j => e (inr j)) (fun _ => lc _) (fun _ => ad _) fun j => f (w j)
  let φ : P →* G ⧸ L := MonoidHom.mk' (fun y => s y * t y) fun y y' => by
    simp only [map_mul, QuotientGroup.mk_mul, Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc (t y).1, ← Subgroup.mem_center_iff.1 (t y).2 (s y'), mul_assoc]
  have fe : ∀ y, φ y = (s y * κ y : G) := fun y => congrArg (fun u : Subgroup.center (G ⧸ L) => (s y : G ⧸ L) * u) ((te y).trans (kf f y).symm)
  refine ⟨φ, fun i => s (a i) * κ (a i), fun i => s (b i) * κ (b i), (sl.prodMk tl).comp fun u => (u.1 : G ⧸ L) * u.2, ?_, fun d o => ?_, fun d o => ⟨κ d, (κ d).2, ?_⟩, fun i => ⟨fe _, fe _⟩, ?_⟩
  · rintro (i | i) <;> change (s _ : G ⧸ L) * t _ = _
    · simp [te, e0, show s (x (inl i)) = _ from congrFun sx i]
    · rw [te, prod_pow_val_eq_of_single (ex L) (c := fun j => e (inr j) (x (inr i))) _ (e1 _) fun j o => e0 _ _ (by simpa), show s _ = 1 from sn (xn i)]
      exact one_mul _
  · rw [hM] at o
    change (s _ : G ⧸ L) * t _ = _
    simp [te, e, o.2 _ (eΛ _), show s _ = 1 from sn o.1]
  · rw [fe, show s _ = 1 from sn o, one_mul]
  let q := QuotientGroup.mk' ⁅(⊤ : Subgroup G), L⁆
  have c : ∀ g, ∀ k : K, ⁅q g, q k⁆ ∈ Subgroup.center _ := fun g k => map_commutatorElement q g k ▸ mk_mem_center_quotient_commutator rfl (hL ▸ Subgroup.commutator_mem_commutator trivial k.2)
  obtain ⟨B, be⟩ := exists_bilinear_commutator_of_mem_center q K c
  have bs : ∀ y k, B (s y) k = ∏ i, B (z (inl i)) k ^ (e (inl i) y).val := fun y k => by
    obtain ⟨t, tl, te⟩ := exists_locallyConstant_hom_eq_prod_pow (ex _) (fun j => e (inl j)) (fun _ => lc _) (fun _ => ad _) fun i => B (z (inl i)) k
    refine (DFunLike.congr_fun (((un _ ((pg.to_quotient _).to_subgroup _)).1 fun i => B (z (inl i)) k).unique (y₁ := (B.flip k).comp s) (y₂ := t)
      ⟨sl.comp (B.flip k), fun d o => ?_, funext fun i => congrArg (B.flip k) (congrFun sx i)⟩ ⟨tl, fun d o => ?_, funext fun i => ?_⟩) y).trans (te y)
    · simp [show s d = 1 from sn o]
    · simp [te, e, en _ d o]
    · exact (te _).trans (prod_pow_val_eq_of_single (ex _) _ (e1 _) fun j o => e0 _ _ (by simpa))
  have bk : ∀ y k, B (κ y) k = ∏ i, B (z (inr i)) k ^ (e (inr i) y).val := fun y k => kf ((B.flip k).comp K.subtype) y
  have := q1 _ (K.map q) g (q ∘ s ∘ a) (q ∘ s ∘ b) (fun i => q (κ (a i))) (fun i => q (κ (b i))) (Subgroup.commutator_le.2 ((QuotientGroup.mk'_surjective _).forall.2 fun g _ => by
    rintro _ ⟨k, o, rfl⟩; exact c g ⟨k, o⟩)) fun i => ⟨⟨_, (κ _).2, rfl⟩, ⟨_, (κ _).2, rfl⟩⟩
  rw [← map_surfaceRelator₇, ← map_surfaceRelator₇, sf.2.1, map_one, map_one, one_mul] at this
  refine (QuotientGroup.eq_one_iff _).1 ((map_surfaceRelator₇ q _ _).trans (this.trans ?_))
  have k := sum_bilinear_val_smul_eq_zero (W := Additive _) (ex _) (fun u j => Additive.ofMul (B (z u) (w j))) (fun j => Subtype.ext ((be _ _).trans (commutatorElement_self _))) (fun i j => Subtype.ext ?_) (fun t u => e u (a t)) (fun t u => e u (b t)) fun u v => ?_
  · replace k : ∏ i, B (s (a i)) (κ (b i)) * (B (s (b i)) (κ (a i)))⁻¹ * B (κ (a i)) (κ (b i)) = 1 := by
      simp only [kf (B _), bs, bk]
      exact k
    rw [← List.prod_ofFn] at k
    simpa [map_list_prod, List.map_ofFn, Function.comp_def, be] using congrArg (Subgroup.center _).subtype k
  · change (B _ _).1 * (B _ _).1 = 1
    rw [be, be, ← commutatorElement_inv, inv_mul_cancel]
  · simpa [e] using congrArg (PadicInt.toZModPow r) (((om p P g a b p2 sf).2 _ (hi.1 (eΛ u)) _ (hi.1 (eΛ v))).1 ((hi.2 _).2 (eΛ u) _ (eΛ v)))
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
