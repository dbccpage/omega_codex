import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.WeightedOrbitSums
section
open scoped Classical
open MulAction
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {T T' X X' Y Z Z' : Type} [Group T] [Group T'] [MulAction T X] [MulAction T' X']
def InFinitelyManyOrbits (T : Type) [Group T] {X : Type} [MulAction T X] (P : X → Prop) : Prop :=
  ∃ W : Set X, W.Finite ∧ ∀ x, P x → ∃ t : T, t • x ∈ W
theorem out_mk (x : X) : ∃ t : T, (Quotient.mk (orbitRel T X) x).out = t • x := by
  obtain ⟨t, ht⟩ : (orbitRel T X) (Quotient.mk (orbitRel T X) x).out x := Quotient.mk_out (s := orbitRel T X) x
  exact ⟨t, ht.symm⟩
theorem InFinitelyManyOrbits.fin {P : X → Prop} (h : InFinitelyManyOrbits T P) : {ω : orbitRel.Quotient T X | P ω.out}.Finite := by
  obtain ⟨W, hW, h⟩ := h
  refine (hW.image (Quotient.mk (orbitRel T X))).subset fun ω hω => ?_
  obtain ⟨t, ht⟩ := h _ hω
  exact ⟨_, ht, (Quotient.sound (s := orbitRel T X) ⟨t, rfl⟩).trans ω.out_eq⟩
theorem InFinitelyManyOrbits.of {Φ : X → ℂ} (hΦ : ∀ (t : T) x, Φ (t • x) = Φ x)
    (h : {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0}.Finite) : InFinitelyManyOrbits T fun x => Φ x ≠ 0 := by
  refine ⟨_, h.image Quotient.out, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := out_mk (T := T) x
  exact ⟨t, Quotient.mk _ x, by simpa [ht, hΦ] using hx, ht⟩
theorem InFinitelyManyOrbits.mono {P Q : X → Prop} (h : InFinitelyManyOrbits T Q) (hP : ∀ x, P x → Q x) : InFinitelyManyOrbits T P :=
  let ⟨W, a, b⟩ := h; ⟨W, a, fun x hx => b x (hP x hx)⟩
theorem InFinitelyManyOrbits.map {P : X → Prop} {Q : X' → Prop} (h : InFinitelyManyOrbits T P) (j : T → T') (i : X → X')
    (hi : ∀ (t : T) x, i (t • x) = j t • i x) (hQ : ∀ y, Q y → ∃ x, P x ∧ i x = y) : InFinitelyManyOrbits T' Q := by
  obtain ⟨W, a, b⟩ := h
  refine ⟨_, a.image i, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hQ y hy
  obtain ⟨t, ht⟩ := b x hx
  exact ⟨j t, _, ht, hi t x⟩
theorem owI (j : T ≃* T') (i : X → X') (inj : Function.Injective i) (hi : ∀ (t : T) x, i (t • x) = j t • i x)
    (Φ : X' → ℂ) (hΦ : ∀ (t : T') x, Φ (t • x) = Φ x) (hs : ∀ y, Φ y ≠ 0 → ∃ x, i x = y) :
    weightedOrbitSum₃ T' X' Φ = weightedOrbitSum₃ T X fun x => Φ (i x) := by
  let q : orbitRel.Quotient T X → orbitRel.Quotient T' X' := fun ω => Quotient.mk _ (i ω.out)
  have hq : Function.Injective q := fun ω ω' e => by
    obtain ⟨t, ht⟩ : (orbitRel T' X') (i ω.out) (i ω'.out) := Quotient.exact e
    rw [← ω.out_eq, ← ω'.out_eq]
    exact Quotient.sound (s := orbitRel T X) ⟨j.symm t, inj (by simpa [hi] using ht)⟩
  unfold weightedOrbitSum₃
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range q), finsum_mem_range hq]
  · refine finsum_congr fun ω => ?_
    obtain ⟨t, ht⟩ := out_mk (T := T') (i ω.out)
    have e1 := Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel (G := T') (a := (q ω).out) (b := i ω.out)
      ⟨t, ht.symm⟩).toEquiv
    have e2 : Nat.card (stabilizer T ω.out) = Nat.card (stabilizer T' (i ω.out)) :=
      Nat.card_congr (j.toEquiv.subtypeEquiv fun s => by
        simp only [mem_stabilizer_iff, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← hi, inj.eq_iff])
    rw [e1, e2, show (q ω).out = _ from ht, hΦ]
  · intro ω hω
    obtain ⟨x, hx⟩ := hs ω.out fun e => hω (by simp [e])
    obtain ⟨t, ht⟩ := out_mk (T := T) x
    refine iff_of_true trivial ⟨Quotient.mk _ x, ?_⟩
    rw [← ω.out_eq, ← hx]
    exact Quotient.sound (s := orbitRel T' X') ⟨j t, by simp only [← hi]; rw [← ht]⟩
theorem ow_eq_finsum_of_free (h : ∀ (t : T) (x : X), t • x = x → t = 1) (Φ : X → ℂ) :
    weightedOrbitSum₃ T X Φ = ∑ᶠ ω : Quotient (orbitRel T X), Φ ω.out := by
  refine finsum_congr fun ω => ?_
  have : stabilizer T ω.out = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun t ht => h t _ ht
  rw [this]; simp
theorem orbitSum_mul_left (c : ℂ) (Φ : X → ℂ) : (weightedOrbitSum₃ T X fun x => c * Φ x) = c * weightedOrbitSum₃ T X Φ := by
  unfold weightedOrbitSum₃
  simp only [mul_div_assoc]
  exact (smul_finsum c _).symm
theorem ow_zpowers_eq_ow_zpowers [MulAction T' X] (ζ : T) (ξ : T') (h : ∀ (n : ℤ) (x : X), ζ ^ n • x = ξ ^ n • x)
    (fr : ∀ (n : ℤ) (x : X), ζ ^ n • x = x → n = 0) (Φ : X → ℂ) :
    weightedOrbitSum₃ (Subgroup.zpowers ζ) X Φ = weightedOrbitSum₃ (Subgroup.zpowers ξ) X Φ := by
  have e : orbitRel (Subgroup.zpowers ζ) X = orbitRel (Subgroup.zpowers ξ) X := by
    ext a b
    constructor <;> rintro ⟨⟨_, n, rfl⟩, ht⟩
    · exact ⟨⟨_, n, rfl⟩, (h n b).symm.trans ht⟩
    · exact ⟨⟨_, n, rfl⟩, (h n b).trans ht⟩
  rw [ow_eq_finsum_of_free, ow_eq_finsum_of_free, e]
  · rintro ⟨_, n, rfl⟩ x hx
    obtain rfl := fr n x ((h n x).trans hx)
    simp
  · rintro ⟨_, n, rfl⟩ x hx
    obtain rfl := fr n x hx
    simp
theorem finiteIndex_of_free_of_inFinitelyManyOrbits [Nonempty X] (h : ∀ (t : T) (x : X), t • x = x → t = 1) (Z : Subgroup T)
    (hf : InFinitelyManyOrbits Z fun _ : X => True) : Z.FiniteIndex := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Finite (orbitRel.Quotient Z X) := Set.finite_univ_iff.1 hf.fin
  have : Finite (T ⧸ Z) := Finite.of_injective
    (fun c : T ⧸ Z => (Quotient.mk _ (c.out⁻¹ • x) : orbitRel.Quotient Z X)) fun c d e => by
      obtain ⟨u, hu⟩ : (orbitRel Z X) (c.out⁻¹ • x) (d.out⁻¹ • x) := Quotient.exact e
      have := h (c.out * u * d.out⁻¹) x (by
        rw [mul_smul, mul_smul, show (u : T) • d.out⁻¹ • x = _ from hu, smul_inv_smul])
      rw [← c.out_eq, ← d.out_eq]
      refine QuotientGroup.eq.2 ?_
      rw [← mul_inv_eq_one.1 this]; simp
  exact Subgroup.finiteIndex_of_finite_quotient
variable [MulAction T Y] [MulAction T Z] [MulAction T Z']
theorem orbitSum_prod_eq_finsum_stabilizer (h : OwF) (a : Y → ℂ) (b : Z → ℂ) (ha : ∀ (t : T) y, a (t • y) = a y)
    (hb : ∀ (t : T) y, b (t • y) = b y) (hf : InFinitelyManyOrbits T fun p : Y × Z => a p.1 * b p.2 ≠ 0) :
    (weightedOrbitSum₃ T (Y × Z) fun p => a p.1 * b p.2) =
      ∑ᶠ ω : orbitRel.Quotient T Y, a ω.out * weightedOrbitSum₃ (stabilizer T ω.out) Z b := by
  rw [h.1 T (Y × Z) Y Prod.fst _ (fun _ _ => rfl) (fun t p => by simp [ha, hb]) hf.fin]
  refine finsum_congr fun ω => ?_
  rw [owI (MulEquiv.refl _) (fun z : Z => (ω.out, z)) (fun _ _ e => (Prod.ext_iff.1 e).2)
    (fun t z => Prod.ext t.2.symm rfl), ← orbitSum_mul_left]
  · simp
  · rintro ⟨t, ht⟩ ⟨y, z⟩
    have : t • y = ω.out ↔ y = ω.out := by
      constructor
      · intro e; exact smul_left_cancel t (e.trans ht.symm)
      · rintro rfl; exact ht
    simp [this, ha, hb]
  · rintro ⟨y, z⟩ hy
    by_cases e : y = ω.out
    · exact ⟨z, by rw [e]⟩
    · simp [e] at hy
theorem InFinitelyManyOrbits.fib {P : Y × Z → Prop} (h : InFinitelyManyOrbits T P) (y : Y) : InFinitelyManyOrbits (stabilizer T y) fun z => P (y, z) := by
  obtain ⟨W, a, b⟩ := h
  let c : Y × Z → T := fun w => if e : ∃ t : T, t • w.1 = y then e.choose else 1
  refine ⟨_, a.image fun w => c w • w.2, fun z hz => ?_⟩
  obtain ⟨t, ht⟩ := b _ hz
  have e : ∃ s : T, s • (t • (y, z)).1 = y := ⟨t⁻¹, by simp⟩
  have : c (t • (y, z)) • t • y = y := by simp only [c, dif_pos e]; exact e.choose_spec
  exact ⟨⟨c (t • (y, z)) * t, by rw [mem_stabilizer_iff, mul_smul, this]⟩, _, ht, (mul_smul _ _ _).symm⟩
theorem InFinitelyManyOrbits.swap {P : Y → Prop} {Q : Y × Z' → Prop} (h : InFinitelyManyOrbits T Q) (z0 : Z') (hP : ∀ y, P y → Q (y, z0)) (ζ : T)
    (hζ : ∀ y : Y, ζ • y = y) (hf : InFinitelyManyOrbits (Subgroup.zpowers ζ) fun _ : Z => True) : InFinitelyManyOrbits T fun p : Y × Z => P p.1 := by
  obtain ⟨W, a, b⟩ := h
  obtain ⟨V, c, d⟩ := hf
  refine ⟨_, (a.image Prod.fst).prod c, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := b _ (hP _ hp)
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := d (t • p.2) trivial
  have : ζ ^ n • t • p.1 = t • p.1 := (stabilizer T (t • p.1)).zpow_mem (hζ _) n
  exact ⟨ζ ^ n * t, ⟨_, ht, by simp [mul_smul, this]⟩, by rw [mul_smul]; exact hn⟩
theorem fin_stab (y : Y) (z : Z) (h : Finite (stabilizer T (y, z))) : Finite (stabilizer (stabilizer T y) z) :=
  Finite.of_injective (fun t => (⟨t.1.1, Prod.ext t.1.2 t.2⟩ : stabilizer T (y, z)))
    fun _ _ e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
theorem mat_abs (h : OwF) [Nonempty Z] (ζ : T) (a : Y → ℂ) (b : Z → ℂ) (b' : Z' → ℂ) (κ : ℂ)
    (ha : ∀ (t : T) y, a (t • y) = a y) (hb : ∀ (t : T) y, b (t • y) = b y) (hb' : ∀ (t : T) y, b' (t • y) = b' y)
    (hζ : ∀ y : Y, ζ • y = y) (hf : InFinitelyManyOrbits (Subgroup.zpowers ζ) fun _ : Z => True)
    (fr : ∀ (t : T) (y : Y) (z : Z), t • y = y → t • z = z → t = 1)
    (hs : ∀ p : Y × Z', Finite (stabilizer T p)) (f1 : InFinitelyManyOrbits T fun p : Y × Z => a p.1 * b p.2 ≠ 0)
    (f2 : InFinitelyManyOrbits T fun p : Y × Z' => a p.1 * b' p.2 ≠ 0) (z1 : ∀ (n : ℤ) (x : Z), ζ ^ n • x = x → n = 0)
    (z2 : ∀ (n : ℤ) (x : Z'), ζ ^ n • x = x → n = 0)
    (hκ : weightedOrbitSum₃ (Subgroup.zpowers ζ) Z b = κ * weightedOrbitSum₃ (Subgroup.zpowers ζ) Z' b') :
    (weightedOrbitSum₃ T (Y × Z) fun p => a p.1 * b p.2) = κ * weightedOrbitSum₃ T (Y × Z') fun p => a p.1 * b' p.2 := by
  rw [orbitSum_prod_eq_finsum_stabilizer h a b ha hb f1, orbitSum_prod_eq_finsum_stabilizer h a b' ha hb' f2, ← smul_eq_mul κ, smul_finsum]
  refine finsum_congr fun ω => ?_
  generalize ω.out = y
  by_cases e : a y = 0
  · simp [e]
  let ξ : stabilizer T y := ⟨ζ, hζ y⟩
  have fr' : ∀ (t : stabilizer T y) (z : Z), t • z = z → t = 1 := fun t z ht => Subtype.ext (fr _ y z t.2 ht)
  have fi : (Subgroup.zpowers ξ).FiniteIndex := finiteIndex_of_free_of_inFinitelyManyOrbits fr' _ (by
    obtain ⟨V, c, d⟩ := hf
    refine ⟨V, c, fun z _ => ?_⟩
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := d z trivial
    exact ⟨⟨_, n, rfl⟩, hn⟩)
  have k1 := (h.2.1 _ Z _ b fi (fun t => hb t.1) ((f1.fib y).mono fun z hz => mul_ne_zero e hz).fin
    fun z => by
      rw [(Subgroup.eq_bot_iff_forall (stabilizer _ z)).2 fun t ht => fr' t z ht]; infer_instance).2
  have k2 := (h.2.1 _ Z' _ b' fi (fun t => hb' t.1) ((f2.fib y).mono fun z hz => mul_ne_zero e hz).fin
    fun z => fin_stab y z (hs _)).2
  rw [← ow_zpowers_eq_ow_zpowers ζ ξ (fun _ _ => rfl) z1] at k1
  rw [← ow_zpowers_eq_ow_zpowers ζ ξ (fun _ _ => rfl) z2] at k2
  have n0 : ((Subgroup.zpowers ξ).index : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fi.index_ne_zero
  have : weightedOrbitSum₃ (stabilizer T y) Z b = κ * weightedOrbitSum₃ (stabilizer T y) Z' b' :=
    mul_left_cancel₀ n0 (by rw [← k1, hκ, k2]; ring)
  rw [this, smul_eq_mul]; ring
theorem orbitSum_prod_eq_zero (h : OwF) [Nonempty Z] [MulAction T' Z] (q : T →* T') (hq : ∀ (t : T) (z : Z), t • z = q t • z)
    (a : Y → ℂ) (b : Z → ℂ) (ha : ∀ (t : T) y, a (t • y) = a y) (hb : ∀ (t : T) y, b (t • y) = b y)
    (hs : ∀ p : Y × Z, Finite (stabilizer T p)) (f1 : InFinitelyManyOrbits T fun p : Y × Z => a p.1 * b p.2 ≠ 0)
    (h0 : ∀ y, a y ≠ 0 → ∀ S : Subgroup T', S ≤ q.range → (∀ z : Z, Finite (stabilizer S z)) →
      {ω : orbitRel.Quotient S Z | b ω.out ≠ 0}.Finite → weightedOrbitSum₃ S Z b = 0) :
    (weightedOrbitSum₃ T (Y × Z) fun p => a p.1 * b p.2) = 0 := by
  rw [orbitSum_prod_eq_finsum_stabilizer h a b ha hb f1]
  refine finsum_eq_zero_of_forall_eq_zero fun ω => ?_
  generalize ω.out = y
  by_cases e : a y = 0
  · simp [e]
  obtain ⟨z0⟩ := ‹Nonempty Z›
  let r := q.comp (stabilizer T y).subtype
  have hr : ∀ (t : stabilizer T y) (z : Z), t • z = r.rangeRestrict t • z := fun t z => hq t.1 z
  have fk : Finite r.rangeRestrict.ker := by
    have := fin_stab y z0 (hs _)
    exact Finite.of_injective _ (Subgroup.inclusion_injective (K := stabilizer (stabilizer T y) z0) fun t ht => by
      rw [mem_stabilizer_iff, hr, MonoidHom.mem_ker.1 ht, one_smul])
  have k := h.2.2 _ _ Z Z r.rangeRestrict (Equiv.refl Z) b r.rangeRestrict_surjective fk hr (by
    rintro ⟨_, t, rfl⟩ z
    exact (congrArg b (hr t z)).symm.trans (hb t.1 z))
  rw [h0 y e r.range (by rintro _ ⟨t, rfl⟩; exact ⟨t.1, rfl⟩) (fun z => by
    have := fin_stab y z (hs _)
    refine Finite.of_surjective (fun t : stabilizer (stabilizer T y) z =>
      (⟨r.rangeRestrict t.1, (hr _ _).symm.trans t.2⟩ : stabilizer r.range z)) ?_
    rintro ⟨⟨_, t, rfl⟩, ht⟩
    exact ⟨⟨t, (hr _ _).trans ht⟩, rfl⟩)
    ((f1.fib y).map r.rangeRestrict id hr fun z hz => ⟨z, mul_ne_zero e hz, rfl⟩).fin] at k
  have n0 : (Nat.card r.rangeRestrict.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  exact mul_eq_zero_of_right _ ((mul_eq_zero.1 k.symm).resolve_left n0)
end
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {Γ : Type} [Group Γ]
def IsBiInvariantUnder₂ (K : Subgroup Γ) (F : Γ → ℂ) : Prop := ∀ a ∈ K, ∀ g, F (a * g) = F g ∧ F (g * a) = F g
def cf (K : Subgroup Γ) (F : Γ → ℂ) (γ : Γ) : Γ ⧸ K → ℂ := fun x => F (x.out⁻¹ * γ * x.out)
theorem IsBiInvariantUnder₂.mk {K : Subgroup Γ} {F : Γ → ℂ} (h : IsBiInvariantUnder₂ K F) (x : Γ) : F (x : Γ ⧸ K).out = F x := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [hk, (h _ k.2 _).2]
theorem cf_mk_eq_apply_conj {K : Subgroup Γ} {F : Γ → ℂ} (h : IsBiInvariantUnder₂ K F) (γ x : Γ) : cf K F γ (x : Γ ⧸ K) = F (x⁻¹ * γ * x) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [cf, hk, show (x * k)⁻¹ * γ * (x * k) = (k : Γ)⁻¹ * (x⁻¹ * γ * x * k) by group, (h _ (K.inv_mem k.2) _).1,
    (h _ k.2 _).2]
theorem cf_smul_of_commute {K : Subgroup Γ} {F : Γ → ℂ} (h : IsBiInvariantUnder₂ K F) {γ t : Γ} (ht : t * γ = γ * t) (x : Γ ⧸ K) :
    cf K F γ (t • x) = cf K F γ x := by
  induction x using QuotientGroup.induction_on with | H x => ?_
  rw [Quotient.smul_mk, cf_mk_eq_apply_conj h, cf_mk_eq_apply_conj h, smul_eq_mul,
    show (t * x)⁻¹ * γ * (t * x) = x⁻¹ * t⁻¹ * (γ * t) * x by group, ← ht]
  congr 1; group
theorem smul_fix {K : Subgroup Γ} {t : Γ} {x : Γ ⧸ K} : t • x = x ↔ x.out⁻¹ * t * x.out ∈ K := by
  conv_lhs => rw [← x.out_eq']
  rw [Quotient.smul_mk, eq_comm, QuotientGroup.eq, smul_eq_mul, mul_assoc]
theorem Fin2.stab {Δ K T : Subgroup Γ} (h : Fin2 Δ K) (hT : T ≤ Δ) (x : Γ ⧸ K) : Finite (stabilizer T x) := by
  have := (h.f2 x.out).to_subtype
  refine Finite.of_injective (β := {b | b ∈ K ∧ x.out * b * x.out⁻¹ ∈ Δ})
    (fun t => ⟨x.out⁻¹ * t.1.1 * x.out, smul_fix.1 t.2, by simpa [mul_assoc] using hT t.1.2⟩) fun s t e => ?_
  exact Subtype.ext (Subtype.ext (by simpa using e))
theorem cen_free {K : Subgroup Γ} {w : Γ} (hw : ∀ g, g * w = w * g) (h : ∀ n : ℤ, w ^ n ∈ K → n = 0) (n : ℤ)
    (x : Γ ⧸ K) (e : w ^ n • x = x) : n = 0 := by
  have := smul_fix.1 e
  rw [(Commute.zpow_right (hw x.out⁻¹) n).eq, inv_mul_cancel_right] at this
  exact h n this
theorem cen_fin {K : Subgroup Γ} [K.Normal] {w : Γ} (hw : ∀ g, g * w = w * g)
    (h : Finite (Γ ⧸ (Subgroup.zpowers w ⊔ K))) : ∃ W : Set (Γ ⧸ K), W.Finite ∧ ∀ x, ∃ n : ℤ, w ^ n • x ∈ W := by
  refine ⟨_, Set.finite_range fun c : Γ ⧸ (Subgroup.zpowers w ⊔ K) => (c.out : Γ ⧸ K), fun x => ?_⟩
  induction x using QuotientGroup.induction_on with | H x => ?_
  obtain ⟨⟨k, hk⟩, e⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers w ⊔ K) x
  obtain ⟨_, ⟨n, rfl⟩, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hk
  refine ⟨n, x, ?_⟩
  simp only [e, Quotient.smul_mk, smul_eq_mul]
  rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ hb, (Commute.zpow_right (hw x) n).eq]
theorem mem_cen {Δ : Subgroup Γ} {γ t : Γ} : t ∈ Δ ⊓ Subgroup.centralizer {γ} ↔ t ∈ Δ ∧ t * γ = γ * t := by
  rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
theorem Reps.emb {Δ K : Subgroup Γ} {E U : Set Γ} {I : Type} {j : I → Γ × Γ} (h : Reps Δ K E U j) {γ : Γ}
    (hγ : γ ∈ E) : ∃ g : {α // ∃ δ ∈ Δ, γ = δ * ((j α).1 * (j α).2 * (j α).1⁻¹) * δ⁻¹} →
      orbitRel.Quotient ↥(Δ ⊓ Subgroup.centralizer {γ}) (Γ ⧸ K), Function.Injective g ∧
      (∀ α, ∃ x : Γ, g α = Quotient.mk _ (x : Γ ⧸ K) ∧ x⁻¹ * γ * x = (j α).2) ∧
      ∀ ω, ω.out.out⁻¹ * γ * ω.out.out ∈ U → ω ∈ Set.range g := by
  have hc := fun α : {α // ∃ δ ∈ Δ, γ = δ * ((j α).1 * (j α).2 * (j α).1⁻¹) * δ⁻¹} => α.2
  choose d hd e using hc
  have e' : ∀ α, (d α * (j α).1)⁻¹ * γ * (d α * (j α).1) = (j α).2 := fun α => by
    have key : ∀ D a b c : Γ, c = D * (a * b * a⁻¹) * D⁻¹ → (D * a)⁻¹ * c * (D * a) = b := by
      intros; subst_vars; group
    exact key _ _ _ _ (e α)
  refine ⟨fun α => Quotient.mk _ ((d α * (j α).1 : Γ) : Γ ⧸ K), fun α β hh => ?_, fun α => ⟨_, rfl, e' α⟩,
    fun ω hω => ?_⟩
  · obtain ⟨⟨t, ht⟩, hu⟩ : (orbitRel ↥(Δ ⊓ Subgroup.centralizer {γ}) (Γ ⧸ K)) _ _ := Quotient.exact hh
    obtain ⟨t1, t2⟩ := mem_cen.1 ht
    have hu' : ((t * (d β * (j β).1) : Γ) : Γ ⧸ K) = (d α * (j α).1 : Γ) := hu
    refine Subtype.ext (h.uniq β α ((d α)⁻¹ * t * d β) (Δ.mul_mem (Δ.mul_mem (Δ.inv_mem (hd α)) t1) (hd β)) _
      (QuotientGroup.eq.1 hu') (by group) ?_).symm
    rw [← e' α, ← e' β]
    have : γ = t * γ * t⁻¹ := by rw [t2]; group
    generalize d α * (j α).1 = a
    generalize d β * (j β).1 = b
    conv_lhs => rw [this]
    group
  · obtain ⟨α, δ, hδ, c, hc, e1, e2⟩ := h.surj ω.out.out _ (by simpa [mul_assoc] using hγ) hω
    have e3 : γ = δ * ((j α).1 * (j α).2 * (j α).1⁻¹) * δ⁻¹ := by
      have : γ = ω.out.out * (c⁻¹ * (j α).2 * c) * ω.out.out⁻¹ := by rw [← e2]; group
      rw [e1] at this
      exact this.trans (by group)
    refine ⟨⟨α, δ, hδ, e3⟩, ?_⟩
    have e4 := e ⟨α, δ, hδ, e3⟩
    have e5 := hd ⟨α, δ, hδ, e3⟩
    refine Eq.trans ?_ ω.out_eq
    beta_reduce
    generalize d ⟨α, δ, hδ, e3⟩ = D at *
    refine Quotient.sound (s := orbitRel _ _) ⟨⟨D * δ⁻¹, mem_cen.2 ⟨Δ.mul_mem e5 (Δ.inv_mem hδ), ?_⟩⟩, ?_⟩
    · conv_lhs => rw [e3]
      conv_rhs => rw [e4]
      group
    · show (D * δ⁻¹) • ω.out = _
      rw [← ω.out.out_eq', e1, Quotient.smul_mk, smul_eq_mul,
        show D * δ⁻¹ * (δ * (j α).1 * c) = D * (j α).1 * c by group, QuotientGroup.mk_mul_of_mem _ hc]
theorem Reps.fin {Δ K : Subgroup Γ} {E U : Set Γ} {I : Type} {j : I → Γ × Γ} (h : Reps Δ K E U j) {γ : Γ}
    (hγ : γ ∈ E) {P : Γ ⧸ K → Prop} (hf : InFinitelyManyOrbits ↥(Δ ⊓ Subgroup.centralizer {γ}) P)
    (hP : ∀ x : Γ, x⁻¹ * γ * x ∈ U → P x) :
    {α | ∃ δ ∈ Δ, γ = δ * ((j α).1 * (j α).2 * (j α).1⁻¹) * δ⁻¹}.Finite := by
  obtain ⟨g, inj, h1, -⟩ := h.emb hγ
  obtain ⟨W, hW, hf⟩ := hf
  refine Set.finite_coe_iff.1 (Set.finite_univ_iff.1 (((hW.image (Quotient.mk _)).preimage inj.injOn).subset
    fun α _ => ?_))
  obtain ⟨x, e1, e2⟩ := h1 α
  obtain ⟨t, ht⟩ := hf x (hP x (e2 ▸ (h.mem _).2))
  exact ⟨_, ht, (Quotient.sound (s := orbitRel _ _) ⟨t, rfl⟩).trans e1.symm⟩
theorem Reps.sum {Δ K : Subgroup Γ} {E U : Set Γ} {I : Type} {j : I → Γ × Γ} (h : Reps Δ K E U j) {γ : Γ}
    (hγ : γ ∈ E) {F : Γ → ℂ} (hF : IsBiInvariantUnder₂ K F) (hU : ∀ g, F g ≠ 0 → g ∈ U)
    (fr : ∀ x, ∀ t ∈ Δ, t * γ = γ * t → x⁻¹ * t * x ∈ K → t = 1) :
    ∑ᶠ α ∈ {α | ∃ δ ∈ Δ, γ = δ * ((j α).1 * (j α).2 * (j α).1⁻¹) * δ⁻¹}, F (j α).2 =
      orb (Δ ⊓ Subgroup.centralizer {γ}) K F γ := by
  obtain ⟨g, inj, h1, h2⟩ := h.emb hγ
  rw [orb, ow_eq_finsum_of_free (X := Γ ⧸ K) fun t x e => Subtype.ext (fr x.out _ (mem_cen.1 t.2).1 (mem_cen.1 t.2).2 (smul_fix.1 e)),
    ← finsum_set_coe_eq_finsum_mem, ← finsum_mem_univ (fun ω : Quotient _ => _),
    finsum_mem_inter_support_eq' _ Set.univ (Set.range g) fun ω hω => iff_of_true trivial (h2 ω (hU _ hω)),
    finsum_mem_range inj]
  refine finsum_congr fun α => ?_
  obtain ⟨x, e1, e2⟩ := h1 α
  obtain ⟨t, ht⟩ := out_mk (T := ↥(Δ ⊓ Subgroup.centralizer {γ})) (x : Γ ⧸ K)
  rw [e1, ht, ← e2, ← cf_mk_eq_apply_conj hF]
  exact (cf_smul_of_commute hF (mem_cen.1 t.2).2 _).symm
end
section
variable {H A : Type} [Group H] [Group A] {KH : Subgroup H} {KA : Subgroup A} {F : H → ℂ} {f : A → ℂ}
def pe (KH : Subgroup H) (KA : Subgroup A) (η : H) (p : (H ⧸ KH) × A ⧸ KA) : (H × A) ⧸ KH.prod KA :=
  (QuotientGroup.prodEquiv KH KA).symm (η⁻¹ • p.1, p.2)
theorem pe_mk_eq_inv_mul (η x : H) (y : A) : pe KH KA η (x, y) = ((η⁻¹ * x, y) : H × A) := rfl
theorem pe_injective₂ (η : H) : Function.Injective (pe KH KA η) := fun p q e => by
  have := Prod.ext_iff.1 ((QuotientGroup.prodEquiv KH KA).symm.injective e)
  exact Prod.ext (smul_left_cancel _ this.1) this.2
theorem exists_pe_eq (η : H) (x : (H × A) ⧸ KH.prod KA) : ∃ p, pe KH KA η p = x := by
  induction x using QuotientGroup.induction_on with | H x => ?_
  exact ⟨((η * x.1 : H), x.2), by rw [pe_mk_eq_inv_mul]; simp⟩
theorem pe_conj_smul (η : H) (t : H × A) (p : (H ⧸ KH) × A ⧸ KA) :
    pe KH KA η ((η * t.1 * η⁻¹) • p.1, t.2 • p.2) = t • pe KH KA η p := by
  obtain ⟨x, y⟩ := p
  induction x using QuotientGroup.induction_on with | H x => ?_
  induction y using QuotientGroup.induction_on with | H y => ?_
  simp only [Quotient.smul_mk, pe_mk_eq_inv_mul, smul_eq_mul]
  congr 1
  ext <;> simp [mul_assoc]
theorem IsBiInvariantUnder₂.prod (hF : IsBiInvariantUnder₂ KH F) (hf : IsBiInvariantUnder₂ KA f) : IsBiInvariantUnder₂ (KH.prod KA) fun g => F g.1 * f g.2 := fun a ha g => by
  simp [hF _ ha.1, hf _ ha.2]
theorem cf_prod_pe_eq_mul (hF : IsBiInvariantUnder₂ KH F) (hf : IsBiInvariantUnder₂ KA f) (η : H) (γ : H × A) (p : (H ⧸ KH) × A ⧸ KA) :
    cf (KH.prod KA) (fun g => F g.1 * f g.2) γ (pe KH KA η p) =
      cf KH F (η * γ.1 * η⁻¹) p.1 * cf KA f γ.2 p.2 := by
  obtain ⟨x, y⟩ := p
  induction x using QuotientGroup.induction_on with | H x => ?_
  induction y using QuotientGroup.induction_on with | H y => ?_
  simp [pe_mk_eq_inv_mul, cf_mk_eq_apply_conj hF, cf_mk_eq_apply_conj hf, cf_mk_eq_apply_conj (hF.prod hf), mul_assoc]
theorem IsComplexHeckeFunction.prod (hF : IsComplexHeckeFunction KH F) (hf : IsComplexHeckeFunction KA f) : IsComplexHeckeFunction (KH.prod KA) fun g => F g.1 * f g.2 := by
  refine ⟨IsBiInvariantUnder₂.prod hF.1 hf.1, ((hF.2.prod hf.2).image (pe KH KA 1)).subset fun δ hδ => ?_⟩
  refine ⟨(δ.out.1, δ.out.2), ⟨?_, ?_⟩, by rw [pe_mk_eq_inv_mul]; simp⟩
  · exact (IsBiInvariantUnder₂.mk hF.1 _).trans_ne (left_ne_zero_of_mul hδ)
  · exact (IsBiInvariantUnder₂.mk hf.1 _).trans_ne (right_ne_zero_of_mul hδ)
theorem trans {T : Type} [Group T] [MulAction T (H ⧸ KH)] [MulAction T (A ⧸ KA)] {Δ : Subgroup (H × A)}
    {γ : H × A} (η : H) (j : T ≃* ↥(Δ ⊓ Subgroup.centralizer {γ}))
    (hp : ∀ (t : T) (y : H ⧸ KH), t • y = (η * (j t).1.1 * η⁻¹) • y)
    (hq : ∀ (t : T) (y : A ⧸ KA), t • y = (j t).1.2 • y) :
    (∀ (t : T) p, pe KH KA η (t • p) = j t • pe KH KA η p) ∧
    (Fin2 Δ (KH.prod KA) → ∀ p : (H ⧸ KH) × A ⧸ KA, Finite (stabilizer T p)) ∧
    ∀ f : A → ℂ, IsBiInvariantUnder₂ KH F → IsBiInvariantUnder₂ KA f → (orb (Δ ⊓ Subgroup.centralizer {γ}) (KH.prod KA) (fun g => F g.1 * f g.2) γ =
      weightedOrbitSum₃ T ((H ⧸ KH) × A ⧸ KA) fun p => cf KH F (η * γ.1 * η⁻¹) p.1 * cf KA f γ.2 p.2) ∧
    ({ω : orbitRel.Quotient ↥(Δ ⊓ Subgroup.centralizer {γ}) ((H × A) ⧸ KH.prod KA) |
      (fun g : H × A => F g.1 * f g.2) (ω.out.out⁻¹ * γ * ω.out.out) ≠ 0}.Finite →
      InFinitelyManyOrbits T fun p : (H ⧸ KH) × A ⧸ KA => cf KH F (η * γ.1 * η⁻¹) p.1 * cf KA f γ.2 p.2 ≠ 0) := by
  have e : ∀ (t : T) p, pe KH KA η (t • p) = j t • pe KH KA η p := fun t p => by
    rw [show t • p = (t • p.1, t • p.2) from rfl, hp, hq]; exact pe_conj_smul _ _ _
  refine ⟨e, fun h p => ?_, fun f hF hf => ?_⟩
  · have := h.stab (T := Δ ⊓ Subgroup.centralizer {γ}) inf_le_left (pe KH KA η p)
    exact Finite.of_injective (β := stabilizer ↥(Δ ⊓ Subgroup.centralizer {γ}) (pe KH KA η p))
      (fun t => ⟨j t.1, (e _ _).symm.trans (congrArg _ t.2)⟩)
      fun _ _ u => Subtype.ext (j.injective (Subtype.mk.inj u))
  have inv := fun (t : ↥(Δ ⊓ Subgroup.centralizer {γ})) x => cf_smul_of_commute (hF.prod hf) (mem_cen.1 t.2).2 x
  refine ⟨?_, fun hh => ?_⟩
  · simp only [← cf_prod_pe_eq_mul hF hf]
    exact owI j _ (pe_injective₂ η) e (cf _ _ γ) inv fun y _ => exists_pe_eq η y
  · obtain ⟨W, a, b⟩ := InFinitelyManyOrbits.of (Φ := cf _ _ γ) inv hh
    refine ⟨_, a.preimage (pe_injective₂ η).injOn, fun p hp => ?_⟩
    obtain ⟨t, ht⟩ := b (pe KH KA η p) (by show cf _ _ γ (pe KH KA η p) ≠ 0; rwa [cf_prod_pe_eq_mul hF hf])
    exact ⟨j.symm t, by simpa [e] using ht⟩
end
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {H A A' : Type} [Group H] [Group A] [Group A'] {KH : Subgroup H} {KA : Subgroup A} {KA' : Subgroup A'}
  {F : H → ℂ} {f : A → ℂ} {f' : A' → ℂ}
theorem cen_fst {z : H × A} (h : z ∈ Subgroup.center (H × A)) (x : H) : x * z.1 = z.1 * x :=
  (Prod.ext_iff.1 (Subgroup.mem_center_iff.1 h (x, 1))).1
theorem cen_snd {z : H × A} (h : z ∈ Subgroup.center (H × A)) (x : A) : x * z.2 = z.2 * x :=
  (Prod.ext_iff.1 (Subgroup.mem_center_iff.1 h (1, x))).2
theorem mat_con (hO : OwF) (hT : TrW) {Δ : Subgroup (H × A)} {Δ' : Subgroup (H × A')} {E : Set (H × A)}
    {R : H × A → H × A' → Prop} {z : H × A} {z' : H × A'} (hM : Mat Δ Δ' E R z z') (hz : z.1 ∈ KH)
    (hF : IsComplexHeckeFunction KH F) (hf : IsComplexHeckeFunction KA f) (hf' : IsComplexHeckeFunction KA' f') (h2 : Fin2 Δ' (KH.prod KA'))
    (hA : Finite (A ⧸ (Subgroup.zpowers z.2 ⊔ KA))) [KA.Normal] (n1 : ∀ n : ℤ, z.2 ^ n ∈ KA → n = 0)
    (n2 : ∀ n : ℤ, z'.2 ^ n ∈ KA' → n = 0)
    (fr : ∀ γ ∈ E, ∀ x, ∀ t ∈ Δ, t * γ = γ * t → x⁻¹ * t * x ∈ KH.prod KA → t = 1) {U : Set A} {Ω : Set A'}
    (hU : ∀ a, f a ≠ 0 → a ∈ U) (hΩ : IsComplexHeckeFunction KA' (Ω.indicator 1))
    (hRΩ : ∀ γ γ', R γ γ' → (∃ y, y⁻¹ * γ.2 * y ∈ U) → ∃ y, y⁻¹ * γ'.2 * y ∈ Ω) {κ : ℂ}
    (hκ : ∀ γ γ', R γ γ' → orb (Subgroup.zpowers z.2) KA f γ.2 = κ * orb (Subgroup.zpowers z'.2) KA' f' γ'.2)
    {γ : H × A} {γ' : H × A'} (hR : R γ γ') :
    InFinitelyManyOrbits ↥(Δ ⊓ Subgroup.centralizer {γ}) (fun x : (H × A) ⧸ KH.prod KA => ∃ g : H × A, (g : (H × A) ⧸ KH.prod KA) = x ∧
      F (g⁻¹ * γ * g).1 ≠ 0 ∧ ∃ y, y⁻¹ * γ.2 * y ∈ U) ∧
    orb (Δ ⊓ Subgroup.centralizer {γ}) (KH.prod KA) (fun g => F g.1 * f g.2) γ =
      κ * orb (Δ' ⊓ Subgroup.centralizer {γ'}) (KH.prod KA') (fun g => F g.1 * f' g.2) γ' := by
  obtain ⟨hγ, hγ'⟩ := hM.mem _ _ hR
  obtain ⟨η, jj, e1, e2, e3⟩ := hM.tor _ _ hR
  let T := ↥(Δ ⊓ Subgroup.centralizer {γ})
  let _ : MulAction T (H ⧸ KH) := compHom _ ((MonoidHom.fst H A).comp (Subgroup.subtype _))
  let _ : MulAction T (A ⧸ KA) := compHom _ ((MonoidHom.snd H A).comp (Subgroup.subtype _))
  let _ : MulAction T (A' ⧸ KA') := compHom _ ((MonoidHom.snd H A').comp ((Subgroup.subtype _).comp jj.toMonoidHom))
  have : Nonempty (A ⧸ KA) := ⟨((1 : A) : A ⧸ KA)⟩
  have L := trans (KH := KH) (KA := KA) (F := F) (T := T) 1 (MulEquiv.refl _)
    (fun t y => by rw [one_mul, inv_one, mul_one]; rfl) fun t y => rfl
  have L' := trans (KH := KH) (KA := KA') (F := F) (T := T) η jj (fun t y => by rw [← e2 t]; rfl) fun t y => rfl
  simp only [one_mul, inv_one, mul_one, ← e1] at L L'
  have hc : ∀ t : T, t.1 * γ = γ * t.1 := fun t => (mem_cen.1 t.2).2
  have hc' : ∀ t : T, (jj t).1 * γ' = γ' * (jj t).1 := fun t => (mem_cen.1 (jj t).2).2
  let ζ : T := ⟨z, mem_cen.2 ⟨hM.zm.1, (Subgroup.mem_center_iff.1 hM.zm.2 γ).symm⟩⟩
  have hζ : ∀ y : H ⧸ KH, ζ • y = y := fun y => smul_fix.2 (by
    show _ * z.1 * _ ∈ KH
    rw [mul_assoc, ← cen_fst hM.zm.2, inv_mul_cancel_left]; exact hz)
  have hz2 : ∀ (n : ℤ) (x : A ⧸ KA), ζ ^ n • x = z.2 ^ n • x := fun n x => by
    show (MonoidHom.snd H A) ((ζ ^ n : T) : H × A) • x = _
    rw [SubgroupClass.coe_zpow, map_zpow]; rfl
  have hz2' : ∀ (n : ℤ) (x : A' ⧸ KA'), ζ ^ n • x = z'.2 ^ n • x := fun n x => by
    show ((jj (ζ ^ n)) : H × A').2 • x = _
    rw [map_zpow, SubgroupClass.coe_zpow, e3 ζ rfl]; exact congrArg (· • x) (map_zpow (MonoidHom.snd H A') z' n)
  have z1 : ∀ (n : ℤ) (x : A ⧸ KA), ζ ^ n • x = x → n = 0 := fun n x h =>
    cen_free (cen_snd hM.zm.2) n1 n x ((hz2 n x).symm.trans h)
  have z2 : ∀ (n : ℤ) (x : A' ⧸ KA'), ζ ^ n • x = x → n = 0 := fun n x h =>
    cen_free (cen_snd hM.zm'.2.1) n2 n x ((hz2' n x).symm.trans h)
  have hfZ : InFinitelyManyOrbits (Subgroup.zpowers ζ) fun _ : A ⧸ KA => True := by
    obtain ⟨W, hW, h⟩ := cen_fin (cen_snd hM.zm.2) hA
    refine ⟨W, hW, fun x _ => ?_⟩
    obtain ⟨n, hn⟩ := h x
    exact ⟨⟨_, n, rfl⟩, by show ζ ^ n • x ∈ W; rw [hz2]; exact hn⟩
  have Fa : InFinitelyManyOrbits T fun p : (H ⧸ KH) × A ⧸ KA => cf KH F γ.1 p.1 ≠ 0 ∧ ∃ y, y⁻¹ * γ.2 * y ∈ U := by
    by_cases hy : ∃ y, y⁻¹ * γ.2 * y ∈ U
    · obtain ⟨y1, hy1⟩ := hRΩ γ γ' hR hy
      have Q := (L'.2.2 (Ω.indicator 1) hF.1 hΩ.1).2 ((hT _ Δ' _ _ (hF.prod hΩ) h2).2.1 γ' hγ')
      refine (Q.swap (P := fun y => cf KH F γ.1 y ≠ 0) (y1 : A' ⧸ KA') (fun y hy' => ?_) ζ hζ hfZ).mono
        fun p hp => hp.1
      rw [cf_mk_eq_apply_conj hΩ.1, Set.indicator_of_mem hy1]; simpa using hy'
    · exact ⟨∅, Set.finite_empty, fun p hp => (hy hp.2).elim⟩
  refine ⟨Fa.map id (pe KH KA 1) L.1 fun x ⟨g, hg, h1, h2⟩ => ⟨((g.1 : H ⧸ KH), (g.2 : A ⧸ KA)), ⟨?_, h2⟩, ?_⟩, ?_⟩
  · rw [cf_mk_eq_apply_conj hF.1]; simpa [mul_assoc] using h1
  · rw [pe_mk_eq_inv_mul, ← hg]; simp
  rw [(L.2.2 f hF.1 hf.1).1, (L'.2.2 f' hF.1 hf'.1).1]
  refine mat_abs hO ζ _ _ _ κ (fun t y => cf_smul_of_commute hF.1 (Prod.ext_iff.1 (hc t)).1 y)
    (fun t y => cf_smul_of_commute hf.1 (Prod.ext_iff.1 (hc t)).2 y) (fun t y => cf_smul_of_commute hf'.1 (Prod.ext_iff.1 (hc' t)).2 y)
    hζ hfZ (fun t y x hy hx => Subtype.ext (fr γ hγ (y.out, x.out) t.1 (mem_cen.1 t.2).1 (hc t)
      (Subgroup.mem_prod.2 ⟨(smul_fix (t := t.1.1)).1 hy, (smul_fix (t := t.1.2)).1 hx⟩))) (L'.2.1 h2)
    (Fa.mono fun p hp => ⟨left_ne_zero_of_mul hp, _, hU _ (right_ne_zero_of_mul hp)⟩)
    ((L'.2.2 f' hF.1 hf'.1).2 ((hT _ Δ' _ _ (hF.prod hf') h2).2.1 γ' hγ')) z1 z2 ?_
  rw [ow_zpowers_eq_ow_zpowers ζ z.2 hz2 z1, ow_zpowers_eq_ow_zpowers ζ z'.2 hz2' z2]
  exact hκ γ γ' hR
theorem orb_centralizer_prod_eq_zero (hO : OwF) (hT : TrW) {Δ' : Subgroup (H × A')} (hF : IsComplexHeckeFunction KH F) (hf' : IsComplexHeckeFunction KA' f')
    (h2 : Fin2 Δ' (KH.prod KA')) {γ' : H × A'} (hγ' : γ' ∈ Δ')
    (h0 : ∀ x : H, F (x⁻¹ * γ'.1 * x) ≠ 0 → ∀ S : Subgroup A',
      (∀ a ∈ S, a * γ'.2 = γ'.2 * a) → (∀ y : A' ⧸ KA', Finite (stabilizer S y)) →
      {ω : orbitRel.Quotient S (A' ⧸ KA') | f' (ω.out.out⁻¹ * γ'.2 * ω.out.out) ≠ 0}.Finite →
      orb S KA' f' γ'.2 = 0) :
    orb (Δ' ⊓ Subgroup.centralizer {γ'}) (KH.prod KA') (fun g => F g.1 * f' g.2) γ' = 0 := by
  let T := ↥(Δ' ⊓ Subgroup.centralizer {γ'})
  let _ : MulAction T (H ⧸ KH) := compHom _ ((MonoidHom.fst H A').comp (Subgroup.subtype _))
  let _ : MulAction T (A' ⧸ KA') := compHom _ ((MonoidHom.snd H A').comp (Subgroup.subtype _))
  have : Nonempty (A' ⧸ KA') := ⟨((1 : A') : A' ⧸ KA')⟩
  have L := trans (KH := KH) (KA := KA') (F := F) (T := T) 1 (MulEquiv.refl _)
    (fun t y => by rw [one_mul, inv_one, mul_one]; rfl) fun t y => rfl
  simp only [one_mul, inv_one, mul_one] at L
  have hc : ∀ t : T, t.1 * γ' = γ' * t.1 := fun t => (mem_cen.1 t.2).2
  rw [(L.2.2 f' hF.1 hf'.1).1]
  refine orbitSum_prod_eq_zero hO ((MonoidHom.snd H A').comp (Subgroup.subtype _)) (fun _ _ => rfl) _ _
    (fun t y => cf_smul_of_commute hF.1 (Prod.ext_iff.1 (hc t)).1 y) (fun t y => cf_smul_of_commute hf'.1 (Prod.ext_iff.1 (hc t)).2 y)
    (L.2.1 h2) ((L.2.2 f' hF.1 hf'.1).2 ((hT _ Δ' _ _ (hF.prod hf') h2).2.1 γ' hγ')) fun y hy S hS h3 h4 =>
      h0 y.out hy S (fun a ha => ?_) h3 h4
  obtain ⟨t, rfl⟩ := hS ha
  exact (Prod.ext_iff.1 (hc t)).2
end
theorem finsum_finsum_fiber {I C : Type} [Finite I] (cl : I → C) (Ψ : I → ℂ) :
    ∑ᶠ c, ∑ᶠ α ∈ {α | cl α = c}, Ψ α = ∑ᶠ α, Ψ α := by
  have := Fintype.ofFinite I
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image cl) _ fun c hc => ?_, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image cl) (fun α _ => Finset.mem_image_of_mem cl
      (Finset.mem_univ α)) Ψ]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [← finsum_mem_coe_finset, Finset.coe_filter]
    simp
  · obtain ⟨α, hα, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hc
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨α, Finset.mem_univ _, hα⟩)
theorem cc_out {G : Type} [Group G] (c : ConjClasses G) : ConjClasses.mk c.out = c :=
  (ConjClasses.quotient_mk_eq_mk _).symm.trans (Quotient.out_eq c)
theorem cc_iff {G : Type} [Group G] {Δ : Subgroup G} (a b : Δ) :
    ConjClasses.mk a = ConjClasses.mk b ↔ ∃ g ∈ Δ, (b : G) = g * a * g⁻¹ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g, g.2, rfl⟩
  · rintro ⟨g, hg, e⟩; exact ⟨⟨g, hg⟩, Subtype.ext e.symm⟩
theorem cmp (hO : OwF) (hT : TrW) : Cmp := by
  intro H A A' _ _ _ Δ Δ' E R z z' KH KA KA' F f f' U Ω κ hM hz hF hf hf' h2 hA hN n1 n2 fr hU _ hΩ hRΩ hκ h0 I j hj
  have hTr := hT (H × A') Δ' (KH.prod KA') _ (hF.prod hf') h2
  have hTΩ := hT (H × A') Δ' (KH.prod KA') _ (hF.prod hΩ) h2
  let γa : I → H × A := fun α => (j α).1 * (j α).2 * (j α).1⁻¹
  have hγa : ∀ α, γa α ∈ E := fun α => (hj.mem α).1
  choose γ'a hγ'a using fun α => hM.ex _ (hγa α)
  let cl : I → ConjClasses Δ' := fun α => ConjClasses.mk ⟨γ'a α, (hM.mem _ _ (hγ'a α)).2⟩
  have hRc : ∀ α c, cl α = c → R (γa α) ((c.out : Δ') : H × A') := fun α c e => by
    rw [← cc_out c] at e
    obtain ⟨g, hg, e⟩ := (cc_iff _ _).1 e
    rw [e]; exact hM.cj' _ _ (hγ'a α) g hg
  have key : ∀ c : ConjClasses Δ', {α | cl α = c}.Finite ∧ ∑ᶠ α ∈ {α | cl α = c}, F (j α).2.1 * f (j α).2.2 =
      κ * orb (Δ' ⊓ Subgroup.centralizer {((c.out : Δ') : H × A')}) (KH.prod KA') (fun g => F g.1 * f' g.2)
        (c.out : Δ') := fun c => by
    by_cases hm : ∃ γ, R γ ((c.out : Δ') : H × A')
    · obtain ⟨γ, hR⟩ := hm
      have hγ := (hM.mem _ _ hR).1
      have hs : {α | cl α = c} = {α | ∃ δ ∈ Δ, γ = δ * γa α * δ⁻¹} := Set.ext fun α => by
        rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hM.iff _ _ _ _ (hγ'a α) hR]
        conv_lhs => rw [← cc_out c]
        exact cc_iff _ _
      have M := mat_con hO hT hM hz hF hf hf' h2 hA n1 n2 fr hU hΩ hRΩ hκ hR
      rw [hs]
      refine ⟨hj.fin hγ M.1 fun x hx => ⟨x, rfl, hx.1, x.2, hx.2⟩, ?_⟩
      rw [← M.2]
      exact hj.sum hγ (F := fun g : H × A => F g.1 * f g.2) (hF.prod hf).1 (fun g hg => ⟨left_ne_zero_of_mul hg, hU _ (right_ne_zero_of_mul hg)⟩)
        (fr γ hγ)
    · have he : {α | cl α = c} = ∅ := Set.eq_empty_of_forall_notMem fun α hα => hm ⟨_, hRc α c hα⟩
      rw [he, orb_centralizer_prod_eq_zero hO hT hF hf' h2 (c.out : Δ').2 fun x hx S => h0 _ (c.out : Δ').2 hm x hx S]
      simp
  have fin : Finite I := by
    refine Set.finite_univ_iff.1 ((hTΩ.1.biUnion fun c _ => (key c).1).subset fun α _ =>
      Set.mem_biUnion (x := cl α) ?_ rfl)
    obtain ⟨η, -, e1, -⟩ := hM.tor _ _ (hRc α _ rfl)
    obtain ⟨y1, hy1⟩ := hRΩ _ _ (hRc α _ rfl) ⟨(j α).1.2, by simpa [γa, mul_assoc] using ((hj.mem α).2).2⟩
    refine ⟨(η⁻¹ * (j α).1.1, y1), mul_ne_zero ?_ ?_⟩
    · have := ((hj.mem α).2).1
      simp only [γa, Prod.fst_mul, Prod.fst_inv] at e1
      convert this using 2
      simp only [Prod.fst_mul, Prod.fst_inv, mul_inv_rev, inv_inv]
      rw [show (j α).2.1 = (j α).1.1⁻¹ * ((j α).1.1 * (j α).2.1 * (j α).1.1⁻¹) * (j α).1.1 by group, e1]
      group
    · simp [Set.indicator_of_mem hy1]
  refine ⟨fin, ?_⟩
  rw [hTr.2.2, ← finsum_finsum_fiber cl, ← smul_eq_mul κ, smul_finsum]
  exact finsum_congr fun c => (key c).2
end HilbertGaloisRepresentation
end
end
