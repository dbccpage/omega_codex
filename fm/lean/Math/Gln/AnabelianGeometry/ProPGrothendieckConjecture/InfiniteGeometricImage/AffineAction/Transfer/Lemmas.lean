import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Transfer.FiniteSetDetection

noncomputable section
namespace ProPGrothendieck.SO.A
open MulAction Subgroup Topology Filter Multiplicative AbsoluteGrothendieck.SecondMomentDistributions PadicInt ProPGrothendieck.SO.V
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B]
variable (p) in
abbrev hzQ := ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup
instance : DiscreteTopology (hzQ p) := QuotientAddGroup.discreteTopology (by convert IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero using 1; ext; simp)
variable (p) in
def SmallIndexNormsVanishModP (F : Subgroup B) (m : ℕ) : Prop := ∀ (X : Type) [Fintype X] [MulAction B X] (y : B → X → ℤ_[p]), IsCoinducedCocycle y → (∀ x : X, F ≤ stabilizer B x ∧ F.relIndex (stabilizer B x) < p ^ m) → ∀ g, (p : ℤ_[p]) ∣ ∑ x, y g x
def hzY (p : ℕ) [Fact p.Prime] (X : Type) := X → ℤ_[p]
theorem exists_padicInt_lift_of_quotient_eq_zero {X : Type} [MulAction B X] {y : B → X → ℚ_[p]} (h : IsCoinducedCocycle y) (k : ∀ g x, (y g x : hzQ p) = 0) : ∃ z : B → X → ℤ_[p], IsCoinducedCocycle z ∧ ∀ g x, (z g x : ℚ_[p]) = y g x :=
  ⟨fun g x => ⟨_, (QuotientAddGroup.eq_zero_iff _).1 (k g x)⟩, ⟨fun x => (h.1 x).subtype_mk _, fun g l x => Subtype.ext (h.2 g l x)⟩, fun _ _ => rfl⟩
variable [MeasureValuedCocycles.Pf B] {t : Finset B} (pr : ProP p B) (de : Dense (Subgroup.closure (t : Set B) : Set B)) {F : Subgroup B} (o : IsOpen (F : Set B)) (fr : IsFreeProPQuotient p (⊥ : Subgroup F))
include pr de o fr
theorem exists_padic_lift_of_le_stabilizer {Z : Type} [MulAction B Z] (hZ : ∀ z : Z, F ≤ stabilizer B z) {E : B → Z × B ⧸ F → hzQ p} (h : IsCoinducedCocycle E) : ∃ e : B → Z × B ⧸ F → ℚ_[p], IsCoinducedCocycle e ∧ ∀ g a, (e g a : hzQ p) = E g a := by
  obtain ⟨n, x, dx, -, -, H, -⟩ := property_of_open_subgroup fz_holds pr de o fr
  choose u cu eu using fun i => H (Pi.mulSingle i (ofAdd 1))
  have : ∀ z : Z, ∃ μ : F →* Multiplicative ℚ_[p], Continuous μ ∧ ∀ f, ((μ f).toAdd : hzQ p) = E f (z, (1 : B)) := fun z => by
    obtain ⟨ν, cν, eν⟩ := h.hom (O := F) (s := (z, (1 : B))) fun f m => Prod.ext (hZ z m) (by simpa using inv_smul_mk_one_of_mem (inv_mem m))
    let μ : F →* Multiplicative ℚ_[p] := .mk' (fun f => ofAdd (∑ i, (ν (x i)).toAdd.out * (u i f).toAdd)) fun a b => by simp [mul_add, Finset.sum_add_distrib]
    have cμ : Continuous μ := continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_subtype_val.comp (cu i)))
    refine ⟨μ, cμ, fun f => congrArg toAdd ((congrFun (Continuous.ext_on dx (continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp (continuous_toAdd.comp cμ))) cν (MonoidHom.eqOn_closure (f := (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (PadicInt.subring p).toAddSubgroup)).comp μ) ?_)) f).trans (eν f))⟩
    rintro _ ⟨j, rfl⟩
    have q : ∀ i, u i (x j) = _ := fun i => congrFun (eu i) j
    exact (congrArg (fun r : ℚ_[p] => ofAdd (r : hzQ p)) (show ∑ i, (ν (x i)).toAdd.out * (u i (x j)).toAdd = (ν (x j)).toAdd.out by rw [Finset.sum_eq_single j (fun i _ r => by simp [q, r.symm]) (by simp)]; simp [q])).trans (congrArg ofAdd (ν (x j)).toAdd.out_eq')
  choose μ cμ eμ using this
  let σ : V.Sc F := ⟨Quotient.out, Quotient.out_eq⟩
  have := QuotientGroup.discreteTopology o
  let _ : TopologicalSpace Z := ⊥
  have : DiscreteTopology Z := ⟨rfl⟩
  have : ContinuousSMul B Z := continuousSMul_iff_stabilizer_isOpen.2 fun z => isOpen_mono (hZ z) o
  refine ⟨fun g a => (E a.2.out a).out - (E (g⁻¹ • a).2.out (g⁻¹ • a)).out + (μ (a.2.out⁻¹ • a.1) (ka σ g a.2)).toAdd, ⟨fun a => (continuous_const.sub ((continuous_of_discreteTopology (f := fun a : Z × B ⧸ F => (E a.2.out a).out)).comp (continuous_inv.smul continuous_const))).add ((cμ _).comp (continuous_sectionCocycle₂ o σ _)), fun g k a => ?_⟩, fun g a => ?_⟩
  · have : (g⁻¹ • a.2).out⁻¹ • g⁻¹ • a.1 = a.2.out⁻¹ • a.1 := by simpa [ka, σ, mul_smul] using hZ (a.2.out⁻¹ • a.1) (inv_mem (ka σ g a.2).2)
    simp only [this, sectionCocycle_mul₃, map_mul, toAdd_mul, mul_inv_rev, mul_smul, Prod.smul_snd, Prod.smul_fst]; ring
  have := (h.2 g (g⁻¹ • a).2.out a).symm.trans ((congrArg (E · a) (by simp [ka, σ, mul_assoc])).trans (h.2 a.2.out (ka σ g a.2) a))
  rw [show a.2.out⁻¹ • a = (a.2.out⁻¹ • a.1, ((1 : B) : B ⧸ F)) from Prod.ext rfl (inv_smul_eq_iff.2 (by simp))] at this
  simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', eμ]
  linear_combination (norm := abel) -this
theorem eq_one_of_pow_prime_eq_one₂ : ∀ z ∈ F, z ^ p = 1 → z = 1 := fun z m e => by_contra fun n => (property_of_open_subgroup fc_holds₃ pr de o fr ⟨z, m⟩ fun q => n (congrArg Subtype.val q)).1 (Subtype.ext e)
theorem prime_dvd_sum_of_vanish_on_centralizers [n : F.Normal] {F₁ : Subgroup B} [n₁ : F₁.Normal] (le : F ≤ F₁) (i : F.relIndex F₁ = p) {b} (b1 : b ∈ F₁) (ce : ∀ g : B ⧸ F, g * b = b * g) {m} (hy : SmallIndexNormsVanishModP p F m) {X : Type} [Fintype X] [MulAction B X] {y : B → X → ℤ_[p]} (gy : IsCoinducedCocycle y)
    (hX : ∀ x : X, F₁ ≤ stabilizer B x ∧ F₁.relIndex (stabilizer B x) < p ^ m) (k : ∀ c, c ^ p = 1 → b⁻¹ * c ∈ F → ∀ z ∈ F₁, z * c = c * z → ∀ x, y z x = 0) (g : B) : (p : ℤ_[p]) ∣ ∑ x, y g x := by
  classical
  have := F.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (B ⧸ F)
  have := QuotientGroup.discreteTopology o
  have := finiteIndex_of_isOpen_subgroup (isOpen_mono le o)
  have tf := fun (A : Subgroup B) (_ : Finite A) => eq_one_of_mem_finite_of_torsionFree pr (eq_one_of_pow_prime_eq_one₂ pr de o fr) A
  have fP : ∀ (g : B) (q : B ⧸ F), g • q = q ↔ g ∈ F := fun g => QuotientGroup.mk_surjective.forall.2 fun x => show (g : B ⧸ F) * x = x ↔ _ by simp
  let Ξ : SubMulAction B (Set (B ⧸ F)) := ⟨{T | stabilizer B T ⊓ F₁ ≤ F}, fun g T h a q => by simpa [mul_assoc] using n.conj_mem _ (h (x := g⁻¹ * a * g) ⟨show (g⁻¹ * a * g) • T = T by rw [mul_smul, mul_smul, show a • g • T = g • T from q.1, inv_smul_smul], n₁.conj_mem' _ q.2 g⟩) g⟩
  have fΞ : ∀ A : Subgroup B, A ⊓ F₁ ≤ F → ∃ T : Ξ, A ≤ stabilizer B T := fun A h => ⟨⟨orbit A (1 : B ⧸ F), fun g q => by
    obtain ⟨a, e⟩ := (Eq.le q.1 (Set.smul_mem_smul_set (mem_orbit_self _)) :)
    have e' : a.1⁻¹ * g ∈ F := by simpa using QuotientGroup.eq.1 e
    simpa using mul_mem (h ⟨a.2, show a.1 ∈ F₁ by simpa using F₁.mul_mem q.2 (F₁.inv_mem (le e'))⟩) e'⟩, fun a m => Subtype.ext (smul_orbit (⟨a, m⟩ : A) _)⟩
  have hΞ : ∀ T : Ξ, F ≤ stabilizer B T := fun T a m => Subtype.ext ((Set.image_congr fun q _ => (fP a q).2 m).trans (Set.image_id' _))
  have := Fintype.ofFinite Ξ
  let _ : TopologicalSpace Ξ := ⊥
  have : DiscreteTopology Ξ := ⟨rfl⟩
  have : ContinuousSMul B Ξ := continuousSMul_iff_stabilizer_isOpen.2 fun z => isOpen_mono (hΞ z) o
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have : ContinuousSMul B X := continuousSMul_iff_stabilizer_isOpen.2 fun z => isOpen_mono (le.trans (hX z).1) o
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (B ⧸ F) := ⟨_, rfl⟩
  have N0 : N ≠ 0 := hN ▸ Fintype.card_ne_zero
  have y1 : ∀ x, y 1 x = 0 := fun x => by simpa using gy.2 1 1 x
  let _ : TopologicalSpace (hzY p X) := Pi.topologicalSpace
  have : CompactSpace (hzY p X) := Pi.compactSpace
  have : T2Space (hzY p X) := Pi.t2Space
  have : TotallyDisconnectedSpace (hzY p X) := Pi.totallyDisconnectedSpace
  let _ : MulAction B (hzY p X) := { smul := fun g v x => N * y g x + v (g⁻¹ • x), one_smul := fun v => funext fun x => show N * y 1 x + v (1⁻¹ • x) = _ by simp [y1]
                                     mul_smul := fun g l v => funext fun x => show N * y (g * l) x + v ((g * l)⁻¹ • x) = N * y g x + (N * y l _ + v (l⁻¹ • g⁻¹ • x)) by rw [gy.2, mul_inv_rev, mul_smul]; ring }
  have : ContinuousSMul B (hzY p X) := ⟨continuous_pi fun x => (continuous_const.mul ((gy.1 x).comp continuous_fst)).add ((continuous_prod_of_discrete_left (f := fun a : X × (X → ℤ_[p]) => a.2 a.1).2 fun x => continuous_apply x).comp ((continuous_fst.inv.smul continuous_const).prodMk continuous_snd))⟩
  let _ : MulAction B {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} :=
    { smul := fun g c => ⟨g * c.1 * g⁻¹, by rw [conj_pow, c.2.1]; simp, QuotientGroup.eq.1 (by simp [← QuotientGroup.eq.2 c.2.2, ce])⟩
      one_smul := fun c => Subtype.ext (show 1 * c.1 * 1⁻¹ = _ by simp)
      mul_smul := fun g k c => Subtype.ext (show g * k * c.1 * (g * k)⁻¹ = g * (k * c.1 * k⁻¹) * g⁻¹ by group) }
  have : ContinuousSMul B {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} := ⟨continuous_induced_rng.2 ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv)⟩
  have : CompactSpace {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} := isCompact_iff_compactSpace.1 ((isClosed_eq (continuous_pow p) continuous_const).inter ((isClosed_of_isOpen F o).preimage (continuous_const_mul _))).isCompact
  have : ContinuousSMul B ({c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} ⊕ Ξ × hzY p X) := ⟨((continuous_smul.sumMap continuous_smul).comp Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨g, _ | _⟩ <;> rfl)⟩
  have st : ∀ (c : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F}) g, g ∈ stabilizer B (.inl c : _ ⊕ Ξ × hzY p X) ↔ g * c = c * g := fun c g => Sum.inl_injective.eq_iff.trans (Subtype.ext_iff.trans mul_inv_eq_iff_eq_mul)
  have pw : ∀ A : Subgroup B, ¬ A ⊓ F₁ ≤ F → ∃ c ∈ A, b⁻¹ * c ∈ F := fun A h => by
    obtain ⟨a, q, r⟩ := SetLike.not_le_iff_exists.1 h
    obtain ⟨j, e⟩ := (d1_bi (F := F.subgroupOf F₁) i (x := (⟨a, q.2⟩ : F₁)) (mt (QuotientGroup.eq_one_iff _).1 r)).2 (⟨b, b1⟩ : F₁)
    exact ⟨_, pow_mem q.1 j.1, (QuotientGroup.eq (s := F.subgroupOf F₁) (a := ⟨b, b1⟩) (b := (⟨a, q.2⟩ : F₁) ^ j.1)).1 e.symm⟩
  have sq : IsSmoothPrimaryTorsion p (1 : Representation ℤ B (hzQ p)) := sh_one (QuotientAddGroup.mk_surjective.forall.2 fun r => ((((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).mul_const ‖r‖).eventually (ge_mem_nhds (by simp : 0 * ‖r‖ < 1))).exists).imp fun j e =>
    (QuotientAddGroup.eq_zero_iff (p ^ j • r)).2 (by simpa using e))
  have s0 := (sq.fn (S := B ⧸ F)).kr (sum_map_equivariant _ 1)
  have cN : ∀ r : ℚ_[p], sm (B ⧸ F) (hzQ p) (.const _ (r / N : ℚ_[p])) = r := fun r => by
    rw [show sm (B ⧸ F) (hzQ p) (.const _ (r / N : ℚ_[p])) = (N • (r / N) : ℚ_[p]) by simp [sm, ← hN, -nsmul_eq_mul], nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N0)]
  have a0 : ∀ A : Subgroup B, Finite A → CocyclesAreCoboundariesOn (kr _ _ (sum_map_equivariant (B ⧸ F) (1 : Representation ℤ B (hzQ p)))) A := fun A f d z => by
    obtain ⟨w, e⟩ := exists_coboundary_of_stabilizer_vanishing sq (Set.toFinite _).isClosed (d := fun g => (d g).1) ⟨z.1.comp _, fun g a k b => congrArg Subtype.val (z.2 g a k b)⟩ fun q => .inl fun a m r => by rw [tf A f a m ((fP a q).1 r), z.one]; rfl
    exact ⟨⟨w - .const _ ((sm _ _ w).out / N : ℚ_[p]), by simp [cN]⟩, fun g m => Subtype.ext ((e g m).trans (LocallyConstant.ext fun q => (sub_sub_sub_cancel_right ..).symm))⟩
  have fi : ∀ {A A' : Subgroup B}, Finite A → A' ≤ A → Finite A' := fun _ l => .of_injective _ (inclusion_injective l)
  obtain ⟨T₀, -⟩ := fΞ ⊥ (by simp)
  let d : B → LocallyConstant X (sm (B ⧸ F) (hzQ p)).ker := fun g => ⟨fun x => ⟨.const _ (y g x / N : ℚ_[p]), (cN _).trans ((QuotientAddGroup.eq_zero_iff _).2 (y g x).2)⟩, .of_discrete _⟩
  have cy : ∀ x, Continuous fun g => (y g x / N : ℚ_[p]) := fun x => (continuous_subtype_val.comp (gy.1 x)).div_const _
  have zd : Z1 ⊤ (fn X (kr _ _ (sum_map_equivariant (B ⧸ F) 1))) d := z1_top.2 ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => (eventually_all.2 fun x => ((IsLocallyConstant.iff_continuous _).2 (QuotientAddGroup.continuous_mk.comp (cy x))).eventually_eq g).mono fun _ e => LocallyConstant.ext fun x => Subtype.ext (congrArg (LocallyConstant.const _) (e x)),
    fun g l => LocallyConstant.ext fun x => Subtype.ext (LocallyConstant.ext fun q => show ((y (g * l) x / N : ℚ_[p]) : hzQ p) = (y g x / N + y l (g⁻¹ • x) / N : ℚ_[p]) by rw [gy.2, PadicInt.coe_add, add_div])⟩
  obtain ⟨E, zE, eE⟩ := exists_cocycle_lift_of_surjective₂ s0.fn.fn (sm Ξ _) (fun m => ⟨_, sm_apply_sg T₀ m⟩) (sum_map_equivariant Ξ _) zd fun c hc H => exists_Db_top_of_stabilizers (S := {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} ⊕ Ξ × hzY p X) pr de o n fr (s0.fn.fn.kr _) T₀ hΞ (fun A f => by
      by_cases q : A ⊓ F₁ ≤ F
      · obtain ⟨T, l⟩ := fΞ A q
        have := Fintype.ofFinite A
        obtain ⟨j, e⟩ := card_dvd_of_injective ((QuotientGroup.mk' F).comp A.subtype) ((injective_iff_map_eq_one _).2 fun a r => Subtype.ext (tf A f a a.2 ((QuotientGroup.eq_one_iff _).1 r)))
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hN] at e
        refine ⟨.inr (T, fun x => j * ∑ a : A, y a x), fun a m => congrArg Sum.inr (Prod.ext (l m) (funext fun x => show N * y a x + j * ∑ a' : A, y a' (a⁻¹ • x) = j * ∑ a : A, y a x from ?_)), fun _ _ => ⟨T, inf_le_left.trans l⟩⟩
        rw [← Equiv.sum_comp (Equiv.mulLeft (⟨a, m⟩ : A)) fun a => y a x]
        simp [gy.2, Finset.sum_add_distrib, e]; ring
      obtain ⟨c, mc, bc⟩ := pw A q
      have c1 := tf A f _ (pow_mem mc p) (by have := (F.subgroupOf F₁).pow_index_mem ⟨c, by simpa using mul_mem b1 (le bc)⟩; rwa [show (F.subgroupOf F₁).index = p from i] at this)
      refine ⟨.inl ⟨c, c1, bc⟩, fun a m => (st _ a).2 (inv_mul_eq_one.1 (tf A f _ (mul_mem (inv_mem (mul_mem m mc)) (mul_mem mc m)) (QuotientGroup.eq.1 (by simp [← QuotientGroup.eq.2 bc, ce])))), ?_⟩
      rintro (c' | ⟨T, v⟩) ne
      · refine fΞ _ (by_contra fun r => ne ?_)
        obtain ⟨c₂, m2, b2⟩ := pw _ r
        obtain rfl := inv_mul_eq_one.1 (tf A f _ (mul_mem (inv_mem mc) m2.1) (by simpa [mul_assoc] using mul_mem (inv_mem bc) b2))
        exact congrArg _ (Subtype.ext (inv_mul_eq_one.1 (eq_one_of_pow_prime_eq_one₂ pr de o fr _ (by simpa [mul_assoc] using mul_mem (inv_mem bc) c'.2.2) (by rw [(Commute.inv_left ((st _ _).1 m2.2)).mul_pow, inv_pow, c1, c'.2.1]; simp))).symm)
      · exact ⟨T, fun a m => congrArg Prod.fst (Sum.inr_injective m.2)⟩)
    (fun A x f l => Aa_kr_of_le_stabilizer s0.fn (fun A' r => have := fi f r; cocyclesAreCoboundariesOn_function_module s0 fun A'' r' => a0 _ (fi this r')) l) hc fun s => (exists_coboundary_of_stabilizer_vanishing s0 (isClosed_eq (continuous_id.smul continuous_const) continuous_const) ⟨(z1_top.1 zd).1.comp_continuous continuous_subtype_val, fun g _ l _ => (z1_top.1 zd).2 g l⟩ fun x => .inl fun a m r => by
      have : y a x = 0 := by
        rcases s with c | ⟨T, v⟩
        · obtain ⟨μ, -, e⟩ := gy.hom (O := stabilizer B x) le_rfl
          have := (map_pow μ ⟨a, r⟩ _).symm.trans ((e _).trans (congrArg ofAdd (k c c.2.1 c.2.2 _ (F₁.pow_index_mem a) (Commute.pow_left ((st c a).1 m) _) x)))
          exact (e ⟨a, r⟩).symm.trans ((pow_eq_one_iff_left FiniteIndex.index_ne_zero).1 this)
        · have : N * y a x + v (a⁻¹ • x) = v x := congrFun (congrArg Prod.snd (Sum.inr_injective m)) x
          simpa [inv_smul_eq_iff.2 r.symm, N0] using this
      exact Subtype.ext (LocallyConstant.ext fun q => by simp [d, this])).elim (H _)
  obtain ⟨lE, cE⟩ := z1_top.1 zE
  obtain ⟨e, ge, ee⟩ := exists_padic_lift_of_le_stabilizer pr de o fr (Z := Ξ × X) (fun z a m => Prod.ext (hΞ _ m) ((hX _).1 (le m))) (E := fun g a => (E g a.1.1 a.1.2).1 a.2) ⟨fun a => (lE.comp fun f => (f a.1.1 a.1.2).1 a.2).continuous, fun g l a => by beta_reduce; rw [cE]; rfl⟩
  obtain ⟨u, gu, eu⟩ := exists_padicInt_lift_of_quotient_eq_zero (y := fun (g : B) (a : Ξ × X) => ∑ q, e g (a, q)) ⟨fun a => continuous_finsetSum _ fun q _ => ge.1 _, fun g l a => by
    beta_reduce; rw [← Equiv.sum_comp (toPerm g⁻¹) fun q => e l (g⁻¹ • a, q), ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => ge.2 g l _⟩ fun g a => (map_sum (QuotientAddGroup.mk' (PadicInt.subring p).toAddSubgroup) _ _).trans ((Finset.sum_congr rfl fun q _ => ee g _).trans (E g a.1 a.2).2)
  obtain ⟨v, gv, ev⟩ := exists_padicInt_lift_of_quotient_eq_zero (y := fun (g : B) (a : X × B ⧸ F) => (y g a.1 : ℚ_[p]) / (N : ℚ_[p]) - ∑ T, e g ((T, a.1), a.2)) ⟨fun a => (cy _).sub (continuous_finsetSum _ fun q _ => ge.1 _), fun g l a => by
    beta_reduce; rw [← Equiv.sum_comp (toPerm g⁻¹) fun T => e l ((T, (g⁻¹ • a).1), (g⁻¹ • a).2), gy.2, PadicInt.coe_add, add_div, sub_add_sub_comm, ← Finset.sum_add_distrib]; exact congrArg _ (Finset.sum_congr rfl fun q _ => ge.2 g l _)⟩ fun g a => by
    beta_reduce; rw [QuotientAddGroup.mk_sub, sub_eq_zero]
    exact ((map_sum (QuotientAddGroup.mk' (PadicInt.subring p).toAddSubgroup) _ _).trans ((Finset.sum_congr rfl fun q _ => ee g _).trans ((map_sum (((LocallyConstant.evalₗ ℤ a.2).toAddMonoidHom.comp (AddSubgroup.subtype _)).comp (LocallyConstant.evalₗ ℤ a.1).toAddMonoidHom) (E g) Finset.univ).symm.trans (congrArg (fun f => (f a.1).1 a.2) (eE g))))).symm
  have ri : ∀ (W : Subgroup B) (x : X), F ≤ W → W ⊓ F₁ ≤ F → W ≤ stabilizer B x → F ≤ W ∧ F.relIndex W < p ^ m := fun W x a c l => ⟨a, by
    rw [le_antisymm (le_inf le a) (inf_comm W F₁ ▸ c), inf_relIndex_right]
    exact (relIndex_le_of_le_right l FiniteIndex.index_ne_zero).trans_lt (hX x).2⟩
  convert dvd_add (hy _ u gu (fun a => ri _ a.2 (fun z m => Prod.ext (hΞ _ m) ((hX _).1 (le m))) (fun z m => a.1.2 ⟨congrArg (fun t : Ξ × X => t.1.1) m.1, m.2⟩) fun z m => congrArg Prod.snd m) g)
    (hy _ v gv (fun a => ri _ a.1 (fun z m => Prod.ext ((hX _).1 (le m)) ((fP _ _).2 m)) (fun z m => (fP _ _).1 (congrArg Prod.snd m.1)) fun z m => congrArg Prod.fst m) g) using 1
  refine Subtype.ext ((map_sum PadicInt.Coe.ringHom _ _).trans (.trans ?_ (congrArg₂ (· + ·) (map_sum PadicInt.Coe.ringHom _ _) (map_sum PadicInt.Coe.ringHom _ _)).symm))
  simp only [show ∀ z, PadicInt.Coe.ringHom (p := p) z = z from fun _ => rfl, eu, ev, Fintype.sum_prod_type, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N0 : (N : ℚ_[p]) ≠ 0)]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => Finset.sum_comm (f := fun T q => e g ((T, x), q)), add_sub_cancel]
end ProPGrothendieck.SO.A
