import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Filter AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsUniversalNormHom IsFreeProPQuotient)
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [Group B] {F N : Subgroup B} [F.Normal] (i : F.index = p) {b c : B}
section
include i
theorem d1_cm (x y : B ⧸ F) : x * y = y * x := have := isCyclic_of_prime_card (α := B ⧸ F) i; (IsCyclic.isMulCommutative (α := B ⧸ F)).1.1 x y
theorem d1_bi {x : B ⧸ F} (n : x ≠ 1) : Function.Bijective fun j : Fin p => x ^ j.1 := by
  have : Finite (B ⧸ F) := Nat.finite_of_card_ne_zero (i ▸ hp.1.ne_zero :)
  have o : orderOf x = p := orderOf_eq_prime (i ▸ pow_card_eq_one') n
  exact (Nat.bijective_iff_injective_and_card _).2 ⟨fun a b e => Fin.ext (pow_injOn_Iio_orderOf (o.symm ▸ a.2) (o.symm ▸ b.2) e), (Nat.card_fin p).trans i.symm⟩
theorem norm_sum_eq_zero_of_central_order_p {y : B → B ⧸ F → ZMod p} (h : ∀ g ∈ N, ∀ k ∈ N, ∀ q, y (g * k) q = y g q + y k (g⁻¹ • q)) (mc : c ∈ N) (n : c ∉ F) (e : y (c ^ p) = y 1) (cm : ∀ z ∈ N, y (z * c) = y (c * z)) {g} (m : g ∈ N) : ∑ᶠ q, y g q = 0 := by
  have sm : ∀ (g : B) (q : B ⧸ F), g • q = g * q := fun g => QuotientGroup.mk_surjective.forall.2 fun _ => rfl
  have bi := d1_bi i (x := (c : B ⧸ F)⁻¹) (by simpa using n)
  have : Finite (B ⧸ F) := .of_surjective _ bi.2
  have := Fintype.ofFinite (B ⧸ F)
  have s : ∀ f : B ⧸ F → ZMod p, ∑ q, f q = ∑ j ∈ Finset.range p, f ((c : B ⧸ F)⁻¹ ^ j) := fun f => by rw [← bi.sum_comp, Finset.sum_range]
  have y1 : ∀ q, y 1 q = 0 := fun q => by simpa using h 1 (one_mem _) 1 (one_mem _) q
  have T : ∀ g ∈ N, ∀ k ∈ N, ∑ q, y (g * k) q = ∑ q, y g q + ∑ q, y k q := fun g a k b => by
    simp only [h g a k b, Finset.sum_add_distrib, add_right_inj]; exact Equiv.sum_comp (toPerm g⁻¹) (y k)
  have Tc : ∑ q, y c q = 0 := by
    rw [s, ← y1 1, ← e]
    suffices ∀ n, ∑ j ∈ Finset.range n, y c ((c : B ⧸ F)⁻¹ ^ j) = y (c ^ n) 1 from this p
    intro n
    induction n with
    | zero => simp [y1]
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ, h _ (pow_mem mc n) _ mc, sm]; simp
  have Tp : ∀ n, ∑ q, y (c ^ n) q = 0 := fun n => n.rec (by simp [y1]) fun n ih => by rw [pow_succ, T _ (pow_mem mc n) _ mc, ih, Tc, add_zero]
  obtain ⟨j, hj⟩ := bi.2 g
  have a := mul_mem (pow_mem mc j) m
  have f : ((c ^ j.1 * g : B) : B ⧸ F) = 1 := by simp [← hj]
  rw [finsum_eq_sum_of_fintype, ← zero_add (∑ q, _), ← Tp j, ← T _ (pow_mem mc j) _ m, s, Tp]
  generalize c ^ j.1 * g = z at a f
  have : ∀ n, y z ((c : B ⧸ F)⁻¹ ^ n) = y z 1 := fun n => n.rec (by simp) fun n ih => by
    have := (h z a c mc ((c : B ⧸ F)⁻¹ ^ n)).symm.trans ((congrFun (cm z a) _).trans (h c mc z a _))
    simpa [sm, f, add_comm, ← ih, pow_succ'] using this.symm
  simp [-inv_pow, this]
end
variable [TopologicalSpace B] [MeasureValuedCocycles.Pf B] {s : Finset B}
omit hp [F.Normal] in
theorem exists_open_subgroup_continuous_hom_extension {P : Type} [Group P] [TopologicalSpace P] [DiscreteTopology P] {ψ : N →* P} (k : Continuous ψ) : ∃ (U : Subgroup B) (l : N ≤ U) (χ : U →* P), IsOpen (U : Set B) ∧ Continuous χ ∧ ∀ y : N, χ (inclusion l y) = ψ y := by
  obtain ⟨W, w, e⟩ := isOpen_induced_iff.1 ((isOpen_discrete {1}).preimage k)
  obtain ⟨O, o, _, l⟩ := exists_open_normal_subset₂ w (e.ge ψ.map_one)
  have := QuotientGroup.discreteTopology o
  obtain ⟨σ, hσ⟩ := ((QuotientGroup.mk' O).subgroupMap_surjective N).hasRightInverse
  let φ := MonoidHom.liftOfRightInverse _ σ hσ ⟨ψ, fun y m => e.le (l ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val m)))⟩
  exact ⟨(N.map (QuotientGroup.mk' O)).comap (QuotientGroup.mk' O), le_comap_map _ _, φ.comp ((QuotientGroup.mk' O).subgroupComap _), (isOpen_discrete (N.map (QuotientGroup.mk' O) : Set (B ⧸ O))).preimage QuotientGroup.continuous_mk,
    (continuous_of_discreteTopology (f := φ)).comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _), MonoidHom.liftOfRightInverse_comp_apply _ σ hσ _⟩
omit [F.Normal] in
theorem finite_continuous_zmod_characters_of_dense (d : Dense (Subgroup.closure (s : Set B) : Set B)) : Finite {χ : B →* Multiplicative (ZMod p) // Continuous χ} :=
  .of_injective (fun χ (x : s) => χ.1 x) fun a b e => Subtype.ext (hom_ext_of_dense_closure d ((IsLocallyConstant.iff_continuous _).2 a.2) ((IsLocallyConstant.iff_continuous _).2 b.2) fun x m => congrFun e ⟨x, m⟩)
omit [F.Normal] in
theorem eq_one_of_mem_finite_of_torsionFree (pr : ProP p B) (tf : ∀ z ∈ F, z ^ p = 1 → z = 1) (A : Subgroup B) [Finite A] : ∀ z ∈ A, z ∈ F → z = 1 := fun z a m => by
  obtain ⟨n, e⟩ := pro_sub pr A ⊥ (isOpen_discrete _) inferInstance
  have : z ^ p ^ n = 1 := congrArg Subtype.val (show (⟨z, a⟩ : A) ^ p ^ n = 1 by rw [← e, index_bot, pow_card_eq_one'])
  clear e
  induction n with
  | zero => simpa using this
  | succ n ih => exact ih (tf _ (pow_mem m _) (by rwa [← pow_mul, ← pow_succ]))
include i in
theorem d1_fin (pr : ProP p B) (tf : ∀ z ∈ F, z ^ p = 1 → z = 1) (A : Subgroup B) [Finite A] (n : A ≠ ⊥) : ∃! c : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F}, A ≤ centralizer {c.1} := by
  obtain ⟨⟨a, m⟩, a1⟩ := ne_bot_iff_exists_ne_one.1 n
  have t := eq_one_of_mem_finite_of_torsionFree pr tf A
  obtain ⟨j, e⟩ := (d1_bi i (x := a) fun o => a1 (Subtype.ext (t a m ((QuotientGroup.eq_one_iff a).1 o)))).2 b
  have m' := pow_mem m j
  have c1 := t _ (pow_mem m' p) (by have := F.pow_index_mem (a ^ j.1); rwa [i] at this)
  refine ⟨⟨a ^ j.1, c1, QuotientGroup.eq.1 e.symm⟩, fun x o => mem_centralizer_singleton_iff.2 (inv_mul_eq_one.1 (t _ (mul_mem (inv_mem (mul_mem o m')) (mul_mem m' o)) (QuotientGroup.eq.1 (d1_cm i (x : B ⧸ F) (a ^ j.1 : B))))), fun c o => Subtype.ext ?_⟩
  refine (inv_mul_eq_one.1 (tf _ (QuotientGroup.eq.1 (e.trans (QuotientGroup.eq.2 c.2.2))) ?_)).symm
  rw [(Commute.inv_left (mem_centralizer_singleton_iff.1 (o m'))).mul_pow, inv_pow, c1, c.2.1]; simp
end ProPGrothendieck.SO.V
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Filter AbsoluteGrothendieck.SecondMomentDistributions
theorem d1_of (su : SU) (fc : FreeProPCentralizers) (dt : StabilizerDetection) : D1 := by
  intro p hp B _ _ _ t pr de F o nF fr i b nb
  classical
  have fin := d1_fin i (b := b) pr fun z m e => by_contra fun n => (property_of_open_subgroup fc pr de o fr ⟨z, m⟩ fun q => n (congrArg Subtype.val q)).1 (Subtype.ext e)
  rcases isEmpty_or_nonempty {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} with e | ne
  · exact ⟨fun M _ ρ c h z _ => dt p B t pr de B M ρ h F o nF fr inferInstance (fun A _ n => e.elim (fin A n).choose) c z fun x => ⟨fun _ => c 1 1, .const _, fun g a k l => by
      rw [mul_eq_right.1 a, mul_eq_right.1 l]; simp⟩, 0, ![], fun j => j.elim0, fun c m => e.elim ⟨c, m⟩, fun _ _ => ⟨1, continuous_const, fun j => j.elim0⟩⟩
  let : MulAction B {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} :=
    { smul := fun g c => ⟨g * c.1 * g⁻¹, by rw [conj_pow, c.2.1]; simp, QuotientGroup.eq.1 ((QuotientGroup.eq.2 c.2.2).trans (by simp [d1_cm i (g : B ⧸ F)]))⟩
      one_smul := fun c => Subtype.ext (show 1 * c.1 * 1⁻¹ = _ by simp)
      mul_smul := fun g k c => Subtype.ext (show g * k * c.1 * (g * k)⁻¹ = g * (k * c.1 * k⁻¹) * g⁻¹ by group) }
  have : ContinuousSMul B {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} := ⟨continuous_induced_rng.2 ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv)⟩
  have : CompactSpace {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} := isCompact_iff_compactSpace.1 ((isClosed_eq (continuous_pow p) continuous_const).inter ((isClosed_of_isOpen F o).preimage (continuous_const_mul _))).isCompact
  have st : ∀ c : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F}, stabilizer B c = centralizer {c.1} := fun c => Subgroup.ext fun g => Subtype.ext_iff.trans (mul_inv_eq_iff_eq_mul.trans mem_centralizer_singleton_iff.symm)
  simp only [← st] at fin
  refine ⟨fun M _ ρ c h z k => dt p B t pr de _ M ρ h F o nF fr ne (fun A _ => fin A) c z fun x => st x ▸ k x x.2, ?_⟩
  have := F.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (B ⧸ F)
  have SR : ∀ z : B → {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} → ZMod p, IsLocallyConstant z.uncurry → (∀ g k x, z (g * k) x = z g x + z k (g⁻¹ • x)) → ∃ χ : B →* Multiplicative (ZMod p), Continuous χ ∧ ∀ x, ∀ g ∈ centralizer {x.1}, (χ g).toAdd = z g x := fun z lz cz => by
    obtain ⟨y, u, ly, cy, e⟩ := su p B t pr de _ _ 1 (sh_one fun m => ⟨1, by simp⟩) F o nF fr ne (fun A _ => fin A) z lz fun g k x x' => by simp [d1, cz]
    replace cy : ∀ g k q x, y (g * k) (q, x) = y g (q, x) + y k (g⁻¹ • q, g⁻¹ • x) := fun g k q x => (sub_eq_zero.1 (congrFun (congrFun (congrFun cy g) k) (q, x))).symm
    refine ⟨.mk' (fun g => ofAdd (u g)) fun g k => ?_, IsLocallyConstant.continuous (f := u) ?_, fun x g m => ?_⟩
    · have := cz g k ne.some
      simp only [e, finsum_eq_sum_of_fintype, cy, Finset.sum_add_distrib, show ∑ q, y k (g⁻¹ • q, g⁻¹ • ne.some) = _ from Equiv.sum_comp (toPerm g⁻¹) fun q => y k (q, g⁻¹ • ne.some)] at this
      change u _ = u g + u k
      linear_combination this
    · convert ((isLocallyConstant_of_uncurry lz).comp (· ne.some)).sub ((isLocallyConstant_of_uncurry ly).comp fun f => ∑ᶠ q, f (q, ne.some)) using 1
      exact funext fun g => eq_sub_of_add_eq (e g _).symm
    · rw [e, norm_sum_eq_zero_of_central_order_p i (y := fun g q => y g (q, x)) (fun g a k _ q => by rw [cy, show g⁻¹ • x = x from (st x).ge (inv_mem a)]) (mem_centralizer_singleton_iff.2 rfl) (fun q => nb (by simpa using mul_mem q (inv_mem x.2.2))) (by rw [x.2.1]) (fun z a => by rw [mem_centralizer_singleton_iff.1 a]) m, add_zero]; rfl
  have := QuotientGroup.discreteTopology o
  let ε := mulEquivOfPrimeCardEq (G := B ⧸ F) (G' := Multiplicative (ZMod p)) i (by simp)
  have sep : ∀ x y : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F}, (∀ χ : {χ : B →* Multiplicative (ZMod p) // Continuous χ}, χ.1 x = χ.1 y) ↔ IsConj x.1 y.1 := fun x y => ⟨fun h => by_contra fun n => by
    obtain ⟨O, oo, _, l⟩ := exists_open_normal_subset₂ ((isCompact_range (f := fun g => g * x.1 * g⁻¹) (by fun_prop)).isClosed.isOpen_compl.preimage (continuous_const_mul y.1)) (by simpa using n)
    have := QuotientGroup.discreteTopology oo
    obtain ⟨χ, c, e⟩ := SR (fun g z => if IsConj (x.1 : B ⧸ O) z.1 then (ε g).toAdd else 0) (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_fst)).comp₂
      ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd))) fun (g : B ⧸ F) (z : B ⧸ O) => if IsConj (x.1 : B ⧸ O) z then (ε g).toAdd else 0) fun g k z => by
      have q : IsConj (z.1 : B ⧸ O) (g⁻¹ • z).1 := isConj_iff.2 ⟨(g⁻¹ : B), rfl⟩
      by_cases r : IsConj (x.1 : B ⧸ O) z.1
      · rw [if_pos r, if_pos r, if_pos (r.trans q), QuotientGroup.mk_mul, map_mul, toAdd_mul]
      · rw [if_neg r, if_neg r, if_neg fun w => r (w.trans q.symm), add_zero]
    have := (e x _ (mem_centralizer_singleton_iff.2 rfl)).symm.trans ((congrArg toAdd (h ⟨χ, c⟩)).trans (e y _ (mem_centralizer_singleton_iff.2 rfl)))
    rw [if_pos (.refl _), if_neg fun w => (QuotientGroup.mk_surjective.exists.1 (isConj_iff.1 w)).elim fun g q => l (QuotientGroup.eq.1 q.symm) ⟨g, by simp⟩] at this
    exact nb (by simpa using mul_mem ((QuotientGroup.eq_one_iff _).1 (ε.map_eq_one_iff.1 this)) (inv_mem x.2.2)), fun h χ => isConj_iff_eq.1 (χ.1.map_isConj h)⟩
  have := finite_continuous_zmod_characters_of_dense (p := p) de
  let ev : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} → {χ : B →* Multiplicative (ZMod p) // Continuous χ} → Multiplicative (ZMod p) := fun x χ => χ.1 x
  have lev : IsLocallyConstant ev := (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun χ => χ.2.comp continuous_subtype_val)
  obtain ⟨m, ⟨η⟩⟩ := Finite.exists_equiv_fin (Set.range ev)
  choose s hs using fun j => (η.symm j).2
  have uq : ∀ j l, IsConj (s j).1 (s l).1 → j = l := fun j l h => η.symm.injective (Subtype.ext ((hs j).symm.trans ((funext ((sep _ _).2 h)).trans (hs l))))
  refine ⟨m, fun j => s j, fun j => (s j).2, fun c k => ?_, fun ψ cψ => ?_⟩
  · have := (sep (s (η ⟨_, ⟨c, k⟩, rfl⟩)) ⟨c, k⟩).1 (congrFun ((hs _).trans (congrArg Subtype.val (η.symm_apply_apply _))))
    exact ⟨_, this, fun j h => uq _ _ (h.trans this.symm)⟩
  have : ∀ j, ∃ χ : B →* Multiplicative (ZMod p), Continuous χ ∧ (∀ y, χ y.1 = ψ j y) ∧ ∀ l ≠ j, ∀ y ∈ centralizer {(s l).1}, χ y = 1 := fun j => by
    obtain ⟨U, l, χ, oU, c, e⟩ := exists_open_subgroup_continuous_hom_extension (cψ j)
    have := U.quotient_finite_of_isOpen oU
    have := QuotientGroup.discreteTopology oU
    obtain ⟨y, hy, ey⟩ : ∃ y : B → B ⧸ U → ZMod p, IsCoinducedCocycle y ∧ ∀ a : U, χ a = ofAdd (y a (1 : B)) := ⟨_, gc_of oU c ⟨Quotient.out, Quotient.out_eq⟩⟩
    let φ : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} → Option (B ⧸ U) := fun x => if h : ∃ g : B, g • s j = x then some h.choose else none
    have φ1 : ∀ g : B, φ (g • s j) = some (g : B ⧸ U) := fun g => by
      have h : ∃ k : B, k • s j = g • s j := ⟨g, rfl⟩
      exact (dif_pos h).trans (congrArg some (QuotientGroup.eq.2 (l ((st _).le (show (_ * g) • s j = _ by rw [mul_smul, inv_smul_eq_iff, h.choose_spec])))))
    have cj : ∀ x, (∃ g : B, g • s j = x) ↔ IsConj (s j).1 x.1 := fun x => (isConj_iff.trans (exists_congr fun g => (Subtype.ext_iff (a1 := g • s j)).symm)).symm
    have cl : ∀ r, IsClosed {x | φ x = r} := by
      rintro (_ | q)
      · convert (lev.isOpen_fiber (ev (s j))).isClosed_compl using 1
        exact Set.ext fun x => ⟨fun (h : φ x = none) q => by simp [φ, (cj x).2 ((sep _ _).1 (congrFun (Eq.symm q)))] at h, fun h => dif_neg fun q => h (funext ((sep _ _).2 ((cj x).1 q))).symm⟩
      · convert (((isClosed_discrete {q}).preimage QuotientGroup.continuous_mk).isCompact.image (continuous_id.smul (continuous_const (y := s j)))).isClosed using 1
        refine Set.ext fun x => ⟨fun (h : φ x = _) => ?_, by rintro ⟨g, rfl, rfl⟩; exact φ1 g⟩
        obtain ⟨g, rfl⟩ : ∃ g : B, g • s j = x := by_contra fun n => by simp [φ, n] at h
        exact ⟨g, Option.some.inj ((φ1 g).symm.trans h), rfl⟩
    have lφ : IsLocallyConstant φ := fun W => by
      convert ((Set.toFinite Wᶜ).isClosed_biUnion fun r _ => cl r).isOpen_compl using 1; ext; simp [not_imp_not]
    obtain ⟨χ', c', e'⟩ := SR (fun g x => (φ x).elim 0 (y g)) ((((IsLocallyConstant.iff_continuous y).2 (continuous_pi hy.1)).comp_continuous continuous_fst).comp₂ (lφ.comp_continuous continuous_snd) fun f r => r.elim 0 f) fun g k x => by
      by_cases h : ∃ a : B, a • s j = x
      · obtain ⟨a, rfl⟩ := h
        rw [← mul_smul, φ1, φ1]; exact hy.2 g k a
      · rw [show φ x = none from dif_neg h, show φ (g⁻¹ • x) = none from dif_neg fun ⟨a, r⟩ => h ⟨g * a, by rw [mul_smul, r, smul_inv_smul]⟩]; exact (add_zero _).symm
    refine ⟨χ', c', fun a => (e' (s j) a a.2).trans ?_, fun r n a k => (e' (s r) a k).trans (by rw [show φ (s r) = none from dif_neg fun w => n (uq _ _ ((cj _).1 w)).symm]; rfl)⟩
    rw [show φ (s j) = _ from one_smul B (s j) ▸ φ1 1, ← e, ey]; rfl
  choose χ c e z using this
  exact ⟨∏ j, χ j, (continuous_finset_prod Finset.univ fun j _ => c j).congr fun g => by simp, fun j y => by rw [MonoidHom.finset_prod_apply, Finset.prod_eq_single j (fun l _ n => z l j n.symm _ y.2) (by simp), e]⟩
end ProPGrothendieck.SO.V
