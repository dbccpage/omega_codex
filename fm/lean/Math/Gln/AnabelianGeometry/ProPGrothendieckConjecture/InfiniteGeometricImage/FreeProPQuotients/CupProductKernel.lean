import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Coinduction

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Finset
open ProPGrothendieck.SO.U (IsUniversalNormHom)
variable {p : ℕ} {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] {ρ : Representation ℤ G M}
theorem a1_cup [MeasureValuedCocycles.Pf G] [Module (ZMod p) M] {χ : G →* Multiplicative (ZMod p)} (u : IsUniversalNormHom ⊥ χ) {m : G → M} (z : Z1 ⊤ ρ m) (N : Submodule (ZMod p) M) (hN : ∀ g, m g ∈ N) :
    ∃ v : G → M, IsLocallyConstant v ∧ (∀ g, v g ∈ N) ∧ ∀ g h, v g + ρ g (v h) - v (g * h) = -(χ h).toAdd • m g := by
  obtain ⟨lm, cm⟩ := z1_top.1 z
  obtain ⟨O, o, -, l⟩ := exists_open_normal_subset₂ (lm.isOpen_fiber 0) z.one
  have := O.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (G ⧸ O)
  obtain ⟨y, hy, e⟩ := universalNorm_bot_iff.1 u O o
  have k : ∀ g (q : G ⧸ O), m (g • q).out = m g + ρ g (m q.out) := fun g q => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul O (g * q.out)
    rw [← cm, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, ha, cm _ a, l a.2, map_zero, add_zero]
  refine ⟨fun g => ∑ q, y g q • m q.out, ((IsLocallyConstant.iff_continuous y).2 (continuous_pi hy.1)).comp fun f => ∑ q, f q • m q.out, fun g => N.sum_mem fun q _ => N.smul_mem _ (hN _), fun g h => ?_⟩
  simp only [hy.2, add_smul, sum_add_distrib, map_sum, ZMod.map_smul, e, finsum_eq_sum_of_fintype]
  rw [← Equiv.sum_comp (toPerm g) fun q => y h (g⁻¹ • q) • m q.out]
  simp [k, sum_add_distrib, sum_smul]
theorem a1_holds : A1 := by
  intro p hp G _ _ _ _ _ _ χ u cχ
  refine ⟨(isOpen_discrete {1}).preimage cχ, fun M _ _ ρ c w s t z d => ?_⟩
  let : MulAction G (Multiplicative (ZMod p)) := .compHom _ χ
  have : ContinuousSMul G (Multiplicative (ZMod p)) := ⟨(cχ.comp continuous_fst).mul continuous_snd⟩
  let := AddCommGroup.zmodModule t
  let τ : Module.End (ZMod p) (LocallyConstant (Multiplicative (ZMod p)) M) := LocallyConstant.comapₗ _ ⟨(· * ofAdd 1), continuous_of_discreteTopology⟩
  let X : Module.End (ZMod p) (LocallyConstant (Multiplicative (ZMod p)) M) := ⟨⟨fun f => ⟨fun a => a.toAdd • f a, .of_discrete _⟩, fun _ _ => by ext; exact smul_add _ _ _⟩, fun _ _ => by ext; exact smul_comm _ _ _⟩
  have tn : ∀ (n : ℕ) f a, (τ ^ n) f a = f (a * ofAdd (n : ZMod p)) := fun n f => by
    induction n with
    | zero => simp
    | succ n ih => intro a; rw [pow_succ', Module.End.mul_apply]; exact (ih _).trans (by rw [Nat.cast_succ, add_comm, ofAdd_add, ← mul_assoc]; rfl)
  have c1 : (τ - 1) * X = X * (τ - 1) + τ := by ext f a; change (a.toAdd + 1) • f _ - a.toAdd • f a = a.toAdd • (f _ - f a) + f _; rw [add_smul, smul_sub, one_smul]; abel
  have cn : ∀ j : ℕ, (τ - 1) ^ (j + 1) * X = X * (τ - 1) ^ (j + 1) + ((j + 1 : ℕ) : ZMod p) • ((τ - 1) ^ (j + 1) + (τ - 1) ^ j) := fun j => by
    induction j with
    | zero => simp [c1]
    | succ j ih =>
      rw [pow_succ' _ (j + 1), mul_assoc, ih, mul_add, ← mul_assoc, c1, mul_smul_comm, Nat.cast_succ (j + 1), add_smul, one_smul, mul_add, ← pow_succ' _ j]
      generalize (τ - 1) ^ (j + 1) = D; noncomm_ring
  have eτ : ∀ g f, (τ - 1) (fn _ ρ g f) = fn _ ρ g ((τ - 1) f) := fun g f => by
    ext a; change ρ g (f (χ g⁻¹ * (a * _))) - _ = ρ g (f (χ g⁻¹ * a * _) - _); rw [map_sub, mul_assoc]; rfl
  have eX : ∀ g f, fn _ ρ g (X f) = X (fn _ ρ g f) - (χ g).toAdd • fn _ ρ g f := fun g f => by
    ext a; change ρ g ((χ g⁻¹ * a).toAdd • f _) = a.toAdd • ρ g _ - (χ g).toAdd • ρ g _; rw [ZMod.map_smul, ← sub_smul, map_inv, toAdd_mul, toAdd_inv, neg_add_eq_sub]; rfl
  have : ∀ j < p, ∀ v, IsCoboundaryOn ⊤ (fn (Multiplicative (ZMod p)) ρ) (fun g k => .const _ (c g k)) v → (∀ g, ((τ - 1) ^ (j + 1)) (v g) = 0) → ∃ u, IsCoboundaryOn ⊤ ρ c u := fun j => by
    induction j with
    | zero =>
      intro _ v hv k
      have : ∀ g a, v g a = v g 1 := fun g a => by
        have := tn a.toAdd.val (v g) 1
        rw [Module.End.pow_apply, Function.iterate_fixed (sub_eq_zero.1 (by simpa using k g))] at this; simpa using this.symm
      exact ⟨(v · 1), isCoboundaryOn_top_iff.2 ⟨(isCoboundaryOn_top_iff.1 hv).1.comp (· 1), fun g h => (DFunLike.congr_fun ((isCoboundaryOn_top_iff.1 hv).2 g h) 1).trans (congrArg (_ + ρ g · - _) (this h _))⟩⟩
    | succ j ih =>
      intro l v hv k
      obtain ⟨lv, cv⟩ := isCoboundaryOn_top_iff.1 hv
      have cm : ∀ g h, (τ - 1) (v (g * h)) = (τ - 1) (v g) + fn _ ρ g ((τ - 1) (v h)) := fun g h => by
        rw [← eτ, ← map_add, eq_comm, ← sub_eq_zero, ← map_sub, ← cv]; exact sub_self _
      have k' : ∀ g, ((τ - 1) ^ (j + 1)) ((τ - 1) (v g)) = 0 := fun g => by rw [← Module.End.mul_apply, ← pow_succ, k]
      obtain ⟨w, lw, nw, cw⟩ := a1_cup u (m := fun g => (τ - 1) (v g)) (z1_top.2 ⟨lv.comp fun f => (τ - 1) f, cm⟩) (LinearMap.ker ((τ - 1) ^ (j + 1))) k'
      have j0 : ((j + 1 : ℕ) : ZMod p) ≠ 0 := fun o => (Nat.le_of_dvd j.succ_pos ((ZMod.natCast_eq_zero_iff _ _).1 o)).not_gt l
      refine ih (by omega) (fun g => v g - ((j + 1 : ℕ) : ZMod p)⁻¹ • (X ((τ - 1) (v g)) - (χ g).toAdd • (τ - 1) (v g) + w g)) (isCoboundaryOn_top_iff.2 ⟨lv.sub ((((lv.comp fun f => X ((τ - 1) f)).sub
        (((IsLocallyConstant.iff_continuous χ).2 cχ).comp₂ lv fun a f => a.toAdd • (τ - 1) f)).add lw).comp (((j + 1 : ℕ) : ZMod p)⁻¹ • ·)), fun g h => ?_⟩) fun g => ?_
      · have := cw g h
        simp only [cv, cm, map_sub (fn _ ρ g), map_add (fn _ ρ g), map_add X, ZMod.map_smul, eX, map_mul χ, toAdd_mul, Function.comp] at this ⊢
        linear_combination (norm := module) ((j + 1 : ℕ) : ZMod p)⁻¹ • this
      · rw [map_sub, map_smul, map_add, map_sub, map_smul, k', nw, ← Module.End.mul_apply _ X, cn, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, k', ← Module.End.mul_apply _ (τ - 1), ← pow_succ]
        simp [-Nat.cast_add, j0]
  obtain ⟨v, hv⟩ := lo_two (S := Multiplicative (ZMod p)) (c := fun g k => .const _ (c g k)) s ⟨z.1.comp _, fun g k l => LocallyConstant.ext fun _ => z.2 g k l⟩ fun a => ⟨w, d.le fun g (o : χ g * a = a) => mul_eq_right.1 o⟩
  refine this (p - 1) (Nat.sub_one_lt hp.1.ne_zero) v hv fun g => ?_
  have e : τ ^ p = 1 := by ext f a; simp [tn]
  have := congrArg (Polynomial.aeval τ) (sub_pow_char (Polynomial.X : Polynomial (ZMod p)) 1)
  simp only [map_pow, map_sub, Polynomial.aeval_X, map_one, one_pow, e, sub_self] at this
  rw [Nat.sub_add_cancel hp.1.one_le, this]; rfl
theorem isCoboundaryOn_unique_of_dense [IsTopologicalGroup G] {s : Set G} (d : Dense (Subgroup.closure s : Set G)) {c} {u v : G → M} (h : IsCoboundaryOn ⊤ ρ c u) (k : IsCoboundaryOn ⊤ ρ c v) (e : ∀ x ∈ s, u x = v x) : u = v := by
  obtain ⟨lu, cu⟩ := isCoboundaryOn_top_iff.1 h
  obtain ⟨lv, cv⟩ := isCoboundaryOn_top_iff.1 k
  have m : ∀ g h, u (g * h) - v (g * h) = u g - v g + ρ g (u h - v h) := fun g h => by rw [map_sub]; linear_combination (norm := abel) cu g h - cv g h
  have o : u 1 - v 1 = 0 := by simpa using m 1 1
  refine funext fun g => sub_eq_zero.1 (d.induction (P := fun g => u g - v g = 0) (fun g q => ?_) ((lu.sub lv).isClosed_fiber 0) g)
  induction q using closure_induction with
  | mem x q => exact sub_eq_zero.2 (e x q)
  | one => exact o
  | mul a b _ _ q r => rw [m, q, r, map_zero, add_zero]
  | inv a _ q => simpa [o, q] using (m a⁻¹ a).symm
theorem exists_forall_open_of_forall_open_exists {I : Type} [Finite I] {P : I → Subgroup G → Prop} (m : ∀ i (O O' : Subgroup G), IsOpen (O : Set G) → O ≤ O' → P i O → P i O') (h : ∀ O : Subgroup G, IsOpen (O : Set G) → ∃ i, P i O) : ∃ i, ∀ O : Subgroup G, IsOpen (O : Set G) → P i O := by
  by_contra! c
  choose O o n using c
  have := coe_iInf (S := O) ▸ isOpen_iInter_of_finite o
  exact (h _ this).elim fun i q => n i (m i _ _ this (iInf_le O i) q)
theorem continuous_of_isOpen_ker [IsTopologicalGroup G] {P : Type} [Group P] [TopologicalSpace P] {t : G →* P} (h : IsOpen (t.ker : Set G)) : Continuous t :=
  have := QuotientGroup.discreteTopology h
  (continuous_of_discreteTopology (f := QuotientGroup.kerLift t)).comp QuotientGroup.continuous_mk
theorem a3_holds : A3 := by
  intro p hp G _ _ _ s _ de U n h
  classical
  have sh : IsSmoothPrimaryTorsion p (1 : Representation ℤ G (ZMod p)) := sh_one fun m => ⟨1, by simp⟩
  have L : ∀ O : Subgroup G, IsOpen (O : Set G) → ∀ (N : Type) [AddCommGroup N] (τ : Representation ℤ G N) (π : LocallyConstant (G ⧸ O) (ZMod p) →+ N), Function.Surjective π → (∀ g m, π (fn _ (1 : Representation ℤ G (ZMod p)) g m) = τ g (π m)) →
      ∀ d, Z1 ⊤ τ d → (∀ u ∈ U, d u = 0) → ∃ y : G → LocallyConstant (G ⧸ O) (ZMod p), IsLocallyConstant y ∧ IsCoinducedCocycle (fun g => ⇑(y g)) ∧ ∀ g, π (y g) = d g := fun O o N _ τ π su e d z k => by
    have := O.quotient_finite_of_isOpen o
    have := Finite.of_injective _ (DFunLike.coe_injective (F := LocallyConstant (G ⧸ O) (ZMod p)))
    obtain ⟨y, a, b⟩ := sl_lift h sh.fn (fun f => LocallyConstant.ext fun q => show p • f q = 0 by simp) π su e z k
    exact ⟨y, (z1_top.1 a).1, ⟨fun q => ((z1_top.1 a).1.comp (· q)).continuous, fun g k => DFunLike.congr_fun ((z1_top.1 a).2 g k)⟩, b⟩
  refine ⟨fun χ e => universalNorm_bot_iff.2 fun O o => ?_, fun c z c1 c2 => ?_⟩
  · have := O.quotient_finite_of_isOpen o
    have := Fintype.ofFinite (G ⧸ O)
    have := QuotientGroup.discreteTopology o
    obtain ⟨y, -, a, b⟩ := L O o _ 1 (.mk' (∑ q, · q) fun _ _ => sum_add_distrib) (fun m => ⟨⟨Pi.single (1 : G) m, .of_discrete _⟩, by simp⟩) (fun g m => Equiv.sum_comp (toPerm g⁻¹) m) (fun g => (χ g).toAdd)
      (z1_top.2 ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_of_isOpen_ker (e ▸ h.1)), map_mul χ⟩) fun u m => e.ge m
    exact ⟨_, a, fun g => by rw [finsum_eq_sum_of_fintype]; exact (b g).symm⟩
  have := U.quotient_finite_of_isOpen h.1
  have := QuotientGroup.discreteTopology h.1
  have c3 : ∀ g (a b : G), (a : G ⧸ U) = b → c g a = c g b := fun g a b e => by rw [← c2 g a _ (QuotientGroup.eq.1 e), mul_inv_cancel_left]
  have c4 : ∀ u ∈ U, ∀ k, c u k = c 1 1 := fun u m k => by rw [← one_mul u, c1 1 u m]; simpa using z.2 1 1 k
  have lβ : IsLocallyConstant (fun g (r : G ⧸ U) => c g (g⁻¹ * r.out)).uncurry := z.1.comp_continuous (continuous_fst.prodMk (continuous_fst.inv.mul (continuous_of_discreteTopology.comp continuous_snd)))
  have dβ : ∀ g k r, cu lβ g r + cu lβ k (g⁻¹ • r) = cu lβ (g * k) r + c g k := fun g k r => by
    change c g _ + c k _ = c _ _ + _
    rw [c3 k (k⁻¹ * (g⁻¹ • r).out) (k⁻¹ * (g⁻¹ * r.out)) (congrArg (fun t : G ⧸ U => k⁻¹ • t) ((Quotient.out_eq _).trans (MulAction.Quotient.mk_smul_out U g⁻¹ r).symm))]
    simpa [add_comm, mul_assoc] using z.2 g k (k⁻¹ * (g⁻¹ * r.out))
  have : Finite {u // IsCoboundaryOn ⊤ 1 c u} := .of_injective (fun u (x : s) => u.1 x) fun u v e => Subtype.ext (isCoboundaryOn_unique_of_dense de u.2 v.2 fun x m => congrFun e ⟨x, m⟩)
  have := profinite_of_isClosed₃ (isClosed_of_isOpen U h.1)
  obtain ⟨⟨u, hu⟩, k⟩ := exists_forall_open_of_forall_open_exists (P := fun (u : {u // IsCoboundaryOn ⊤ 1 c u}) (N : Subgroup U) => IsSumOverFiniteGSet (U ⧸ N) fun y : U => u.1 y - c 1 1) (fun _ _ _ o l t => t.le o l) fun N o => by
    have oo : IsOpen (N.map U.subtype : Set G) := h.1.isOpenMap_subtype_val _ o
    have := (N.map U.subtype).quotient_finite_of_isOpen oo
    have := N.quotient_finite_of_isOpen o
    have := Fintype.ofFinite (G ⧸ N.map U.subtype)
    have := Fintype.ofFinite (U ⧸ N)
    have := QuotientGroup.discreteTopology oo
    let φ := quotientMapOfLE (map_subtype_le N)
    let π : LocallyConstant (G ⧸ N.map U.subtype) (ZMod p) →+ LocallyConstant (G ⧸ U) (ZMod p) := .mk' (fun f => ⟨fun r => ∑ q with φ q = r, f q, .of_discrete _⟩) fun _ _ => LocallyConstant.ext fun _ => sum_add_distrib
    have e : ∀ g f, π (fn _ (1 : Representation ℤ G (ZMod p)) g f) = fn _ (1 : Representation ℤ G (ZMod p)) g (π f) := fun g f => LocallyConstant.ext fun r => sum_equiv (toPerm g⁻¹) (QuotientGroup.mk_surjective.forall.2 fun x => by
      simp only [mem_filter, mem_univ, true_and]; exact (smul_left_cancel_iff g⁻¹).symm) fun _ _ => rfl
    obtain ⟨y, ly, a, b⟩ := L _ oo _ (dq (G ⧸ U) 1) ((cs _ _).mkQ.toAddMonoidHom.comp π) ((cs _ _).mkQ_surjective.comp fun f => ⟨⟨fun q => if q = (φ q).out then f (φ q) else 0, .of_discrete _⟩, LocallyConstant.ext fun r => by
        have : φ r.out = r := r.out_eq
        exact (sum_eq_single_of_mem (r.out : G ⧸ N.map U.subtype) (by simpa) fun q m n => if_neg (by rwa [(mem_filter.1 m).2])).trans (by simp [this])⟩)
      (fun g f => congrArg (cs _ _).mkQ (e g f)) ((cs _ _).mkQ ∘ cu lβ) (z1_top.2 ⟨(isLocallyConstant_curry₃ lβ).comp _, fun g k => (mkQ_eq_iff_exists_add_const.2 ⟨_, dβ g k⟩).symm⟩) fun u m => (mkQ_eq_iff_exists_add_const (g := 0)).2 ⟨c 1 1, fun r => (c4 u m _).trans (zero_add _).symm⟩
    choose u hu using fun g => mkQ_eq_iff_exists_add_const.1 (b g).symm
    let ι : U ⧸ N → G ⧸ N.map U.subtype := Quotient.map' Subtype.val fun x y m => QuotientGroup.leftRel_apply.2 ⟨_, QuotientGroup.leftRel_apply.1 m, rfl⟩
    refine ⟨⟨u, isCoboundaryOn_top_iff.2 ⟨?_, fun g k => ?_⟩⟩, fun g r => -y g (ι r), ⟨fun r => ((a.1 _).comp continuous_subtype_val).neg, fun g k => QuotientGroup.mk_surjective.forall.2 fun x => (congrArg Neg.neg (a.2 g k _)).trans (neg_add _ _)⟩, fun g => ?_⟩
    · convert ((isLocallyConstant_curry₃ lβ).sub (ly.comp π)).comp (· 1) using 1
      exact funext fun g => eq_sub_of_add_eq' (hu g 1).symm
    · have q : π (y (g * k)) 1 = π (y g) 1 + π (y k) (g⁻¹ • 1) := by rw [show y (g * k) = y g + fn _ (1 : Representation ℤ G (ZMod p)) g (y k) from LocallyConstant.ext (a.2 g k), map_add, e]; rfl
      have := dβ g k 1
      rw [hu, hu, hu, q] at this
      change _ = u g + u k - _
      linear_combination -this
    · change u g - _ = _
      rw [finsum_eq_sum_of_fintype, sum_neg_distrib, ← c4 g g.2 _, show c g _ = _ from hu g 1, sub_add_cancel_right, neg_inj]
      refine (sum_bij (fun r _ => ι r) (QuotientGroup.mk_surjective.forall.2 fun x _ => mem_filter.2 ⟨mem_univ _, (QuotientGroup.eq_one_iff _).2 x.2⟩)
        (QuotientGroup.mk_surjective.forall.2 fun x _ => QuotientGroup.mk_surjective.forall.2 fun x' _ o => QuotientGroup.eq.2 ((mem_map_iff_mem U.subtype_injective).1 (QuotientGroup.eq.1 o)))
        (QuotientGroup.mk_surjective.forall.2 fun x m => ⟨(⟨x, (QuotientGroup.eq_one_iff _).1 (mem_filter.1 m).2⟩ : U), mem_univ _, rfl⟩) fun _ _ => rfl).symm
  have cu := (isCoboundaryOn_top_iff.1 hu).2
  refine ⟨u, .mk' (fun y => ofAdd (u y - c 1 1)) fun a b => congrArg ofAdd ?_, hu, universalNorm_bot_iff.2 k, fun y => by simp [cu 1 1]⟩
  have : c 1 1 = u a + u b - u (a * b) := (c4 _ a.2 _).symm.trans (cu a b)
  change u (a * b) - _ = _ - _ + (_ - _)
  linear_combination this
end ProPGrothendieck.SO.V
