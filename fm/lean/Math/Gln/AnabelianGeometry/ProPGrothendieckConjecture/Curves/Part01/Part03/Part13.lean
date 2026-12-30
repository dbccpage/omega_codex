import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
section
variable {Q G A : Type} [Group Q] [Group G] [AddCommGroup A] {π : Q →* G} {c : Q → G → A} (hc : ∀ a b z, c (a * b) z = c a z + c b ((π a)⁻¹ * z))
include hc
theorem induced_cocycle_one (z : G) : c 1 z = 0 := by simpa using hc 1 1 z
theorem induced_cocycle_inv (g : Q) (z : G) : c g⁻¹ z = -c g (π g * z) := by
  have := hc g⁻¹ g z
  rw [inv_mul_cancel, induced_cocycle_one hc, map_inv, inv_inv] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem induced_cocycle_conj (g : Q) {y : Q} (m : π y = 1) (z : G) : c (g * y * g⁻¹) z = c y ((π g)⁻¹ * z) := by
  rw [hc, hc, induced_cocycle_inv hc, map_mul, m, mul_one, mul_inv_cancel_left]
  abel
theorem induced_cocycle_pow (x : Q) (a : ℕ) (z : G) : c (x ^ a) z = ∑ s ∈ Finset.range a, c x ((π x ^ s)⁻¹ * z) := by
  induction a with
  | zero => simpa using induced_cocycle_one hc z
  | succ a ih => rw [pow_succ, hc, ih, Finset.sum_range_succ, map_pow]
theorem exists_factorial_smul_conj_eq [Fintype G] (k : Q →* Q) (hk : ∀ y, IsConj y (k y)) : ∃ h : G, ∀ g y, π y = 1 → (Fintype.card G).factorial • c y (h⁻¹ * (π (k g))⁻¹ * h * π g) = (Fintype.card G).factorial • c y 1 := by
  have k1 : ∀ y, π y = 1 → π (k y) = 1 := fun y m => by
    obtain ⟨g, e⟩ := isConj_iff.1 (hk y)
    rw [← e, map_mul, map_mul, m, mul_one, ← map_mul, mul_inv_cancel, map_one]
  let H : G → Subgroup π.ker := fun h =>
    { carrier := {y | ∀ z, c (k y) z = c y (h⁻¹ * z)}
      mul_mem' := fun {a b} u v z => by
        rw [Subgroup.coe_mul, map_mul, hc, hc, k1 a a.2, show π a = 1 from a.2, inv_one, one_mul, one_mul, u, v]
      one_mem' := fun z => by rw [Subgroup.coe_one, map_one, induced_cocycle_one hc, induced_cocycle_one hc]
      inv_mem' := fun {a} u z => by
        rw [Subgroup.coe_inv, map_inv, induced_cocycle_inv hc, induced_cocycle_inv hc, k1 a a.2, show π a = 1 from a.2, one_mul, one_mul, u] }
  obtain ⟨h, -, f, l⟩ := Subgroup.exists_index_le_card_of_leftCoset_cover (H := H) (g := fun _ => 1) (s := Finset.univ) (Set.eq_univ_of_forall fun y => by
    obtain ⟨g, e⟩ := isConj_iff.1 (hk y)
    refine Set.mem_iUnion₂.2 ⟨π g, Finset.mem_univ _, y, fun z => ?_, one_mul y⟩
    rw [← e, induced_cocycle_conj hc g y.2])
  have pw : ∀ y n z, π y = 1 → c (y ^ n) z = n • c y z := fun y n z m => by simp [induced_cocycle_pow hc, m]
  have s : ∀ y z, π y = 1 → (Fintype.card G).factorial • c (k y) z = (Fintype.card G).factorial • c y (h⁻¹ * z) := fun y z m => by
    have := Subgroup.pow_mem_of_index_ne_zero_of_dvd f.1 ⟨y, m⟩ (n := (Fintype.card G).factorial) (fun _ a b => Nat.dvd_factorial a (b.trans l)) z
    rwa [Subgroup.coe_pow, map_pow, pw _ _ _ m, pw _ _ _ (k1 y m)] at this
  refine ⟨h, fun g y m => ?_⟩
  have := s (g * y * g⁻¹) (h * π g) (by simp [m])
  rw [map_mul, map_mul, map_inv, induced_cocycle_conj hc _ (k1 y m), s y _ m, induced_cocycle_conj hc _ m] at this
  simpa [mul_assoc] using this
theorem exists_pow_eq_of_nsmul_cocycle_eq [DecidableEq G] {x w : Q} {v : A} {n a : ℕ} (t : ℕ) {u : G} (hv : n • v ≠ 0) (hx : ∀ z, c x z = if z = 1 then v else 0) (hw : ∀ z, c w z = 0) (a0 : 0 < a) (ao : a ≤ orderOf (π x))
    (e : n • c (x ^ a * (w ^ t)⁻¹) u = n • c (x ^ a * (w ^ t)⁻¹) 1) : ∃ s < a, π x ^ s = u := by
  have k : ∀ z, c (x ^ a * (w ^ t)⁻¹) z = ∑ s ∈ Finset.range a, if π x ^ s = z then v else 0 := fun z => by
    simp [hc, induced_cocycle_inv hc, induced_cocycle_pow hc, hw, hx, inv_mul_eq_one]
  by_contra! n
  rw [k, k, Finset.sum_eq_zero fun s m => if_neg (n s (Finset.mem_range.1 m)), smul_zero, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 a0) fun s m s0 =>
    if_neg (pow_ne_one_of_lt_orderOf s0 ((Finset.mem_range.1 m).trans_le ao)), if_pos (pow_zero _)] at e
  exact hv e.symm
end
theorem eq_one_of_smul_eq_faithful {Q G A : Type} [Group Q] [Group G] [Finite G] [DecidableEq G] [AddCommGroup A] {π : Q →* G} {c : Q → G → A × A} (hc : ∀ a b z, c (a * b) z = c a z + c b ((π a)⁻¹ * z))
    {x w : Q} {v : A} {n : ℕ} {u : G} (hv : n • v ≠ 0) (hx : ∀ z, c x z = (if z = 1 then v else 0, 0)) (hw : ∀ z, c w z = (0, if z = 1 then v else 0))
    (e : ∀ y, π y = 1 → n • c y u = n • c y 1) : u = 1 := by
  have h1 : ∀ a b z, (c (a * b) z).1 = (c a z).1 + (c b ((π a)⁻¹ * z)).1 := fun a b z => by rw [hc]; rfl
  have h2 : ∀ a b z, (c (a * b) z).2 = (c a z).2 + (c b ((π a)⁻¹ * z)).2 := fun a b z => by rw [hc]; rfl
  obtain ⟨s, l, rfl⟩ := exists_pow_eq_of_nsmul_cocycle_eq (c := fun a z => (c a z).1) h1 (x := x) (w := w) 0 hv (fun z => by rw [hx]) (fun z => by rw [hw]) (orderOf_pos _) le_rfl (congrArg Prod.fst (e _ (by simp [pow_orderOf_eq_one])))
  obtain ⟨t, -, o⟩ := exists_pow_eq_of_nsmul_cocycle_eq (c := fun a z => (c a z).2) h2 (x := w) (w := x) 0 hv (fun z => by rw [hw]) (fun z => by rw [hx]) (orderOf_pos _) le_rfl (congrArg Prod.snd (e _ (by simp [pow_orderOf_eq_one])))
  rcases s.eq_zero_or_pos with rfl | s0
  · exact pow_zero _
  obtain ⟨s', l', o'⟩ := exists_pow_eq_of_nsmul_cocycle_eq (c := fun a z => (c a z).1) h1 (x := x) (w := w) t hv (fun z => by rw [hx]) (fun z => by rw [hw]) s0 l.le (congrArg Prod.fst (e _ (by simp [o])))
  exact absurd (pow_injOn_Iio_orderOf (l'.trans l) l o') l'.ne
open Multiplicative in
theorem exists_conj_mod_openNormal_of_isConj {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {r : ℕ} {x : Fin (r + 2) → Q} (fe : IsFreeProPOn₂ p x) (k : Q →* Q) (hk : ∀ y, IsConj y (k y))
    (O : OpenNormalSubgroup Q) : ∃ q, ∀ y, (k y)⁻¹ * (q * y * q⁻¹) ∈ O := by
  classical
  let G := Q ⧸ O.toSubgroup
  have : Finite G := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := Fintype.ofFinite G
  let π : Q →* G := QuotientGroup.mk' _
  obtain ⟨e, he⟩ := fe.1 O.toOpenSubgroup
  have he' : Nat.card G = p ^ e := he
  obtain ⟨n, hn⟩ : ∃ n, n = (Fintype.card G).factorial := ⟨_, rfl⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  let R := ZMod (p ^ n)
  have pg : IsPGroup p (Multiplicative (R × R) ≀ᵣ G) := .of_card (n := (n + n) * Nat.card G + e) (by
    rw [RegularWreathProduct.card, Nat.card_congr toAdd, Nat.card_prod, Nat.card_zmod, pow_add, pow_mul, pow_add, ← he'])
  obtain ⟨t, ⟨lt, ht⟩, -⟩ := fe.2 _ pg fun i => ⟨fun z => ofAdd (if i = 0 then (if z = 1 then 1 else 0, 0) else (0, if z = 1 then 1 else 0)), π (x i)⟩
  have lπ : IsLocallyConstant π := by
    have := QuotientGroup.discreteTopology O.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have tr : RegularWreathProduct.rightHom.comp t = π := (fe.2 G (.of_card he') (π ∘ x)).unique ⟨lt.comp RegularWreathProduct.right, funext fun i => congrArg RegularWreathProduct.right (congrFun ht i)⟩ ⟨lπ, rfl⟩
  have hc : ∀ a b z, toAdd ((t (a * b)).left z) = toAdd ((t a).left z) + toAdd ((t b).left ((π a)⁻¹ * z)) := fun a b z => by rw [map_mul, ← tr]; rfl
  obtain ⟨h, o⟩ := exists_factorial_smul_conj_eq (c := fun a z => toAdd ((t a).left z)) hc k hk
  obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective _ h
  refine ⟨q, fun g => (QuotientGroup.eq_one_iff _).1 ?_⟩
  have := eq_one_of_smul_eq_faithful (c := fun a z => toAdd ((t a).left z)) hc (x := x 0) (w := x 1) (v := 1) (by
    rw [← hn, nsmul_one, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (hn ▸ Nat.factorial_pos _) (Nat.lt_pow_self hp.1.one_lt))
    (fun z => by rw [show t (x 0) = _ from congrFun ht 0]; simp) (fun z => by rw [show t (x 1) = _ from congrFun ht 1]; simp) (o g)
  show π _ = 1
  have := congrArg (fun a => π q * a * (π q)⁻¹) (show (π q)⁻¹ * (π (k g))⁻¹ * π q * π g = 1 from this)
  simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left, one_mul, mul_inv_cancel] using this
theorem layerAuxStatement_holds : LayerAuxStatement := fun p _ Q _ _ _ _ _ r x _ fe k hk => by
  have cl : ∀ O : OpenNormalSubgroup Q, IsClosed {q | ∀ y, (k y)⁻¹ * (q * y * q⁻¹) ∈ O} := fun O => by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => O.isClosed.preimage (by fun_prop)
  have : Nonempty (OpenNormalSubgroup Q) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩⟩
  obtain ⟨q, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun O : OpenNormalSubgroup Q => {q | ∀ y, (k y)⁻¹ * (q * y * q⁻¹) ∈ O})
    (fun O O' => ⟨O ⊓ O', fun _ m y => (m y).1, fun _ m y => (m y).2⟩) (exists_conj_mod_openNormal_of_isConj fe k.toMulEquiv.toMonoidHom hk) (fun O => (cl O).isCompact) cl
  refine ⟨q, fun y => inv_mul_eq_one.1 (by_contra fun n => ?_)⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (k y)⁻¹ * (q * y * q⁻¹))) (Ne.symm n)
  exact hN (Set.mem_iInter.1 h N y) rfl
theorem layerAuxStatement_of (_ : GroupTupleLemma) : LayerAuxStatement := layerAuxStatement_holds
end ProPGrothendieck.CurveTowers.A
