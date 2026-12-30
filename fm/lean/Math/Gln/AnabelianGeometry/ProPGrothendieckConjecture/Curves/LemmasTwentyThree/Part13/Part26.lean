import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.A.P ProPGrothendieck.CurveTowers.T.B
open scoped Classical
theorem transfer_comp_subgroupComap₃ {G G' A : Type} [Group G] [Group G'] [CommGroup A] {H : Subgroup G} [H.FiniteIndex] (f : G' →* G) (s : Function.Surjective f) [(H.comap f).FiniteIndex] (φ : H →* A) (g : G') :
    (φ.comp (f.subgroupComap H)).transfer g = φ.transfer (f g) := by
  let e : G' ⧸ H.comap f ≃ G ⧸ H := .ofBijective (Quotient.map' f fun a b o => QuotientGroup.leftRel_apply.2 (by simpa using QuotientGroup.leftRel_apply.1 o)) ⟨QuotientGroup.mk_surjective.forall₂.2 fun a b o =>
    QuotientGroup.eq.2 (by simpa using QuotientGroup.eq.1 o), QuotientGroup.mk_surjective.forall.2 (s.forall.2 fun a => ⟨a, rfl⟩)⟩
  have ee : ∀ q, (f g)⁻¹ • e q = e (g⁻¹ • q) := QuotientGroup.mk_surjective.forall.2 fun a => congrArg QuotientGroup.mk (by simp)
  let _ := H.fintypeQuotientOfFiniteIndex
  let _ := (H.comap f).fintypeQuotientOfFiniteIndex
  have m : ∀ q : G' ⧸ H.comap f, q.out⁻¹ * (g * (g⁻¹ • q).out) ∈ H.comap f := fun q => QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq', smul_inv_smul])
  rw [transfer_eq_prod_of_section _ _ QuotientGroup.out_eq' g m, transfer_eq_prod_of_section φ (fun q => f (e.symm q).out) (fun q => (congrArg e (QuotientGroup.out_eq' _)).trans (e.apply_symm_apply q)) (f g) (e.surjective.forall.2 fun q => by simpa [ee] using m q)]
  exact Fintype.prod_equiv e _ _ fun q => congrArg φ (Subtype.ext (show f _ = _ by simp [ee]))
theorem cocycle_pow_apply_of_mulSingle {Q X A : Type} [Group Q] [MulAction Q X] [Finite X] [CommGroup A] (b : Q) (y : X) (c : A) : ∃ n : ℕ, b ^ n • y = y ∧ ∀ (F : Q → X → A) x, M2c F → F b = Pi.mulSingle x c →
    (x = y → F (b ^ n) y = c) ∧ ((∀ i : ℕ, b ^ i • x ≠ y) → F (b ^ n) y = 1) := by
  have k : ∀ F : Q → X → A, M2c F → ∀ n : ℕ, F (b ^ n) y = ∏ i ∈ Finset.range n, F b ((b ^ i)⁻¹ • y) := fun F f n => by
    induction n with
    | zero => simp [m2_c1 f]
    | succ n i => rw [pow_succ, f, i, Finset.prod_range_succ]
  refine ⟨MulAction.period b y, MulAction.pow_period_smul b y, fun F x f e => ⟨?_, fun o => ?_⟩⟩ <;> rw [k F f, e]
  · rintro rfl
    exact (Finset.prod_eq_single 0 (fun i m n => Pi.mulSingle_eq_of_ne (fun o => MulAction.pow_smul_ne_of_lt_period n.bot_lt (Finset.mem_range.1 m) (inv_smul_eq_iff.1 o).symm) _)
      fun o => (o (Finset.mem_range.2 (Function.minimalPeriod_pos_of_mem_periodicPts ((MulAction.injective b).mem_periodicPts x)))).elim).trans (by simp)
  exact Finset.prod_eq_one fun i _ => Pi.mulSingle_eq_of_ne (fun q => o i (inv_smul_eq_iff.1 q).symm) _
variable {p : ℕ} [hp : Fact p.Prime] {P D : Type} [Group P] [TopologicalSpace P] [Group D] [TopologicalSpace D]
theorem Fe_comp_continuous_mulEquiv {n} {y : Fin (n + 2) → P} (h : A.IsFreeProPOn₂ p y) (e : P ≃* D) (c : Continuous e) (c' : Continuous e.symm) : A.IsFreeProPOn₂ p (e ∘ y) :=
  ⟨fun U => (h.1 (U.comap e.toMonoidHom c)).imp fun _ o => (U.toSubgroup.index_comap_of_surjective (f := e.toMonoidHom) e.surjective).symm.trans o, fun B _ _ b α => let ⟨t, ⟨l, o⟩, u⟩ := h.2 B b α
    ⟨t.comp e.symm.toMonoidHom, ⟨l.comp_continuous c', funext fun i => by simpa using congrFun o i⟩, fun s ⟨l, o⟩ => by rw [← u (s.comp e.toMonoidHom) ⟨l.comp_continuous c, o⟩]; ext; simp⟩⟩
theorem exists_isFreeProPOn_exchange {n : ℕ} {y : Fin (n + 2) → P} (h : A.IsFreeProPOn₂ p y) (χ : P →* Multiplicative (ZMod p)) (lc : Continuous χ) (s : Set (Fin (n + 2))) (hs : ∀ j ∈ s, χ (y j) = 1) (d : P) (hd : χ d ≠ 1) (k) (hk : k ∉ s) :
    ∃ z : Fin (n + 2) → P, A.IsFreeProPOn₂ p z ∧ z k = d ∧ ∀ j ∈ s, z j = y j :=
  have c : Continuous (Subgroup.topEquiv (G := P)).symm := continuous_id.subtype_mk _
  let ⟨_, a, b, o⟩ := Fe_exchange (Fe_comp_continuous_mulEquiv h Subgroup.topEquiv.symm c continuous_subtype_val) (.of_card (n := 1) (by simp)) (χ.comp (Subgroup.subtype _)) ((IsLocallyConstant.iff_continuous _).2 (lc.comp continuous_subtype_val))
    (fun g => by simpa using pow_card_eq_one' (x := χ g)) s hs ⟨d, trivial⟩ hd k hk
  ⟨_, Fe_comp_continuous_mulEquiv a Subgroup.topEquiv continuous_subtype_val c, congrArg Subtype.val b, fun j m => congrArg Subtype.val (o j m)⟩
theorem Fe_cusps_succ_and_surface_generators {g r N : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g (r + 1) P) (σ : Fin (N + 2) ≃ Fin r ⊕ Fin g ⊕ Fin g) : A.IsFreeProPOn₂ p (Sum.elim (fun i => S.c i.succ (ofAdd 1)) (Sum.elim S.a S.b) ∘ σ) := ⟨S.pro, fun B _ _ b α => by
  obtain ⟨α, rfl⟩ := (σ.arrowCongr (.refl B)).symm.surjective α
  have k : ∀ (u v : Fin g → B) (w : Fin (r + 1) → B), CuspidalExtension.rel u v w = 1 ↔ w 0 = (List.ofFn fun i => u i * v i * (u i)⁻¹ * (v i)⁻¹).prod⁻¹ * (List.ofFn fun i : Fin r => w i.succ).prod⁻¹ := fun u v w => by
    rw [CuspidalExtension.rel, List.ofFn_succ (f := w), List.prod_cons, mul_eq_one_iff_inv_eq, eq_mul_inv_iff_mul_eq, eq_comm]
  obtain ⟨t, ⟨l, a1, a2, a3⟩, u⟩ := S.univ B b (fun i => α (.inr (.inl i))) (fun i => α (.inr (.inr i))) (Fin.cons ((List.ofFn fun i => α (.inr (.inl i)) * α (.inr (.inr i)) * (α (.inr (.inl i)))⁻¹ * (α (.inr (.inr i)))⁻¹).prod⁻¹ * (List.ofFn fun i => α (.inl i)).prod⁻¹) fun i => α (.inl i)) ((k _ _ _).2 rfl)
  refine ⟨t, ⟨l, funext fun j => show t (Sum.elim _ _ (σ j)) = α (σ j) by rcases σ j with i | i | i; exacts [a3 i.succ, a1 i, a2 i]⟩, fun s ⟨l, o⟩ => ?_⟩
  replace o : ∀ j, s (Sum.elim (fun i => S.c i.succ (ofAdd 1)) (Sum.elim S.a S.b) j) = α j := σ.surjective.forall.2 (congrFun o)
  refine u s ⟨l, fun i => o (.inr (.inl i)), fun i => o (.inr (.inr i)), Fin.cases ?_ fun i => o (.inl i)⟩
  simp only [← o]
  exact (k _ _ fun i => s (S.c i (ofAdd 1))).1 (by simpa [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def, -List.ofFn_succ] using congrArg s S.one)⟩
variable [Pf P] [Pf D]
theorem exists_continuous_lift_of_ker_le {A : Type} [Group A] [TopologicalSpace A] (q : P →* D) (c : Continuous q) (s : Function.Surjective q) (χ : P →* A) (l : Continuous χ) (k : q.ker ≤ χ.ker) : ∃ χ' : D →* A, Continuous χ' ∧ ∀ x, χ' (q x) = χ x :=
  have e : ∀ x, q.liftOfSurjective s ⟨χ, k⟩ (q x) = χ x := fun x => q.liftOfRightInverse_comp_apply _ _ _ x
  ⟨_, (c.isClosedMap.isQuotientMap c s).continuous_iff.2 (l.congr fun x => (e x).symm), e⟩
theorem norm_surjective_mod_basis_part_of_free_quotient {H : Subgroup P} (q : H →* D) (c : Continuous q) (s : Function.Surjective q) (oH : IsOpen (H : Set P)) {n} {y : Fin (n + 2) → D} (h : A.IsFreeProPOn₂ p y) (m : Fin (n + 2) → ℕ) :
    CurveTowers.T.K.EveryKillingClassIsNorm p (((Subgroup.normalClosure (Set.range fun i => y i ^ m i)).topologicalClosure.comap q).map H.subtype) H := by
  intro V le W _ e oV oW nW ⟨nV, ec, en⟩
  have := profinite_of_isOpen_subgroup_torsion V oV
  have := profinite_of_isOpen_subgroup_torsion H oH
  let f := q.comp (Subgroup.inclusion le)
  have cf : Continuous f := c.comp (continuous_subtype_val.subtype_mk _)
  have of : IsOpen (f.range : Set D) := ((q.isOpenMap_of_sigmaCompact s c).comp (Topology.IsOpenEmbedding.inclusion le (oV.preimage continuous_subtype_val)).isOpenMap).isOpen_range
  have := profinite_of_isOpen_subgroup_torsion _ of
  have kn : ∀ x : V, f.rangeRestrict x = 1 → x.1 ∈ _ := fun x o => Subgroup.mem_map_of_mem H.subtype (x := Subgroup.inclusion le x) (Subgroup.ker_le_comap q (Subgroup.normalClosure (Set.range fun i => y i ^ m i)).topologicalClosure (congrArg Subtype.val o))
  obtain ⟨e', c', he⟩ := exists_continuous_lift_of_ker_le f.rangeRestrict (cf.subtype_mk _) f.rangeRestrict_surjective e ec fun x o => en x (kn x o)
  obtain ⟨W, o', rfl⟩ : ∃ W' : Subgroup f.range, IsOpen (W' : Set f.range) ∧ W'.comap f.rangeRestrict = W :=
    ⟨_, f.rangeRestrict.isOpenMap_of_sigmaCompact f.rangeRestrict_surjective (cf.subtype_mk _) _ oW, Subgroup.comap_map_eq_self fun x o => nW (kn x o)⟩
  have : W.FiniteIndex := have := W.quotient_finite_of_isOpen o'; Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨l, l1, l2, K, k1, k2, k3, k4⟩ := CurveTowers.T.K.exists_transfer_eq_killing_powers h f.range.subtype of.isOpenEmbedding_subtypeVal W o' e' c' m fun i g => by
    obtain ⟨x, o⟩ := s (g⁻¹ * y i ^ m i * g)
    have u := Subgroup.mem_map_of_mem H.subtype (Subgroup.mem_comap.2 (o ▸ Subgroup.le_topologicalClosure _ (Subgroup.normalClosure_normal.conj_mem' _ (Subgroup.subset_normalClosure (Set.mem_range_self (f := fun i => y i ^ m i) i)) g)))
    exact ⟨f.rangeRestrict ⟨x, nV u⟩, nW u, o, (he _).trans (en _ u)⟩
  refine ⟨l.comp (f.rangeRestrict.subgroupComap W), l1.comp (((cf.subtype_mk _).comp continuous_subtype_val).subtype_mk _), fun d u => k4 _ ?_, MonoidHom.ext fun g => by rw [transfer_comp_subgroupComap₃ _ f.rangeRestrict_surjective, l2, he]⟩
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 k3)) k2 ((Subgroup.mem_map_iff_mem (x := Subgroup.inclusion le d.1) Subtype.val_injective).1 u)
theorem exists_two_independent_classes_killing {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p (g + 2) n P) (z : Fin (g + 2) → P) : ∃ l : Fin 2 → P →* Multiplicative (ZMod p), (∀ k, Continuous (l k) ∧ (∀ i, l k (z i) = 1) ∧ ∀ i, l k (S.c i (ofAdd 1)) = 1) ∧
    ∀ a b : ZMod p, (∀ x, a * (l 0 x).toAdd + b * (l 1 x).toAdd = 0) → a = 0 ∧ b = 0 := by
  have u := fun w : Fin (g + 2) ⊕ Fin (g + 2) → ZMod p => S.univ (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) (fun i => ofAdd (w (.inl i))) (fun i => ofAdd (w (.inr i))) 1 (by simp [CuspidalExtension.rel, List.prod_ofFn])
  choose L l1 l2 l3 l4 using fun w => (u w).exists
  let M : (Fin (g + 2) ⊕ Fin (g + 2) → ZMod p) →ₗ[ZMod p] Fin (g + 2) → ZMod p := (AddMonoidHom.mk' (fun w i => (L w (z i)).toAdd) fun w v => funext fun i => by
    rw [(u (w + v)).unique ⟨l1 _, l2 _, l3 _, l4 _⟩ (y₂ := L w * L v) ⟨(l1 w).mul (l1 v), by simp [l2], by simp [l3], by simp [l4]⟩]; rfl).toZModLinearMap p
  obtain ⟨w, i⟩ := exists_linearIndependent_of_le_finrank (show 2 ≤ Module.finrank (ZMod p) M.ker by
    have := M.finrank_range_add_finrank_ker
    have := M.range.finrank_le
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at *
    omega)
  refine ⟨fun k => L (w k), fun k => ⟨(l1 _).continuous, congrFun (w k).2, l4 _⟩, fun a b o => ?_⟩
  have := Fintype.linearIndependent_iff.1 i ![a, b] (Subtype.ext (funext fun j => by
    rcases j with j | j
    exacts [by simpa [l2] using o (S.a j), by simpa [l3] using o (S.b j)]))
  exact ⟨this 0, this 1⟩
theorem exists_layer_marks_totally_ramified {r g : ℕ} {a : Fin r → ℕ} {S : CuspidalExtension.ProPSurfaceGroup p (g + 2) (r + 1) P} {φ : P →ₜ* D} (p2 : p ≠ 2) (h : OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ (Fin.cons 0 fun i => p ^ a i)) (U : Subgroup D) (hU : IsOpen (U : Set D))
    (mk : ∀ (i : Fin r) x t, φ (x * S.c i.succ (ofAdd t) * x⁻¹) ∈ U → (p : ℤ_[p]) ^ a i ∣ t) (l : P →* Multiplicative (ZMod p)) (ls : Function.Surjective l) (lU : ∀ x, φ x ∈ U → l x = 1) (l0 : ∀ t, l (S.c 0 t) = 1) :
    ∃ (γ m : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (m + 3) U), g ≤ γ ∧ (∃ κ : Fin r → ℕ, (∀ i, κ i * p ^ a i = U.index) ∧ 2 * γ + m + 5 + ∑ i, κ i = r * U.index + U.index * (2 * g + 3)) ∧
      ∀ i x t (d : U), d = φ (x * S.c i (ofAdd t) * x⁻¹) → ∃ b v s, d = v * T.c b (ofAdd s) * v⁻¹ := by
  classical
  have := profinite_of_isOpen_subgroup_torsion U hU
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨V, _, γ, k, T, ψ, a', j, q, ε, hT, f0, f4, f1, f2, f3, q₀, e, cs, hγ⟩ := openSubgroup_surfaceGroup_genus_formula h (by omega) (by omega) U hU
  obtain ⟨m, s, hs⟩ := exists_fin_embedding_mem_range_iff fun b => j b = 0
  obtain ⟨T', -, -, hc⟩ := orbifoldQuotientLemma1_holds p γ k V U T ψ a' _ s hT (fun b => (mul_eq_zero.1 ((f0 _).trans (by rw [(hs _).1 ⟨b, rfl⟩]; rfl))).resolve_left (f4 _)) fun b hb => Subtype.ext (by
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (mt (hs b).2 hb)
    obtain ⟨x, hx⟩ := h.1 (q b)
    have := (ψ (T.c b (ofAdd 1))).2
    rw [f1, ← hi, ← hx] at this ⊢
    rw [to_one _ _ (to_kill h i.succ) (mk i x _ (by simpa using this))]; simp)
  have ix := U.index_comap_of_surjective (f := φ.toMonoidHom) h.1
  have c0 : m = Fintype.card {b // j b = 0} := by
    rw [← Fintype.card_congr (Equiv.subtypeEquivRight hs), Fintype.card_range, Fintype.card_fin]
  have c1 : ∀ i : Fin r, Fintype.card {b // j b = i.succ} * p ^ a i = U.index := fun i => by
    rw [← ix, ← sum_cusp_degrees_eq_index cs i.succ, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b _ => congrArg _ (le_antisymm ((pow_dvd_pow_iff p0 PadicInt.prime_p.not_isUnit).1 (mk i (q₀ b) _ ((congrArg (fun c => φ (q₀ b * S.c c (ofAdd (p ^ e b)) * (q₀ b)⁻¹) ∈ U) b.2).mp ((cs.1 b _).2 dvd_rfl))))
      ((pow_dvd_pow_iff p0 PadicInt.prime_p.not_isUnit).1 ((cs.1 b _).1 (show φ _ ∈ U from ?_))))
    rw [b.2, map_mul, map_mul, show φ (S.c i.succ (ofAdd (p ^ a i))) = 1 from to_kill h i.succ]; simp
  have c2 : k = m + ∑ i : Fin r, Fintype.card {b // j b = i.succ} := by
    rw [c0, ← Fin.sum_univ_succ fun c => Fintype.card {b // j b = c}, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv j), Fintype.card_fin]
  have c3 : m ≤ U.index := by
    rw [← ix, ← sum_cusp_degrees_eq_index cs 0, c0, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Nat.one_le_pow _ _ hp.out.pos
  have c4 : p ≤ m := by
    have := Fintype.card_le_of_surjective (fun b : {b // j b = 0} => l (q₀ b)) (ls.forall.2 fun x => by
      obtain ⟨b, ⟨y, v, o, t, rfl⟩, -⟩ := cs.2 0 x
      exact ⟨⟨b, y⟩, by simp [lU v o, l0]⟩)
    simpa [c0] using this
  have c5 : ∑ i : Fin r, Fintype.card {b // j b = i.succ} ≤ r * U.index := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos (a i))).trans_eq (c1 i)
  have := hp.out.two_le
  rw [ix, c2, show 2 * (g + 2) + (r + 1) - 2 = r + (2 * g + 3) by omega, mul_add, mul_comm _ r] at hγ
  have := Nat.le_mul_of_pos_left (2 * g + 2) (show 0 < U.index by omega)
  have := Nat.mul_succ U.index (2 * g + 2)
  simp only [Nat.succ_eq_add_one, add_assoc, Nat.reduceAdd] at this
  obtain ⟨γ, rfl⟩ : ∃ x, γ = x + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ x, m = x + 3 := ⟨m - 3, by omega⟩
  choose w hw using fun b => isConj_iff.1 (hc b)
  refine ⟨γ, m, T', by omega, ⟨_, c1, by omega⟩, Fin.cases (fun x t d o => ?_) fun i x t d o => ⟨0, 1, 0, Subtype.ext ?_⟩⟩
  swap
  · have := to_one _ _ (to_kill h i.succ) (mk i x t (o ▸ d.2))
    rw [o, map_mul, map_mul, this]; simp
  obtain ⟨b, y, v, z, u, o'⟩ := f3 0 (φ x)
  have k1 : q b * φ (S.c (j b) (ofAdd t)) * (q b)⁻¹ = v⁻¹ * d * v := by
    rw [o, y, map_mul, map_mul, map_inv, o', show v * q b * φ (S.c 0 u) * φ (S.c 0 (ofAdd t)) * (v * q b * φ (S.c 0 u))⁻¹ = v * q b * φ (S.c 0 (ofAdd t)) * (v * q b)⁻¹ from conj_mul_padicHom_eq_conj (φ.comp (S.c 0)) _ _ _]; group
  obtain ⟨c, rfl⟩ := f2 b t (k1 ▸ mul_mem (mul_mem (inv_mem z) d.2) z)
  obtain ⟨b, rfl⟩ := (hs b).2 y
  have k2 := congrArg Subtype.val (map_apply_ofAdd_eq_conj_of_one (T.c (s b)) (T'.c b) ψ.toMonoidHom ψ.continuous 1 _ (hw b).symm c)
  refine ⟨b, ⟨v, z⟩ * w b, c, Subtype.ext ?_⟩
  have k3 := k1.symm.trans ((f1 _ _).symm.trans k2)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, one_mul] at k3 ⊢
  rw [mul_inv_rev, ← mul_assoc, mul_assoc v, mul_assoc v, ← k3]; group
end ProPGrothendieck.CurveTowers.W
