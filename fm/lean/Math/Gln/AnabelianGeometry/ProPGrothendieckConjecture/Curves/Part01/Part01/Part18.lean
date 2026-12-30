import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup
open scoped commutatorElement
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D]
theorem exists_hom_cusp_eq_ite (T : CuspidalExtension.ProPSurfaceGroup p g n P) (b b' : Fin n) : ∃ e : P →ₜ* Multiplicative ℤ_[p], ∀ i s, i ≠ b' → e (T.c i (ofAdd s)) = if i = b then ofAdd s else 1 := by
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨e, ⟨-, -, h⟩, -⟩ := surfaceUniversalProperty_holds p g n P T _ (padicPowersInProPGroups_holds p).2.1 1 1 (Pi.mulSingle b (ofAdd 1) / Pi.mulSingle b' (ofAdd 1)) ((map_rel_eq_prod_of_commGroup (.id _) _ _ _).trans (by simp [Finset.prod_div_distrib]))
  refine ⟨e, fun i s o => (map_apply_ofAdd_eq_conj_of_one (T.c i) (.id _) e.toMonoidHom e.continuous (if i = b then 1 else 0) 1 ((h i).trans ?_) s).trans ?_⟩ <;> by_cases k : i = b
  · subst k; simp [o]
  all_goals simp [o, k]
theorem exists_finset_dense_closure_of_surjective (T : CuspidalExtension.ProPSurfaceGroup p g n P) (φ : P →ₜ* D) (h : Function.Surjective φ) : ∃ s : Finset D, Dense (Subgroup.closure (s : Set D) : Set D) := by
  refine ⟨((((Set.finite_range T.a).union (Set.finite_range T.b)).union (Set.finite_range fun i => T.c i (ofAdd 1))).image φ.toMonoidHom).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, ← MonoidHom.map_closure]
  exact h.denseRange.dense_image φ.continuous T.dense
theorem exists_equiv_fin_sum_zero_one (γ m : ℕ) : ∃ σ : Fin (2 * γ + m + 4 + 2) ≃ Fin (m + 2) ⊕ Fin (γ + 2) ⊕ Fin (γ + 2), σ 0 = .inl 0 ∧ σ 1 = .inl 1 :=
  ⟨(((Equiv.refl _).sumCongr finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))).symm, (Equiv.symm_apply_eq _).2 (Fin.ext rfl), (Equiv.symm_apply_eq _).2 (Fin.ext rfl)⟩
theorem exists_continuous_transfer_eq (rc : ClassesWithTwoPoles) (p2 : p ≠ 2) {N : ℕ} {y : Fin (N + 2) → P} (h : IsFreeProPOn₂ p y) (W : Subgroup P) [W.FiniteIndex] (e : P →* Multiplicative ℤ_[p]) (o : IsOpen (W : Set P)) (c : Continuous e) :
    ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ MonoidHom.transfer l = e := by
  obtain ⟨T⟩ := nonempty_genus_one_surface_of_free h
  let f : (⊤ : Subgroup P) ≃* P := Subgroup.topEquiv
  have i : (W.comap f.toMonoidHom).FiniteIndex := ⟨by rw [W.index_comap_of_surjective (f := f.toMonoidHom) f.surjective]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨l, l1, l2⟩ : ∃ l : W.comap f.toMonoidHom →* Multiplicative ℤ_[p], Continuous l ∧ MonoidHom.transfer l = e.comp f.toMonoidHom := @(rc p ⟨P, 1, fun _ => 2, p2, h.1, fun _ => le_rfl, (unitriangular_CU_holds p _ _ P T (by omega)).1, exists_finset_dense_closure_of_surjective T (.id _) Function.surjective_id⟩ N T ⊤).1 ⊤ le_rfl (W.comap f.toMonoidHom) i (e.comp f.toMonoidHom)
    (o.preimage continuous_subtype_val) (c.comp continuous_subtype_val)
  let κ : W →* W.comap f.toMonoidHom := (f.symm.toMonoidHom.comp W.subtype).codRestrict _ fun x => x.2
  refine ⟨l.comp κ, l1.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _), MonoidHom.ext (f.surjective.forall.2 fun x => ?_)⟩
  rw [← transfer_comp_subgroupComap₂ f, show (l.comp κ).comp (f.toMonoidHom.subgroupComap W) = l from MonoidHom.ext fun _ => rfl, l2]
  rfl
omit [Pf P] in
theorem exists_unramified_class_killing (S : CuspidalExtension.ProPSurfaceGroup p 1 n P) (z : P) : ∃ l : P →* Multiplicative (ZMod p), IsLocallyConstant l ∧ Function.Surjective l ∧ l z = 1 ∧ ∀ i, l (S.c i (ofAdd 1)) = 1 := by
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by simpa using hp.out⟩
  choose L h using fun u v : Multiplicative (ZMod p) => (S.univ _ (.of_card (n := 1) (by simp)) (fun _ => u) (fun _ => v) 1 ((map_rel_eq_prod_of_commGroup (.id _) _ _ _).trans (by simp))).exists
  suffices ∃ l : P →* Multiplicative (ZMod p), IsLocallyConstant l ∧ (∃ x, l x ≠ 1) ∧ l z = 1 ∧ ∀ i, l (S.c i (ofAdd 1)) = 1 from this.imp fun l ⟨a, ⟨x, b⟩, c⟩ =>
    ⟨a, MonoidHom.range_eq_top.1 (l.range.eq_bot_or_eq_top_of_prime_card.resolve_left fun k => b (k.le ⟨x, rfl⟩)), c⟩
  obtain ⟨a1, a2, a3, a4⟩ := h (ofAdd 1) 1
  obtain ⟨b1, b2, b3, b4⟩ := h 1 (ofAdd 1)
  by_cases k : L (ofAdd 1) 1 z = 1
  · exact ⟨_, a1, ⟨_, by rw [a2 0]; simp⟩, k, a4⟩
  exact ⟨L 1 (ofAdd 1) ^ (L (ofAdd 1) 1 z).toAdd.val / L (ofAdd 1) 1 ^ (L 1 (ofAdd 1) z).toAdd.val, (b1.comp (· ^ (L (ofAdd 1) 1 z).toAdd.val)).div (a1.comp (· ^ (L 1 (ofAdd 1) z).toAdd.val)), ⟨S.b 0, by simpa [a3, b3, ← ofAdd_nsmul] using k⟩,
    toAdd.injective (by simp [mul_comm]), fun i => by simp [a4, b4]⟩
theorem exists_commutator_not_mem_closure_cusps (O : OpenSubgroup P) (T : CuspidalExtension.ProPSurfaceGroup p (g + 2) n O.toSubgroup) (C : Set P) (h : ∀ d ∈ C, ∃ b v s, d = (v * T.c b s * v⁻¹ : O.toSubgroup)) :
    ∃ x y : O.toSubgroup, ⁅x.1, y.1⁆ ∉ (Subgroup.closure C).topologicalClosure := by
  have := profinite_of_isOpen_subgroup_torsion O.toSubgroup O.isOpen
  obtain ⟨G, _, _, _, ψ, nv, s, k⟩ := exists_notVirtuallyCommutative_quotient_killing_cusps T
  obtain ⟨x, -, y, -, c⟩ := nv ⊤
  obtain ⟨x, rfl⟩ := s x
  obtain ⟨y, rfl⟩ := s y
  refine ⟨x, y, fun m => c ?_⟩
  have le : C ⊆ ψ.toMonoidHom.ker.map O.toSubgroup.subtype := fun d o => by
    obtain ⟨b, v, s, rfl⟩ := h d o
    exact ⟨_, show ψ (v * T.c b s * v⁻¹) = 1 by simp [k], rfl⟩
  obtain ⟨w, w1, w2⟩ := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 le) (O.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage ψ.continuous)) m
  rw [show w = ⁅x, y⁆ from Subtype.ext w2] at w1
  exact commutatorElement_eq_one_iff_commute.1 ((map_commutatorElement ψ x y).symm.trans w1)
theorem exists_hom_ne_one_of_eq_cu_pow {Y : Su p} {r a N : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {φ : Y.Q →ₜ* P} (O : OpenSubgroup P) (h : ∃ (γ m : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (m + 3) O.toSubgroup), (2 * γ + m + 5) * p ^ a = N ∧ (∀ b, ∃ x t, (T.c b (ofAdd 1) : P) = φ (x * S.c 0 t * x⁻¹)) ∧
    ∀ x t (d : O.toSubgroup), d = φ (x * S.c 0 (ofAdd t) * x⁻¹) → ∃ b v s, d = v * T.c b (ofAdd s) * v⁻¹ ∧ (t ≠ 0 → s ≠ 0)) : max 2 (N / p ^ a) * p ^ a = N ∧ (∃ (k : ℕ) (y : Fin (k + 2) → O.toSubgroup), IsFreeProPOn₂ p y ∧ max 2 (N / p ^ a) = k + 1) ∧
      ∀ q k (d : O.toSubgroup), d = φ (cu S 0 q) ^ p ^ k → ∃ e : O.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e d ≠ 1 := by
  have := profinite_of_isOpen_subgroup_torsion O.toSubgroup O.isOpen
  obtain ⟨γ, m, T, h, -, h2⟩ := h
  obtain ⟨σ, -⟩ := exists_equiv_fin_sum_zero_one γ m
  have nn : max 2 (N / p ^ a) = 2 * γ + m + 5 := by rw [← h, Nat.mul_div_cancel _ (pow_pos hp.out.pos a)]; omega
  refine ⟨(congrArg (· * p ^ a) nn).trans h, ⟨_, _, isFreeProPOn_of_surfaceGroup_with_cusp T σ, nn⟩, fun q k d e => ?_⟩
  obtain ⟨b, v, s, rfl, s0⟩ := h2 q (p ^ k : ℕ) d (by rw [e, sh_nat, ← conj_pow, map_pow φ]; rfl)
  obtain ⟨b', n⟩ := exists_ne b
  obtain ⟨f, hf⟩ := exists_hom_cusp_eq_ite T b b'
  exact ⟨f.toMonoidHom, f.continuous, show f _ ≠ 1 by simpa [hf b s n.symm] using s0 (Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero))⟩
theorem exists_layer_markPowerSubgroup_le (rc : ClassesWithTwoPoles) {Y : Su p} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) {t : Y.Q →* Y.Q} (rt : IsRetractionOfRank 1 t) (tk : ∀ i x s, t (x * S.c i s * x⁻¹) = 1) (a : ℕ) : ∃ (V : Subgroup Y.Q) (l : Y.Q →* Multiplicative (ZMod p)), IsOpen (V : Set Y.Q) ∧ (∀ y, t y ∈ V) ∧
    Function.Surjective l ∧ (∀ x ∈ V, l x = 1) ∧ (∀ s, l (S.c 0 s) = 1) ∧ S.c 0 (ofAdd 1) ∉ V ∧ MarkPowerSubgroup S a ≤ V ∧ ∀ (i : Fin r) x s, x * S.c i.succ (ofAdd s) * x⁻¹ ∈ V → (p : ℤ_[p]) ^ a ∣ s := by
  have : Pf Y.Q := {}
  obtain ⟨tc, tt, z, tz⟩ := rt
  obtain ⟨l, l1, l2, l3, l4⟩ := exists_unramified_class_killing S (z 0)
  have lo : IsOpen (l.ker : Set Y.Q) := l1.isOpen_fiber 1
  have lc := l.ker.isClosed_of_isOpen lo
  have lt : ∀ y, t y ∈ l.ker := fun y => closure_minimal ((Subgroup.closure_le l.ker).2 (Set.range_subset_iff.2 (Fin.forall_fin_one.2 l3))) lc (tz.le ⟨y, rfl⟩)
  have cl : ∀ i q, cu S i q ∈ l.ker := fun i q => by simp [cu, l4]
  obtain ⟨o, ho⟩ := l2 (ofAdd 1)
  obtain ⟨e, ec, he⟩ := ((rc p Y r S ⟨l.ker, lo⟩).2 cl).2 0 1 0 o fun k => by have : l (1 * o⁻¹) = 1 := k.2; simp [ho] at this
  choose γ hγ using fun i : Fin r => exists_hom_cusp_eq_ite S i.succ 0
  let τ : l.ker →* l.ker := (t.comp l.ker.subtype).codRestrict _ fun x => lt x
  let K (k : ℕ) := (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup
  have hK : ∀ k x, x ∈ K k ↔ (p : ℤ_[p]) ^ k ∣ toAdd x := fun k x => Ideal.mem_span_singleton (x := toAdd x)
  have oK : ∀ k, IsOpen (K k : Set (Multiplicative ℤ_[p])) := fun k => by
    convert (to_op (pow_ne_zero k (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℤ_[p]) ≠ 0))).isClosed.isOpen_compl.preimage continuous_toAdd using 1
    exact Set.ext fun x => (hK k x).trans not_not.symm
  let e' : l.ker →* Multiplicative ℤ_[p] := e
  let V := ((K 1).comap (e' / e'.comp τ)).map l.ker.subtype ⊓ ⨅ i, (K a).comap ((γ i).toMonoidHom / (γ i).toMonoidHom.comp t)
  have hV : ∀ x, x ∈ V ↔ (∃ m : x ∈ l.ker, e' ⟨x, m⟩ / e' ⟨t x, lt x⟩ ∈ K 1) ∧ ∀ i, γ i x / γ i (t x) ∈ K a := fun x =>
    and_congr ⟨by rintro ⟨y, k, rfl⟩; exact ⟨y.2, k⟩, fun ⟨m, k⟩ => ⟨_, k, rfl⟩⟩ Subgroup.mem_iInf
  have oV : IsOpen (V : Set Y.Q) := by
    refine (lo.isOpenMap_subtype_val _ ((oK 1).preimage (ec.div' (ec.comp ((tc.comp continuous_subtype_val).subtype_mk fun x => lt x))))).inter ?_
    rw [Subgroup.coe_toSubmonoid, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => (oK a).preimage ((γ i).continuous.div' ((γ i).continuous.comp tc))
  have t1 : ∀ x, t x = 1 → e' ⟨t x, lt x⟩ = 1 := fun x k => (congrArg e' (Subtype.ext k)).trans (map_one _)
  refine ⟨V, l, oV, fun y => (hV _).2 ⟨⟨lt y, by simp [tt]⟩, fun i => by simp [tt]⟩, l2, fun x m => ((hV x).1 m).1.1, fun s => padicHom_mem_of_isClosed_of_one_mem _ _ lc (l4 0) s.toAdd, fun m => ?_,
    Subgroup.topologicalClosure_minimal _ ((Subgroup.normalClosure_le_normal ?_).trans V.normalCore_le) (V.isClosed_of_isOpen oV), fun i x s m => ?_⟩
  · obtain ⟨m, k⟩ := ((hV _).1 m).1
    rw [t1 _ (by simpa using tk 0 1 (ofAdd 1)), show e' ⟨_, m⟩ = _ from (he 0 1 _ (by simp [cu])).1 ⟨rfl, by simp⟩, div_one, hK, pow_one] at k
    exact PadicInt.prime_p.not_dvd_one k
  · rintro _ ⟨i, rfl⟩ x
    have k := tk i.succ x (ofAdd 1 ^ p ^ a)
    rw [map_pow] at k
    refine (hV _).2 ⟨⟨by simp [l4], ?_⟩, fun j => ?_⟩
    · rw [t1 _ k, show e' _ = e' (⟨_, cl i.succ x⟩ ^ p ^ a) from congrArg e' (Subtype.ext conj_pow.symm), map_pow, show e' _ = 1 from (he i.succ x _ rfl).2 (by simp) (by simp)]; simp
    · rw [k, hK]; simp
  · simpa [tk, hK, hγ] using ((hV _).1 m).2 i
theorem auxiliary_group_statement_of (rc : ClassesWithTwoPoles) : GenusOneGroupStatement := by
  intro p hp Y r S t rt tk a _
  have : Pf Y.Q := {}
  have tk : ∀ i x s, t (x * S.c i s * x⁻¹) = 1 := fun i x s => by
    have : t (S.c i s) = 1 := padicHom_mem_of_isClosed_of_one_mem _ t.ker (isClosed_singleton.preimage rt.1) (by simpa [cu] using tk i) s.toAdd
    simp [this]
  obtain ⟨V, l, oV, v1, v2, v3, v4, v5, v6, v7⟩ := exists_layer_markPowerSubgroup_le rc S rt tk a
  obtain ⟨D, _, _, _, φ, φs, φk⟩ := exists_profinite_quotient_ker_eq (MarkPowerSubgroup S a) (Subgroup.is_normal_topologicalClosure _) (Subgroup.isClosed_topologicalClosure _)
  have pr : OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ (Fin.cons 0 fun _ => p ^ a) := ⟨φs, by
    have k := fun i : Fin r => sh_nat (S.c i.succ) (p ^ a)
    rw [Nat.cast_pow] at k
    rw [φk]
    refine congrArg (fun H : Subgroup Y.Q => closure (H : Set Y.Q)) (le_antisymm (Subgroup.normalClosure_mono ?_) (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 (Fin.cases (by simp) fun i => ?_))))
    · rintro _ ⟨i, rfl⟩; exact ⟨i.succ, k i⟩
    · exact Subgroup.subset_normalClosure ⟨i, (k i).symm⟩⟩
  let P : OpenSubgroup D := ⟨V.map φ.toMonoidHom, φ.toMonoidHom.isOpenMap_of_sigmaCompact φs φ.continuous _ oV⟩
  have hP : ∀ x, φ x ∈ P → x ∈ V := fun x m => (Subgroup.comap_map_eq_self (φk.le.trans v6)).le m
  have lay := fun O (o : O ≤ P) => exists_layer_marks_totally_ramified₂ Y.odd pr O.toSubgroup O.isOpen (fun i x s m => v7 i x s (hP _ (o m))) l v2 (fun x m => v3 x (hP _ (o m))) v4 fun m => v5 (hP _ (o m))
  have nc : ∀ O ≤ P, ∃ x y : O.toSubgroup, ⁅x.1, y.1⁆ ∉ (Subgroup.closure {y ∈ O | ∃ q t, y = φ (q * S.c 0 t * q⁻¹)}).topologicalClosure := fun O o => by
    obtain ⟨γ, m, T, -, -, h⟩ := lay O o
    exact exists_commutator_not_mem_closure_cusps O T _ fun d ⟨d1, q, u, d2⟩ => let ⟨b, v, s, e, _⟩ := h q u.toAdd ⟨d, d1⟩ d2; ⟨b, v, _, congrArg Subtype.val e⟩
  have nv : NotVirtuallyCommutative D := fun U => by
    obtain ⟨x, y, h⟩ := nc (U ⊓ P) inf_le_right
    exact ⟨x, x.2.1, y, y.2.1, fun c => h ((commutatorElement_eq_one_iff_commute.2 c).symm ▸ one_mem _)⟩
  have fq : ∀ O ≤ P, ∀ (W : Subgroup O.toSubgroup) [W.FiniteIndex] (e : O.toSubgroup →* Multiplicative ℤ_[p]), IsOpen (W : Set O.toSubgroup) → Continuous e → ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ MonoidHom.transfer l = e := fun O o W _ e a b => by
    have := profinite_of_isOpen_subgroup_torsion O.toSubgroup O.isOpen
    obtain ⟨γ, m, T, -⟩ := lay O o
    obtain ⟨σ, -⟩ := exists_equiv_fin_sum_zero_one γ m
    exact exists_continuous_transfer_eq rc Y.odd (isFreeProPOn_of_surfaceGroup_with_cusp T σ) W e a b
  have ls := fun O (o : O ≤ P) => exists_hom_ne_one_of_eq_cu_pow O (lay O o)
  have ce : Subgroup.center D = ⊥ := eq_bot_iff.2 fun x c => (orbifoldQuotientLemma2_of_orbifoldQuotientLemma1 orbifoldQuotientLemma1_holds wt_SH p _ _ _ D S φ _ pr nv (by omega)).2.2.2.2.1 ⊤ x fun y _ => (Subgroup.mem_center_iff.1 c y).symm
  have po : ∀ U : OpenSubgroup D, ∃ e, U.toSubgroup.index = p ^ e := fun U => (Y.pro (U.comap φ.toMonoidHom φ.continuous)).imp fun _ => (U.toSubgroup.index_comap_of_surjective (f := φ.toMonoidHom) φs).symm.trans
  have ra : ∀ q, ∃ o ∈ P, o⁻¹ * q ∈ φ '' t.ker := φs.forall.2 fun q => ⟨_, ⟨_, v1 q, rfl⟩, (t q)⁻¹ * q, by simp [rt.2.1], by simp⟩
  obtain ⟨x, y, h⟩ := nc P le_rfl
  obtain ⟨γ, m, T, -, h1, -⟩ := lay P le_rfl
  obtain ⟨σ, s0, s1⟩ := exists_equiv_fin_sum_zero_one γ m
  have cI : ∀ b, (T.c b (ofAdd 1) : D) ∈ φ '' t.ker := fun b => let ⟨x, u, e⟩ := h1 b; ⟨_, tk 0 x u, e.symm⟩
  obtain ⟨z, z1, z2, z3⟩ : ∃ z : Fin (2 * γ + m + 4 + 2) → P.toSubgroup, IsFreeProPOn₂ p z ∧ (z 0).1 ∈ φ '' t.ker ∧ (z 1).1 ∈ φ '' t.ker :=
    ⟨_, isFreeProPOn_of_surfaceGroup_with_cusp T σ, by rw [Function.comp_apply, s0]; exact cI _, by rw [Function.comp_apply, s1]; exact cI _⟩
  exact ⟨⟨D, 1, fun O => max 2 ((p ^ a + (p ^ a - 1) * r) * O.index / p ^ a), Y.odd, po, fun _ => le_max_left _ _, ce, exists_finset_dense_closure_of_surjective S φ φs⟩,
    φ.toMonoidHom, P, _, z, φ.continuous, φs, φk, rfl, z1, z2, z3, ra, fq, fun k => h (k (Subgroup.commutator_mem_commutator x.2 y.2)), ls⟩
end ProPGrothendieck.CurveTowers.A.P
