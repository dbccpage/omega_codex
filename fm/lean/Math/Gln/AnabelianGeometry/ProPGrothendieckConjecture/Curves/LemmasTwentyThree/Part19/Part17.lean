import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part57
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterLifting.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (Su)
open scoped Classical Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
theorem exists_zmod_hom_le_ker_ne_top (M : Subgroup Y.Q) (o : IsOpen (M : Set Y.Q)) (n : M ≠ ⊤) : ∃ l : Y.Q →* Multiplicative (ZMod p), Continuous l ∧ M ≤ l.ker ∧ l.ker ≠ ⊤ := by
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o M.one_mem
  obtain ⟨e, he⟩ := Y.pro V.toOpenSubgroup
  let φ := QuotientGroup.mk' V.toSubgroup
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  have k : φ.ker ≤ M := by rw [QuotientGroup.ker_mk']; exact hV
  obtain ⟨ψ, a, b⟩ := HyperbolicCurves.gr_char (IsPGroup.of_card (G := Y.Q ⧸ V.toSubgroup) he) (K := M.map φ) fun o => n (by rw [← Subgroup.comap_map_eq_self k, o, Subgroup.comap_top])
  have c : M ≤ (ψ.comp φ).ker := Subgroup.map_le_iff_le_comap.1 a
  refine ⟨ψ.comp φ, continuous_of_continuousAt_one _ (continuousAt_const (y := 1) |>.congr ?_), c, fun o => b (top_unique fun x _ => ?_)⟩
  · filter_upwards [V.isOpen.mem_nhds (x := 1) (one_mem _)] with x hx using (c (hV hx)).symm
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact o.ge (Subgroup.mem_top y)
variable {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (r + 1) Y.Q) {t : Y.Q →* Y.Q}
include S in
theorem ker_retraction_eq_normalClosure_range (ct : Continuous t) (tt : ∀ y, t (t y) = t y) (cd : Nat.card {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker} = p ^ (γ + 2)) :
    ∃ (m : ℕ) (n : Fin m → Y.Q), m ≤ r + γ + 2 ∧ t.ker ≤ (Subgroup.normalClosure (Set.range n)).topologicalClosure ∧ ∀ i, t (n i) = 1 := by
  let σ : Fin (r + 2 * γ + 2 + 2) ≃ Fin r ⊕ Fin (γ + 2) ⊕ Fin (γ + 2) := Fintype.equivOfCardEq (by simp; omega)
  have fe := Fe_cusps_succ_and_surface_generators S σ
  set y := Sum.elim (fun i => S.c i.succ (ofAdd 1)) (Sum.elim S.a S.b) ∘ σ with hy
  have P1 : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
  have u := fun w : Fin (r + 2 * γ + 2 + 2) → ZMod p => fe.2 _ P1 fun i => ofAdd (w i)
  choose L l1 l2 using fun w => (u w).exists
  have l3 : ∀ w i, L w (y i) = ofAdd (w i) := fun w i => congrFun (l2 w) i
  have uq : ∀ (l : Y.Q →* Multiplicative (ZMod p)), Continuous l → l = L fun i => (l (y i)).toAdd := fun l c => (u _).unique ⟨(IsLocallyConstant.iff_continuous _).2 c, rfl⟩ ⟨l1 _, l2 _⟩
  let ev : Y.Q → Module.Dual (ZMod p) (Fin (r + 2 * γ + 2 + 2) → ZMod p) := fun x => (AddMonoidHom.mk' (fun w => (L w x).toAdd) fun w v => by
    rw [(u (w + v)).unique ⟨l1 _, l2 _⟩ (y₂ := L w * L v) ⟨(l1 w).mul (l1 v), funext fun i => by simp [l3]⟩]; rfl).toZModLinearMap p
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod p) (ev '' (t.ker : Set Y.Q))
  choose n n1 n2 using f1
  have key : ∀ l : Y.Q →* Multiplicative (ZMod p), Continuous l → (∀ i, l (n i) = 1) → t.ker ≤ l.ker := fun l c h x m => by
    have : ev x ∈ Submodule.span (ZMod p) (Set.range f) := f2.ge (Submodule.subset_span ⟨x, m, rfl⟩)
    have z : ∀ φ ∈ Submodule.span (ZMod p) (Set.range f), φ (fun i => (l (y i)).toAdd) = 0 := fun φ hφ => by
      induction hφ using Submodule.span_induction with
      | mem φ h' =>
        obtain ⟨i, rfl⟩ := h'
        rw [← n2 i]
        change (L _ (n i)).toAdd = 0
        rw [← uq l c, h]; rfl
      | zero => rfl
      | add a b _ _ ha hb => simp [ha, hb]
      | smul a b _ hb => simp [hb]
    have := z _ this
    change (L _ x).toAdd = 0 at this
    rw [← uq l c] at this
    exact toAdd.injective this
  refine ⟨_, n, ?_, ?_, n1⟩
  · have e := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span (ZMod p) (ev '' (t.ker : Set Y.Q)))
    have : p ^ (γ + 2) ≤ p ^ Module.finrank (ZMod p) (Submodule.span (ZMod p) (ev '' (t.ker : Set Y.Q))).dualCoannihilator := by
      have c2 : Nat.card (Submodule.span (ZMod p) (ev '' (t.ker : Set Y.Q))).dualCoannihilator = p ^ Module.finrank (ZMod p) (Submodule.span (ZMod p) (ev '' (t.ker : Set Y.Q))).dualCoannihilator := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      rw [← cd, ← c2]
      refine Nat.card_le_card_of_injective (fun l => ⟨fun i => (l.1 (y i)).toAdd, (Submodule.mem_dualCoannihilator _).2 fun φ hφ => ?_⟩) fun l l' o => Subtype.ext ?_
      · induction hφ using Submodule.span_induction with
        | mem φ h' =>
          obtain ⟨x, m, rfl⟩ := h'
          change (L _ x).toAdd = 0
          rw [← uq l.1 l.2.1, show l.1 x = 1 from l.2.2 m]; rfl
        | zero => rfl
        | add a b _ _ ha hb => simp [ha, hb]
        | smul a b _ hb => simp [hb]
      · rw [uq l.1 l.2.1, uq l'.1 l'.2.1]
        exact congrArg L (congrArg Subtype.val o)
    have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 this
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at e
    omega
  · set N := (Subgroup.normalClosure (Set.range n)).topologicalClosure with hN
    have nN : N.Normal := Subgroup.is_normal_topologicalClosure _
    have cN : IsClosed (N : Set Y.Q) := Subgroup.isClosed_topologicalClosure _
    have Nk : N ≤ t.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 n1)) (isClosed_singleton.preimage ct)
    have cl : IsClosed ((t.range ⊔ N : Subgroup Y.Q) : Set Y.Q) := by
      rw [Subgroup.mul_normal]
      exact ((isCompact_range ct).mul cN.isCompact).isClosed
    have top : t.range ⊔ N = ⊤ := (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨t.range ⊔ N, cl⟩).trans (sInf_eq_top.2 fun M ⟨o, hM⟩ => by
      by_contra ne
      obtain ⟨l, c, a, b⟩ := exists_zmod_hom_le_ker_ne_top M o ne
      have k := key l c fun i => a (hM (le_sup_right (a := t.range) (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩))))
      refine b (top_unique fun x _ => ?_)
      have h1 : t x ∈ l.ker := a (hM (le_sup_left (b := N) ⟨x, rfl⟩))
      have h2 : (t x)⁻¹ * x ∈ l.ker := k (by simp [tt])
      simpa using mul_mem h1 h2)
    intro x m
    have : x ∈ ((t.range ⊔ N : Subgroup Y.Q) : Set Y.Q) := top ▸ trivial
    rw [Subgroup.mul_normal] at this
    obtain ⟨_, ⟨z, rfl⟩, b, hb, rfl⟩ := this
    have : t z = 1 := by simpa [tt, show t b = 1 from Nk hb] using m
    simpa [this] using hb
variable {S}
theorem map_conj_cusp_eq_one (ct : Continuous t) (tc : ∀ i q, t (cu S i q) = 1) (i q s) : t (q * S.c i s * q⁻¹) = 1 := by
  have : t.comp (S.c i).toMonoidHom = 1 := continuous_hom_padicInt_ext_one _ 1 (ct.comp (S.c i).continuous) continuous_const (by simpa [cu] using tc i 1)
  simp [show t (S.c i s) = 1 from DFunLike.congr_fun this s]
theorem index_mul_le_card_cusps_of_ker_le (ct : Continuous t) (tc : ∀ i q, t (cu S i q) = 1) (U : OpenSubgroup Y.Q) (kU : t.ker ≤ U) {k : ℕ} {i : Fin k → Fin (r + 1)} {q e} (cs : IsOpenSubgroupCusps S U.toSubgroup i q e) : U.toSubgroup.index * (r + 1) ≤ k := by
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  choose β h1 h2 using fun (c : Fin (r + 1)) (x : Y.Q) => (cs.2 c x).exists
  have := Nat.card_le_card_of_injective (fun z : (Y.Q ⧸ U.toSubgroup) × Fin (r + 1) => β z.2 z.1.out⁻¹) fun ⟨x, c⟩ ⟨x', c'⟩ o => by
    replace o : β c x.out⁻¹ = β c' x'.out⁻¹ := o
    obtain rfl : c = c' := by rw [← h1 c x.out⁻¹, o, h1]
    obtain ⟨v, mv, s, e1⟩ := h2 c x.out⁻¹
    obtain ⟨v', mv', s', e2⟩ := h2 c x'.out⁻¹
    rw [← o] at e2
    refine Prod.ext ?_ rfl
    rw [← x.out_eq', ← x'.out_eq']
    refine QuotientGroup.eq.2 ?_
    rw [e1, ← inv_inv x'.out, e2]
    have : q (β c x.out⁻¹) * S.c c (s * s'⁻¹) * (q (β c x.out⁻¹))⁻¹ ∈ U.toSubgroup := kU (map_conj_cusp_eq_one ct tc _ _ _)
    convert mul_mem (mul_mem mv this) (inv_mem mv') using 1
    simp only [map_mul, map_inv]; group
  simpa [Nat.card_prod, Subgroup.index] using this
include S in
theorem exists_independent_classes_through_retraction (ct : Continuous t) (tt : ∀ y, t (t y) = t y) (cd : Nat.card {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker} = p ^ (γ + 2)) (U : OpenSubgroup Y.Q) (kU : t.ker ≤ U) {g k : ℕ}
    (T : CuspidalExtension.ProPSurfaceGroup p (g + 2) (k + 1) U.toSubgroup) (num : 2 * g + k + 3 = U.toSubgroup.index * (2 * γ + r + 3)) (kk : U.toSubgroup.index * (r + 1) ≤ k + 1) :
    ∃ χ : Fin (g + 2) → U.toSubgroup →* Multiplicative (ZMod p), (∀ j, Continuous (χ j) ∧ ∀ d : U.toSubgroup, t d = 1 → χ j d = 1) ∧ ∀ c : Fin (g + 2) → ZMod p, (∀ x, ∑ j, c j * (χ j x).toAdd = 0) → c = 0 := by
  obtain ⟨m, n, hm, hn, n1⟩ := ker_retraction_eq_normalClosure_range S ct tt cd
  have : Pf Y.Q := {}
  have := profinite_of_isOpen_subgroup_torsion U.toSubgroup U.isOpen
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let _ := Fintype.ofFinite (Y.Q ⧸ U.toSubgroup)
  let σ : Fin (k + 2 * g + 2 + 2) ≃ Fin k ⊕ Fin (g + 2) ⊕ Fin (g + 2) := Fintype.equivOfCardEq (by simp; omega)
  have fe := Fe_cusps_succ_and_surface_generators T σ
  set y := Sum.elim (fun i => T.c i.succ (ofAdd 1)) (Sum.elim T.a T.b) ∘ σ with hy
  have P1 : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
  have u := fun w : Fin (k + 2 * g + 2 + 2) → ZMod p => fe.2 _ P1 fun i => ofAdd (w i)
  choose L l1 l2 using fun w => (u w).exists
  have l3 : ∀ w i, L w (y i) = ofAdd (w i) := fun w i => congrFun (l2 w) i
  have mem : ∀ (x : Y.Q) i, x⁻¹ * n i * x ∈ U.toSubgroup := fun x i => kU (by simp [n1])
  let Λ : (Fin (k + 2 * g + 2 + 2) → ZMod p) →ₗ[ZMod p] (Y.Q ⧸ U.toSubgroup) × Fin m → ZMod p := (AddMonoidHom.mk' (fun w z => (L w ⟨_, mem z.1.out z.2⟩).toAdd) fun w v => funext fun z => by
    rw [(u (w + v)).unique ⟨l1 _, l2 _⟩ (y₂ := L w * L v) ⟨(l1 w).mul (l1 v), funext fun i => by simp [l3]⟩]; rfl).toZModLinearMap p
  obtain ⟨w, li⟩ := exists_linearIndependent_of_le_finrank (show g + 2 ≤ Module.finrank (ZMod p) Λ.ker by
    have a1 := Λ.finrank_range_add_finrank_ker
    have a2 := Λ.range.finrank_le
    have a3 : Fintype.card (Y.Q ⧸ U.toSubgroup) = U.toSubgroup.index := (Nat.card_eq_fintype_card).symm
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, a3] at a1 a2
    have a4 := Nat.mul_le_mul_left U.toSubgroup.index hm
    rw [show U.toSubgroup.index * (2 * γ + r + 3) = 2 * (U.toSubgroup.index * γ) + U.toSubgroup.index * r + 3 * U.toSubgroup.index by ring] at num
    rw [show U.toSubgroup.index * (r + 1) = U.toSubgroup.index * r + U.toSubgroup.index by ring] at kk
    rw [show U.toSubgroup.index * (r + γ + 2) = U.toSubgroup.index * r + U.toSubgroup.index * γ + 2 * U.toSubgroup.index by ring] at a4
    omega)
  refine ⟨fun j => L (w j), fun j => ⟨(l1 _).continuous, fun d o => ?_⟩, fun c o => funext (Fintype.linearIndependent_iff.1 li c (Subtype.ext (funext fun i => ?_)))⟩
  · have cl : IsClosed (((L (w j)).ker.map U.toSubgroup.subtype : Subgroup Y.Q) : Set Y.Q) := (((l1 (w j)).isClosed_fiber 1).isCompact.image continuous_subtype_val).isClosed
    have le : Subgroup.normalClosure (Set.range n) ≤ (L (w j)).ker.map U.toSubgroup.subtype := (Subgroup.closure_le _).2 fun a ha => by
      obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 ha
      obtain ⟨c, rfl⟩ := isConj_iff.1 hc
      obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup c⁻¹
      have z : L (w j) ⟨_, mem (QuotientGroup.mk c⁻¹ : Y.Q ⧸ U.toSubgroup).out i⟩ = 1 := toAdd.injective (congrFun (LinearMap.mem_ker.1 (w j).2) (QuotientGroup.mk c⁻¹, i))
      refine ⟨v * ⟨_, mem (QuotientGroup.mk c⁻¹ : Y.Q ⧸ U.toSubgroup).out i⟩ * v⁻¹, by simp [MonoidHom.mem_ker, z], ?_⟩
      simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, hv]; group
    obtain ⟨d', h1, h2⟩ := Subgroup.topologicalClosure_minimal _ le cl (hn (show d.1 ∈ t.ker from o))
    rwa [← Subtype.ext h2 (a1 := d') (a2 := d)]
  · simpa [l3] using o (y i)
end ProPGrothendieck.CurveTowers.W
