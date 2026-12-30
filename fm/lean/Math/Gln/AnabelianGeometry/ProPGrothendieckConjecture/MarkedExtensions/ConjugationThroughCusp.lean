import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Extension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n j k : ℕ}
def haR {C F : Type} [Group C] [Group F] (c : C →* F) (j : ℕ) : Setoid (Fin j → F) := ⟨fun s t => ∃ z, MulAut.conj (c z) ∘ s = t, fun s => ⟨1, by simp⟩,
  by rintro s _ ⟨z, rfl⟩; exact ⟨z⁻¹, by funext i; simp [mul_assoc]⟩, by rintro s _ _ ⟨z, rfl⟩ ⟨y, rfl⟩; exact ⟨y * z, by funext i; simp⟩⟩
theorem exists_Sa_separating_of_conj_not_mem {C F : Type} [Group C] [TopologicalSpace C] [CompactSpace C] [Group F] [TopologicalSpace F] [Pf F] (c : C →ₜ* F) (A B : Set (Fin j → F)) (a : IsClosed A) (b : IsClosed B)
    (h : ∀ s ∈ A, ∀ z, MulAut.conj (c z) ∘ s ∉ B) : ∃ D, IsClopenSaturated (haR c.toMonoidHom j) D ∧ A ⊆ D ∧ Disjoint B D :=
  SE_holds C _ _ (fun z => MulAut.conj (c z.1) ∘ z.2) A B (continuous_pi fun i => by change Continuous fun z : C × (Fin j → F) => c z.1 * z.2 i * (c z.1)⁻¹; fun_prop)
    (fun _ _ => Iff.rfl) a b (by rintro s u _ v ⟨z, rfl⟩; exact h s u z v)
variable (X : HyperbolicMarkedExtension p g n)
theorem apply_eq_zero_of_index_eq_zero (iz : IZ) (vp : SurfaceGroupAffineActions) (G : Subgroup X.E) {C : Type} [Group C] [TopologicalSpace C] [CompactSpace C] (c : C →ₜ* X.F) (hn : ∀ x ∈ G, ∀ z, ∃ z', KernelConj X.M x (c z) = c z')
    (Z : Set (Fin j → X.F)) (m : LocallyConstant (Fin j → X.F) (ZMod (p ^ k)) → ZMod (p ^ k)) (Q : LocallyConstant (Fin j → X.F) (ZMod (p ^ k)) → Prop) (hQ : ∀ φ, Q φ ↔ IsInvariantVanishingOn (fun z => (MulAut.conj (c z) ∘ ·)) Z φ)
    (add : ∀ φ ψ, Q φ → Q ψ → m (φ + ψ) = m φ + m ψ) (inv : ∀ φ ψ, ∀ x ∈ G, Q φ → (∀ t, ψ t = φ (KernelConj X.M x ∘ t)) → m φ = m ψ) (φ) (h : Q φ)
    (inf : ∀ t, φ t ≠ 0 → ∀ H : Subgroup G, (∀ x ∈ H, ∃ z, MulAut.conj (c z) ∘ KernelConj X.M x ∘ t = t) → H.index = 0) : m φ = 0 := by
  simp only [hQ] at add inv h
  let _ : MulAction G X.F := MulAction.compHom _ ((KernelConj X.M).comp G.subtype)
  have ct : ∀ x, Continuous (KernelConj X.M x) := fun x => continuous_kernelConj_apply _ continuous_const continuous_id
  refine iz p G _ (haR c.toMonoidHom j) {t | φ t ≠ 0} k ⟨⟨⟨{φ | IsInvariantVanishingOn (fun z => (MulAut.conj (c z) ∘ ·)) Z φ}, fun a b => ⟨fun z t => congrArg₂ (· + ·) (a.1 z t) (b.1 z t), fun t u => by
      simp [a.2 t u, b.2 t u]⟩⟩, fun _ _ => rfl, fun _ _ => rfl⟩, fun a => ⟨fun z t => congrArg (-·) (a.1 z t), fun t u => by simp [a.2 t u]⟩⟩ m
    ⟨vp p g n X.F X.M.S G j fun x => ⟨1, _, ct x, fun q => (one_mul _).symm⟩, fun x => continuous_comp_left_tuple _ (ct x), ?_, fun s t r => ?_,
      ⟨(φ.2.isClopen_fiber 0).compl, by rintro s _ ⟨z, rfl⟩ u; exact fun v => u ((h.1 z s).symm.trans v)⟩, inf⟩
    (fun φ a ψ b => add φ ψ a b) (fun φ a D d => ⟨fun z t => ?_, fun t u => ?_⟩) (fun φ a ψ _ x b => inv φ ψ x x.2 a b) φ h fun t u => not_not.1 u
  · rintro x s _ ⟨z, rfl⟩
    obtain ⟨y, e⟩ := hn x x.2 z
    exact ⟨y, (e ▸ aut_comp_conj_comp (KernelConj X.M x) (c z) s :).symm⟩
  · obtain ⟨D, a, b, d⟩ := exists_Sa_separating_of_conj_not_mem c {s} {t} isClosed_singleton isClosed_singleton (by rintro _ rfl z e; exact r ⟨z, e⟩)
    exact ⟨D, a, b rfl, Set.disjoint_singleton_left.1 d⟩
  · by_cases u : t ∈ D
    · rw [φ.indicator_of_mem _ u]; exact (φ.indicator_of_mem _ (d.2 _ _ ⟨z, rfl⟩ u)).trans (a.1 z t)
    · rw [φ.indicator_of_notMem _ u]; exact φ.indicator_of_notMem _ fun v => u (d.2 _ _ ((haR c.toMonoidHom j).symm ⟨z, rfl⟩) v)
  · by_cases v : t ∈ D
    · rw [φ.indicator_of_mem _ v, a.2 t u]
    · rw [φ.indicator_of_notMem _ v]
theorem Cp_of_conj_fixed_by_finite_index {D G : Subgroup X.E} (fc : X.FiniteOrbitTrivialOrCuspidal D) (hG : ((G.map X.M.π.toMonoidHom).comap X.M.π.toMonoidHom).relIndex D ≠ 0) (H : Subgroup G) (hH : H.index ≠ 0) (q : X.F)
    (h : ∀ x ∈ H, ∃ y, MulAut.conj y (KernelConj X.M x q) = q) : IsTrivialOrCuspidal X.M.S q := by
  refine fc q (((H.map G.subtype).map X.M.π.toMonoidHom).comap X.M.π.toMonoidHom) ?_ ?_
  · rw [Subgroup.relIndex_comap] at hG ⊢
    refine Subgroup.relIndex_ne_zero_trans ?_ hG
    rw [← Subgroup.relIndex_comap]
    exact fun c => hH (Nat.eq_zero_of_zero_dvd (c ▸ Subgroup.index_dvd_of_le fun x a => ⟨x, ⟨x, a, rfl⟩, rfl⟩))
  · rintro d ⟨_, ⟨x, a, rfl⟩, e⟩
    obtain ⟨u, hu⟩ := (X.M.ex (d * x⁻¹)).1 (by rw [map_mul, Subgroup.coe_inv, map_inv, mul_inv_eq_one]; exact e.symm)
    obtain ⟨y, hy⟩ := h x a
    refine ⟨u * y⁻¹, fun _ => ?_⟩
    conv_rhs => rw [← hy]
    simp only [MulAut.conj_apply, map_mul, map_inv, hu, j_kernelConj, Subgroup.coe_inv]; group
theorem Fa_character_comp_ker : IsCompactMarkedAutGroup X.M.S (X.χ.comp X.M.π.toMonoidHom) (KernelConj X.M) X.M.π.toMonoidHom.ker :=
  ⟨X.ct.comp X.M.π.continuous, continuous_kernelConj_apply _ continuous_fst continuous_snd, fun x => X.M.mark x _ (j_kernelConj _ x), inferInstance, isClosed_singleton.preimage X.M.π.continuous, le_antisymm
    (by rintro _ ⟨x, a, rfl⟩; obtain ⟨q, rfl⟩ := (X.M.ex x).1 a; exact ⟨q, (kernelConj_j_eq_conj _ q).symm⟩) (by rintro _ ⟨q, rfl⟩; exact ⟨_, Mx_proj_comp_j _ q, kernelConj_j_eq_conj _ q⟩)⟩
theorem fixedClassesBoundOnCusps_of_hypotheses (iz : IZ) (vp : SurfaceGroupAffineActions) (cc : SurfaceGroupCuspidalElements) : FixedClassesBoundOnCusps := by
  intro p _ g n X D j o ⟨_, _, d3, d4⟩ fc ho h i k φ e1 e2
  obtain ⟨c1, c2, -⟩ := cc p g n X.F X.M.S X.hy
  have := (surfaceGroupBasicProperties_holds.2.2.1 p).1
  let G := cuspStabilizer (X.M.S.c i) (X.χ.comp X.M.π.toMonoidHom) (KernelConj X.M) ⊓ D
  have fx : ∀ x ∈ G, ∀ s, KernelConj X.M x (X.M.S.c i s) = X.M.S.c i s := fun x a s => by
    have := a.1 s.toAdd
    erw [d4 x a.2, one_mul] at this; exact this
  have hG : ((G.map X.M.π.toMonoidHom).comap X.M.π.toMonoidHom).relIndex D ≠ 0 := fun c => by
    have := finiteIndex_cuspStabilizer_sup (Fa_character_comp_ker X) (fun x a => (congrArg X.χ a).trans (map_one _)) i
    refine Subgroup.FiniteIndex.index_ne_zero (H := (cuspStabilizer (X.M.S.c i) (X.χ.comp X.M.π.toMonoidHom) (KernelConj X.M) ⊔ X.M.π.toMonoidHom.ker).subgroupOf D)
      (Nat.eq_zero_of_zero_dvd (c ▸ Subgroup.index_dvd_of_le fun x a => ?_))
    obtain ⟨y, u, z, v, e⟩ := Subgroup.mem_sup_of_normal_right.1 a
    obtain ⟨q, rfl⟩ := (X.M.ex z).1 v
    exact ⟨y, ⟨u, eq_mul_inv_of_mul_eq e ▸ D.mul_mem x.2 (D.inv_mem (d3 q))⟩, by rw [← e, map_mul, show X.M.π.toMonoidHom _ = 1 from v, mul_one]⟩
  refine apply_eq_zero_of_index_eq_zero X iz vp G (X.M.S.c i) (fun x a z => ⟨z, fx x a z⟩) ∅ (o _ k) _ (fun _ => Iff.rfl) (fun φ ψ _ _ => (ho.1.1 _).1 k φ ψ) (fun φ ψ x a b e => ?_) φ
    ⟨conj_invariant_of_invariant_generator _ φ e1, fun _ => False.elim⟩ fun t u H v => by_contra fun w => u ?_
  · obtain ⟨o', m, bc⟩ := h x a.2
    have := m (X.M.S.c i (ofAdd 1)) k φ ψ fun t => by simpa using e t
    rw [fx x a] at this
    exact (sub_eq_zero.1 (Kc_of_vanishesOnCuspGroups (vanishesOnCuspGroups_of_Bc bc) i k φ (b.1 _))).trans this
  · choose s hs using fun a => c2 i (ofAdd 1) (t a) (by simp) (c1 _ _ (Cp_of_conj_fixed_by_finite_index X fc hG H w _ fun x b => (v x b).elim fun z e => ⟨_, congrFun e a⟩) (.inr ⟨i, _, .refl _⟩)
      (Cp_of_conj_fixed_by_finite_index X fc hG H w _ fun x b => (v x b).elim fun z e => ⟨X.M.S.c i z, by
        have : MulAut.conj (X.M.S.c i z) (X.M.S.c i (ofAdd 1)) = X.M.S.c i (ofAdd 1) := mul_inv_eq_iff_eq_mul.2 ((Commute.all z _).map _)
        simp only [map_mul, map_inv, fx x x.2, this, show MulAut.conj _ (KernelConj X.M x (t a)) = t a from congrFun e a]⟩))
    rw [show t = X.M.S.c i ∘ s from funext hs, e2]
theorem ho_of (iz : IZ) (vp : SurfaceGroupAffineActions) (cc : SurfaceGroupCuspidalElements) : FixedClassCoboundaryStatement := by
  intro p _ g n X D j o ⟨_, _, _, d4⟩ fc ho h hk
  obtain ⟨c1, c2, -⟩ := cc p g n X.F X.M.S X.hy
  obtain ⟨μ, h1, h2⟩ := movingCuspExistence_OB_holds p g n X.F X.M.S j X.hy
  refine h2 o ho hk fun V => ?_
  obtain ⟨U, u1, u2, u3, u4⟩ := hi_u (Fa_character_comp_ker X) V
  have hG : ((D.map X.M.π.toMonoidHom).comap X.M.π.toMonoidHom).relIndex D ≠ 0 := by rw [Subgroup.relIndex_eq_one.2 (Subgroup.le_comap_map _ _)]; simp
  refine ⟨U, u1, u2, u3, fun k φ e => apply_eq_zero_of_index_eq_zero X iz vp D (.id _) (fun x _ z => ⟨_, rfl⟩) _ (μ U o k) _ (fun _ => Iff.rfl) (((h1 U u2 u3).1 o ho hk).1 k) (fun φ ψ x a b f => ?_) φ e
    fun t u H v => by_contra fun w => u (e.2 t ?_)⟩
  · obtain ⟨o', m, bc⟩ := h x a
    obtain ⟨⟨l, z, ξ, a1, a2⟩, a3⟩ := (h1 U u2 u3).2 k φ b
    rw [← a3 _ 1 o o' ψ (continuous_action_apply₂ (Fa_character_comp_ker X) x) (d4 x a ▸ X.M.mark x _ (j_kernelConj _ x)) (u4 x) ho hk m fun t => by simpa using f t, a2, a2, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact Bc_sum_eq_zero_of_cycle bc z ξ a1
  · have k1 : ∀ a, IsTrivialOrCuspidal X.M.S (t a) := fun a => Cp_of_conj_fixed_by_finite_index X fc hG H w _ fun x b => (v x b).elim fun z e => ⟨_, congrFun e a⟩
    by_cases t1 : ∀ a, t a = 1
    · exact .inl fun a => t1 a ▸ U.one_mem
    obtain ⟨a, ha⟩ := not_forall.1 t1
    obtain ⟨i, s, r⟩ := (k1 a).resolve_left ha
    obtain ⟨y, r⟩ := isConj_iff.1 r
    refine .inr ⟨i, y, fun b => (c2 i s (y⁻¹ * t b * y⁻¹⁻¹) (by rintro rfl; exact ha (by simp [← r])) ?_).imp fun _ e => by rw [← e]; group⟩
    have := (c1 _ _ (k1 b) (k1 a) (Cp_of_conj_fixed_by_finite_index X fc hG H w _ fun x c => (v x c).elim fun z e => ⟨z, by
      simp only [map_mul, map_inv, show ∀ a, MulAut.conj z (KernelConj X.M x (t a)) = t a from congrFun e]⟩)).conj y⁻¹
    rwa [← r, show y⁻¹ * (y * X.M.S.c i s * y⁻¹) * y⁻¹⁻¹ = X.M.S.c i s by group] at this
theorem sumOfResidues_of_hypothesis (cc : SurfaceGroupCuspidalElements) : HR := by
  intro p hp g n F _ _ _ S j o hy ho ka i k φ e
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have := (surfaceGroupBasicProperties_holds.2.2.1 p).1
  refine functional_eq_zero_of_sub_const (ho.2 _) φ ?_
  have e1 : (φ - LocallyConstant.const _ (φ 1) :) 1 = 0 := sub_self (φ 1)
  have e : ∀ t, (φ - LocallyConstant.const _ (φ 1) :) (MulAut.conj (S.c i (ofAdd 1)) ∘ t) = (φ - LocallyConstant.const _ (φ 1) :) t := fun t => congrArg (· - φ 1) (e t)
  generalize φ - LocallyConstant.const _ (φ 1) = φ at e e1
  let I (l : Fin n) : Set (Fin j → F) := Set.range fun s => S.c l ∘ s
  have cl : ∀ l, IsClosed (I l) := fun l => (isCompact_range (continuous_pi fun a => (S.c l).continuous.comp (continuous_apply a))).isClosed
  choose! D d1 d2 d3 using fun (v : ZMod (p ^ k)) (h : v ≠ 0) => exists_Sa_separating_of_conj_not_mem (.id F) (I i ∩ φ ⁻¹' {v}) (⋃ l, I l ∩ {t | l = i → φ t ≠ v}) ((cl i).inter (φ.2.isClosed_fiber v))
    (isClosed_iUnion_of_finite fun l => (cl l).inter ⟨φ.2 {r | l = i → r ≠ v}ᶜ⟩) (by
      rintro _ ⟨⟨s, rfl⟩, u⟩ z w
      obtain ⟨l, ⟨s', w1⟩, w2⟩ := Set.mem_iUnion.1 w
      obtain ⟨a, ha⟩ : ∃ a, s a ≠ 1 := by
        by_contra! c
        exact h (u.symm.trans ((congrArg φ (funext fun a => by simp [c])).trans e1))
      obtain ⟨rfl, -, r, rfl⟩ := (cc p g n F S hy).2.2.1 _ _ _ _ z ha (congrFun w1 a).symm
      exact w2 rfl ((conj_invariant_of_invariant_generator _ φ e r _).trans u))
  let ψ : LocallyConstant (Fin j → F) (ZMod (p ^ k)) := ∑ v : {v : ZMod (p ^ k) // v ≠ 0}, (LocallyConstant.const _ v.1).indicator (d1 v v.2).1
  have pv : ∀ t, ψ t = ∑ v : {v : ZMod (p ^ k) // v ≠ 0}, if t ∈ D v then v.1 else 0 := fun t =>
    (map_sum (LocallyConstant.evalAddMonoidHom (Y := ZMod (p ^ k)) t) _ _).trans (Finset.sum_congr rfl fun v _ => LocallyConstant.indicator_apply_eq_if (LocallyConstant.const _ v.1) t (d1 v v.2).1)
  have inv : ∀ y t, ψ (MulAut.conj y ∘ t) = ψ t := fun y t => by
    rw [pv, pv]
    exact Finset.sum_congr rfl fun v _ => if_congr ⟨(d1 v v.2).2 _ _ ((haR _ j).symm ⟨y, rfl⟩), (d1 v v.2).2 _ _ ⟨y, rfl⟩⟩ rfl rfl
  have no : ∀ l s v, v ≠ 0 → (l = i → φ (S.c l ∘ s) ≠ v) → S.c l ∘ s ∉ D v := fun l s v h u => Set.disjoint_left.1 (d3 v h) (Set.mem_iUnion.2 ⟨l, ⟨s, rfl⟩, u⟩)
  have h1 := ka i k (φ - ψ) (fun t => congrArg₂ (· - ·) (e t) (inv _ t)) fun s => sub_eq_zero.2 (by
    rw [pv]
    by_cases z : φ (S.c i ∘ s) = 0
    · exact z.trans (Finset.sum_eq_zero fun v _ => if_neg (no i s v.1 v.2 fun _ c => v.2 (c.symm.trans z))).symm
    · rw [Fintype.sum_eq_single (⟨_, z⟩ : {v : ZMod (p ^ k) // v ≠ 0}) fun v u => if_neg (no i s v.1 v.2 fun _ c => u (Subtype.ext c.symm))]
      exact (if_pos (d2 _ z ⟨⟨s, rfl⟩, rfl⟩)).symm)
  let l : F →* Multiplicative (ZMod (p ^ k)) := MonoidHom.mk' (fun x => ofAdd (o x k ψ)) fun x y => ho.1.2.2 x y k ψ ψ fun t => by simp [inv]
  have h2 := congrArg l S.one
  simp only [CuspidalExtension.rel, map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn, Function.comp_def, map_inv, mul_inv_cancel_comm, mul_inv_cancel, Finset.prod_const_one, one_mul, map_one] at h2
  rw [Finset.prod_eq_single i (fun b _ u => ka b k ψ (inv _) fun s => (pv _).trans (Finset.sum_eq_zero fun v _ => if_neg (no b s v.1 v.2 fun c => (u c).elim))) (by simp)] at h2
  rw [Mz_map_sub (ho.1.1 _)] at h1
  exact (sub_eq_zero.1 h1).trans h2
end ProPGrothendieck.MarkedExtensions₂
