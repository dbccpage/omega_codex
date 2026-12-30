import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open Topology
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem eq_one_of_forall_characteristic_mem {y : Y.Q} (h : ∀ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O → y ∈ O) : y = 1 := by_contra fun n => (exists_Cr_subset_of_isOpen Y isOpen_compl_singleton (Ne.symm n)).elim fun O o => o.2 (h O o.1) rfl
theorem exists_monoidHom_ultrafilter_limit (𝒰 : Ultrafilter ℕ) (g : ℕ → MulAut Y.Q) (c : ∀ b, Continuous (g b)) : ∃ f : Y.Q →* Y.Q, (∀ y, Tendsto (g · y) 𝒰 (𝓝 (f y))) ∧ ∀ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O → ∀ᶠ b in 𝒰, ∀ y, (g b y)⁻¹ * f y ∈ O := by
  choose f _ hf using fun y => isCompact_univ.ultrafilter_le_nhds (𝒰.map (g · y)) (by simp)
  replace hf : ∀ y, Tendsto (g · y) 𝒰 (𝓝 (f y)) := hf
  have m : ∀ y z, f (y * z) = f y * f z := fun y z => tendsto_nhds_unique (hf _) (by simpa using (hf y).mul (hf z))
  refine ⟨.mk' f m, hf, fun O o => ?_⟩
  have := O.quotient_finite_of_isOpen o.1
  filter_upwards [eventually_all.2 fun q : Y.Q ⧸ O => ((hf q.out).inv.mul_const (f q.out)).eventually (o.1.mem_nhds (by simp))] with b h y
  obtain ⟨z, e⟩ := QuotientGroup.mk_out_eq_mul O y
  have := h y
  rw [e, m, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc _ (f y)] at this
  exact (O.mul_mem_cancel_right ((O.isClosed_of_isOpen o.1).mem_of_tendsto (hf z) (.of_forall fun b => o.2 _ (c b) _ z.2))).1 ((O.mul_mem_cancel_left (O.inv_mem (o.2 _ (c b) _ z.2))).1 this)
theorem exists_hasMultiplier_limit (𝒰 : Ultrafilter ℕ) (g : ℕ → MulAut Y.Q) {q} (c : ∀ b, HasMultiplier₂ (g b) q) : ∃ k, HasMultiplier₂ k q ∧ ∀ (n : ℕ) y, Tendsto (fun b => (g b ^ n) y) 𝒰 (𝓝 ((k ^ n) y)) := by
  obtain ⟨f, a, b⟩ := exists_monoidHom_ultrafilter_limit 𝒰 g fun b => (c b).1
  obtain ⟨f', -, b'⟩ := exists_monoidHom_ultrafilter_limit 𝒰 (g ·)⁻¹ fun b => continuous_inv_mulAut_of_t2 (c b).1
  let k : MulAut Y.Q := ⟨⟨f, f', fun y => (inv_mul_eq_one.1 (eq_one_of_forall_characteristic_mem fun O o => ((b O o).and (b' O o)).exists.elim fun i h => by
    simpa [mul_assoc] using O.mul_mem (o.2 _ (continuous_inv_mulAut_of_t2 (c i).1) _ (h.1 y)) (h.2 (f y)))).symm, fun y => (inv_mul_eq_one.1 (eq_one_of_forall_characteristic_mem fun O o => ((b O o).and (b' O o)).exists.elim fun i h => by
    simpa [mul_assoc] using O.mul_mem (o.2 _ (c i).1 _ (h.2 y)) (h.1 (f' y)))).symm⟩, f.map_mul⟩
  have nb : ∀ y, ∀ W ∈ 𝓝 y, ∃ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O ∧ ∀ z, z⁻¹ * y ∈ O → z ∈ W := fun y W h => by
    obtain ⟨V, v, o, m⟩ := mem_nhds_iff.1 h
    exact (exists_Cr_subset_of_isOpen Y (o.preimage (f := fun z => y * z⁻¹) (by fun_prop)) (by simpa)).imp fun O => And.imp_right fun w z e => v (by simpa using w e)
  refine ⟨k, ⟨continuous_of_continuousAt_one f fun W h => (nb _ W h).elim fun O o => mem_map.2 <| mem_of_superset (o.1.1.mem_nhds O.one_mem) fun y m => (b O o.1).exists.elim fun i e => o.2 _ (by
    simpa using O.mul_mem (o.1.2 _ (c i).1 _ m) (e y)), fun l m u v => tendsto_nhds_unique ?_ (tendsto_const_nhds.congr (l₁ := 𝒰) fun i => ((c i).2 l m u v).symm)⟩, fun n y W h => (nb _ W h).elim fun O o => (b O o.1).mono fun i e => o.2 _ ?_⟩
  · have t := fun (l : Y.Q →* Multiplicative ℤ_[p]) (u : Continuous l) y => ((continuous_toAdd.comp u).tendsto _).comp (a y)
    exact tendsto_finsetSum _ fun j _ => ((t l u _).mul (t m v _)).sub ((t l u _).mul (t m v _))
  · exact n.rec (by simp) fun n w => by simpa [pow_succ', mul_assoc] using O.mul_mem (o.1.2 _ (c i).1 _ w) (show (g i ((k ^ n) y))⁻¹ * k ((k ^ n) y) ∈ O from e _)
theorem form_mul_pow_eq_form_pow {O : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup O) {x o} (m : o ∈ O) (h : ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom (Subgroup.zpowers x ⊔ O) l → l o = 0) {n : ℕ} (e : x ^ n ∈ O) {l : Y.Q → ℤ_[p]} (u : IsZeroExtendedHom O l) : l ((x * o) ^ n) = l (x ^ n) := by
  classical
  have := normal_of_Cr c
  let g := ∑ i ∈ Finset.range n, l ∘ ⇑(conj x ^ (i + 1))
  have hg : IsZeroExtendedHom O g := Ho_of_mem_span (sum_mem fun i _ => Submodule.subset_span (isForm_comp_of_isOpenInvariant u (continuous_coe_pow (hasMultiplier_conj_one x).1 _) ((Ke_of_Cr c (hasMultiplier_conj_one x).1).pow _)))
  have i1 : g ∘ conj x = g := add_right_cancel (b := l ∘ ⇑(conj x ^ (0 + 1))) (by
    rw [show g ∘ conj x = ∑ i ∈ Finset.range n, l ∘ ⇑(conj x ^ (i + 1 + 1)) from _root_.funext fun y => by simp [g, pow_succ _ (_ + 1)], ← Finset.sum_range_succ' fun i => l ∘ ⇑(conj x ^ (i + 1)), Finset.sum_range_succ, pow_succ, ← map_pow]
    exact congrArg (_ + · ∘ _) (form_comp_conj u e))
  have i2 : ∀ (j : ℤ) y, g (x ^ j * y * (x ^ j)⁻¹) = g y := fun j => by
    have w : ∀ (j : ℕ) y, g (x ^ j * y * (x ^ j)⁻¹) = g y := fun j => by have := comp_pow_eq_of_comp_eq i1 j; rw [← map_pow] at this; exact congrFun this
    obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
    exacts [by simpa using w j, fun y => by rw [← w j]; simp [mul_assoc]]
  obtain ⟨φ, w⟩ := exists_monoidHom_eq_form hg
  have ex : ∀ y ∈ Subgroup.zpowers x ⊔ O, ∃ j : ℤ, ∃ z ∈ O, x ^ j * z = y := fun y m => by
    obtain ⟨_, ⟨j, rfl⟩, z⟩ := Subgroup.mem_sup_of_normal_right.1 m
    exact ⟨j, z⟩
  choose! j z z1 z2 using ex
  let L := fun y => if y ∈ Subgroup.zpowers x ⊔ O then j y * g (x ^ n) + n * g (z y) else 0
  have sp : ∀ (i : ℤ), ∀ v ∈ O, L (x ^ i * v) = i * g (x ^ n) + n * g v := fun i v a => by
    have b := Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers x i) a
    have d : z (x ^ i * v) = x ^ (i - j (x ^ i * v)) * v := by rw [sub_eq_neg_add, zpow_add, mul_assoc, zpow_neg, eq_inv_mul_iff_mul_eq, z2 _ b]
    have f := (O.mul_mem_cancel_right a).1 (d ▸ z1 _ b)
    have := congrArg (fun y => (φ y).toAdd) (show (⟨_, f⟩ : O) ^ n = ⟨_, e⟩ ^ (i - j (x ^ i * v)) from Subtype.ext (by simp only [SubgroupClass.coe_zpow, ← zpow_natCast, zpow_comm]))
    simp only [map_pow, map_zpow, toAdd_pow, toAdd_zpow, ← w, nsmul_eq_mul, zsmul_eq_mul, Int.cast_sub] at this
    rw [show L _ = _ from if_pos b, d, hg.2.2 _ f v a]; linear_combination this
  have ad : ∀ y ∈ Subgroup.zpowers x ⊔ O, ∀ v ∈ Subgroup.zpowers x ⊔ O, L (y * v) = L y + L v := fun y a v b => by
    have d := this.conj_mem _ (z1 y a) (x ^ (-j v))
    rw [← z2 y a, ← z2 v b, show x ^ j y * z y * (x ^ j v * z v) = x ^ (j y + j v) * (x ^ (-j v) * z y * (x ^ (-j v))⁻¹ * z v) by group, sp _ _ (O.mul_mem d (z1 v b)), sp _ _ (z1 y a), sp _ _ (z1 v b), hg.2.2 _ d _ (z1 v b), i2]
    push_cast; ring
  have s0 : ∀ v ∈ O, L v = n * g v := fun v a => by simpa using sp 0 v a
  have := (s0 o m).symm.trans (h L ⟨continuous_iff_continuousAt.2 fun y => (em (y ∈ Subgroup.zpowers x ⊔ O)).elim (fun a => ContinuousAt.congr (f := fun v => L y + n * g (y⁻¹ * v)) (by have := hg.1; fun_prop)
    (mem_of_superset ((c.1.preimage (continuous_const_mul y⁻¹)).mem_nhds (by simp)) fun v b => show L y + n * g (y⁻¹ * v) = L v by rw [← s0 (y⁻¹ * v) b, ← ad y a (y⁻¹ * v) (Subgroup.mem_sup_right b), mul_inv_cancel_left]))
    fun a => continuousAt_const.congr (mem_of_superset ((Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right c.1)).isOpen_compl.mem_nhds a) fun v b => (if_neg b).symm), fun y a => if_neg a, ad⟩)
  have r : ∀ i : ℕ, (x * o) ^ i * (x ^ i)⁻¹ ∈ O ∧ l ((x * o) ^ i * (x ^ i)⁻¹) = (∑ i ∈ Finset.range i, l ∘ ⇑(conj x ^ (i + 1))) o := fun i => i.rec (by simpa using u.2.2 1 O.one_mem 1 O.one_mem) fun i r => by
    have b := c.2 _ (continuous_coe_pow (hasMultiplier_conj_one x).1 (i + 1)) o m
    rw [show (x * o) ^ i.succ * (x ^ i.succ)⁻¹ = (x * o) ^ i * (x ^ i)⁻¹ * (conj x ^ (i + 1)) o by rw [← map_pow, MulAut.conj_apply, pow_succ (x * o)]; nth_rw 2 [pow_succ x]; simp only [mul_assoc, inv_mul_cancel_left], u.2.2 _ r.1 _ b, r.2, Finset.sum_range_succ]
    exact ⟨O.mul_mem r.1 b, rfl⟩
  rcases mul_eq_zero.1 this with a | a
  · simp [Nat.cast_eq_zero.1 a]
  rw [← inv_mul_cancel_right ((x * o) ^ n) (x ^ n), u.2.2 _ (r n).1 _ e, (r n).2.trans a, zero_add]
theorem isOfFinOrder_multiplier_of_fixes_class (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (wl : CuspidalExtension.LF) {k : MulAut Y.Q} {q x} (hk : HasMultiplier₂ k q) {O₀ : Subgroup Y.Q} (c₀ : IsOpenCharacteristicSubgroup O₀) {f : Y.Q → ℤ_[p]} (hf : IsZeroExtendedHom (Subgroup.zpowers x ⊔ O₀) f) (u : IsUnit (f x))
    (h : ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom (Subgroup.zpowers x ⊔ O) l → (∀ y, y⁻¹ * (k ^ (n : ℕ)) y ∈ O) ∧ l ((k ^ n) x) = l x) : IsOfFinOrder q := by
  have : (In Y).Normal := ⟨by rintro _ ⟨y, rfl⟩ k; exact ⟨k y, MulEquiv.ext fun z => by simp⟩⟩
  have xU : ∀ O, x ∈ Subgroup.zpowers x ⊔ O := fun _ => Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  obtain ⟨φ, w⟩ := exists_monoidHom_eq_form hf
  have x1 : x ≠ 1 := fun e => u.ne_zero ((congrArg f e).trans ((w 1).trans (by simp)))
  let C : Subgroup (MulAut Y.Q) := ⟨⟨⟨{g | Continuous g}, fun a b => a.comp b⟩, continuous_id⟩, continuous_inv_mulAut_of_t2⟩
  have ct : In Y ⊔ Subgroup.zpowers k ≤ C := sup_le (by rintro _ ⟨y, rfl⟩; exact (hasMultiplier_conj_one y).1) (Subgroup.zpowers_le.2 hk.1)
  have kP : k ∈ In Y ⊔ Subgroup.zpowers k := Subgroup.mem_sup_right (Subgroup.mem_zpowers k)
  have z0 : ∀ V : Subgroup Y.Q, IsZeroExtendedHom V (0 : Y.Q → ℤ_[p]) := fun _ => Ho_of_mem_span (zero_mem _)
  let S : Subgroup Y.Q → Y.Q → Subgroup (MulAut Y.Q) := fun V v => ⟨⟨⟨{g | Continuous g ∧ (IsOpen (V : Set Y.Q) → IsOpenInvariant g V ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom V l → l (g v) = l v)},
    fun a b => ⟨a.1.comp b.1, fun o => ⟨(a.2 o).1.mul (b.2 o).1, fun l e => ((b.2 o).2 _ (isForm_comp_of_isOpenInvariant e a.1 (a.2 o).1)).trans ((a.2 o).2 l e)⟩⟩⟩, continuous_id, fun o => ⟨⟨o, fun _ => .rfl⟩, fun _ _ => rfl⟩⟩,
    fun a => ⟨continuous_inv_mulAut_of_t2 a.1, fun o => ⟨(a.2 o).1.inv, fun l e => by simpa using ((a.2 o).2 _ (isForm_comp_of_isOpenInvariant e (continuous_inv_mulAut_of_t2 a.1) (a.2 o).1.inv)).symm⟩⟩⟩
  have cS : ∀ V v, ∀ y ∈ V, conj y ∈ S V v := fun V v y m => ⟨(hasMultiplier_conj_one y).1, fun o => ⟨IsNormalIn.ke ⟨le_rfl, V.le_normalizer⟩ o m, fun l e => congrFun (form_comp_conj e m) v⟩⟩
  obtain ⟨N, hN⟩ := fn p Y.Q Y.g Y.a Y.b _ Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨y, rfl⟩; simpa [HasMultiplier₂] using hasMultiplier_conj_one y) _ le_sup_left ct x ⟨x1, fun O n c e => by
    obtain ⟨m, m0, hm⟩ := h O c
    have o := (hm 0 (z0 _)).1 x
    have : k ^ m ∈ S O (x ^ n) := ⟨continuous_coe_pow hk.1 m, fun _ => ⟨Ke_of_Cr c (continuous_coe_pow hk.1 m), fun l a => by
      rw [map_pow, ← mul_inv_cancel_left x ((k ^ m) x)]
      exact form_mul_pow_eq_form_pow c o (fun l b => add_eq_left.1 ((b.2.2 x (xU O) _ (Subgroup.mem_sup_right o)).symm.trans ((congrArg l (mul_inv_cancel_left _ _)).trans (hm l b).2))) e a⟩⟩
    refine ⟨S O (x ^ n) ⊓ _, inf_le_right, ?_, fun g a => ⟨(a.1.2 c.1).1.2, fun l m b d => by rw [(a.1.2 c.1).2 l b, (a.1.2 c.1).2 m d]⟩⟩
    have := O.quotient_finite_of_isOpen c.1
    rw [Subgroup.inf_relIndex_right]
    refine @Subgroup.index_ne_zero_of_finite _ _ _ (.of_surjective (fun a : (Y.Q ⧸ O) × Set.Ico (0 : ℤ) m => QuotientGroup.mk ⟨conj a.1.out * k ^ a.2.1, Subgroup.mul_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩⟩) (QuotientGroup.mk_surjective.forall.2 fun ⟨g, a⟩ => ?_))
    obtain ⟨_, ⟨y, rfl⟩, _, ⟨i, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 a
    refine ⟨⟨y, i % m, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, QuotientGroup.eq.2 ?_⟩
    convert (S O _).mul_mem (cS O _ _ (c.2 _ (ct (inv_mem (zpow_mem kP (i % m)))) _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (y : Y.Q ⧸ O))))) (zpow_mem ‹k ^ m ∈ _› (i / m)) using 0
    refine iff_of_eq (congrArg (· ∈ S O (x ^ n)) (show (conj (y : Y.Q ⧸ O).out * k ^ (i % m))⁻¹ * (conj y * k ^ i) = _ from ?_))
    rw [← zpow_natCast, ← zpow_mul, eq_sub_of_add_eq (Int.mul_ediv_add_emod i m), sub_eq_neg_add, zpow_add, zpow_neg]
    exact MulEquiv.ext fun _ => by simp [mul_assoc]⟩
  obtain ⟨O, c, le⟩ := exists_Cr_subset_of_isOpen Y N.isOpen N.one_mem
  obtain ⟨m, m0, hm⟩ := h O₀ c₀
  have tv := (hm 0 (z0 _)).1
  have := normal_of_Cr c
  have := normal_of_Cr c₀
  obtain ⟨j, j0, hj, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr c (continuous_coe_pow hk.1 m))
  obtain ⟨y, hy⟩ := hN _ (pow_mem (pow_mem kP m) j) fun v => by simpa using N.inv_mem (le (hj v))
  have oU := Subgroup.isOpen_mono (le_sup_right (a := Subgroup.zpowers x)) c₀.1
  have s1 : (k ^ m) ^ j ∈ S _ x := pow_mem (⟨continuous_coe_pow hk.1 m, fun o => ⟨⟨o, fun v => by rw [← mul_inv_cancel_left v ((k ^ m) v), Subgroup.mul_mem_cancel_right _ (Subgroup.mem_sup_right (tv v))]⟩, fun l a => (hm l a).2⟩⟩ : k ^ m ∈ S _ x) j
  have s2 := congrFun (comp_pow_eq_of_comp_eq (l := QuotientGroup.mk) (_root_.funext fun y => (QuotientGroup.eq.2 (tv y)).symm) j)
  have h1 := multiplier_Hm_mul (hasMultiplier_conj_one y⁻¹) (hasMultiplier_pow (hasMultiplier_pow hk m) j)
  generalize (k ^ m) ^ j = g at *
  have cl : ∀ g : MulAut Y.Q, Continuous g → ∀ v, g v ∈ (Subgroup.zpowers x).topologicalClosure → ∀ z ∈ (Subgroup.zpowers v).topologicalClosure, g z ∈ (Subgroup.zpowers x).topologicalClosure := fun g a v b =>
    Subgroup.topologicalClosure_minimal _ (t := Subgroup.comap g.toMonoidHom (Subgroup.zpowers x).topologicalClosure) (Subgroup.zpowers_le.2 b) ((Subgroup.isClosed_topologicalClosure _).preimage a)
  have xc := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)
  have r : ∀ i : ℕ, ((conj y⁻¹ * g) ^ i) x ∈ (Subgroup.zpowers x).topologicalClosure ∧ ∃ z : Y.Q, (z : Y.Q ⧸ O₀) = (y⁻¹ : Y.Q) ^ i ∧ (conj y⁻¹ * g) ^ i = conj z * g ^ i := fun i => i.rec ⟨xc, 1, by simp⟩ fun i ⟨a, z, b, d⟩ => by
    rw [pow_succ', pow_succ', pow_succ', ← b]
    exact ⟨cl _ h1.1 x (cl _ (hasMultiplier_conj_one y⁻¹).1 _ (by simpa [mul_assoc] using xc) _ hy) _ a, y⁻¹ * g z, congrArg (((y⁻¹ : Y.Q) : Y.Q ⧸ O₀) * ·) (s2 z), by rw [d]; exact MulEquiv.ext fun _ => by simp [mul_assoc]⟩
  have := O₀.quotient_finite_of_isOpen c₀.1
  obtain ⟨a, z, b, d⟩ := r O₀.index
  have s3 := (d ▸ (S _ x).mul_mem (cS _ x z (Subgroup.mem_sup_right ((QuotientGroup.eq_one_iff z).1 (b.trans pow_card_eq_one')))) (pow_mem s1 _) :).2 oU
  have h2 := hasMultiplier_pow h1 O₀.index
  generalize (conj y⁻¹ * g) ^ O₀.index = σ at *
  have : MeasureValuedCocycles.Pf Y.Q := {}
  refine (((one_mul (_ : ℤ_[p]ˣ) ▸ (wl p Y.g 0 Y.Q ⟨Y.a, Y.b, nofun, Y.pro, by simpa [CuspidalExtension.rel, rel] using Y.sf.2.1, fun D _ _ e u v w o => by
    simpa [funext_iff] using Y.sf.2.2 D e u v (by simpa [CuspidalExtension.rel, rel] using o)⟩ ⟨σ, h2.1, continuous_inv_mulAut_of_t2 h2.1⟩ _ x (by have := Y.sf.1; omega) ⟨nofun, fun l m _ _ => h2.2 l.toMonoidHom m.toMonoidHom l.2 m.2⟩ x1
      (inv_mul_eq_one.1 (eq_one_of_forall_characteristic_mem fun V o => ?_))).of_pow O₀.index_ne_zero_of_finite :).of_pow j0).of_pow m0)
  have := normal_of_Cr o
  obtain ⟨e, t⟩ := proP_surfaceGroup Y V o.1 ‹_›
  obtain ⟨_, ⟨a1, a2⟩, i, rfl⟩ := mem_closure_iff.1 a _ ((o.1.preimage (continuous_const_mul (σ x)⁻¹)).inter (isOpen_lt (hf.1.sub continuous_const).norm continuous_const)) ⟨by simp, show ‖f (σ x) - f x‖ < (p : ℝ) ^ (-(e : ℤ)) by
    rw [s3.2 f hf, sub_self, norm_zero]; exact zpow_pos (Nat.cast_pos.2 hp.1.pos) _⟩
  have : f (x ^ i) - f x = (i - 1 : ℤ) * f x := by rw [show f (x ^ i) = _ from w (⟨x, xU _⟩ ^ i), map_zpow, toAdd_zpow, ← w]; push_cast; ring
  obtain ⟨v, y⟩ := PadicInt.norm_int_le_pow_iff_dvd.1 (by simpa only [this, norm_mul, PadicInt.isUnit_iff.1 u, mul_one] using (le_of_lt a2 : ‖f (x ^ i) - f x‖ ≤ _))
  have := V.mul_mem a1 (V.inv_mem (V.zpow_mem (V.pow_index_mem x) v))
  rwa [t, ← zpow_natCast, ← zpow_mul, Nat.cast_pow, ← y, show (σ x)⁻¹ * x ^ i * (x ^ (i - 1))⁻¹ = (σ x)⁻¹ * x by group] at this
end ProPGrothendieck.SO.C
