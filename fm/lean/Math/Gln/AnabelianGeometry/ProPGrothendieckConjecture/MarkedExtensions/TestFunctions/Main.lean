import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements
import Mathlib.Topology.Instances.ZMod

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Pointwise
section
variable {p : ℕ} [Fact p.Prime] {F G N : Type} [Group F] [TopologicalSpace F] [Group G] [CommGroup N] [TopologicalSpace N] {j : ℕ}
def centredSliceTestFunction {C : Set (Fin (j + 1) → F)} (h : IsClopen C) {k : ℕ} (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) : LocallyConstant (Fin j → F) (ZMod (p ^ k)) :=
  (φ - LocallyConstant.const _ (φ 1)).indicator (h.preimage (f := fun t : Fin j → F => (Fin.cons 1 t : Fin (j + 1) → F)) (by fun_prop))
omit [Fact p.Prime] in
open Classical in
theorem cut_locallyConstant_apply {C : Set (Fin (j + 1) → F)} (h : IsClopen C) {k : ℕ} (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) (t) :
    centredSliceTestFunction h φ t = if (Fin.cons 1 t : Fin (j + 1) → F) ∈ C then φ t - φ 1 else 0 := by
  split_ifs with e
  · exact LocallyConstant.indicator_of_mem _ _ e
  · exact LocallyConstant.indicator_of_notMem _ _ e
omit [Fact p.Prime] in
theorem Nj_comp_cut {C : Set (Fin (j + 1) → F)} (h : IsClopen C) (h1 : ∀ (σ : Equiv.Perm (Fin (j + 1))) t, t ∘ σ ∈ C ↔ t ∈ C) (h2 : ∀ (x : F) t, x • t ∈ C ↔ t ∈ C)
    {m : TestFunctionFunctional p (Fin j → F)} (hm : IsAutomorphismLeadingTerm m) : IsAutomorphismLeadingTerm (fun k φ => m k (centredSliceTestFunction h φ) : TestFunctionFunctional p (Fin j → F)) := by
  classical
  refine ⟨⟨⟨fun k φ ψ => ?_, fun k k' θ φ ψ e => hm.1.1.2 k k' θ _ _ fun t => ?_⟩, fun k r => ?_⟩, fun a a1 a2 k φ ψ e => hm.2.1 a a1 a2 k (centredSliceTestFunction h φ) _ fun t => ?_,
    fun k φ ψ e1 e2 => hm.2.2 k (φ.indicator h) _ (fun x t => ?_) fun t => ?_⟩
  · refine Eq.trans (congrArg (m k) ?_) (hm.1.1.1 k _ _)
    ext t; simp only [cut_locallyConstant_apply, LocallyConstant.add_apply]; split_ifs <;> abel
  · simp only [cut_locallyConstant_apply, e]; split_ifs <;> simp
  · refine Eq.trans (congrArg (m k) ?_) (hm.1.2 k 0)
    ext t; simp [cut_locallyConstant_apply]
  · have : ∀ π : Equiv.Perm (Fin j), (Fin.cons 1 (t ∘ π) : Fin (j + 1) → F) ∈ C ↔ (Fin.cons 1 t : Fin (j + 1) → F) ∈ C := fun π => by
      rw [← h1 (Equiv.Perm.decomposeFin.symm (0, π)) (Fin.cons 1 t)]
      refine iff_of_eq (congrArg (· ∈ C) (funext fun i => ?_))
      cases i using Fin.cases <;> simp
    simp only [cut_locallyConstant_apply, e, this]
    split_ifs
    · rw [Finset.sum_sub_distrib]; rfl
    · simp
  · simp only [LocallyConstant.indicator_apply_eq_if, h2, e1]
  · have : (Fin.snoc t 1 : Fin (j + 1) → F) ∈ C ↔ (Fin.cons 1 t : Fin (j + 1) → F) ∈ C := by
      rw [Fin.snoc_eq_cons_rotate]; exact h1 (finRotate _) _
    have e3 : ψ 1 = 0 := by
      rw [e2, sub_eq_zero]; congr 1; funext i
      rw [show (Fin.cons 1 1 : Fin (j + 1) → F) i = 1 by cases i using Fin.cases <;> simp]
      cases i using Fin.lastCases <;> simp
    simp only [cut_locallyConstant_apply, LocallyConstant.indicator_apply_eq_if, this, e3, e2 t]
    split_ifs <;> simp
variable {a : G →* MulAut N} {χ : G →* ℤ_[p]ˣ} {ac : G →* MulAut F} {μ : N → TestFunctionFunctional p (Fin (j + 1) → F)} (ly : IsSuccLayer a χ ac μ)
include ly
def measureMonoidHom : N →* Multiplicative (TestFunctionFunctional p (Fin (j + 1) → F)) := MonoidHom.mk' (fun x => ofAdd (μ x)) fun x y => congrArg ofAdd (ly.2.1 x y)
theorem continuous_of_measure_comp_eq [CompactSpace N] (e : N → N) (h : ∀ k φ, ∃ ψ, ∀ x, μ (e x) k φ = μ x k ψ) : Continuous e := by
  have c : Continuous μ := continuous_pi fun k => continuous_pi fun φ => (ly.2.2.2.1 k φ).continuous
  rw [(c.isClosedEmbedding ly.1).isEmbedding.continuous_iff]
  refine continuous_pi fun k => continuous_pi fun φ => ?_
  obtain ⟨ψ, hψ⟩ := h k φ
  exact (ly.2.2.2.1 k ψ).continuous.congr fun x => (hψ x).symm
theorem exists_finset_testFunctions_mem_openSubgroup [CompactSpace N] (V : OpenSubgroup N) : ∃ I : Finset (Σ k, LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))), ∀ x, (∀ i ∈ I, μ x i.1 i.2 = 0) → x ∈ V := by
  obtain ⟨I, hI⟩ := V.isOpen.isClosed_compl.isCompact.elim_finite_subcover
    (fun i : (Σ k, LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) => (fun x => μ x i.1 i.2) ⁻¹' {0}ᶜ) (fun i => ly.2.2.2.1 _ _ _) fun x hx => by
      by_contra h
      simp only [Set.mem_iUnion, not_exists, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at h
      have : x = 1 := ly.1 ((funext fun k => funext fun φ => h ⟨k, φ⟩).trans (congrArg toAdd (measureMonoidHom ly).map_one).symm)
      exact hx (this ▸ V.one_mem)
  refine ⟨I, fun x h => by_contra fun hx => ?_⟩
  obtain ⟨i, hi, e⟩ := Set.mem_iUnion₂.1 (hI hx)
  exact e (h i hi)
theorem Pp_of_testFunctions [Pf N] : IsProPGroup₃ p N := fun V => by
  obtain ⟨I, hI⟩ := exists_finset_testFunctions_mem_openSubgroup ly V
  have : Finite (N ⧸ V.toSubgroup) := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  refine IsPGroup.iff_card.1 fun y => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨∑ i ∈ I, i.1, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  refine hI _ fun i hi => ?_
  have e : μ (x ^ p ^ ∑ i ∈ I, i.1) = (p ^ ∑ i ∈ I, i.1) • μ x := congrArg toAdd ((measureMonoidHom ly).map_pow x _)
  obtain ⟨c, hc⟩ := pow_dvd_pow p (Finset.single_le_sum (f := fun i : (Σ k, LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) => i.1) (fun _ _ => Nat.zero_le _) hi)
  rw [e, hc]
  change (p ^ i.1 * c) • μ x i.1 i.2 = 0
  rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
theorem exists_continuous_hom_measure_eq_slice [CompactSpace N] {C : Set (Fin (j + 1 + 1) → F)} (h : IsClopen C) (h1 : ∀ (σ : Equiv.Perm (Fin (j + 1 + 1))) t, t ∘ σ ∈ C ↔ t ∈ C) (h2 : ∀ (x : F) t, x • t ∈ C ↔ t ∈ C) :
    ∃ e : N →* N, Continuous e ∧ ∀ x k φ, μ (e x) k φ = μ x k (centredSliceTestFunction h φ) := by
  choose e he using fun x => (ly.2.2.1 _).1 (Nj_comp_cut h h1 h2 ((ly.2.2.1 _).2 ⟨x, rfl⟩))
  refine ⟨MonoidHom.mk' e fun x y => ly.1 ?_, continuous_of_measure_comp_eq ly _ fun k φ => ⟨centredSliceTestFunction h φ, fun x => ?_⟩, fun x k φ => ?_⟩
  · rw [ly.2.1, he, he, he, ly.2.1]; rfl
  · exact congrFun (congrFun (he x) k) φ
  · exact congrFun (congrFun (he x) k) φ
theorem continuous_of_continuous_ac [CompactSpace N] (z : G) (hz : Continuous (ac z)) : Continuous (a z) :=
  continuous_of_measure_comp_eq ly _ fun k φ => ⟨gsT _ (ac z ∘ ·) (by fun_prop) φ, fun x => ly.2.2.2.2 z x k φ _ fun _ => rfl⟩
theorem slice_hom_equivariant (z : G) (hz : Continuous (ac z)) {C C' : Set (Fin (j + 1 + 1) → F)} (h : IsClopen C) (h' : IsClopen C') (hC : ∀ t, ac z ∘ t ∈ C' ↔ t ∈ C)
    {e e' : N →* N} (he : ∀ x k φ, μ (e x) k φ = μ x k (centredSliceTestFunction h φ)) (he' : ∀ x k φ, μ (e' x) k φ = μ x k (centredSliceTestFunction h' φ)) (x : N) : e' (a z x) = a z (e x) := by
  refine ly.1 (funext fun k => funext fun φ => ?_)
  rw [he', ly.2.2.2.2 z (e x) k φ (gsT _ (ac z ∘ ·) (by fun_prop) φ) fun _ => rfl, he]
  refine ly.2.2.2.2 z x k _ _ fun t => ?_
  have e1 : (Fin.cons 1 (ac z ∘ t) : Fin (j + 1 + 1) → F) = ac z ∘ Fin.cons 1 t := by
    funext i; cases i using Fin.cases <;> simp
  have e2 : (ac z ∘ (1 : Fin (j + 1) → F)) = 1 := by funext i; simp
  rw [cut_locallyConstant_apply, cut_locallyConstant_apply, scaledTestFunction_apply, scaledTestFunction_apply, e1, e2]
  by_cases ht : (Fin.cons 1 t : Fin (j + 1 + 1) → F) ∈ C
  · rw [if_pos ht, if_pos ((hC _).2 ht), mul_sub]
  · rw [if_neg ht, if_neg (mt (hC _).1 ht), mul_zero]
end
section
theorem exists_finiteIndex_fixing_quotient {G M : Type} [Group G] [CommGroup M] (c : G → M →* M) (h1 : ∀ e, c 1 e = e) (hm : ∀ z w e, c (z * w) e = c z (c w e)) (K L : Subgroup M) (ψ : G)
    (hL : ∀ z, ∀ e ∈ L, c z e ∈ L) (hi : K.relIndex L ≠ 0) (hK : ∀ e ∈ K, c ψ e ∈ K) :
    ∃ H : Subgroup (Multiplicative ℤ), H.index ≠ 0 ∧ ∀ x ∈ H, ∀ e ∈ L, (c (ψ ^ toAdd x) e : M ⧸ K) = e := by
  let H : Subgroup G := { carrier := {z | ∀ e ∈ L, (c z e : M ⧸ K) = e}
                          one_mem' := fun e _ => by rw [h1]
                          mul_mem' := fun {z w} hz hw e he => by rw [hm, hz _ (hL _ _ he), hw _ he]
                          inv_mem' := fun {z} hz e he => by rw [← hz _ (hL _ _ he), ← hm, mul_inv_cancel, h1] }
  have hp : ∀ n : ℕ, ∀ e ∈ K, c (ψ ^ n) e ∈ K := fun n => by
    induction n with
    | zero => intro e he; rwa [pow_zero, h1]
    | succ n ih => intro e he; rw [pow_succ', hm]; exact hK _ (ih _ he)
  have : Finite (L ⧸ K.subgroupOf L) := Subgroup.index_ne_zero_iff_finite.1 hi
  let f : ℕ → L ⧸ K.subgroupOf L → L ⧸ K.subgroupOf L := fun n q => (⟨c (ψ ^ n) q.out, hL _ _ q.out.2⟩ : L)
  have key : ∀ r s, r < s → f r = f s → ∃ n : ℕ, 0 < n ∧ ψ ^ n ∈ H := fun r s hrs h => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hrs
    refine ⟨d + 1, by omega, fun e he => ?_⟩
    let q : L ⧸ K.subgroupOf L := (⟨_, hL (ψ ^ r)⁻¹ e he⟩ : L)
    have e1 : ((q.out : M))⁻¹ * c (ψ ^ r)⁻¹ e ∈ K := (QuotientGroup.eq (s := K.subgroupOf L)).1 q.out_eq'
    have e2 : ∀ n : ℕ, (c (ψ ^ n) q.out : M ⧸ K) = c (ψ ^ n * (ψ ^ r)⁻¹) e := fun n => QuotientGroup.eq.2 (by
      rw [hm, ← map_inv, ← map_mul]; exact hp n _ e1)
    have e3 : (c (ψ ^ r) q.out : M ⧸ K) = c (ψ ^ (r + d + 1)) q.out := QuotientGroup.eq.2 ((QuotientGroup.eq (s := K.subgroupOf L)).1 (congrFun h q))
    rw [e2, e2, mul_inv_cancel, h1, show r + d + 1 = d + 1 + r by ring, pow_add, mul_inv_cancel_right] at e3
    exact e3.symm
  obtain ⟨r, s, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨n, hn, hψ⟩ := (lt_or_gt_of_ne hne).elim (key r s · h) (key s r · h.symm)
  refine ⟨(AddSubgroup.zmultiples (n : ℤ)).toSubgroup, by simpa [Int.index_zmultiples] using hn.ne', fun x hx => ?_⟩
  obtain ⟨u, hu⟩ : (n : ℤ) ∣ toAdd x := Int.mem_zmultiples_iff.1 hx
  rw [hu, zpow_mul, zpow_natCast]
  exact H.zpow_mem hψ u
variable {F G : Type} [Group F] [Group G] (ac : G →* MulAut F) (D : Subgroup G) (j : ℕ)
def permuteActTranslate (z : (Equiv.Perm (Fin j) × F × D) × (Fin j → F)) : Fin j → F := fun i => z.1.2.1 * ac z.1.2.2 (z.2 (z.1.1 i))
def permuteActTranslateSetoid : Setoid (Fin j → F) where
  r s t := ∃ z, permuteActTranslate ac D j (z, s) = t
  iseqv := ⟨fun s => ⟨1, funext fun i => by simp [permuteActTranslate]⟩,
    by rintro s _ ⟨⟨σ, x, d⟩, rfl⟩; exact ⟨⟨σ⁻¹, ac d⁻¹ x⁻¹, d⁻¹⟩, funext fun i => by simp [permuteActTranslate]⟩,
    by rintro s _ _ ⟨⟨σ, x, d⟩, rfl⟩ ⟨⟨σ', x', d'⟩, rfl⟩; exact ⟨⟨σ * σ', x' * ac d' x, d' * d⟩, funext fun i => by simp [permuteActTranslate, mul_assoc]⟩⟩
theorem relation_comp_ac_of_normal (hD : D.Normal) (z : G) (s t : Fin j → F) (h : permuteActTranslateSetoid ac D j s t) : permuteActTranslateSetoid ac D j (ac z ∘ s) (ac z ∘ t) := by
  obtain ⟨⟨σ, x, d⟩, rfl⟩ := h
  exact ⟨⟨σ, ac z x, _, hD.conj_mem _ d.2 z⟩, funext fun i => by simp [permuteActTranslate]⟩
theorem exists_pow_fixes_of_relation (z : G) (t : Fin j → F) (h : permuteActTranslateSetoid ac D j (ac z ∘ t) t) : ∃ d ∈ D, ∃ n, 0 < n ∧ ∀ u v, ac ((d * z) ^ n) ((t u)⁻¹ * t v) = (t u)⁻¹ * t v := by
  obtain ⟨⟨σ, x, d⟩, h⟩ := h
  have e : ∀ i, ac (d * z) (t (σ i)) = x⁻¹ * t i := fun i => by rw [← congrFun h i]; simp [permuteActTranslate]
  have k : ∀ n : ℕ, ∀ u v, ac ((d * z) ^ n) ((t ((σ ^ n) u))⁻¹ * t ((σ ^ n) v)) = (t u)⁻¹ * t v := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u v
      rw [pow_succ, map_mul ac, MulAut.mul_apply, pow_succ' σ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, map_mul (ac (d * z)), map_inv, e, e, ← ih u v]
      congr 1; group
  refine ⟨d, d.2, orderOf σ, orderOf_pos σ, fun u v => ?_⟩
  simpa using k (orderOf σ) u v
theorem exists_Sa_separating_of_not_relation (se : CompactFamilyClassesSeparated) [TopologicalSpace F] [Pf F] [TopologicalSpace G] [Pf G] (hc : Continuous fun z : G × F => ac z.1 z.2) (hD : IsClosed (D : Set G))
    (A B : Set (Fin j → F)) (hA : IsClosed A) (hB : IsClosed B) (h : ∀ s ∈ A, ∀ t ∈ B, ¬ permuteActTranslateSetoid ac D j s t) : ∃ C, IsClopenSaturated (permuteActTranslateSetoid ac D j) C ∧ A ⊆ C ∧ Disjoint B C := by
  let _ : TopologicalSpace (Equiv.Perm (Fin j)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin j)) := ⟨rfl⟩
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  refine se _ _ _ (permuteActTranslate ac D j) A B (continuous_pi fun i => ?_) (fun _ _ => Iff.rfl) hA hB h
  have c : Continuous fun z : Equiv.Perm (Fin j) × (Fin j → F) => z.2 (z.1 i) := continuous_prod_of_discrete_left.2 fun σ => continuous_apply (σ i)
  exact Continuous.mul (by fun_prop) (hc.comp (Continuous.prodMk (f := fun z : (Equiv.Perm (Fin j) × F × D) × (Fin j → F) => (z.1.2.2 : G)) (by fun_prop)
    (c.comp (f := fun z : (Equiv.Perm (Fin j) × F × D) × (Fin j → F) => (z.1.1, z.2)) (by fun_prop))))
end
theorem layersAreSpread_of_classesSeparated (sp : ProPGrothendieck.MarkedExtensions₂.CompactActionBlocks) (se : ProPGrothendieck.MarkedExtensions₂.CompactFamilyClassesSeparated) (vp : ProPGrothendieck.MarkedExtensions₂.SurfaceGroupAffineActions) : ProPGrothendieck.MarkedExtensions₂.LayersAreSpread := by
  intro p _ g n F _ _ _ S G N _ _ _ _ _ _ χ ac a j μ D ψ hy hc ex ly
  refine ⟨Pp_of_testFunctions ly, fun hD cD kD hψ V K L hL KL hV hi hK => ?_⟩
  classical
  have cz : ∀ z, Continuous (ac z) := fun z => hc.comp (Continuous.prodMk_right z)
  have mL : ∀ e, e ∈ L ↔ e ∈ EquivariantEndomorphisms a D := fun e => by rw [← hL]; rfl
  let c : G → (N →* N) →* (N →* N) := fun z => MonoidHom.mk' (fun e => (a z).toMonoidHom.comp (e.comp (a z⁻¹).toMonoidHom)) fun e e' => by ext; simp
  have ca : ∀ z e x, c z e x = a z (e (a z⁻¹ x)) := fun _ _ _ => rfl
  obtain ⟨H, iH, hH⟩ := exists_finiteIndex_fixing_quotient c (fun e => by ext; simp [ca]) (fun z w e => by ext; simp [ca]) K L ψ (fun z e he => by
    obtain ⟨e1, e2⟩ := (mL e).1 he
    refine (mL _).2 ⟨(continuous_of_continuous_ac ly z (cz _)).comp (e1.comp (continuous_of_continuous_ac ly z⁻¹ (cz _))), fun d hd x => ?_⟩
    have := e2 _ (hD.conj_mem _ hd z⁻¹) (a z⁻¹ x)
    rw [ca, ca, show a z⁻¹ (a d x) = a (z⁻¹ * d * z⁻¹⁻¹) (a z⁻¹ x) by simp, this]; simp) hi hK
  obtain ⟨I, hI⟩ := exists_finset_testFunctions_mem_openSubgroup ly V
  obtain ⟨k, hk⟩ := Pp_of_testFunctions ly V
  let R := permuteActTranslateSetoid ac D (j + 1 + 1)
  obtain ⟨W, sW, AW, BW⟩ := exists_Sa_separating_of_not_relation ac D (j + 1 + 1) se hc cD ((fun t : Fin (j + 1) → F => (Fin.cons 1 t : Fin (j + 1 + 1) → F)) '' ⋃ i ∈ I, i.2 ⁻¹' {i.2 1}ᶜ) (⋂ u, ⋂ v, {t | t u = t v})
    (((isClosed_biUnion_finset fun i _ => (i.2.isLocallyConstant.isClopen_fiber _).compl.1).isCompact.image (by fun_prop)).isClosed)
    (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop)) (by
      rintro _ ⟨s, hs, rfl⟩ t ht h
      obtain ⟨⟨σ, x, d⟩, h⟩ := R.symm h
      obtain ⟨i, -, e⟩ := Set.mem_iUnion₂.1 hs
      refine e (congrArg i.2 (funext fun u => ?_))
      refine (congrFun h u.succ).symm.trans (Eq.trans ?_ (congrFun h 0))
      exact congrArg (fun y => x * ac d y) (Set.mem_iInter₂.1 ht _ _))
  let _ : MulAction (Multiplicative ℤ) F := MulAction.compHom F (ac.comp (zpowersHom G ψ))
  have io : IsSeparatedWithInfiniteOrbits p (Multiplicative ℤ) R W := by
    refine ⟨vp p g n F S _ _ fun x => ⟨1, _, cz (ψ ^ toAdd x), fun q => (one_mul _).symm⟩, fun x => continuous_pi fun i => (cz _).comp (continuous_apply i),
      fun x => relation_comp_ac_of_normal ac D _ hD _, fun s t h => ?_, sW, fun t ht J hJ => by_contra fun iJ => ?_⟩
    · obtain ⟨C, c1, c2, c3⟩ := exists_Sa_separating_of_not_relation ac D _ se hc cD {s} {t} isClosed_singleton isClosed_singleton (by rintro _ rfl _ rfl; exact h)
      exact ⟨C, c1, c2 rfl, Set.disjoint_left.1 c3 rfl⟩
    obtain ⟨d, hd, m, hm, e⟩ := exists_pow_fixes_of_relation ac D _ _ t (hJ _ (J.pow_index_mem (ofAdd 1)))
    refine Set.disjoint_left.1 BW (Set.mem_iInter₂.2 fun u v => by_contra fun ne => hψ ?_) ht
    have := exponent_isOfFinOrder_of_fixed_element p g n F S ⟨ac _, cz _, by simpa using cz ((d * ψ ^ toAdd (ofAdd (1 : ℤ) ^ J.index)) ^ m)⁻¹⟩ _ _ hy (ex _) (fun h => ne (inv_mul_eq_one.1 h)) (e u v)
    rw [map_pow, map_mul, show χ d = 1 from kD hd, one_mul] at this
    simpa [isOfFinOrder_pow, hm.ne', iJ] using this
  obtain ⟨r, C, x, h1, h2⟩ := sp p _ _ R W H k io iH
  have sa : ∀ i l, IsClopenSaturated R ((x i l).1 • C i) := fun i l => by
    have e : (x i l).1 • C i = (fun t => (x i l).1⁻¹ • t) ⁻¹' C i := by ext t; exact Set.mem_smul_set_iff_inv_smul_mem
    rw [e]; exact ⟨(h1 i).1.1.preimage (io.2.1 _), fun s t a b => (h1 i).1.2 _ _ (io.2.2.1 _ _ _ a) b⟩
  have iv : ∀ C, IsClopenSaturated R C → ∀ z t s, permuteActTranslate ac D _ (z, t) = s → (s ∈ C ↔ t ∈ C) := fun C h z t s e => ⟨h.2 _ _ (R.symm ⟨z, e⟩), h.2 _ _ ⟨z, e⟩⟩
  choose E cE hE using fun C (h : IsClopenSaturated R C) => exists_continuous_hom_measure_eq_slice ly h.1 (fun σ t => iv C h (σ, 1, 1) _ _ (funext fun i => by simp [permuteActTranslate]))
    fun y t => iv C h (1, y, 1) _ _ (funext fun i => by simp [permuteActTranslate])
  have EL : ∀ C h, E C h ∈ L := fun C h => (mL _).2 ⟨cE C h, fun d hd => slice_hom_equivariant ly d (cz d) h.1 h.1
    (fun t => iv C h (1, 1, ⟨d, hd⟩) _ _ (funext fun i => by simp [permuteActTranslate])) (hE C h) (hE C h)⟩
  have nj : ∀ y, IsAutomorphismLeadingTerm (μ y) := fun y => (ly.2.2.1 _).2 ⟨y, rfl⟩
  have e1 : E W sW = ∏ z : Fin r × Fin (p ^ k), E _ (sa z.1 z.2) := by
    ext y
    refine ly.1 (funext fun k' => funext fun φ => ?_)
    have : μ ((∏ z : Fin r × Fin (p ^ k), E _ (sa z.1 z.2)) y) = ∑ z : Fin r × Fin (p ^ k), μ (E _ (sa z.1 z.2) y) := by
      rw [MonoidHom.finsetProd_apply]; exact congrArg toAdd (map_prod (measureMonoidHom ly) _ _)
    rw [this, Finset.sum_apply, Finset.sum_apply, Finset.sum_congr rfl fun z _ => hE _ (sa z.1 z.2) y k' φ, ← Mz_map_sum (nj y).1.1, hE]
    congr 1; ext t
    refine Eq.trans ?_ (map_sum (LocallyConstant.evalAddMonoidHom (Y := ZMod (p ^ k')) t) (fun z : Fin r × Fin (p ^ k) => centredSliceTestFunction (sa z.1 z.2).1 φ) Finset.univ).symm
    change _ = ∑ z : Fin r × Fin (p ^ k), centredSliceTestFunction (sa z.1 z.2).1 φ t
    simp only [cut_locallyConstant_apply]
    split_ifs with ht
    · obtain ⟨z, a, b⟩ := h2 _ ht
      rw [Finset.sum_eq_single z (fun y _ c => if_neg fun d => c (b y d)) (by simp), if_pos a]
    · exact (Finset.sum_eq_zero fun y _ => if_neg fun d => ht ((h1 _).2.2 _ d)).symm
  have e2 : ∀ i l, (E _ (sa i l) : (N →* N) ⧸ K) = E _ (h1 i).1 := fun i l => by
    rw [← hH _ (x i l).2 _ (EL _ (h1 i).1)]
    congr 1; ext y
    rw [ca, ← slice_hom_equivariant ly (ψ ^ toAdd (x i l).1) (cz _) (h1 i).1.1 (sa i l).1 (fun t => Set.smul_mem_smul_set_iff (a := (x i l).1)) (hE _ (h1 i).1) (hE _ (sa i l))]
    simp
  have e3 : E W sW ∈ K := by
    rw [← QuotientGroup.eq_one_iff, e1, QuotientGroup.mk_prod, Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Finset.prod_congr rfl fun l _ => e2 i l, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine hV _ (L.pow_mem (EL _ _) _) ?_
    rintro _ ⟨y, rfl⟩
    have := V.toSubgroup.pow_index_mem (E _ (h1 i).1 y)
    rwa [hk] at this
  refine (K.mul_mem_cancel_right (K.inv_mem e3)).1 (hV _ (L.mul_mem ((mL _).2 ⟨continuous_id, fun _ _ _ => rfl⟩) (L.inv_mem (EL _ _))) ?_)
  rintro _ ⟨y, rfl⟩
  refine hI _ fun i hi => ?_
  have e4 : μ ((MonoidHom.id N * (E W sW)⁻¹) y) = μ y - μ (E W sW y) :=
    (congrArg μ (div_eq_mul_inv y _).symm).trans (congrArg toAdd ((measureMonoidHom ly).map_div y (E W sW y)))
  rw [e4, Pi.sub_apply, Pi.sub_apply, hE, ← Mz_map_sub (nj y).1.1, ← (nj y).1.2 i.1 (i.2 1)]
  congr 1; ext t
  rw [LocallyConstant.sub_apply, cut_locallyConstant_apply]
  split_ifs with ht
  · simp
  · simpa using (by_contra fun h => ht (AW ⟨t, Set.mem_iUnion₂.2 ⟨i, hi, h⟩, rfl⟩) : i.2 t = i.2 1)
end ProPGrothendieck.MarkedExtensions₂
