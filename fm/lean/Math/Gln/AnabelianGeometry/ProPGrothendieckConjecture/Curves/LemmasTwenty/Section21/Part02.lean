import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.U
open Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {r : ℕ}
theorem isLocallyConstant_of_isOpen_ker₄ {H : Type} [Group H] (f : Q →* H) (h : IsOpen (f.ker : Set Q)) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [(h.preimage (continuous_const_mul x⁻¹)).mem_nhds (show x⁻¹ * x ∈ f.ker by simp)] with y o
    have : f (x⁻¹ * y) = 1 := o
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
theorem conj_image_range_eq_closure_zpowers [T2Space Q] (e : Multiplicative ℤ_[p] →ₜ* Q) (g : Q) : MulAut.conj g '' Set.range e = closure (Subgroup.zpowers (g * e (ofAdd 1) * g⁻¹) : Set Q) := by
  have c : Continuous fun s : ℤ_[p] => g * e (ofAdd s) * g⁻¹ := (continuous_const.mul (e.continuous.comp continuous_ofAdd)).mul continuous_const
  have k : ∀ m : ℤ, (g * e (ofAdd 1) * g⁻¹) ^ m = g * e (ofAdd (m : ℤ_[p])) * g⁻¹ := fun m => by
    rw [conj_zpow, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  refine subset_antisymm ?_ (closure_minimal ?_ ?_)
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact PadicInt.denseRange_intCast.induction_on (p := fun s => g * e (ofAdd s) * g⁻¹ ∈ closure (Subgroup.zpowers (g * e (ofAdd 1) * g⁻¹) : Set Q)) (toAdd s)
      (isClosed_closure.preimage c) fun m => subset_closure ⟨m, k m⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (k m).symm⟩
  · exact ((isCompact_range e.continuous).image ((continuous_const.mul continuous_id).mul continuous_const)).isClosed
theorem exists_zmod_hom_of_pow_eq_one {D : Type} [Group D] (q : ℕ) (d : D) (h : d ^ q = 1) : ∃ f : Multiplicative (ZMod q) →* D, f (ofAdd 1) = d ∧ ∀ z, ∃ m : ℤ, f z = d ^ m := by
  let φ : ZMod q →+ Additive D := ZMod.lift q ⟨zmultiplesHom _ (Additive.ofMul d), by
    change (q : ℤ) • Additive.ofMul d = 0
    rw [natCast_zsmul, ← ofMul_pow, h, ofMul_one]⟩
  have k : ∀ m : ℤ, φ m = m • Additive.ofMul d := fun m => ZMod.lift_coe _ _ m
  refine ⟨MonoidHom.mk' (fun z => (φ z.toAdd).toMul) fun a b => by simp, ?_, fun z => ?_⟩
  · have := k 1
    rw [Int.cast_one, one_zsmul] at this
    exact congrArg Additive.toMul this
  · obtain ⟨m, e⟩ := ZMod.intCast_surjective z.toAdd
    refine ⟨m, ?_⟩
    change (φ z.toAdd).toMul = _
    rw [← e, k]
    rfl
theorem cuspidalExtension_rel_genus_one {D : Type} [Group D] (u v : Fin 1 → D) (w : Fin r → D) : CuspidalExtension.rel u v w = u 0 * v 0 * (u 0)⁻¹ * (v 0)⁻¹ * (List.ofFn w).prod := by
  simp [CuspidalExtension.rel]
variable (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Q)
def isMaximalUnramifiedQuotient (s : ℕ) (t : Q →* Multiplicative (ZMod (p ^ s)) × Multiplicative (ZMod (p ^ s))) : Prop :=
  IsLocallyConstant t ∧ (∀ i, t (S.a i) = (ofAdd 1, 1)) ∧ (∀ i, t (S.b i) = (1, ofAdd 1)) ∧ ∀ i, t (S.c i (ofAdd 1)) = 1
omit [IsTopologicalGroup Q] in
theorem exists_isMaximalUnramifiedQuotient (s : ℕ) : ∃ t, isMaximalUnramifiedQuotient S s t :=
  (S.univ _ (IsPGroup.of_card (n := s + s) (by simp [pow_add])) _ _ (fun _ => 1) (by rw [cuspidalExtension_rel_genus_one]; simp)).exists
omit [IsTopologicalGroup Q] in
theorem exists_factor_comp_of_isLocallyConstant {s t} (h : isMaximalUnramifiedQuotient S s t) {D : Type} [Group D] [Finite D] (hD : IsPGroup p D) (f : Q →* D) (l : IsLocallyConstant f) (c : ∀ i, f (S.c i (ofAdd 1)) = 1)
    (a : f (S.a 0) ^ p ^ s = 1) (b : f (S.b 0) ^ p ^ s = 1) : ∃ g : _ →* D, f = g.comp t := by
  have o := congrArg f S.one
  rw [cuspidalExtension_rel_genus_one] at o
  simp only [map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def, c, map_one] at o
  have o' : CuspidalExtension.rel (fun i => f (S.a i)) (fun i => f (S.b i)) (fun _ : Fin (r + 1) => 1) = 1 := by rwa [cuspidalExtension_rel_genus_one]
  have cm : Commute (f (S.a 0)) (f (S.b 0)) := by
    rw [List.ofFn_const, List.prod_replicate, one_pow, mul_one, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at o
    exact o
  obtain ⟨α, α1, α2⟩ := exists_zmod_hom_of_pow_eq_one _ _ a
  obtain ⟨β, β1, β2⟩ := exists_zmod_hom_of_pow_eq_one _ _ b
  refine ⟨α.noncommCoprod β fun x y => ?_, (S.univ D hD _ _ _ o').unique ⟨l, fun _ => rfl, fun _ => rfl, c⟩ ⟨by rw [MonoidHom.coe_comp]; exact h.1.comp _, fun i => ?_, fun i => ?_, fun i => ?_⟩⟩
  · obtain ⟨m, e⟩ := α2 x
    obtain ⟨n, e'⟩ := β2 y
    rw [e, e']
    exact cm.zpow_zpow _ _
  · rw [MonoidHom.comp_apply, h.2.1, Subsingleton.elim i 0]; simp [α1]
  · rw [MonoidHom.comp_apply, h.2.2.1, Subsingleton.elim i 0]; simp [β1]
  · rw [MonoidHom.comp_apply, h.2.2.2, map_one]
variable [CompactSpace Q]
omit hp in
theorem isOpen_normalCore_openSubgroup (U : OpenSubgroup Q) : IsOpen (U.toSubgroup.normalCore : Set Q) := by
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ U.isClosed)
theorem ker_maximalUnramifiedQuotient_le {s t} (h : isMaximalUnramifiedQuotient S s t) (U : OpenSubgroup Q) (c : ∀ g i, g * S.c i (ofAdd 1) * g⁻¹ ∈ U) (a : S.a 0 ^ p ^ s ∈ U) (b : S.b 0 ^ p ^ s ∈ U) : t.ker ≤ U.toSubgroup := by
  obtain ⟨e, k⟩ := S.pro ⟨_, isOpen_normalCore_openSubgroup U⟩
  have : Finite (Q ⧸ U.toSubgroup.normalCore) := Nat.finite_of_card_ne_zero (k.trans_ne (pow_ne_zero _ hp.1.ne_zero))
  have hD : IsPGroup p (Q ⧸ U.toSubgroup.normalCore) := .of_card k
  have l := isLocallyConstant_of_isOpen_ker₄ (QuotientGroup.mk' U.toSubgroup.normalCore) (by rw [QuotientGroup.ker_mk']; exact isOpen_normalCore_openSubgroup U)
  have c' : ∀ i, QuotientGroup.mk' U.toSubgroup.normalCore (S.c i (ofAdd 1)) = 1 := fun i => (QuotientGroup.eq_one_iff _).2 fun g => c g i
  obtain ⟨t', h'⟩ := exists_isMaximalUnramifiedQuotient S e
  have z : ∀ d : Q ⧸ U.toSubgroup.normalCore, d ^ p ^ e = 1 := fun d => by rw [← show Nat.card _ = _ from k]; exact pow_card_eq_one'
  obtain ⟨g', e'⟩ := exists_factor_comp_of_isLocallyConstant S h' hD _ l c' (z _) (z _)
  have n : ∀ y ∈ U, QuotientGroup.mk' U.toSubgroup.normalCore y = 1 := fun y m => (QuotientGroup.eq_one_iff _).2 fun g => by
    have : QuotientGroup.mk' U.toSubgroup.normalCore (y⁻¹ * (g * y * g⁻¹)) = 1 := by
      rw [e', MonoidHom.comp_apply, show t' (y⁻¹ * (g * y * g⁻¹)) = 1 by simp, map_one]
    simpa using mul_mem (show y ∈ U.toSubgroup from m) (U.toSubgroup.normalCore_le ((QuotientGroup.eq_one_iff _).1 this))
  obtain ⟨g, e⟩ := exists_factor_comp_of_isLocallyConstant S h hD _ l c' (by rw [← map_pow]; exact n _ a) (by rw [← map_pow]; exact n _ b)
  refine fun y m => U.toSubgroup.normalCore_le ((QuotientGroup.eq_one_iff _).1 ?_)
  change QuotientGroup.mk' _ y = 1
  rw [e, MonoidHom.comp_apply, show t y = 1 from m, map_one]
omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem isFreeProPOn_of_span_abelian_quotients {n : ℕ} {x y : Fin (n + 2) → Q} (f : A.IsFreeProPOn₂ p y) (h : ∀ (C : Type) [CommGroup C] (ψ : Q →* C), IsLocallyConstant ψ → (∀ i, ψ (x i) = 1) → ∀ z, ψ z = 1) : A.IsFreeProPOn₂ p x := by
  refine ⟨f.1, fun P _ _ hP => ?_⟩
  have inj : Function.Injective fun t : {t : Q →* P // IsLocallyConstant t} => t.1 ∘ x := by
    rintro ⟨t, l⟩ ⟨t', l'⟩ e
    let τ := (t.prod t').rangeRestrict
    have lτ : IsLocallyConstant τ := IsLocallyConstant.desc _ Subtype.val (l.prodMk l') Subtype.val_injective
    have hR : IsPGroup p (t.prod t').range := IsPGroup.to_subgroup (fun z => by
      obtain ⟨i, a⟩ := hP z.1
      obtain ⟨j, b⟩ := hP z.2
      exact ⟨i + j, Prod.ext (by simp [pow_add, pow_mul, a]) (by simp [pow_add, pow_mul', b])⟩) _
    let E : Subgroup (t.prod t').range := ((MonoidHom.fst P P).eqLocus (MonoidHom.snd P P)).subgroupOf _
    rcases eq_top_or_exists_le_coatom E with o | ⟨M, hM, o⟩
    · exact Subtype.ext (MonoidHom.ext fun z => o.ge (Subgroup.mem_top (τ z)))
    have := hR.isNilpotent
    have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
    have : Nontrivial (_ ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
    have : IsSimpleGroup (_ ⧸ M) := ⟨fun H _ => (hM.le_iff.1 (QuotientGroup.le_comap_mk' M H)).symm.imp
      (fun a => Subgroup.comap_injective (QuotientGroup.mk'_surjective M) (by rw [a, MonoidHom.comap_bot, QuotientGroup.ker_mk']))
      fun a => Subgroup.comap_injective (QuotientGroup.mk'_surjective M) (by rw [a, Subgroup.comap_top])⟩
    let _ : CommGroup (_ ⧸ M) := { (inferInstance : Group (_ ⧸ M)) with mul_comm := IsSimpleGroup.comm_iff_isSolvable.2 inferInstance }
    refine (hM.1 (eq_top_iff.2 fun z _ => ?_)).elim
    obtain ⟨z, rfl⟩ := (t.prod t').rangeRestrict_surjective z
    exact (QuotientGroup.eq_one_iff _).1 (h _ ((QuotientGroup.mk' M).comp τ) (lτ.comp _) (fun i => (QuotientGroup.eq_one_iff _).2 (o (congrFun e i))) z)
  choose u u1 u2 using fun α => (f.2 P hP α).exists
  have sj := Finite.surjective_of_injective (inj.comp (f := fun α => ⟨u α, u1 α⟩) fun α β e => by rw [← u2 α, ← u2 β, show u α = u β from congrArg Subtype.val e])
  intro α
  obtain ⟨β, e⟩ := sj α
  exact ⟨u β, ⟨u1 β, e⟩, fun t ⟨a, b⟩ => congrArg Subtype.val (@inj ⟨t, a⟩ ⟨u β, u1 β⟩ (b.trans e.symm))⟩
theorem deepUnramifiedLayerBases_of (fo : A.GroupTupleLemma) : DeepUnramifiedLayerBases := by
  rintro p _ Q _ _ _ _ _ r S p2 _ ⟨i₀, q₀, rfl⟩ U O hU
  classical
  obtain ⟨s, k⟩ := S.pro ⟨_, isOpen_normalCore_openSubgroup (U ⊓ O)⟩
  have pw : ∀ y : Q, y ^ p ^ s ∈ U ⊓ O := fun y => (U ⊓ O).toSubgroup.normalCore_le (by rw [← k]; exact Subgroup.pow_index_mem _ y)
  obtain ⟨t, h⟩ := exists_isMaximalUnramifiedQuotient S s
  let V : OpenSubgroup Q := ⟨t.ker, h.1 {1}⟩
  have : V.toSubgroup.Normal := t.normal_ker
  have : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let _ := V.toSubgroup.fintypeQuotientOfFiniteIndex
  have cV : ∀ g i, g * S.c i (ofAdd 1) * g⁻¹ ∈ V.toSubgroup := fun g i => t.normal_ker.1 _ (h.2.2.2 i) g
  have qV : ∀ y : Q, y ^ p ^ s ∈ V.toSubgroup := fun y => by
    change t _ = 1
    have z : ∀ d : Multiplicative (ZMod (p ^ s)), d ^ p ^ s = 1 := fun d => by simpa using pow_card_eq_one' (x := d)
    rw [map_pow]
    exact Prod.ext (z _) (z _)
  refine ⟨V, ker_maximalUnramifiedQuotient_le S h U (fun g i => hU ⟨_, ⟨i, g, rfl⟩, _, ⟨_, rfl⟩, rfl⟩) (pw _).1 (pw _).1, ?_, ?_⟩
  · rintro y ⟨_, ⟨i, g, rfl⟩, m⟩
    rw [conj_image_range_eq_closure_zpowers] at m
    exact closure_minimal (Subgroup.zpowers_le.2 (cV g i)) V.isClosed m
  have fe := A.P.isFreeProPOn_of_surfaceGroup_with_cusp (N := r) S (Fintype.equivOfCardEq (by simp))
  obtain ⟨_, _, pv, -⟩ := fo p Q r _ p2 fe V
  obtain ⟨y, n, hy⟩ := (OpenImageReduction.sf p {p} Q ⟨p2, rfl, fun U q c d => by
    obtain ⟨e, k⟩ := S.pro U.toOpenSubgroup
    exact (Nat.prime_dvd_prime_iff_eq c Fact.out).1 (c.dvd_of_dvd_pow (k ▸ d))⟩ V.toSubgroup V.isOpen).2 _ _
    ⟨by omega, fun G _ _ k => fe.2 G ((A.isPGroup_iff_prime_dvd_card_mem_singleton G).2 k)⟩
  let z₀ : (Q ⧸ V.toSubgroup) × Fin (r + 1) := (((q₀⁻¹ : Q) : Q ⧸ V.toSubgroup), i₀)
  have cd : Fintype.card {z // z ≠ z₀} + 2 = FreeGroupTowers.rk V.toSubgroup (r + 2) := by
    have := Fintype.card_pos_iff.2 ⟨z₀⟩
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card] at this ⊢
    change _ = Nat.card _ * (r + 1) + 1
    omega
  generalize FreeGroupTowers.rk V.toSubgroup (r + 2) = m at y n hy cd
  subst cd
  let e := (Fintype.equivFin {z // z ≠ z₀}).symm
  let w : (Q ⧸ V.toSubgroup) × Fin (r + 1) → V.toSubgroup := fun z => ⟨_, cV z.1.out⁻¹ z.2⟩
  refine ⟨_, Fin.cons ⟨_, qV (S.a 0)⟩ (Fin.cons ⟨_, qV (S.b 0)⟩ fun m => w (e m)), fun m => MulAut.conj (e m).1.1.out⁻¹ '' Set.range (S.c (e m).1.2),
    isFreeProPOn_of_span_abelian_quotients (y := y) ⟨pv, fun G _ _ k => hy G ((A.isPGroup_iff_prime_dvd_card_mem_singleton G).1 k)⟩ fun C _ ψ l o => ?_, (pw _).2, (pw _).2, fun m => ⟨⟨_, _, rfl⟩, conj_image_range_eq_closure_zpowers _ _⟩, ?_⟩
  · have o1 : ∀ z ≠ z₀, ψ (w z) = 1 := fun z a => by
      have := o (e.symm ⟨z, a⟩).succ.succ
      simpa only [Fin.cons_succ, e.apply_symm_apply] using this
    have tr : ∀ i, ψ.transfer (S.c i (ofAdd 1)) = ∏ κ, ψ (w (κ, i)) := fun i => by
      have f : ∀ κ : Q ⧸ V.toSubgroup, (S.c i (ofAdd 1))⁻¹ • κ = κ := QuotientGroup.mk_surjective.forall.2 fun g => by
        rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
        simpa using cV g⁻¹ i
      rw [A.P.transfer_eq_prod_of_section ψ _ QuotientGroup.out_eq' _ fun κ => by simpa only [f, inv_inv, mul_assoc] using cV κ.out⁻¹ i]
      exact Finset.prod_congr rfl fun κ _ => congrArg ψ (Subtype.ext (by simp only [w, f, inv_inv, mul_assoc]))
    have o2 := congrArg ψ.transfer S.one
    rw [cuspidalExtension_rel_genus_one] at o2
    simp only [map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def, map_one, mul_inv_cancel_comm, mul_inv_cancel, one_mul, List.prod_ofFn, tr] at o2
    rw [← Fintype.prod_prod_type_right fun z => ψ (w z), Fintype.prod_eq_single z₀ o1] at o2
    have o3 : ∀ z, ψ (w z) = 1 := fun z => if a : z = z₀ then a ▸ o2 else o1 z a
    have := ker_maximalUnramifiedQuotient_le S h ⟨ψ.ker.map V.toSubgroup.subtype, V.isOpen.isOpenMap_subtype_val _ (l {1})⟩ (fun g i => by
      obtain ⟨u, a⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g⁻¹
      refine ⟨u * w ((g⁻¹ : Q), i) * u⁻¹, ψ.normal_ker.1 _ (o3 _) u, ?_⟩
      simp only [w, a, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
      group) ⟨_, o 0, rfl⟩ ⟨_, o 1, rfl⟩
    intro z
    obtain ⟨z', a, b⟩ := this z.2
    exact Subtype.ext b ▸ a
  · rintro _ ⟨i, g, rfl⟩
    have cj : ∀ (u v : Q) (X : Set Q), MulAut.conj u '' (MulAut.conj v '' X) = MulAut.conj (u * v) '' X := fun u v X => by
      rw [Set.image_image, map_mul]; rfl
    by_cases a : (((g⁻¹ : Q) : Q ⧸ V.toSubgroup), i) = z₀
    · obtain ⟨b, rfl⟩ := Prod.ext_iff.1 a
      exact ⟨_, QuotientGroup.eq.1 b, .inl (by rw [cj]; simp)⟩
    · obtain ⟨u, b⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g⁻¹
      exact ⟨u, u.2, .inr ⟨e.symm ⟨_, a⟩, by simp only [e.apply_symm_apply, cj, b]; simp⟩⟩
end ProPGrothendieck.CurveTowers.T.U
