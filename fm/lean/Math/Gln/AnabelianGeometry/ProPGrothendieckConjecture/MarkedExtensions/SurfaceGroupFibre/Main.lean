import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.TangentVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceZariskiDensity
open scoped Matrix Topology Classical
theorem outerActions_statement_holds : SurfaceGroupOuterActions.LargeOrbitsLoewyLength :=
  have an := SurfaceGroupOuterActions.an_holds₂
  have rp := SurfaceGroupOuterActions.rp_of_an an
  have gr := SurfaceGroupOuterActions.wordGrading_of an (SurfaceGroupOuterActions.li_of_an an)
  SurfaceGroupOuterActions.ob_of_an_of_go an (SurfaceGroupOuterActions.unboundedOrbitRank_of_triangularFamily an (SurfaceGroupOuterActions.li_of_an an) rp (SurfaceGroupOuterActions.ar_of_rp_of_co_of_ld rp (SurfaceGroupOuterActions.repDeformation_co gr (SurfaceGroupOuterActions.repDeformation_n1 an rp gr (SurfaceGroupOuterActions.ns_of_an_of_rp_of_gr an rp gr))) (SurfaceGroupOuterActions.ld_of_an_of_rp an rp)) (SurfaceGroupOuterActions.repDeformation_id an rp) (SurfaceGroupOuterActions.familyThickening_of rp) (SurfaceGroupOuterActions.yf_of_rp rp))
variable {p : ℕ} [Fact p.Prime]
theorem den_fr (X : SurfaceGroupOuterActions.Fr p) (x : X.Q) (V : Subgroup X.G) (hV : V.index ≠ 0) (h : ∀ u ∈ V, IsConj x (X.κ u x)) : x = 1 := by
  by_contra x1
  have pp : p.Prime := Fact.out
  obtain ⟨O, o⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := x)) (Ne.symm x1)
  obtain ⟨c, c', ob⟩ := outerActions_statement_holds p X O 1
  obtain ⟨N, e, -, -, b⟩ := ob (c' + (V.index + 1)) (by omega)
  have st : ∀ u, ∀ q ∈ N.toSubgroup, X.κ u q ∈ N.toSubgroup := fun u q w => e.ge (SurfaceGroupOuterActions.C.action_mem_layerSubgroup (e.le w) u)
  have := N.isNormal'
  let π := QuotientGroup.mk' N.toSubgroup
  have cj : ∀ u {y z}, IsConj (π y) (π z) → IsConj (π (X.κ u y)) (π (X.κ u z)) := fun u _ _ => (QuotientGroup.map _ _ (X.κ u).toMonoidHom (st u)).map_isConj
  let S : Subgroup X.G := ⟨⟨⟨{u | IsConj (π x) (π (X.κ u x))}, fun {u v} s t => s.trans (by simpa using cj u t)⟩, by simpa [-isConj_iff] using IsConj.refl (π x)⟩, fun {u} s => IsConj.symm (by simpa using cj u.1⁻¹ s)⟩
  have k := b x (fun w => o w rfl) S fun u => isConj_iff.trans ((QuotientGroup.mk'_surjective _).exists.trans (exists_congr fun y => QuotientGroup.eq))
  rw [one_mul, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos pp.pos _)] at k
  have le : V ≤ S := fun u w => π.map_isConj (h u w)
  exact ((Nat.lt_succ_self _).trans (Nat.lt_pow_self pp.one_lt)).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hV) (k.trans (Subgroup.index_dvd_of_le le)))
variable {g : ℕ} (X : HyperbolicMarkedExtension p g 0)
theorem fibre_isProPSurfaceGroup : ProPGrothendieck.IsProPSurfaceGroup p X.M.S.a X.M.S.b := by
  refine ⟨by have := X.hy; omega, by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using X.M.S.one, fun P _ _ hP α β r => ?_⟩
  simpa [funext_iff] using X.M.S.univ P hP α β Fin.elim0 (by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using r)
theorem den_h2 (e : X.E) (l m : X.F →* Multiplicative ℤ_[p]) (hl : Continuous l) (hm : Continuous m) :
    om p (CuspidalExtension.KernelConj X.M e ∘ X.M.S.a) (CuspidalExtension.KernelConj X.M e ∘ X.M.S.b) l m = X.χ (X.M.π e) * om p X.M.S.a X.M.S.b l m :=
  (X.M.mark e _ (CuspidalExtension.j_kernelConj X.M e)).2 ⟨l, hl⟩ ⟨m, hm⟩ (fun i => i.elim0) fun i => i.elim0
abbrev den_Y (hp : p ≠ 2) : ClosedProPSurfaceGroup p := { Q := X.F, g := g, a := X.M.S.a, b := X.M.S.b, odd := hp, pro := X.M.S.pro, sf := fibre_isProPSurfaceGroup X }
def den_E : Subgroup X.E where
  carrier := {e | ∀ l : X.F →* Multiplicative ℤ_[p], Continuous l → ∀ q, (p : ℤ_[p]) ∣ (l (CuspidalExtension.KernelConj X.M e q / q)).toAdd}
  one_mem' l _ q := by simp
  mul_mem' {e f} s t l c q := by
    have := (s l c (CuspidalExtension.KernelConj X.M f q)).add (t l c q)
    simpa using this
  inv_mem' {e} s l c q := by
    have := (s l c (CuspidalExtension.KernelConj X.M e⁻¹ q)).neg_right
    simpa using this
theorem den_mem (hp : p ≠ 2) (e : X.E) (h : ∀ l : X.F →* Multiplicative ℤ_[p], Continuous l → ∀ i,
    (p : ℤ_[p]) ∣ (l (CuspidalExtension.KernelConj X.M e (Sum.elim X.M.S.a X.M.S.b i) / Sum.elim X.M.S.a X.M.S.b i)).toAdd) : e ∈ den_E X := fun l c q => by
  obtain ⟨m, -, -, -, p4⟩ := exists_dual_basis_additive_characters (den_Y X hp)
  have := p4 _ (isHom_toAdd_character (Y := den_Y X hp) ⟨l.comp (CuspidalExtension.KernelConj X.M e).toMonoidHom / l,
    (c.comp (CuspidalExtension.continuous_kernelConj_apply X.M continuous_const continuous_id)).div' c⟩) q
  simp only [map_div] at h ⊢
  exact this ▸ Finset.dvd_sum fun i _ => (h l c i).mul_left _
theorem den_open (hp : p ≠ 2) : IsOpen (den_E X : Set X.E) := by
  obtain ⟨m, p1, -, -, p4⟩ := exists_dual_basis_additive_characters (den_Y X hp)
  have ev : ∀ᶠ e in 𝓝 (1 : X.E), ∀ i k, ‖m k (CuspidalExtension.KernelConj X.M e (Sum.elim X.M.S.a X.M.S.b i) / Sum.elim X.M.S.a X.M.S.b i)‖ < 1 := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => ContinuousAt.eventually_lt ?_ continuousAt_const ?_
    · exact (((continuousOn_univ.1 (p1 k).1).comp ((CuspidalExtension.continuous_kernelConj_apply X.M continuous_id continuous_const).div' continuous_const)).norm).continuousAt
    · have : m k 1 = 0 := (surfaceCharacterOfAdditive (Y := den_Y X hp) _ (p1 k)).1.map_one
      simp [this]
  refine Subgroup.isOpen_of_mem_nhds _ (ev.mono fun e h => den_mem X hp e fun l c i => ?_)
  rw [p4 _ (isHom_toAdd_character (Y := den_Y X hp) ⟨l, c⟩)]
  exact Finset.dvd_sum fun k _ => ((PadicInt.norm_lt_one_iff_dvd _).1 (h i k)).mul_right _
theorem den_op (hp : p ≠ 2) (D : Subgroup X.E) (hG : X.IsGeometricSubgroup D) (hD : X.IsZariskiDenseInSymplectic D) : ∃ N : ℕ, ∀ u v : Fin g → X.F,
    (∀ l m : X.F →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = om p X.M.S.a X.M.S.b l m) →
    (∀ l : X.F →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (u i / X.M.S.a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (v i / X.M.S.b i)).toAdd) →
    ∃ e ∈ D, ∀ l : X.F →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (CuspidalExtension.KernelConj X.M e (X.M.S.a i)) = l (u i) ∧ l (CuspidalExtension.KernelConj X.M e (X.M.S.b i)) = l (v i) := by
  let Y := den_Y X hp
  let κ := CuspidalExtension.KernelConj X.M
  have kc : ∀ e (c : X.F → X.F), (∀ x, X.M.j (c x) = e * X.M.j x * e⁻¹) → c = κ e := fun e c h => funext fun x => X.M.inj ((h x).trans (CuspidalExtension.j_kernelConj X.M e x).symm)
  have con : Continuous fun x : X.E × X.F => κ x.1 x.2 := CuspidalExtension.continuous_kernelConj_apply X.M continuous_fst continuous_snd
  obtain ⟨l, p1, p2, p3, p4⟩ := exists_dual_basis_additive_characters Y
  set x : Ix g → X.F := Sum.elim X.M.S.a X.M.S.b with hx
  have hk : ∀ e m, IsHom p ⊤ m → IsHom p ⊤ fun q => m (κ e q) := fun e m hl =>
    ⟨((continuousOn_univ.1 hl.1).comp (con.comp (Continuous.prodMk_right e))).continuousOn, fun a _ b _ => by simp only [map_mul]; exact hl.2 _ trivial _ trivial⟩
  replace p2 : ∀ i k, l k (x i) = (1 : Matrix (Ix g) (Ix g) ℤ_[p]) i k := p2
  replace p4 : ∀ m : X.F → ℤ_[p], IsHom p ⊤ m → ∀ q, m q = ∑ k : Ix g, l k q * m (x k) := p4
  have p5 : ∀ (v : Ix g → ℤ_[p]) i, ∑ k : Ix g, l k (x i) * v k = v i := fun v i => by simp [p2, Matrix.one_apply, -Fintype.sum_sum_type]
  have p6 : ∀ v w, om p X.M.S.a X.M.S.b (surfaceCharacterOfAdditive (Y := Y) _ (p3 v)).1 (surfaceCharacterOfAdditive (Y := Y) _ (p3 w)).1 = sy v w := fun v w => Finset.sum_congr rfl fun i _ => by
    rw [← p5 v (.inl i), ← p5 v (.inr i), ← p5 w (.inl i), ← p5 w (.inr i)]; rfl
  let ρ : D →* Matrix (Ix g) (Ix g) ℤ_[p] := ⟨⟨fun e => .of fun i k => l k (κ e.1⁻¹ (x i)), Matrix.ext fun i j => by simp [p2]⟩,
    fun a b => Matrix.ext fun i j => by simpa [Matrix.mul_apply, -Fintype.sum_sum_type] using p4 _ (hk b.1⁻¹ _ (p1 j)) (κ a.1⁻¹ (x i))⟩
  have hρ : ∀ e i k, ρ e i k = l k (κ e.1⁻¹ (x i)) := fun _ _ _ => rfl
  have sp : ∀ e, symplecticAdjoint₂ (ρ e) * ρ e = 1 := fun e => preserves_symplecticForm_iff_adjoint_mul_eq_one.1 fun v w => by
    have := den_h2 X e.1⁻¹ _ _ (surfaceCharacterOfAdditive (Y := Y) _ (p3 v)).2 (surfaceCharacterOfAdditive (Y := Y) _ (p3 w)).2
    rw [hG.2.2.2 _ (inv_mem e.2), Units.val_one, one_mul, p6] at this
    exact this
  have : CompactSpace D := isCompact_iff_compactSpace.1 hG.2.1.isCompact
  have hc : Continuous ρ := continuous_pi fun i => continuous_pi fun j => (continuousOn_univ.1 (p1 j).1).comp (con.comp (continuous_subtype_val.inv.prodMk continuous_const))
  obtain ⟨m, m1, m2⟩ := hD
  have e : ∀ k q, (m k q).toAdd = l k q := fun k q => (p4 _ (isHom_toAdd_character (Y := Y) ⟨(m k).toMonoidHom, (m k).continuous⟩) q).trans (by simp [hx, m1 k, -Fintype.sum_sum_type])
  obtain ⟨n, hn⟩ := containsCongruenceSubgroup_of_zariskiDense (MonoidHom.mrange ρ) hp (zero_lt_two.trans_le (fibre_isProPSurfaceGroup X).1) (isCompact_range hc).isClosed (by
    rintro _ ⟨e, rfl⟩
    exact ⟨sp e, e⁻¹, by rw [← one_mul (ρ e⁻¹), ← sp e, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]⟩) fun B hB f hf => m2 f (fun u h1 c h2 => by
    rw [kc u c h2]
    refine (congrArg (MvPolynomial.eval · f) (funext fun y => ?_)).trans (hf _ ⟨⟨u⁻¹, D.inv_mem h1⟩, rfl⟩)
    rw [e, RingHom.mapMatrix_apply, Matrix.map_apply, hρ, inv_inv]; rfl) B hB
  refine ⟨n, fun u v b1 b2 => ?_⟩
  obtain ⟨e, ha⟩ := hn (.of fun i k => l k (Sum.elim u v i)) (fun v w => (b1 _ _ (surfaceCharacterOfAdditive (Y := Y) _ (p3 v)).2 (surfaceCharacterOfAdditive (Y := Y) _ (p3 w)).2).trans (p6 v w)) fun i j => by
    rw [Matrix.sub_apply, ← p2]
    have := b2 _ (surfaceCharacterOfAdditive (Y := Y) _ (p1 j)).2
    simp only [map_div, toAdd_div] at this
    rcases i with i | i
    exacts [(this i).1, (this i).2]
  have k : ∀ (t : Y.ContinuousPadicHom) i, t.1 (κ e.1⁻¹ (x i)) = t.1 (Sum.elim u v i) := fun t i =>
    (p4 _ (isHom_toAdd_character t) _).trans ((Finset.sum_congr rfl fun j _ => by rw [← hρ, ha]; rfl).trans (p4 _ (isHom_toAdd_character t) _).symm)
  exact ⟨e.1⁻¹, inv_mem e.2, fun t ht i => ⟨k ⟨t, ht⟩ (.inl i), k ⟨t, ht⟩ (.inr i)⟩⟩
theorem den_j (q : X.F) : X.M.j q ∈ den_E X := fun l _ y => by
  simp [CuspidalExtension.kernelConj_j_eq_conj]
def den_F (hp : p ≠ 2) (D : Subgroup X.E) (hI : X.HasInfiniteOrderExponent) (hG : X.IsGeometricSubgroup D) (hD : X.IsZariskiDenseInSymplectic D) : SurfaceGroupOuterActions.Fr p :=
  have : CompactSpace (den_E X) := isCompact_iff_compactSpace.1 ((den_E X).isClosed_of_isOpen (den_open X hp)).isCompact
  { Q := X.F, E := den_E X, g := g, a := X.M.S.a, b := X.M.S.b
    j := X.M.j.toMonoidHom.codRestrict _ (den_j X)
    κ := (CuspidalExtension.KernelConj X.M).comp (den_E X).subtype
    G := D.subgroupOf _
    χ := X.χ.comp (X.M.π.toMonoidHom.comp (den_E X).subtype)
    odd := hp
    pro := fun N o _ => X.M.S.pro ⟨N, o⟩
    sf := fibre_isProPSurfaceGroup X
    con := ⟨X.M.j.continuous.subtype_mk _, X.ct.comp (X.M.π.continuous.comp continuous_subtype_val),
      CuspidalExtension.continuous_kernelConj_apply X.M (continuous_subtype_val.comp continuous_fst) continuous_snd⟩
    inn := fun e q => ⟨Subtype.ext (CuspidalExtension.j_kernelConj X.M e q), CuspidalExtension.kernelConj_j_eq_conj X.M q, hG.2.2.1 q⟩
    geo := by
      refine ⟨hG.1.subgroupOf _, hG.2.1.preimage continuous_subtype_val, fun e h => hG.2.2.2 _ h, ?_⟩
      obtain ⟨x, hx⟩ := hI
      obtain ⟨e, rfl⟩ := X.M.surj x
      have := (den_E X).quotient_finite_of_isOpen (den_open X hp)
      obtain ⟨k, k0, -, hk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := den_E X) Subgroup.index_ne_zero_of_finite e
      by_contra f
      rw [not_infinite_iff_finite] at f
      have := (MonoidHom.range _).subtype.isOfFinOrder (@isOfFinOrder_of_finite _ _ f ⟨_, ⟨_, hk⟩, rfl⟩)
      exact hx ((isOfFinOrder_pow.1 (by rw [← map_pow, ← map_pow]; exact this)).resolve_right k0.ne')
    h2 := fun e => den_h2 X e
    sm := fun e => e.2
    op := by
      obtain ⟨N, h⟩ := den_op X hp D hG hD
      refine ⟨N + 1, fun u v b1 b2 => ?_⟩
      obtain ⟨e, he, k⟩ := h u v b1 fun l c i => (b2 l c i).imp (pow_dvd_pow _ N.le_succ).trans (pow_dvd_pow _ N.le_succ).trans
      refine ⟨⟨e, den_mem X hp e fun l c i => ?_⟩, he, k⟩
      rcases i with i | i
      · simpa [(k l c i).1] using (dvd_pow_self _ N.succ_ne_zero).trans (b2 l c i).1
      · simpa [(k l c i).2] using (dvd_pow_self _ N.succ_ne_zero).trans (b2 l c i).2 }
theorem den_holds : DenseActionFiniteOrbitClasses := fun p _ g X D hp hI hG hD q H hH h => by
  refine .inl (den_fr (den_F X hp D hI hG hD) q (H.comap ((den_E X).subtype.comp (D.subgroupOf _).subtype)) (fun z => hH ?_) fun u w => ?_)
  · refine Subgroup.relIndex_eq_zero_of_le_right ?_ ((Subgroup.index_comap _ _).symm.trans z)
    rintro _ ⟨u, rfl⟩
    exact u.2
  · obtain ⟨y, hy⟩ := h _ w
    change IsConj q (CuspidalExtension.KernelConj X.M u.1.1 q)
    exact isConj_iff.2 ⟨y, X.M.inj (by rw [map_mul, map_mul, map_inv, CuspidalExtension.j_kernelConj]; exact (hy ()).symm)⟩
end ProPGrothendieck.MarkedExtensions₂
