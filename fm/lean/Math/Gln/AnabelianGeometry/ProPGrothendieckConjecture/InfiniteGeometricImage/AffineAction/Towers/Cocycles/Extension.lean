import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Cocycles.InducedCocycle
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.QuotientGenus

noncomputable section
namespace ProPGrothendieck.SO.A.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover AbsoluteGrothendieck.UniformWeights ProPGrothendieck.SO.C ProPGrothendieck.IR
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem smallTowerExtension_of_rootTower (tx : RootTowerProperties) : SmallTowerExtensionStatement := by
  rintro p hp Y τ s q u₀ a b c d k bk O σ Γ u π ⟨o, ⟨pO, v0, an, nv, _⟩, two⟩ nn ⟨-, -, -, -, hπ, sπ, -, I, pa, m⟩ ⟨e, um⟩ dz
  classical
  obtain ⟨a1, a2, -⟩ := SO.U.t0_of p Y _ O (tx p Y τ s q u₀ a b c d k bk).1 o
  generalize ImageRootWeightZeroSubgroup (τ (.ofAdd 1)) s = X at *
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have oV i := (a1 i).1
  have aV := antitone_nat_of_succ_le fun i => (a1 i).2.2.1
  have lV i : FrattiniTowerStep X O i ≤ O := aV i.zero_le
  have lH i : FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := iInf_le _ i
  have cof : ∀ W : Set Y.Q, IsOpen W → ↑(FrattiniTowerIntersection X O) ⊆ W → ∃ i, ↑(FrattiniTowerStep X O i) ⊆ W := fun W w h => CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (FrattiniTowerStep X O i : Set Y.Q)) aV.directed_ge
    (fun i => Subgroup.isClosed_of_isOpen _ (oV i)) fun y z => w.mem_nhds (h (Subgroup.mem_iInf.2 (Set.mem_iInter.1 z)))
  let N := (FrattiniTowerIntersection X O).subgroupOf O
  have nN : N.Normal := ⟨fun z w y => Subgroup.mem_iInf.2 fun i => (nv i).1.conj_mem z (lH i w) y⟩
  have cj : ∀ (y : O) z, z ∈ N → y⁻¹ * z * y ∈ N := fun y z w => nN.conj_mem' z w y
  have cN : IsClosed (N : Set O) := IsClosed.preimage continuous_subtype_val (by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (oV i) : IsClosed (FrattiniTowerIntersection X O : Set Y.Q))
  have co : ∀ B : Subgroup O, IsOpen (B : Set O) → N ≤ B → ∃ i, RelativeTowerStep X O i ≤ B := fun B a b =>
    (cof _ (o.isOpenMap_subtype_val _ a) fun y w => ⟨⟨y, lH 0 w⟩, b w, rfl⟩).imp fun i c y w => by obtain ⟨z, m, e⟩ := c w; exact Subtype.ext e ▸ m
  have ho : ∀ {W : Subgroup Y.Q}, IsOpen (W : Set Y.Q) → ∀ y ∈ W, IsZeroExtendedHom W (I W y) := fun w y a => ((pa _ w).1 _).2 ⟨y, a, rfl⟩
  have kz : ∀ z ∈ N, π z = 0 → ∀ i (l : Y.Q → ℤ_[p]), IsZeroExtendedHom (FrattiniTowerStep X O i) l → l z = 0 := fun z w z0 i l hl => by
    obtain ⟨y, -, rfl⟩ := ((pa _ (oV i)).1 l).1 hl
    rw [(pa _ (oV i)).2.1, nn _ (lV i) (oV i) (lH i) (I _ z) fun W le ow h => ⟨_, (pa _ (oV i)).2.2.2.1 W le ow z (h w), fun r x => ?_⟩]
    · exact neg_zero
    obtain ⟨j, f⟩ := cof W ow h
    have g : ∀ v ∈ W, v⁻¹ * r * v ∈ FrattiniTowerIntersection X O := fun v t => cj ⟨v, lV i (le t)⟩ ⟨r, lH 0 x⟩ x
    refine (((pa _ ow).2.2.2.1 _ f (oV j) z (lH j w)).2.2 r fun v t => lH j (g v t)).trans (finsum_eq_zero_of_forall_eq_zero fun v => ?_)
    rw [← ((m ⟨_, lH 0 (g _ v.out.2)⟩ (g _ v.out.2)).2.2 z).2 w j, z0, map_zero]
    rfl
  have hπ' : SurfaceGroupFreeCover.IsContinuousHomOn N fun z : O => π z := ⟨hπ.1.comp continuous_subtype_val.continuousOn fun _ => id, fun y a z b => hπ.2 _ a _ b⟩
  have sπ' : ∀ w, ∃ z ∈ N, π z = w := fun w => let ⟨z, a, b⟩ := sπ.ge (Set.mem_univ w); ⟨⟨z, lH 0 a⟩, a, b⟩
  have ii : ∀ i (x : O), ∀ y ∈ N, ∀ n ∈ N, Γ.I i (Γ.ρ x (π y)) (π n) = I (FrattiniTowerStep X O i) y (x⁻¹ * n * x : O) := fun i x y a n b => by
    rw [← ((m (x⁻¹ * n * x) (cj x n b)).2.2 y).2 a i, ← (Γ.iv.1 i x (π y) _).1, ((m (x⁻¹ * n * x) (cj x n b)).2.2 x).1]
    simp [mul_assoc]
  have eq : ∀ {A : Type} [AddCommGroup A] [Module ℤ_[p] A] (f : Γ.M →ₗ[ℤ_[p]] A) (α : O →* Module.End ℤ_[p] A) (β : O → A), (∀ z ∈ N, f (π z) = β z) → (∀ y, ∀ n ∈ N, β (y * n * y⁻¹) = α y (β n)) →
      ∀ y w, f (Γ.ρ y w) = α y (f w) := fun f α β h g y w => by
    obtain ⟨z, a, rfl⟩ := sπ' w
    rw [((m z a).2.2 y).1, h z a, ← g y z a]
    exact h _ (nN.conj_mem z a y)
  obtain ⟨h, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y o
  refine false_of_forall_Fix_imp_Ext (c := e) pO (isProPSurfaceGroup_surfaceSystem_top sf) ⟨nN, cN, v0, fun i => ⟨(nv i).1, (nv i).2, (an i.lt_succ_self).le, Subgroup.comap_mono (lH i)⟩, co⟩ (fun i => (an i.lt_succ_self).ne) (fun A _ _ _ ⟨j, hj⟩ oA ht β hl ha he => ?_) ⟨0, ?_⟩
    fun Φ _ _ _ φ f1 f2 f3 f4 β g1 g2 => dz Φ (O.subtype.comp φ) f1 f2 (continuous_subtype_val.comp f3) (by rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 f4, ← MonoidHom.range_eq_map, O.range_subtype]) β g1 g2 0
  · let _ : Module (ZMod (p ^ j)) A := AddCommGroup.zmodModule hj
    let _ : Module ℤ_[p] A := Module.compHom A (PadicInt.toZModPow j)
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    have sc : ∀ a : A, Continuous fun r : ℤ_[p] => r • a := fun a => ((MM.isLocallyConstant_toZModPow₄ p j).comp (· • a)).continuous
    let α : O →* Module.End ℤ_[p] A := ⟨⟨fun y => ⟨DistribSMul.toAddMonoidHom A y, fun r a => ZMod.map_smul (DistribSMul.toAddMonoidHom A y) (PadicInt.toZModPow j r) a⟩, LinearMap.ext (one_smul _)⟩,
      fun y z => LinearMap.ext (mul_smul y z)⟩
    obtain ⟨W, γ, x1, x2, x3, g1, g2, -, x7⟩ := equivariant_hom_extends_to_open_subgroup N nN oA ht β hl ha he
    obtain ⟨i, le⟩ := co W x1 x2
    have tr : ∀ v ∈ RelativeTowerStep X O i, α v = 1 := fun v w => LinearMap.ext (x3 v (le w))
    obtain ⟨f, fc, fe⟩ := exists_continuous_linear_factor sc cN hπ' sπ' ⟨continuousOn_iff_continuous_restrict.2 hl.continuous, ha⟩ fun z w z0 => by
      obtain ⟨h, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y (oV i)
      have : CompactSpace (FrattiniTowerStep X O i) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (oV i)).isCompact
      let ι := Subgroup.inclusion (lV i)
      have pr : ProP p (FrattiniTowerStep X O i) := fun N n _ => by
        obtain ⟨j, w⟩ := Y.pro ⟨N.map (Subgroup.subtype _), (oV i).isOpenMap_subtype_val _ n⟩
        exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
      have ex : ∀ z : FrattiniTowerStep X O i, γ (ι z) = ∑ j, l j z • γ (ι (x j)) := SurfaceGroupOuterActions.M.mk_dense pr sf ((MonoidHom.mk' (fun z => Multiplicative.ofAdd (γ (ι z))) fun a b => by exact g2 (ι a) (le (show _ from a.2)) (ι b) (le (show _ from b.2))).eqLocus
        (.mk' (fun z => .ofAdd (∑ j, l j z • γ (ι (x j)))) fun a b => congrArg Multiplicative.ofAdd (by simp only [Subgroup.coe_mul, (B.1 _).1.2.2 _ a.2 _ b.2, add_smul, Finset.sum_add_distrib]; rfl)))
        (isClosed_eq (f := fun z => γ (ι z)) (g := fun z : FrattiniTowerStep X O i => ∑ j, l j z • γ (ι (x j))) (g1.continuous.comp (continuous_inclusion (lV i))) (continuous_finsetSum _ fun j _ => (sc _).comp ((B.1 j).1.1.comp continuous_subtype_val)))
        fun j => by
          rw [Sum.elim_comp_inl_inr]
          exact congrArg Multiplicative.ofAdd (by simp [show ∀ i, l i (x j) = _ from fun i => (B.1 i).2.2 j, -Fintype.sum_sum_type])
      exact (x7 z w).symm.trans ((ex ⟨z, lH i w⟩).trans (Finset.sum_eq_zero fun j _ => (congrArg (· • _) (kz z w z0 i _ (B.1 j).1)).trans (zero_smul _ _)))
    obtain ⟨L, hL⟩ := um A α f i sc fc tr (eq f α β fe he)
    simp only [← fe _, hL, IsLocallyConstant.iff_continuous]
    suffices ∃ φ : O → A, Continuous φ ∧ (∀ y z, φ (y * z) = φ y + α y (φ z)) ∧ ∀ n ∈ N, φ n = (L.map fun w => ∑ᶠ x : O ⧸ RelativeTowerStep X O i, Γ.I i (Γ.ρ x.out w.1) (π n) • α x.out w.2).sum from
      this.imp fun φ t => ⟨t.1, t.2.1, fun n w => by rw [t.2.2 n w, ← hL, fe n w]⟩
    clear hL
    induction L with
    | nil => exact ⟨0, continuous_const, by simp, by simp⟩
    | cons w L ih =>
      obtain ⟨φ, p1, p2, p3⟩ := ih
      obtain ⟨y, a, ey⟩ := sπ' w.1
      have t := ho (oV i) y (lH i a)
      have := (nv i).1
      obtain ⟨ψ, q1, q2, q3⟩ := exists_induced_cocycle sc (nv i).2 α tr (t.1.comp continuous_subtype_val) (fun y a z b => t.2.2 _ a _ b) w.2
      exact ⟨ψ + φ, q1.add p1, fun y z => by simp only [Pi.add_apply, p2, q2, map_add]; abel, fun n b => by
        simp only [Pi.add_apply, List.map_cons, List.sum_cons, p3 n b, q3 n (lH i b), ← ey, ii i _ y a n b]; rfl⟩
  obtain ⟨i1, i2, -, -, i5⟩ := pa O o
  obtain ⟨ε, hε⟩ := i5 h _ _ sf
  let S := Submodule.span ℤ_[p] (I O '' FrattiniTowerIntersection X O)
  have inv : ∀ {l : Y.Q → ℤ_[p]}, IsZeroExtendedHom O l → ∀ y n : O, l (y * n * y⁻¹ : O) = l n := fun t y n => by
    have a := t.2.2 _ (y * n * y⁻¹).2 _ y.2
    rw [← Subgroup.coe_mul, inv_mul_cancel_right, Subgroup.coe_mul, t.2.2 _ y.2 _ n.2, add_comm] at a
    exact (add_right_cancel a).symm
  have key : ∀ z ∈ O, ∃ z' ∈ O, (∀ n ∈ FrattiniTowerIntersection X O, I O z' n = 0) ∧ (p : ℤ_[p]) ^ e • I O z - I O z' ∈ S := fun z w => by
    have t := ho o z w
    have sc : ∀ a : ℤ_[p], Continuous fun r : ℤ_[p] => r • a := fun a => by fun_prop
    obtain ⟨f, fc, fe⟩ := exists_continuous_linear_factor sc cN hπ' sπ' (β := fun y => I O z y) ⟨(t.1.comp continuous_subtype_val).continuousOn, fun y _ z _ => t.2.2 _ y.2 _ z.2⟩ fun y a b => kz y a b 0 _ t
    obtain ⟨L, hL⟩ := um _ 1 f 0 sc fc (fun _ _ => rfl) (eq f 1 _ fe fun y n _ => inv t y n)
    obtain ⟨g, g1, g2⟩ : ∃ g ∈ S, ∀ n ∈ N, g n = (L.map fun w => ∑ᶠ x : O ⧸ RelativeTowerStep X O 0, Γ.I 0 (Γ.ρ x.out w.1) (π n) • (1 : O →* Module.End ℤ_[p] ℤ_[p]) x.out w.2).sum := by
      clear hL
      induction L with
      | nil => exact ⟨0, zero_mem _, by simp⟩
      | cons w L ih =>
        obtain ⟨g, g1, g2⟩ := ih
        obtain ⟨y, a, ey⟩ := sπ' w.1
        have : Subsingleton (O ⧸ RelativeTowerStep X O 0) := v0 ▸ QuotientGroup.subsingleton_quotient_top
        refine ⟨w.2 • I O y + g, add_mem (S.smul_mem _ (Submodule.subset_span ⟨y, a, rfl⟩)) g1, fun n b => ?_⟩
        rw [List.map_cons, List.sum_cons, ← g2 n b, finsum_eq_single _ ((1 : O) : O ⧸ RelativeTowerStep X O 0) fun x t => (t (Subsingleton.elim _ _)).elim, ← ey, ii 0 _ y a n b]
        have := inv (ho o y y.2) ((1 : O) : O ⧸ RelativeTowerStep X O 0).out⁻¹ n
        rw [inv_inv] at this
        exact congrArg (· + g n) ((mul_comm _ _).trans (congrArg (· * w.2) this.symm))
    obtain ⟨z', a, b⟩ := (i1 ((p : ℤ_[p]) ^ e • I O z - g)).1 (Ho_of_mem_span (sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span t)) (Submodule.span_mono (by rintro _ ⟨y, a, rfl⟩; exact ho o y (lH 0 a)) g1)))
    refine ⟨z', a, fun n c => ?_, by rwa [b, sub_sub_cancel]⟩
    have := (g2 ⟨n, lH 0 c⟩ c).trans (hL _).symm
    rw [fe _ c] at this
    simp [b, this]
  have p0 : (p : ℤ_[p]) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)
  obtain ⟨y, y1, y2, z, z1⟩ : ∃ y ∈ O, (∀ n ∈ FrattiniTowerIntersection X O, I O y n = 0) ∧ ∃ z, I O y z ≠ 0 := by
    by_contra! w
    obtain ⟨F, li, hF⟩ := two 0
    refine li.ne_zero 0 (funext fun z => by_contra fun n => ?_)
    obtain ⟨F1, F2⟩ := hF 0
    obtain ⟨z', a, b, c⟩ := key z (by_contra fun t => n (F1.2.1 z t))
    choose v _ hv using fun j => (i1 _).1 (B.1 j).1
    have la : ∀ y, ∑ j, zC p (I O y (v j)) * F 0 (x j) = -F 0 y := fun y => by simp only [B.2 _ F1 y, ← hv, i2 y, map_neg, neg_mul, Finset.sum_neg_distrib]; rfl
    have : ∀ g ∈ S, ∑ j, zC p (g (v j)) * F 0 (x j) = 0 := fun g t => by
      induction t using Submodule.span_induction with
      | mem _ t => obtain ⟨y, t, rfl⟩ := t; rw [la, F2 y (a2 _ o (lH 0) t), neg_zero]
      | zero => simp
      | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
      | smul r _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]
    have := this _ c
    simp only [Pi.sub_apply, Pi.smul_apply, w z' a b, sub_zero, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, la] at this
    exact mul_ne_zero ((map_ne_zero_iff _ zC_injective).2 p0) (neg_ne_zero.2 n) this
  obtain ⟨z', a, b, c⟩ := key z (by_contra fun t => z1 ((ho o y y1).2.1 z t))
  have : ∀ g ∈ S, g y = 0 := fun g t => (Submodule.span_le (p := LinearMap.ker (LinearMap.proj y : (Y.Q → ℤ_[p]) →ₗ[ℤ_[p]] _))).2 (by rintro _ ⟨n, t, rfl⟩; exact (i2 n y).trans (neg_eq_zero.2 (y2 n t))) t
  have dn : ∀ y ∈ O, (∀ n ∈ FrattiniTowerIntersection X O, I O y n = 0) → IsContinuousHomKilling p ⊤ N fun z : O => I O y z := fun y a b => ⟨⟨((ho o y a).1.comp continuous_subtype_val).continuousOn, fun v _ z _ => (ho o y a).2.2 _ v.2 _ z.2⟩, fun n => b n⟩
  rw [v0]
  refine ⟨h, _, _, _, _, isProPSurfaceGroup_surfaceSystem_top sf, dn y y1 y2, dn z' a b, fun w => mul_ne_zero p0 z1 ?_⟩
  have e1 : I O y z' = 0 := (hε y z').trans (mul_eq_zero_of_right _ w)
  have e2 : (p : ℤ_[p]) ^ e * I O z y - I O z' y = 0 := this _ c
  rw [i2 z, i2 z', e1] at e2
  linear_combination -e2
end ProPGrothendieck.SO.A.B
