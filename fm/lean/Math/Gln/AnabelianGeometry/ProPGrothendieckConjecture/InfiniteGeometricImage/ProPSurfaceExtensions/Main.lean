import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.OpenCentralizer
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.NormVanishing

noncomputable section
namespace ProPGrothendieck.SO.D
open MulAut Subgroup Topology Multiplicative Filter AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SO.V ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open AbsoluteGrothendieck.SurfaceGroupFreeCover (IsCofinalOpenNormalTower)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {G : Type} [Group G] {V O : Subgroup G} {l : G → ℂ_[p]}
variable (V l) in
def dmA : Prop := ∀ y ∈ V, ∀ z ∈ V, l (y * z) = l y + l z
def dmA.h (h : dmA V l) : V →* Multiplicative ℂ_[p] := .mk' (fun y => ofAdd (l y)) fun a b => h _ a.2 _ b.2
theorem dmA.cj (h : dmA V l) {g y} (a : g ∈ V) (b : y ∈ V) : l (g * y * g⁻¹) = l y := show h.h (⟨g, a⟩ * ⟨y, b⟩ * ⟨g, a⟩⁻¹) = h.h ⟨y, b⟩ by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
theorem dmA.dv (h : dmA V l) {g y} (a : g ∈ V) (b : y ∈ V) : l (g * y⁻¹) = l g - l y := eq_sub_of_add_eq (by rw [← h _ (mul_mem a (inv_mem b)) _ b, inv_mul_cancel_right])
theorem dmA.sm {k} {l : Fin k → G → ℂ_[p]} (h : ∀ i, dmA V (l i)) (c : Fin k → ℂ_[p]) : dmA V fun y => ∑ i, c i * l i y := fun y a z b => by simp [h _ y a z b, mul_add, Finset.sum_add_distrib]
variable [TopologicalSpace G] [MeasureValuedCocycles.Pf G]
theorem dmA.pw (h : dmA V l) (o : IsOpen (O : Set G)) {y} (m : y ∈ V) (z : ∀ n : ℕ, y ^ n ∈ O → l (y ^ n) = 0) : l y = 0 := by
  obtain ⟨n, n0, -, q⟩ := O.exists_pow_mem_of_index_ne_zero (finiteIndex_of_isOpen_subgroup o).index_ne_zero y
  simpa [n0.ne'] using show n • l y = 0 from (map_pow h.h ⟨y, m⟩ n).symm.trans (z n q)
theorem dense_closure_of_characters_trivial (pr : ProP p G) {A : Set G} (h : ∀ χ : G →* Multiplicative (ZMod p), IsLocallyConstant (χ.comp (⊤ : Subgroup G).subtype) → (∀ a ∈ A, χ a = 1) → χ.comp (⊤ : Subgroup G).subtype = 1) : Dense (Subgroup.closure A : Set G) := by_contra fun d => by
  obtain ⟨χ, c, u, k⟩ := exists_character_of_not_dense pr d
  obtain ⟨g, e⟩ := u (ofAdd 1)
  exact (one_ne_zero (α := ZMod p)) (ofAdd.injective (e.symm.trans (DFunLike.congr_fun (h χ ((IsLocallyConstant.iff_continuous _).2 (c.comp continuous_subtype_val)) fun a m => k (Subgroup.subset_closure m)) ⟨g, trivial⟩)))
omit hp in
theorem firstCountable_of_dense_closure_range {n} {x : Fin n → G} (d : Dense (Subgroup.closure (Set.range x) : Set G)) : FirstCountableTopology G := by
  have := (FreeGroup.toWord_injective (α := Fin n)).countable
  have : Group.FG (FreeGroup (Fin n)) := Group.fg_iff.2 ⟨_, FreeGroup.closure_range_of _, Set.finite_range _⟩
  rw [← FreeGroup.range_lift_eq_closure] at d
  have : (𝓝 (1 : G)).IsCountablyGenerated := HasCountableBasis.isCountablyGenerated (p := fun S : Finset (FreeGroup (Fin n)) => _root_.closure (FreeGroup.lift x '' (Subgroup.closure (S : Set (FreeGroup (Fin n))) : Set _)) ∈ 𝓝 1) (s := fun S => _root_.closure (FreeGroup.lift x '' (Subgroup.closure (S : Set (FreeGroup (Fin n))) : Set _))) ⟨⟨fun W => ⟨fun w => by
    obtain ⟨N, o, -, le⟩ := exists_open_normal_subset₂ isOpen_interior (mem_interior_iff_mem_nhds.2 w)
    have := finiteIndex_of_isOpen_subgroup o
    have : (N.comap (FreeGroup.lift x)).FiniteIndex := ⟨by rw [index_comap]; exact FiniteIndex.index_ne_zero⟩
    obtain ⟨S, e⟩ := (Group.fg_iff_subgroup_fg _).1 (fg_of_index_ne_zero (N.comap (FreeGroup.lift x)))
    exact ⟨S, by rw [e]; exact mem_of_superset (o.mem_nhds N.one_mem) (DenseRange.subset_closure_image_preimage_of_isOpen d o), by rw [e]; exact (closure_minimal (Set.image_preimage_subset _ _) (isClosed_of_isOpen N o)).trans (le.trans interior_subset)⟩, fun ⟨_, a, b⟩ => mem_of_superset a b⟩⟩, Set.to_countable _⟩
  exact ⟨fun g => map_mul_left_nhds_one g ▸ inferInstance⟩
end
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {m : Y.Q → ℂ_[p]}
theorem exists_padic_character_ne_one_of_Ho (o : IsOpen (U : Set Y.Q)) (h : IsZeroExtendedHom U m) {y : U} (n : m y ≠ 0) : ∃ α : U →* Multiplicative ℤ_[p], Continuous α ∧ α y ≠ 1 ∧ ∀ z : U, m z = 0 → α z = 1 := by
  obtain ⟨g, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨φ, k⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 n)
  obtain ⟨c, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun i => φ (m (x i))
  choose r e using e
  have q : ∀ z, algebraMap ℤ_[p] ℚ_[p] (∑ i, l i z * r i) = c.1 • φ (m z) := fun z => by
    rw [b.2 m h z, map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, e, mul_smul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def (algebraMap ℤ_[p] ℚ_[p] _)]; rfl
  refine ⟨.mk' (fun z => ofAdd (∑ i, l i z * r i)) fun a d => by simp [(b.1 _).1.2.2 _ a.2 _ d.2, add_mul, Finset.sum_add_distrib], show Continuous fun z : U => ∑ i, l i z * r i from continuous_finsetSum _ fun i _ => ((b.1 i).1.1.comp continuous_subtype_val).mul continuous_const,
    fun w => smul_ne_zero (nonZeroDivisors.coe_ne_zero c) k ((q y).symm.trans ((congrArg _ w).trans (map_zero _))), fun z w => Subtype.ext ((q z).trans (by rw [w, map_zero, smul_zero]; rfl))⟩
theorem lg_eq_zero_of_fixed {k : MulAut Y.Q} (h : m ∘ k = m) : HyperbolicCurves.lg k m = 0 := funext fun u => by
  simp only [HyperbolicCurves.lg, show ∀ n : ℕ, m ((k ^ n) u) = m u from fun n => congrFun (comp_pow_eq_of_comp_eq h n) u, sub_self, mul_zero]; exact tendsto_const_nhds.limUnder_eq
theorem noFixedClassOnDeepTowers_of (t0 : T0) (t1 : SO.U.T1) (r1 : R1) (ci : InfiniteIndexClosedSubgroups) (cd : FixedFamilyGivesSurface) (en : FormsDependentOnKernel) : NoFixedClassOnDeepTowers₂ := by
  intro p hp Y X t U l tw sm hm vu ks xp cU hl nl gr
  classical
  by_contra! bad
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := (ci p Y).1
  obtain ⟨U₁, c₁, n, N, ⟨j, nz, rfl⟩, f, hf, li⟩ : ∃ O, IsOpenCharacteristicSubgroup O ∧ ∃ (n : ℕ) (N : _), IsUnipotentLogarithm O (t ^ n) N ∧ ∃ l : Fin 2 → Y.Q → ℂ_[p], (∀ i, IsZeroExtendedHom O (l i)) ∧ LinearIndependent ℂ_[p] (N ∘ l) := by
    by_contra! h
    obtain ⟨n, n0, e⟩ := r1 p Y t hm vu h U cU
    obtain ⟨G, a, -, b, c⟩ := A.gr_ad Y
    exact smul_ne_zero (Nat.cast_ne_zero.2 n0) nl ((c t (a t sm) l n (A.growth_property_of_homomorphism b cU.1 hl)).symm.trans (lg_eq_zero_of_fixed (e l hl)))
  have cm : ∀ {V : Subgroup Y.Q} {m : Y.Q → ℂ_[p]} (g : Y.Q) (c : ℂ_[p]), V.Normal → dmA V m → dmA V fun z => c * (m (g * z * g⁻¹) - m z) := fun g c n h y a z b => by
    beta_reduce; rw [← conj_mul, h _ (n.conj_mem _ a g) _ (n.conj_mem _ b g), h _ a _ b]; ring
  obtain ⟨V₀, c₀, L, hL, iL⟩ : ∃ V, IsOpenCharacteristicSubgroup V ∧ ∃ L : Fin 3 → Y.Q → ℂ_[p], (∀ i, dmA V (L i) ∧ Continuous (L i) ∧ ∀ b ∈ X V, L i b = 0) ∧ ∀ c : Fin 3 → ℂ_[p], (∀ y ∈ V, ∑ i, c i * L i y = 0) → c = 0 := by
    generalize 3 = k
    induction k with
    | zero => exact ⟨U, cU, ![], nofun, fun _ _ => Subsingleton.elim _ _⟩
    | succ k ih =>
      obtain ⟨V, cV, L, hL, iL⟩ := ih
      have := mt (gr V (normal_of_Cr cV)) fun e => nl (lg_eq_zero_of_fixed (by rw [(Ho_indicator_and_eq_zero_of_restrict hl cV.1 (e ▸ bot_le)).2 fun y q => by rw [Subgroup.mem_bot.1 (e.le q)]; simpa using hl.2.2 1 (one_mem _) 1 (one_mem _)]; rfl))
      push Not at this
      obtain ⟨V', n', o', g, mg, y, my, q⟩ := this
      rw [(tw.1 V' o').1] at q
      push Not at q
      obtain ⟨m, a, b, q⟩ := q (mul_mem (n'.conj_mem _ my g) (inv_mem my))
      obtain ⟨W, cW, lW⟩ := exists_Cr_subset_of_isOpen Y (cV.1.inter o') ⟨one_mem _, one_mem _⟩
      refine ⟨W, cW, Fin.cons m L, Fin.cases ⟨fun y u z v => a.2.2 y (lW u).2 z (lW v).2, a.1, fun z u => b z ((tw.1 V' o').2 W (fun _ u => (lW u).2) cW.1 u)⟩ fun i => ⟨fun y u z v => (hL i).1 y (lW u).1 z (lW v).1, (hL i).2.1,
        fun z u => (hL i).2.2 z ((tw.1 V cV.1).2 W (fun _ u => (lW u).1) cW.1 u)⟩, fun c e => ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at e
      have s := dmA.sm (fun i => (hL i).1) fun i => c i.succ
      have c0 := (mul_eq_zero.1 ((cm g (c 0) n' a.2.2).pw cW.1 my fun n u => by linear_combination e _ ((normal_of_Cr cW).conj_mem _ u g) - e _ u - s.cj mg (lW u).1)).resolve_right (dmA.dv a.2.2 (n'.conj_mem _ my g) my ▸ q)
      exact funext (Fin.cases c0 (congrFun (iL _ fun y u => s.pw cW.1 u fun n v => by simpa [c0] using e _ v)))
  replace iL : ∀ O : Subgroup Y.Q, IsOpen (O : Set Y.Q) → ∀ c : Fin 3 → ℂ_[p], (∀ y ∈ O, ∑ i, c i * L i y = 0) → c = 0 := fun O o c e => iL c fun y u => (dmA.sm (fun i => (hL i).1) c).pw o u fun _ => e _
  obtain ⟨U₂, c₂, l₂⟩ := exists_Cr_subset_of_isOpen Y (c₁.1.inter c₀.1) ⟨one_mem _, one_mem _⟩
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ c₂.1)
  obtain ⟨s, ds⟩ := fg_sub (s := Finset.univ.image (Sum.elim Y.a Y.b)) (fun y => SurfaceGroupOuterActions.M.mk_dense (proP_surfaceGroup Y) Y.sf (Subgroup.closure _).topologicalClosure (isClosed_topologicalClosure _) (fun i => le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) y) c₂.1
  have := finite_continuous_zmod_characters_of_dense (p := p) ds
  let Z : {V : Subgroup Y.Q // V.Normal ∧ IsOpen (V : Set Y.Q)} → Subgroup Y.Q := fun V =>
    { carrier := {g | ∀ m : Y.Q → ℂ_[p], IsZeroExtendedHom V m → (∀ b ∈ X V, m b = 0) → ∀ y ∈ V.1, m (g * y * g⁻¹) = m y}
      mul_mem' := fun {g h} a b m u v y w => by rw [← b m u v y w, ← a m u v _ (V.2.1.conj_mem _ w h)]; congr 1; group
      one_mem' := fun _ _ _ _ _ => by simp
      inv_mem' := fun {g} a m u v y w => by rw [← a m u v _ (V.2.1.conj_mem _ w g⁻¹)]; congr 1; group }
  have zZ := gr (⨅ V, Z V) ⟨fun g a h => Subgroup.mem_iInf.2 fun V m u v y w => by
      have := V.2.1
      simpa [mul_assoc] using Subgroup.mem_iInf.1 a V _ (A.gr_hc V.2.2 this u h) (fun b r => v _ (Normal.map_conj_eq V.1 h ▸ tw.2 _ ⟨h, rfl⟩ V V.2.2 b r :)) _ (this.conj_mem' _ w h)⟩
    fun V n o g a y w => ((tw.1 V o).1 _).2 ⟨mul_mem (n.conj_mem _ w g) (inv_mem w), fun m u v => by rw [dmA.dv u.2.2 (n.conj_mem _ w g) w, Subgroup.mem_iInf.1 a ⟨V, n, o⟩ m u v y w, sub_self]⟩
  obtain ⟨J, hJ⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed ((c₂.1.isOpenMap_subtype_val _ (isOpen_iInter_of_finite fun β : {χ : U₂ →* Multiplicative (ZMod p) // Continuous χ} => (isOpen_discrete {1}).preimage β.2)).isClosed_compl.isCompact) (fun V => (Z V : Set Y.Q))
    (fun V => by
      change IsClosed {g : Y.Q | ∀ m : Y.Q → ℂ_[p], IsZeroExtendedHom V m → (∀ b ∈ X V, m b = 0) → ∀ y ∈ V.1, m (g * y * g⁻¹) = m y}; simp only [Set.setOf_forall]
      exact isClosed_iInter fun m => isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq (u.1.comp (by fun_prop)) continuous_const)
    (Set.eq_empty_of_forall_notMem fun g q => q.1 ⟨1, by simp, (Subgroup.mem_bot.1 (zZ.le (Subgroup.mem_iInf.2 (Set.mem_iInter.1 q.2)))).symm⟩)
  obtain ⟨W, cW, lW⟩ := exists_Cr_subset_of_isOpen Y (c₂.1.inter (isOpen_biInter_finset (s := J) fun V _ => V.2.2)) ⟨one_mem _, Set.mem_iInter₂.2 fun V _ => one_mem V.1⟩
  obtain ⟨O, le, cr, q⟩ := bad W cW
  refine q fun Φ _ _ _ φ pΦ fΦ cφ rφ β fa fi => by_contra fun ne => ?_
  obtain ⟨a1, a2, -⟩ := t0 p Y _ O tw cr.1
  obtain ⟨M, M0, q, mq, tu⟩ := t1 p Y _ O t tw cr.1 hm.1 vu ks xp
  replace tu := fun y => ((tu _ rfl).1.2 y).2
  generalize hV : FrattiniTowerStep X O = V at a1 fa fi ne
  have V0 : V 0 = O := hV ▸ rfl
  have hH : ∀ y, y ∈ FrattiniTowerIntersection X O ↔ ∀ i, y ∈ V i := fun y => hV ▸ Subgroup.mem_iInf
  have st : ∀ i, V (i + 1) = V i → ∀ j, V (j + i) = V i := fun i e j => j.rec (congrArg V (zero_add i)) fun j w => by rw [Nat.succ_add, ← hV, t0_s, hV, w, ← hV, ← t0_s, hV, e]
  generalize FrattiniTowerIntersection X O = H at *
  have oV i := (a1 i).1
  have an := antitone_nat_of_succ_le fun i => (a1 i).2.2.1
  have lV i : V i ≤ O := (an i.zero_le).trans_eq V0
  have lH i : H ≤ V i := fun y m => (hH y).1 m i
  have nO := normal_of_Cr cr
  have cj i y : IsOpenInvariant (conj y) (V i) := ⟨oV i, fun z => by
    have := (a1 i).2.2.2 (conj y) (hasMultiplier_conj_one y).1 (tw.2 _ ⟨y, rfl⟩) (Subgroup.Normal.map_conj_eq O y)
    exact (this ▸ Subgroup.mem_map_iff_mem (f := (conj y).toMonoidHom) (conj y).injective :)⟩
  have nV i : (V i).Normal := ⟨fun z m y => ((cj i y).2 z).2 m⟩
  have nH : H.Normal := ⟨fun z m y => (hH _).2 fun i => (nV i).conj_mem z (lH i m) y⟩
  have T : IsCofinalOpenNormalTower (H.subgroupOf O) fun i => (V i).subgroupOf O := ⟨nH.subgroupOf O, IsClosed.preimage continuous_subtype_val (show IsClosed (H : Set Y.Q) from
    (Set.ext fun y => (hH y).trans Set.mem_iInter.symm : (H : Set Y.Q) = ⋂ i, V i) ▸ isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (oV i)), by simp [V0],
    fun i => ⟨(nV i).subgroupOf O, (oV i).preimage continuous_subtype_val, Subgroup.comap_mono (a1 i).2.2.1, Subgroup.comap_mono (lH i)⟩, fun B a b =>
      (CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (V i : Set Y.Q)) an.directed_ge (fun i => Subgroup.isClosed_of_isOpen _ (oV i)) fun y w => (cr.1.isOpenMap_subtype_val _ a).mem_nhds
        ⟨⟨y, lV 0 (Set.mem_iInter.1 w 0)⟩, b ((hH y).2 (Set.mem_iInter.1 w)), rfl⟩).imp fun i c y w => by obtain ⟨z, m, e⟩ := c w; exact Subtype.ext e ▸ m⟩
  have O2 : O ≤ U₂ := fun y m => (lW (le m)).1
  have kH : ∀ i, ∀ y ∈ H, L i y = 0 := fun i y m => (hL i).2.2 y (a2 _ c₀.1 (fun z u => (l₂ (O2 (lV 0 (lH 0 u)))).2) m)
  obtain ⟨d, x, fx⟩ := id fΦ
  have := firstCountable_of_dense_closure_range (x := fun i => (x i).1) (dense_closure_of_characters_trivial pΦ fun χ c k => (fx _ (.of_card (n := 1) (by simp)) 1).unique ⟨c, fun i => k _ ⟨i, rfl⟩⟩ ⟨.const 1, fun _ => rfl⟩)
  obtain ⟨i, g, g1, Γ, _, _, _, _, _, _, π, a, b, ⟨cπ, sπ, kπ⟩, sf⟩ := cd p Φ pΦ (H.comap φ) (fun i => (V i).comap φ) β Y.odd fΦ (AbsoluteGrothendieck.SurfaceGroupFreeCover.tower_comap_of_surjective (φ.codRestrict O fun z => rφ.le ⟨z, rfl⟩) (cφ.subtype_mk _) (fun y => (rφ.ge y.2).imp fun _ => Subtype.ext) T :)
    (fun i e => one_ne_zero (congrFun (iL _ (oV i) 1 fun y m => Finset.sum_eq_zero fun k _ => by
      rw [kH k y ((hH y).2 fun r => an (r.le_add_right i) ((st i (le_antisymm (an i.le_succ) fun z u => (rφ.ge (lV i u)).elim fun w s => s ▸ e.ge (show φ w ∈ V i from s ▸ u)) r).ge m)), mul_zero]) 0)) fa fi ne
  have : MeasureValuedCocycles.Pf Γ := {}
  have := profinite_of_isClosed₃ (U := (V i).comap φ) ((isClosed_of_isOpen _ (oV i)).preimage cφ)
  have pΓ : ProP p Γ := fun N o n => by simpa [index_comap_of_surjective N sπ] using pro_sub pΦ _ (N.comap π) (o.preimage cπ) inferInstance
  have sV : ∀ y ∈ V i, ∃ v : (V i).comap φ, φ v = y := fun y m => (rφ.ge (lV i m)).elim fun w s => ⟨⟨w, show φ w ∈ V i from s ▸ m⟩, s⟩
  have g2 : 2 ≤ g := g1.lt_of_ne fun e => by
    subst e
    choose F cF eF using fun k => exists_continuous_factor_of_ker_le π cπ sπ (.mk' (fun v => ofAdd (L k (φ v))) fun u v => (congrArg (L k) (φ.map_mul u v)).trans ((hL k).1 _ (l₂ (O2 (lV i u.2))).2 _ (l₂ (O2 (lV i v.2))).2)) ((hL k).2.1.comp (cφ.comp continuous_subtype_val)) fun v m => kH k _ ((kπ v).1 m)
    have := (Fintype.linearIndependent_iff.2 fun c e => congrFun (iL _ (oV i) c fun y m => by
      obtain ⟨v, rfl⟩ := sV y m
      have := Continuous.ext_on (dense_closure_of_characters_trivial pΓ (A := {(a 0).1, (b 0).1}) fun χ c k => (sf.2 _ (.of_card (n := 1) (by simp)) 1 1 (by simp)).unique ⟨c, Fin.forall_fin_one.2 (k _ (.inl rfl)), Fin.forall_fin_one.2 (k _ (.inr rfl))⟩ ⟨.const 1, fun _ => rfl, fun _ => rfl⟩)
        (continuous_ofAdd.comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_toAdd.comp (cF k)))) continuous_const (MonoidHom.eqOn_closure (f := .mk' (fun z => ofAdd (∑ k, c k * (F k z).toAdd)) fun u v => by simp [mul_add, Finset.sum_add_distrib]) (g := 1) (by
          rintro _ (rfl | rfl); exacts [(Finset.sum_apply 0 _ _).symm.trans (congrFun e 0), (Finset.sum_apply 1 _ _).symm.trans (congrFun e 1)]))
      exact (Finset.sum_congr rfl fun k _ => congrArg (c k * toAdd ·) (eF k v).symm).trans (congrFun this (π v))) : LinearIndependent ℂ_[p] fun k => ![(F k (a 0)).toAdd, (F k (b 0)).toAdd]).fintype_card_le_finrank
    simp at this
  let Y' : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := ⟨Γ, g, _, _, Y.odd, fun N => (pΓ _ (have := finiteIndex_of_isOpen_subgroup N.isOpen; isOpen_of_isClosed_of_finiteIndex _ (normalCore_isClosed _ N.isClosed)) inferInstance).elim fun e r => ((Nat.dvd_prime_pow hp.1).1 ((index_dvd_of_le (normalCore_le N.toSubgroup)).trans r.dvd)).imp fun _ => And.right,
    isProPSurfaceGroup_comp_equiv topEquiv continuous_subtype_val (continuous_id.subtype_mk _) (a := a) (b := b) ⟨g2, sf.1, fun P _ _ r α β e => by simpa only [funext_iff, Function.comp_apply] using sf.2 P r α β e⟩⟩
  let K : Subgroup U₂ :=
    { carrier := {u | ∀ y ∈ V i, u.1 * y * u.1⁻¹ * y⁻¹ ∈ H}
      mul_mem' := fun {u v} r s y m => by simpa [mul_assoc] using mul_mem (r _ ((nV i).conj_mem _ m v)) (s y m)
      one_mem' := fun _ _ => by simp
      inv_mem' := fun {u} r y m => by simpa [mul_assoc] using inv_mem (r _ ((nV i).conj_mem' _ m u)) }
  have : K.Normal := ⟨fun u r v y m => by simpa [mul_assoc] using nH.conj_mem _ (r _ ((nV i).conj_mem' _ m v)) v⟩
  have := profinite_quo K (by
    change IsClosed {u : U₂ | ∀ y ∈ V i, u.1 * y * u.1⁻¹ * y⁻¹ ∈ H}; simp only [Set.setOf_forall, hH]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun k => (isClosed_of_isOpen _ (oV k)).preimage (by fun_prop))
  have HK : ∀ u : U₂, u.1 ∈ H → u ∈ K := fun u m y _ => by simpa [mul_assoc] using mul_mem m (nH.conj_mem _ (inv_mem m) y)
  have KH : ∀ u ∈ K, u.1 ∈ V i → u.1 ∈ H := fun u r m => by
    obtain ⟨v, e⟩ := sV _ m
    exact e ▸ (kπ v).1 (eq_of_conj_eq_conj (Y := Y') (z := 1) (MulEquiv.ext (sπ.forall.2 fun w => by simpa [mul_inv_eq_one] using (kπ (v * w * v⁻¹ * w⁻¹)).2 (by simpa [Subgroup.mem_comap, e] using r _ w.2))))
  let ι : (V i).comap φ →* U₂ := (φ.comp (Subgroup.subtype _)).codRestrict U₂ fun v => O2 (lV i v.2)
  obtain ⟨j', cj', ej⟩ := exists_continuous_factor_of_ker_le π cπ sπ ((QuotientGroup.mk' K).comp ι) (QuotientGroup.continuous_mk.comp ((cφ.comp continuous_subtype_val).subtype_mk _)) fun v m => (QuotientGroup.eq_one_iff _).2 (HK _ ((kπ v).1 m))
  have rj : j'.range = ((V i).subgroupOf U₂).map (QuotientGroup.mk' K) := le_antisymm (by rintro _ ⟨z, rfl⟩; obtain ⟨v, rfl⟩ := sπ z; exact ⟨ι v, v.2, (ej v).symm⟩) (by
    rintro _ ⟨u, m, rfl⟩; obtain ⟨v, e⟩ := sV _ m; exact ⟨π v, (ej v).trans (congrArg (QuotientGroup.mk' K) (Subtype.ext e))⟩)
  have h0 : IsZeroExtendedHom U₂ (Set.indicator U₂ (L 0)) := ⟨(hL 0).2.1.indicator (by simp [IsClopen.frontier_eq ⟨isClosed_of_isOpen _ c₂.1, c₂.1⟩]), fun y => (Set.indicator_of_notMem · _), fun y u z v => by
    rw [Set.indicator_of_mem u, Set.indicator_of_mem v, Set.indicator_of_mem (U₂.mul_mem u v), (hL 0).1 y (l₂ u).2 z (l₂ v).2]⟩
  obtain ⟨y₀, n₀⟩ : ∃ y : U₂, Set.indicator U₂ (L 0) y ≠ 0 := not_forall.1 fun e => by simpa using congrFun (iL _ c₂.1 (Pi.single 0 1) fun y m => by simpa [Fin.sum_univ_succ, m] using e ⟨y, m⟩) 0
  obtain ⟨α, cα, nα, kα⟩ := exists_padic_character_ne_one_of_Ho c₂.1 h0 n₀
  have sK := QuotientGroup.mk'_surjective K
  obtain ⟨α', cα', eα⟩ := exists_continuous_factor_of_ker_le (QuotientGroup.mk' K) QuotientGroup.continuous_mk sK α cα fun u r => kα u ((Set.indicator_of_mem u.2 _).trans ((hL 0).1.pw (oV i) (l₂ u.2).2 fun n m => kH 0 _ (KH (u ^ n) (pow_mem ((QuotientGroup.eq_one_iff u).1 r) n) m)))
  have : FirstCountableTopology U₂ := IsInducing.subtypeVal.firstCountableTopology
  obtain ⟨c, c', cn, e⟩ := en p (U₂ ⧸ K) (proP_finitelyGenerated_of_surjective (pro_sub (proP_surfaceGroup Y) U₂) ds _ QuotientGroup.continuous_mk sK).1 Y' j' cj' ((injective_iff_map_eq_one _).2 (sπ.forall.2 fun v r => (kπ v).2 (KH _ ((QuotientGroup.eq_one_iff _).1 ((ej v).symm.trans r)) v.2)))
    (rj ▸ QuotientGroup.isOpenMap_coe _ ((oV i).preimage continuous_subtype_val)) (rj ▸ ((nV i).subgroupOf _).map _ sK) (eq_bot_iff.2 fun z r => by
      obtain ⟨u, rfl⟩ := sK z
      exact (QuotientGroup.eq_one_iff _).2 fun y m => KH (u * ⟨y, O2 (lV i m)⟩ * u⁻¹ * ⟨y, O2 (lV i m)⟩⁻¹) ((QuotientGroup.eq_one_iff _).1 (by simpa [mul_inv_eq_iff_eq_mul] using (r _ (rj.ge ⟨⟨y, O2 (lV i m)⟩, m, rfl⟩)).symm)) (mul_mem ((nV i).conj_mem _ m u) (inv_mem m)))
    Y U₂ _ α' c₂.1 QuotientGroup.continuous_mk sK cα' (fun r => nα (by rw [← eα, r]; rfl)) (fun χ r u w => by
      obtain ⟨v, s, k⟩ := not_not.1 fun k => hJ.le ⟨k, Set.mem_iInter₂.2 fun V' k m mo mx y my => by
        have lo : O ≤ V' := fun z u => Set.mem_iInter₂.1 (lW (le u)).2 V' k
        simpa [sub_eq_zero] using (cm u.1 1 V'.2.1 mo.2.2).pw (oV i) my fun n s => by
          rw [one_mul, ← dmA.dv mo.2.2 (V'.2.1.conj_mem _ (pow_mem my n) _) (pow_mem my n)]
          exact mx _ (a2 _ V'.2.2 ((lH 0).trans ((lV 0).trans lo)) ((QuotientGroup.eq_one_iff u).1 w _ s))⟩
      exact Subtype.ext k ▸ Set.mem_iInter.1 s ⟨χ, r⟩) _ _ (Ho_indicator_and_eq_zero_of_restrict (hf 0) c₂.1 fun _ u => (l₂ u).1).1 (Ho_indicator_and_eq_zero_of_restrict (hf 1) c₂.1 fun _ u => (l₂ u).1).1
  have hF := A.hom_on_subgroup_add (A.gr_hs c (hf 0)) (A.gr_hs c' (hf 1))
  have cM := continuous_coe_pow hm.1 M
  have hM := isForm_comp_of_isOpenInvariant hF cM (Ke_of_Cr c₁ cM)
  have O1 : O ≤ U₁ := fun y m => (l₂ (O2 m)).1
  have fx : (c • f 0 + c' • f 1) ∘ ⇑(t ^ M) = c • f 0 + c' • f 1 := add_neg_eq_zero.1 (neg_one_smul ℂ_[p] (c • f 0 + c' • f 1) ▸ (Ho_indicator_and_eq_zero_of_restrict (A.hom_on_subgroup_add hM (A.gr_hs (-1) hF)) cr.1 O1).2 fun y m => by
    have r := O2 (lV 0 (lH 0 (tu y m)))
    have := e ⟨_, r⟩ ((QuotientGroup.eq_one_iff _).2 (HK _ (tu y m)))
    rw [Set.indicator_of_mem r, Set.indicator_of_mem r] at this
    rw [Pi.add_apply, ← dmA.cj hM.2.2 (O1 mq) (O1 m), neg_one_smul, Pi.neg_apply, ← sub_eq_add_neg]
    exact (dmA.dv hF.2.2 (O1 (cr.2 _ cM _ (nO.conj_mem _ m q))) (O1 m)).symm.trans this)
  obtain ⟨P, eP⟩ := exists_pullback_sub_one_pow_eq_aeval nz M0 1
  have z := eP _ hF
  rw [pow_one, pow_one, ← Module.End.mul_apply, ← pb_pow₂ (k := t ^ n), (show Commute (pb (t ^ n) ^ M - 1) (Polynomial.aeval (pb (t ^ n)) P) by have := (Commute.all Polynomial.X P).map (Polynomial.aeval (pb (t ^ n))); rw [Polynomial.aeval_X] at this; exact (this.pow_left M).sub_left (.one_left _)).eq, Module.End.mul_apply, pb_pow₂, pow_right_comm,
    show (pb ((t ^ M) ^ n) - 1) (c • f 0 + c' • f 1) = 0 from sub_eq_zero.2 (comp_pow_eq_of_comp_eq fx n), map_zero] at z
  have := Fintype.linearIndependent_iff.1 li ![c, c'] (by
    rw [Fin.sum_univ_two]; refine ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm.trans ?_
    rw [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun k _ => by rw [LinearMap.smul_apply, pow_succ, Module.End.mul_apply]; exact (congrArg _ ((congrArg _ z).trans (map_zero _))).trans (smul_zero _))
  exact cn.elim (· (this 0)) (· (this 1))
end ProPGrothendieck.SO.D
