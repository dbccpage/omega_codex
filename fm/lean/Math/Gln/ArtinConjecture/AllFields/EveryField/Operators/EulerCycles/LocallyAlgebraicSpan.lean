import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.TranslationTwist
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  {R : Type} [CommRing R] {S T : Set (Pl K)} {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ} {y : Mat K N N}
open ArtinSoluble.L.Loc.LocalModelProperties (extendByZeroFromUnits_val extendByZeroFromUnits_of_not_isUnit isCc_extendByZeroFromUnits)
open ArtinSoluble.L.Op.AdelicRules (sg ev_adeleSingle_self ev_adeleSingle_of_ne continuous_adeleSingle₃ ev_idele ev_idele_ne)

namespace LocallyAlgebraicSpan
theorem ev_inc {u v} (h : u ≠ 𝔰.X.pl v) (x) : ev u (𝔰.X.inc v x).val = 1 := by rw [𝔰.X.inc_eq]; exact ev_idele_ne h _

theorem part_inc (v x) : part (wild p K) (𝔰.X.inc v x) = 𝔰.X.inc v x := idele_ext fun u => by
  rw [evalUnits_part, ite_eq_left_iff]
  exact fun n => Units.ext (ev_inc 𝔰 (ne_of_mem_of_not_mem (place_mem_wild 𝔰 v) n).symm x).symm

theorem algCharacter_inc (v x) : ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter 𝔰.X w (𝔰.X.inc v x) = algHom (w ⟨v, ·⟩) x := by
  rw [ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter_eq_prod, Fintype.prod_eq_single v fun u n => ?_]
  · rw [𝔰.X.inc_eq]
    exact congrArg _ (Units.ext ((π_eq 𝔰 v _).trans ((congrArg _ (ev_idele _)).trans ((𝔰.X.iso v).apply_symm_apply _))))
  · refine (congrArg _ (Units.ext ((π_eq 𝔰 u _).trans ?_))).trans (map_one (algHom (w ⟨u, ·⟩)))
    rw [ev_inc 𝔰 (𝔰.X.pl.injective.ne n), map_one]; rfl

def parts (y : Mat K N N) : Mat K N N × ∀ v, Matrix (Fin N) (Fin N) (𝒦 v) := (idem (wild p K)ᶜ • (y - 1) + 1, fun v => y.map (𝔰.X.π v))

theorem closed_parts : IsClosedEmbedding (parts (N := N) 𝔰) := by
  refine LeftInverse.isClosedEmbedding (f := fun z => .of fun i j => idem (wild p K)ᶜ * z.1 i j + ∑ v, sg (𝔰.X.pl v) ((𝔰.X.iso v).symm (z.2 v i j)))
    (fun y => mat_ext fun u => Matrix.ext fun i j => ?_) (continuous_matrix fun i j => (continuous_const.mul (continuous_fst.matrix_elem i j)).add
      (continuous_finset_sum _ fun v _ => (continuous_adeleSingle₃ _).comp (((𝔰.X.iso v).toEquiv.continuous_symm_iff.2 (𝔰.X.homeo v).isOpenMap).comp
        (((continuous_apply v).comp continuous_snd).matrix_elem i j))))
    (.prodMk (by fun_prop) (continuous_pi fun v => continuous_id.matrix_map (𝔰.X.cont v)))
  have a (u : Pl K) x : ev u (sg u x) = x := ev_adeleSingle_self x
  have b {v : Pl K} (n : u ≠ v) x : ev u (sg v x) = 0 := ev_adeleSingle_of_ne n x
  simp only [parts, map_apply, of_apply, π_eq, RingEquiv.symm_apply_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, (ev u).map_add,
    (ev u).map_mul, (ev u).map_sub, map_sum (ev u), ArtinSoluble.Z.K.Ad.ev_idem]
  split_ifs with m
  · rw [Finset.sum_eq_zero fun v _ => b (ne_of_mem_of_not_mem (place_mem_wild 𝔰 v) m).symm _]; ring
  · obtain ⟨v, rfl⟩ := (mem_wild_iff 𝔰).1 (not_not.1 m)
    rw [Fintype.sum_eq_single v fun _ n => b (𝔰.X.pl.injective.ne n.symm) _, a]; ring

theorem invOn_iff (le : wild p K ⊆ S) : y ∈ invOn N S ↔ (parts 𝔰 y).1 ∈ invOn N S ∧ ∀ v, IsUnit (y.map (𝔰.X.π v)) := by
  have a v : IsUnit (y.map (𝔰.X.π v)) ↔ ev (𝔰.X.pl v) y.det ≠ 0 := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero, π_eq, RingEquiv.map_ne_zero_iff]
  have b u : ev u (parts 𝔰 y).1.det = if u ∈ wild p K then 1 else ev u y.det := by
    rw [RingHom.map_det, RingHom.map_det, parts, RingHom.map_add, RingHom.map_one, RingHom.mapMatrix_apply, map_idem_smul, ← RingHom.mapMatrix_apply, RingHom.map_sub]
    by_cases m : u ∈ wild p K <;> simp [m]
  refine ⟨fun h => ⟨fun u m => ?_, fun v => (a v).2 (h _ (le (place_mem_wild 𝔰 v)))⟩, fun h u m => ?_⟩
  · rw [b]; split_ifs; exacts [one_ne_zero, h u m]
  by_cases c : u ∈ wild p K
  · obtain ⟨v, rfl⟩ := (mem_wild_iff 𝔰).1 c; exact (a v).1 (h.2 v)
  · simpa only [b, if_neg c] using h.1 u m

theorem isTest_parts (le : wild p K ⊆ S) {Y} (t : Kron.IsTest (invOn N S) Y) {B : ∀ v, Set (Matrix (Fin N) (Fin N) (𝒦 v))} (b : ∀ v, Kron.IsTest {a | IsUnit a} (B v)) :
    Kron.IsTest (invOn N S) (parts 𝔰 ⁻¹' Y ×ˢ Set.univ.pi B) :=
  ⟨(closed_parts 𝔰).isCompact_preimage (t.1.prod (isCompact_univ_pi fun v => (b v).1)),
    (t.2.prod (isOpen_set_pi Set.finite_univ fun v _ => (b v).2)).preimage (closed_parts 𝔰).continuous, fun _ m => (invOn_iff 𝔰 le).2 ⟨t.3 m.1, fun v => (b v).3 (m.2 v trivial)⟩⟩

theorem open_val (L : Type) [NormedField L] : IsOpenEmbedding (Units.val : GL (Fin N) L → _) :=
  ⟨Units.isEmbedding_val_mk' (f := Inv.inv) (fun a u => (continuousAt_matrix_inv a (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((isUnit_iff_isUnit_det a).1 u).ne_zero)).continuousWithinAt) fun u => (coe_units_inv u).symm,
    (congrArg IsOpen (Set.ext fun a => (isUnit_iff_isUnit_det a).trans isUnit_iff_ne_zero)).mpr (isOpen_ne_fun continuous_id.matrix_det continuous_const)⟩

theorem test_mat (L : Type) [NormedField L] [ProperSpace L] [IsUltrametricDist L] {V} {a : Matrix (Fin N) (Fin N) L} (h : V ∈ 𝓝 a) : ∃ U, Kron.IsTest V U ∧ a ∈ U :=
  Kron.exists_test (X := Fin N → Fin N → L) h

theorem pure_matrixCoeff_mem_alg (lev : IsLev p S) {Y} (t : Kron.IsTest (invOn N S) Y) {Φ : ∀ v, GL (Fin N) (𝒦 v) → 𝒱.End (𝒦 v) ℂ_[p]} (c : ∀ v, IsCc (Φ v)) :
    (sliceTimesWildFunctions 𝔰 Y fun v g => mc 𝒱 w v (Φ v g) g) ∈ alg 𝔰 S 𝒱 w := by
  have c v := isCc_extendByZeroFromUnits (c v)
  have b := isTest_parts 𝔰 lev.2 t (B := fun v => support (ext0 (Φ v))) fun v =>
    ⟨(c v).2.of_isClosed_subset ((c v).1.isClopen_fiber 0).compl.1 subset_closure, (c v).1 {0}ᶜ, fun a n => by_contra fun u => n (extendByZeroFromUnits_of_not_isUnit _ u)⟩
  have e y : wildPlacesProduct 𝔰 (fun v g => mc 𝒱 w v (Φ v g) g) y = wildPlacesProduct 𝔰 (fun v => mc 𝒱 w v (ext0 (Φ v) (y.map (𝔰.X.π v)))) y := Finset.prod_congr rfl fun v _ => by
    by_cases u : IsUnit (y.map (𝔰.X.π v))
    · obtain ⟨g, e⟩ := u; simp only [← e, extendByZeroFromUnits_val]
    · simp only [extendByZeroFromUnits_of_not_isUnit _ u]
  refine (mem_locs_iff_compact_support_locally_span lev.1).2 ⟨⟨_, b.3, b.1, fun y n => ?_⟩, fun y _ => ?_⟩
  · obtain ⟨m, n⟩ := Set.indicator_apply_ne_zero.1 n
    refine ⟨m, fun v _ (z : ext0 _ (y.map _) = _) => n ((e y).trans (Finset.prod_eq_zero (Finset.mem_univ v) ?_))⟩
    simp only [z]
    exact congrFun (ArtinSoluble.L.Loc.LocalModelProperties.extendByZeroFromUnits_eq (Ψ := 0) (fun _ => by simp [mc]) (by simp)) _
  have o := t.isClopen.preimage (closed_parts (N := N) 𝔰).continuous.fst
  by_cases m : (parts 𝔰 y).1 ∈ Y
  swap; · exact ⟨0, zero_mem _, (o.compl.2.eventually_mem m).mono fun _ c => Set.indicator_of_notMem c _⟩
  refine ⟨_, Submodule.subset_span ⟨fun v => ext0 (Φ v) (y.map (𝔰.X.π v)), rfl⟩, ?_⟩
  filter_upwards [o.2.eventually_mem m, eventually_all.2 fun v => ((c v).1.comp_continuous (continuous_id.matrix_map (𝔰.X.cont v))).eventually_eq y] with z m k
  simp only [Function.comp, id] at k
  exact (Set.indicator_of_mem m _).trans ((e z).trans (by simp only [k]))
end LocallyAlgebraicSpan
open LocallyAlgebraicSpan

theorem alg_eq (lev : IsLev p S) : alg 𝔰 S 𝒱 w = .span ℂ_[p] {h | ∃ Y, Kron.IsTest (invOn N S) Y ∧
    ∃ Φ : ∀ v, GL (Fin N) (𝒦 v) → 𝒱.End (𝒦 v) ℂ_[p], (∀ v, IsCc (Φ v)) ∧ h = sliceTimesWildFunctions 𝔰 Y fun v g => mc 𝒱 w v (Φ v g) g} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 fun _ ⟨Y, t, Φ, c, e⟩ => e ▸ pure_matrixCoeff_mem_alg 𝔰 lev t c)
  rintro _ ⟨U, t, _, ⟨C, rfl⟩, rfl⟩
  refine (isDist_ind _ _).mem_of_cover t (Q := (Submodule.span ℂ_[p] _).toAddSubgroup)
    (𝓑 := {X | ∃ Y, ∃ B : ∀ v, Set (Matrix (Fin N) (Fin N) (𝒦 v)), Kron.IsTest (invOn N S) Y ∧ (∀ v, Kron.IsTest {a | IsUnit a} (B v)) ∧ X = parts 𝔰 ⁻¹' Y ×ˢ Set.univ.pi B})
    ?_ ?_ fun y m => ?_
  · rintro _ ⟨Y, B, a, b, rfl⟩ _ ⟨Y', B', a', b', rfl⟩
    exact ⟨_, _, a.inter a'.isClopen, fun v => (b v).inter (b' v).isClopen, by rw [Set.pi_inter_distrib, ← Set.prod_inter_prod]; rfl⟩
  · rintro _ ⟨Y, B, a, b, rfl⟩
    refine ⟨isTest_parts 𝔰 lev.2 a b, Submodule.subset_span ⟨Y, a, fun v g => (B v).indicator (fun _ => C v) g.val, fun v =>
      ⟨((LocallyConstant.const _ (C v)).indicator (b v).isClopen).2.comp_continuous Units.continuous_val,
        .intro' ((open_val (𝒦 v)).isInducing.isCompact_preimage' (b v).1 (b v).3) ((b v).isClopen.1.preimage Units.continuous_val) fun _ n => if_neg n⟩, funext fun y => ?_⟩⟩
    have e v a : ext0 (fun g => mc 𝒱 w v ((B v).indicator (fun _ => C v) g.val) g) a = if a ∈ B v then ext0 (mc 𝒱 w v (C v)) a else 0 := by
      by_cases u : IsUnit a
      · obtain ⟨g, rfl⟩ := u; split_ifs with m <;> simp [extendByZeroFromUnits_val, m, mc]
      · simp only [extendByZeroFromUnits_of_not_isUnit _ u, ite_self]
    rw [sliceTimesWildFunctions, Set.indicator_apply, Set.indicator_apply]
    simp only [wildPlacesProduct, e, Fintype.prod_ite_zero, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, ite_and, parts, Set.mem_setOf_eq]
  obtain ⟨V, o, rfl⟩ := (closed_parts 𝔰).isOpen_iff.1 t.2
  obtain ⟨A, A', a, a', ma, ma', le⟩ := isOpen_prod_iff.1 o _ _ m
  obtain ⟨A', a', le'⟩ := isOpen_pi_iff'.1 a' _ ma'
  have inv := (invOn_iff 𝔰 lev.2).1 (t.3 m)
  obtain ⟨Y, ty, my⟩ := Kron.exists_test ((a.inter (Tr.isOpen_invOn lev.1)).mem_nhds ⟨ma, inv.1⟩)
  have (v : P) := FiniteDimensional.proper ℚ_[p] (𝒦 v)
  choose B b mb using fun v => test_mat (𝒦 v) (((a' v).1.inter (open_val (𝒦 v)).isOpen_range).mem_nhds ⟨(a' v).2, inv.2 v⟩)
  exact ⟨_, ⟨Y, B, ty.mono Set.inter_subset_right, fun v => (b v).mono Set.inter_subset_right, rfl⟩, ⟨my, fun v _ => mb v⟩,
    fun z m => le ⟨(ty.3 m.1).1, le' fun v _ => ((b v).3 (m.2 v trivial)).1⟩⟩

end ArtinAllFields.EF.Op.EulerCycleRatio
