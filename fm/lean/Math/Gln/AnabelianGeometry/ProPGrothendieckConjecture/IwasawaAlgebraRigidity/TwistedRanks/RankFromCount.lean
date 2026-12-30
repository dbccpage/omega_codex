import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.MatrixAction.Conjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.KummerCocycleTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.Torsion

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B Filter Topology
section
variable {R G : Type} (M : Type) {M' : Type} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
def leftCocycleSubmodule (η : G → R) (H : Subgroup G) : Submodule R (G → M) where
  carrier := {f | Continuous f ∧ ∀ x ∈ H, ∀ u, f (x * u) = f x + η x • f u}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun x m u => by simp only [Pi.add_apply, a.2 x m, b.2 x m, smul_add]; abel⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun x m u => by simp only [Pi.smul_apply, a.2 x m, smul_add, smul_comm r]⟩
variable {M}
def a1P {η : G → R} {H : Subgroup G} (l : M →ₗ[R] M') (c : Continuous l) : leftCocycleSubmodule M η H →ₗ[R] leftCocycleSubmodule M' η H :=
  (l.compLeft G).restrict fun f a => ⟨c.comp a.1, fun x m u => by simp [a.2 x m]⟩
theorem a1_one {η : G →* R} {H : Subgroup G} {f} (a : f ∈ leftCocycleSubmodule M η H) : f 1 = 0 := by simpa using a.2 1 H.one_mem 1
theorem a1_sh [IsTopologicalGroup G] [CompactSpace G] (η : G →* R) (c : ∀ m : M, Continuous (η · • m)) (H : Subgroup G) (o : IsOpen (H : Set G)) :
    ∃ n, n + 1 = H.index ∧ Nonempty (leftCocycleSubmodule M η H ≃ₗ[R] leftCocycleSubmodule M (η.comp H.subtype) ⊤ × (Fin n → M)) := by
  classical
  obtain ⟨T, hT, h1⟩ := H.exists_isComplement_right 1
  have := H.quotient_finite_of_isOpen o
  have : Finite T := Nat.finite_of_card_ne_zero (hT.card_right.trans_ne Subgroup.index_ne_zero_of_finite)
  let e := Finite.equivFin {t : T // t ≠ ⟨1, h1⟩}
  refine ⟨_, ?_, ⟨.trans (.ofBijective (LinearMap.prod (M₂ := leftCocycleSubmodule M (η.comp H.subtype) ⊤) ((LinearMap.funLeft R M Subtype.val).restrict (p := leftCocycleSubmodule M η H) fun f a => ⟨a.1.comp continuous_subtype_val, fun x _ u => a.2 x x.2 u⟩)
    ((LinearMap.funLeft R M fun t : {t : T // t ≠ ⟨1, h1⟩} => t.1.1).comp (Submodule.subtype _))) ⟨(injective_iff_map_eq_zero _).2 fun f z => Subtype.ext (funext fun u => ?_), fun ⟨a, m⟩ => ?_⟩)
    (.prodCongr (.refl _ _) (.funCongrLeft R M e.symm))⟩⟩
  · rw [← hT.card_right, ← Nat.card_congr (Equiv.optionSubtypeNe (⟨1, h1⟩ : T)), Finite.card_option]
  · rw [← hT.equiv_fst_mul_equiv_snd u, f.2.2 _ (hT.equiv u).1.2, show f.1 (hT.equiv u).1 = 0 from congrFun (congrArg (·.1.1) z) _, show f.1 (hT.equiv u).2 = 0 from ?_]
    · simp
    by_cases q : (hT.equiv u).2 = ⟨1, h1⟩
    · rw [q]; exact a1_one f.2
    exact congrFun (congrArg (·.2) z) ⟨_, q⟩
  let m' : T → M := fun t => if q : t = ⟨1, h1⟩ then 0 else m ⟨t, q⟩
  have k : ∀ x : H, a.1 (hT.equiv x).1 + η (hT.equiv x).1 • m' (hT.equiv x).2 = a.1 x := fun x => by
    rw [hT.equiv_fst_eq_self_of_mem_of_one_mem h1 x.2, hT.equiv_snd_eq_one_of_mem_of_one_mem h1 x.2]
    simp [m']
  have lc : ∀ u, ∀ᶠ v in 𝓝 u, (hT.equiv v).2 = (hT.equiv u).2 := fun u => by
    filter_upwards [(o.preimage (continuous_mul_const u⁻¹)).mem_nhds (show u * u⁻¹ ∈ H by simp)] with v q
    rw [← inv_mul_cancel_right v u, hT.equiv_mul_left_of_mem q]
  have c1 : Continuous fun u => (hT.equiv u).1 := continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun u =>
    (continuous_mul_const ((hT.equiv u).2 : G)⁻¹).continuousAt.congr ((lc u).mono fun v q => by rw [← q]; exact (hT.equiv_fst_eq_mul_inv v).symm))
  refine ⟨⟨fun u => a.1 (hT.equiv u).1 + η (hT.equiv u).1 • m' (hT.equiv u).2, (a.2.1.comp c1).add (continuous_iff_continuousAt.2 fun u =>
    ((c (m' (hT.equiv u).2)).comp (continuous_subtype_val.comp c1)).continuousAt.congr ((lc u).mono fun v q => by rw [← q]; rfl)), fun x q u => ?_⟩, Prod.ext (Subtype.ext (funext k)) (funext fun t => ?_)⟩
  · dsimp only
    rw [k ⟨x, q⟩, hT.equiv_mul_left_of_mem q, smul_add, ← add_assoc, smul_smul, ← map_mul]
    exact congrArg (· + _) (a.2.2 ⟨x, q⟩ trivial (hT.equiv u).1)
  show a.1 (hT.equiv t.1.1).1 + η (hT.equiv t.1.1).1 • m' (hT.equiv t.1.1).2 = m t
  rw [hT.equiv_fst_eq_one_of_mem_of_one_mem H.one_mem t.1.2, hT.equiv_snd_eq_self_of_mem_of_one_mem H.one_mem t.1.2, show a.1 ⟨1, H.one_mem⟩ = 0 from a1_one a.2]
  simp [m', t.2]
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem a1_w0 {x : ℚ_[p]} : (Submodule.Quotient.mk x : PadicQuotientModule p) = 0 ↔ ‖x‖ ≤ 1 := (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_one.trans ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩)
instance discreteTopology_twistedRankTarget : DiscreteTopology (PadicQuotientModule p) := QuotientAddGroup.discreteTopology (by
  convert IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero using 1
  exact Set.ext fun x => (Submodule.Quotient.mk_eq_zero _).symm.trans (a1_w0.trans mem_closedBall_zero_iff.symm))
instance a1_cs : ContinuousConstSMul ℤ_[p] (PadicQuotientModule p) := ⟨fun _ => continuous_of_discreteTopology⟩
variable (p) in
def a1m (n : ℕ) : ℚ_[p] →ₗ[ℤ_[p]] PadicQuotientModule p := (Submodule.mkQ _).comp ((LinearMap.mulRight ℚ_[p] ((p : ℚ_[p]) ^ n)⁻¹).restrictScalars _)
theorem a1_m0 {n x} : a1m p n x = 0 ↔ ‖x / p ^ n‖ ≤ 1 := by rw [div_eq_mul_inv]; exact a1_w0
theorem a1_mc (n) : Continuous (a1m p n) := continuous_quot_mk.comp (continuous_mul_const _)
theorem a1_p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
theorem a1_mp (n x) : p • a1m p (n + 1) x = a1m p n x := (map_nsmul (Submodule.mkQ _) _ _).symm.trans (congrArg (Submodule.mkQ _) (by
  have := a1_p0 (p := p)
  simp; field_simp; ring))
theorem levelMap_surjective (n) : Function.Surjective (a1m p n) := (Submodule.mkQ_surjective _).comp (mul_right_surjective₀ (inv_ne_zero (pow_ne_zero _ a1_p0)))
theorem eq_of_forall_levelMap_eq {x y} (h : ∀ n, a1m p n x = a1m p n y) : x = y := sub_eq_zero.1 (eq_zero_of_norm_div_pow_le_one fun n => a1_m0.1 (by rw [map_sub, h, sub_self]))
theorem a1_lift {X : Type} [TopologicalSpace X] (w : ℕ → X → PadicQuotientModule p) (c : ∀ n, Continuous (w n)) (h : ∀ n x, p • w (n + 1) x = w n x) : ∃ e : X → ℚ_[p], Continuous e ∧ ∀ n x, a1m p n (e x) = w n x := by
  have b : ∀ n x y, a1m p n x = a1m p n y → dist x y ≤ ‖(p : ℚ_[p])‖ ^ n := fun n x y e => by
    rw [dist_eq_norm, ← div_le_one (pow_pos (norm_pos_iff.2 a1_p0) n), ← norm_pow, ← norm_div, ← a1_m0, map_sub, e, sub_self]
  choose e he using fun x => IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => a1m p n ⁻¹' {w n x}) (fun n y (o : _ = _) => show _ = _ by rw [← a1_mp, o, h]) (fun n => levelMap_surjective n _)
    ((levelMap_surjective 0 (w 0 x)).elim fun y o => (isCompact_closedBall y _).of_isClosed_subset (isClosed_singleton.preimage (a1_mc 0)) fun z q => b 0 z y (q.trans o.symm)) fun n => isClosed_singleton.preimage (a1_mc n)
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at he
  refine ⟨e, continuous_iff_continuousAt.2 fun x => Metric.continuousAt_iff'.2 fun ε o => ?_, fun n x => he x n⟩
  obtain ⟨n, q⟩ := exists_pow_lt_of_lt_one o (Padic.norm_p_lt_one (p := p))
  exact (((IsLocallyConstant.iff_continuous _).2 (c n)).eventually_eq x).mono fun y a => (b n _ _ (by rw [he, he, a])).trans_lt q
theorem exists_smul_eq_of_padicInt_ne_zero {a : ℤ_[p]} (h : a ≠ 0) (w : PadicQuotientModule p) : ∃ v, a • v = w := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact ⟨Submodule.Quotient.mk (x / a), congrArg Submodule.Quotient.mk (mul_div_cancel₀ x (PadicInt.coe_ne_zero.2 h))⟩
theorem a1_lam {y : ℂ_[p]} (n : y ≠ 0) : ∃ l : ℂ_[p] →+ PadicQuotientModule p, Continuous l ∧ ∀ a : ℚ_[p], l (a • y) = Submodule.Quotient.mk a := by
  let _ : DivisibleBy (PadicQuotientModule p) ℤ := divisibleByOfSMulRightSurj _ _ fun {k} o w => (exists_smul_eq_of_padicInt_ne_zero (Int.cast_ne_zero.2 o) w).imp fun v e => (Int.cast_smul_eq_zsmul _ k v).symm.trans e
  let B := (IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] (norm_pos_iff.2 n)).toAddSubgroup
  have hB : ∀ z, z ∈ B ↔ ‖z‖ ≤ ‖y‖ := fun z => mem_closedBall_zero_iff
  have : DiscreteTopology (ℂ_[p] ⧸ B) := QuotientAddGroup.discreteTopology (OpenAddSubgroup.isOpen _)
  let f : ℚ_[p] →+ ℂ_[p] ⧸ B := (QuotientAddGroup.mk' B).comp (LinearMap.toSpanSingleton ℚ_[p] _ y).toAddMonoidHom
  have hf : ∀ a, f a = 0 ↔ (Submodule.Quotient.mk a : PadicQuotientModule p) = 0 := fun a => by
    refine (QuotientAddGroup.eq_zero_iff (a • y)).trans ?_
    rw [hB, a1_w0, norm_smul, mul_le_iff_le_one_left (norm_pos_iff.2 n)]
  obtain ⟨l, e⟩ := (Module.Baer.of_divisible (PadicQuotientModule p)).extension_property_addMonoidHom (QuotientAddGroup.lift (1 : Submodule ℤ_[p] ℚ_[p]).toAddSubgroup f fun a m => (hf a).2 ((Submodule.Quotient.mk_eq_zero _).2 m))
    ((injective_iff_map_eq_zero _).2 (QuotientAddGroup.mk_surjective.forall.2 fun a => (hf a).1)) (.id _)
  exact ⟨l.comp (QuotientAddGroup.mk' B), (continuous_of_discreteTopology (f := l)).comp QuotientAddGroup.continuous_mk, fun a => DFunLike.congr_fun e (a : ℚ_[p] ⧸ _)⟩
theorem a1_sep {y : ℂ_[p]} (h : ∀ l : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], Continuous l → l y = 0) : y = 0 := by
  by_contra n
  obtain ⟨l, cl, e⟩ := a1_lam n
  obtain ⟨L, c, k⟩ := a1_lift (fun m (z : ℂ_[p]) => l (((p : ℚ_[p]) ^ m)⁻¹ • z)) (fun m => cl.comp (continuous_const_smul _)) fun m z => by
    have := a1_p0 (p := p)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul]
    congr 2; field_simp; ring
  have ad : ∀ a b, L (a + b) = L a + L b := fun a b => eq_of_forall_levelMap_eq fun m => by rw [map_add, k, k, k, smul_add, map_add]
  have s : ∀ (a : ℚ_[p]) z, L (a • z) = a • L z := fun a z => (Padic.denseRange_ratCast p).induction_on (p := fun a => L (a • z) = a • L z) a
    (isClosed_eq (c.comp (continuous_id.smul continuous_const)) (continuous_id.smul continuous_const)) fun q => map_ratCast_smul (AddMonoidHom.mk' L ad) ℚ_[p] ℚ_[p] q z
  have := k 1 y
  rw [show L y = 0 from h ⟨⟨L, ad⟩, s⟩ c, map_zero, e, eq_comm, a1_w0, pow_one, norm_inv, inv_le_one₀ (norm_pos_iff.2 a1_p0)] at this
  exact this.not_gt Padic.norm_p_lt_one
omit hp in
theorem a1_div {C : Type} [AddCommGroup C] (f : {c : C | p • c = 0}.Finite) {c : C} (h : ∀ n, ∃ a, p ^ n • a = c) : ∃ b : C, p • b = c ∧ ∀ n, ∃ a, p ^ n • a = b := by
  choose a e using h
  have k : ∀ n, p • p ^ n • a (n + 1) = c := fun n => by rw [smul_smul, ← pow_succ', e]
  have := f.to_subtype
  obtain ⟨y, o⟩ := Finite.exists_infinite_fiber fun n => (⟨p ^ n • a (n + 1) - p ^ 0 • a 1, show _ = _ by rw [smul_sub, k, k, sub_self]⟩ : {c : C | p • c = 0})
  refine ⟨y + p ^ 0 • a 1, by rw [smul_add, k, y.2, zero_add], fun n => ?_⟩
  obtain ⟨m, rfl, l⟩ := (Set.infinite_coe_iff.1 o).exists_gt n
  exact ⟨p ^ (m - n) • a (m + 1), by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' l.le, sub_add_cancel]⟩
variable {G : Type} [Group G] [TopologicalSpace G] {η : G → ℤ_[p]}
theorem a1_int (e : leftCocycleSubmodule ℚ_[p] η ⊤) (h : ∀ u, ‖e.1 u‖ ≤ 1) : ∃ a : leftCocycleSubmodule ℤ_[p] η ⊤, ∀ u, a.1 u = e.1 u := ⟨⟨fun u => ⟨_, h u⟩, e.2.1.subtype_mk _, fun x m u => Subtype.ext (e.2.2 x m u)⟩, fun _ => rfl⟩
theorem a1_bas (f : {c : leftCocycleSubmodule (PadicQuotientModule p) η ⊤ | p • c = 0}.Finite) {r : ℕ} (h : Nat.card {c : leftCocycleSubmodule (PadicQuotientModule p) η ⊤ | p • c = 0 ∧ ∀ n, ∃ a, p ^ n • a = c} = p ^ r) :
    Nonempty (Module.Basis (Fin r) ℤ_[p] (leftCocycleSubmodule ℤ_[p] η ⊤)) := by
  let ρ : ℕ → leftCocycleSubmodule ℤ_[p] η ⊤ →ₗ[ℤ_[p]] leftCocycleSubmodule (PadicQuotientModule p) η ⊤ := fun n => a1P ((a1m p n).comp (Algebra.linearMap _ _)) ((a1_mc n).comp continuous_subtype_val)
  have r1 : ∀ n e, p • ρ (n + 1) e = ρ n e := fun n e => Subtype.ext (funext fun u => a1_mp n _)
  have r0 : ∀ e, ρ 0 e = 0 := fun e => Subtype.ext (funext fun u => a1_m0.2 (by simpa using (e.1 u).2))
  have := f.to_subtype
  choose s hs using fun c : leftCocycleSubmodule (PadicQuotientModule p) η ⊤ => show ∃ u, c.1 u = 0 → c = 0 from (em (c = 0)).elim (fun o => ⟨1, fun _ => o⟩) fun o =>
    (Function.ne_iff.1 (mt Subtype.ext o)).imp fun _ a b => (a b).elim
  have : Module.Finite ℤ_[p] (leftCocycleSubmodule ℤ_[p] η ⊤) := .of_injective ((LinearMap.funLeft _ _ fun c : {c : leftCocycleSubmodule (PadicQuotientModule p) η ⊤ | p • c = 0} => s c).comp (Submodule.subtype _))
    ((injective_iff_map_eq_zero _).2 fun e o => Subtype.ext (funext fun u => Subtype.ext (eq_zero_of_norm_div_pow_le_one fun n => a1_m0.1 (congrFun (congrArg Subtype.val (show ρ n e = 0 from ?_)) u))))
  swap
  · induction n with
    | zero => exact r0 e
    | succ n i => exact hs _ ((congrArg (fun z : ℤ_[p] => a1m p _ z) (congrFun o ⟨_, (r1 n e).trans i⟩)).trans (map_zero _))
  let b := Module.finBasis ℤ_[p] (leftCocycleSubmodule ℤ_[p] η ⊤)
  suffices Module.finrank ℤ_[p] (leftCocycleSubmodule ℤ_[p] η ⊤) = r from ⟨this ▸ b⟩
  let τ := (PadicInt.toZMod.toAddMonoidHom.compLeft _).comp b.equivFun.toAddMonoidHom
  have k : τ.ker = (ρ 1).toAddMonoidHom.ker := AddSubgroup.ext fun e => by
    have d : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := fun x => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    trans ∃ a, p • a = e
    · refine ⟨fun o => ?_, fun ⟨a, o⟩ => o ▸ (map_nsmul τ p a).trans (by ext; simp)⟩
      choose y hy using fun i => (d _).1 (congrFun o i)
      exact ⟨b.equivFun.symm y, b.equivFun.injective (funext fun i => by rw [map_nsmul, LinearEquiv.apply_symm_apply, Pi.smul_apply, nsmul_eq_mul]; exact (hy i).symm)⟩
    refine ⟨fun ⟨a, o⟩ => o ▸ (map_nsmul (ρ 1) p a).trans ((r1 0 a).trans (r0 a)), fun o => ?_⟩
    obtain ⟨a, q⟩ := a1_int (η := η) ⟨fun u => e.1 u * ((p : ℚ_[p]) ^ 1)⁻¹, (continuous_subtype_val.comp e.2.1).mul continuous_const, fun x m u => by simp [e.2.2 x m, add_mul, Algebra.smul_def, mul_assoc]⟩
      fun u => a1_w0.1 (congrFun (congrArg Subtype.val o) u)
    refine ⟨a, Subtype.ext (funext fun u => Subtype.ext ?_)⟩
    have := a1_p0 (p := p)
    have q : (a.1 u : ℚ_[p]) = e.1 u * ((p : ℚ_[p]) ^ 1)⁻¹ := q u
    simp [q]; field_simp
  have s : Function.Surjective τ := (Function.Surjective.comp_left (ZMod.ringHom_surjective (PadicInt.toZMod (p := p)))).comp b.equivFun.surjective
  refine Nat.pow_right_injective hp.out.two_le (Eq.trans ?_ h)
  rw [show {c : leftCocycleSubmodule (PadicQuotientModule p) η ⊤ | p • c = 0 ∧ ∀ n : ℕ, ∃ a, p ^ n • a = c} = ((ρ 1).toAddMonoidHom.range : Set _) from Set.ext fun c => ⟨fun ⟨c0, c1⟩ => ?_, ?_⟩, SetLike.coe_sort_coe, ← AddSubgroup.index_ker, ← k, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.2 s]
  · simp
  · choose! v v1 v2 using fun c => a1_div f (c := c)
    have i : ∀ n m, ∃ a, p ^ m • a = v^[n] c := fun n => n.rec c1 fun n i => by rw [Function.iterate_succ_apply']; exact v2 _ i
    obtain ⟨e, e1, e2⟩ := a1_lift (fun n => (p • v^[n] c).1) (fun n => (p • v^[n] c).2.1) fun n u => by rw [Function.iterate_succ_apply', v1 _ (i n)]; rfl
    obtain ⟨a, q⟩ := a1_int ⟨e, e1, fun x m u => eq_of_forall_levelMap_eq fun n => by rw [map_add, map_smul, e2, e2, e2]; exact (p • v^[n] c).2.2 x m u⟩ fun u => by
      simpa using a1_m0.1 ((e2 0 u).trans (congrFun (congrArg Subtype.val c0) u))
    exact ⟨a, Subtype.ext (funext fun u => (congrArg (a1m p 1) (q u)).trans ((e2 1 u).trans (congrFun (congrArg Subtype.val (v1 c c1)) u)))⟩
  rintro ⟨e, rfl⟩
  exact ⟨(r1 0 e).trans (r0 e), fun n => ⟨ρ (n + 1) e, n.rec (by simp) fun n i => by rw [pow_succ, mul_smul, r1, i]⟩⟩
theorem a1_rk [CompactSpace G] (f : {c : leftCocycleSubmodule (PadicQuotientModule p) η ⊤ | p • c = 0}.Finite) {r : ℕ} (h : Nat.card {c : leftCocycleSubmodule (PadicQuotientModule p) η ⊤ | p • c = 0 ∧ ∀ n, ∃ a, p ^ n • a = c} = p ^ r) :
    Module.finrank ℂ_[p] (leftCocycleSubmodule ℂ_[p] (NumberFieldCase₂.padicIntToPadicComplex₆ p ∘ η) ⊤) = r := by
  obtain ⟨b⟩ := a1_bas f h
  let β : G → Fin r → ℚ_[p] := fun u i => (b i).1 u
  have w : ∀ (a : ℤ_[p]) (y : ℂ_[p]), NumberFieldCase₂.padicIntToPadicComplex₆ p a * y = (a : ℚ_[p]) • y := fun a y => (Algebra.smul_def (a : ℚ_[p]) y).symm
  have li : LinearIndependent ℚ_[p] fun i u => β u i := (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1
    (b.linearIndependent.map' (((Algebra.linearMap ℤ_[p] ℚ_[p]).compLeft G).comp (Submodule.subtype _)) (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp_left.comp Subtype.val_injective)))
  rw [show leftCocycleSubmodule ℂ_[p] (NumberFieldCase₂.padicIntToPadicComplex₆ p ∘ η) ⊤ = Submodule.span ℂ_[p] (Set.range fun i u => NumberFieldCase₂.padicIntToPadicComplex₆ p ((b i).1 u)) from le_antisymm (fun c m => ?_) (Submodule.span_le.2 ?_), finrank_span_eq_card, Fintype.card_fin]
  · refine Fintype.linearIndependent_iff.2 fun y o i => a1_sep fun l _ => Fintype.linearIndependent_iff.1 li (fun i => l (y i)) (funext fun u => ?_) i
    have := congrArg l (congrFun o u)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (y _), w, map_sum, map_smul, Pi.zero_apply, map_zero] at this ⊢
    simpa only [mul_comm] using this
  · rintro _ ⟨i, rfl⟩
    exact ⟨NumberFieldCase₂.isometry_padicIntToPadicComplex.continuous.comp (b i).2.1, fun x m u => by simp [(b i).2.2 x m]⟩
  · let F := Finsupp.linearCombination ℚ_[p] β
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (F.ker.liftQ F le_rfl) (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    have le : F.ker ≤ (Finsupp.linearCombination ℚ_[p] c).ker := fun a o => a1_sep fun l cl => by
      obtain ⟨t, t0, ht⟩ := exists_ne_zero_norm_mul_le_one_of_continuous (cl.comp m.1)
      obtain ⟨e, q⟩ := a1_int (η := η) ⟨fun u => t * l (c u), continuous_const.mul (cl.comp m.1), fun x i u => by
        simp only [m.2 x i u, Function.comp_apply, smul_eq_mul, w, map_add, map_smul]
        exact (mul_add _ _ _).trans (congrArg _ (mul_left_comm t (η x : ℚ_[p]) _))⟩ ht
      have : (t • l).comp (Finsupp.linearCombination ℚ_[p] c) = (Fintype.linearCombination ℚ_[p] fun i => (b.repr e i : ℚ_[p])).comp F := Finsupp.lhom_ext' fun u => LinearMap.ext_ring (by
        have := (q u).symm.trans (congrArg (fun z : leftCocycleSubmodule ℤ_[p] η ⊤ => (z.1 u : ℚ_[p])) (b.sum_repr e).symm)
        simpa [F, β, Fintype.linearCombination_apply, mul_comm, -Module.Basis.sum_repr] using this)
      exact (mul_eq_zero.1 ((LinearMap.congr_fun this a).trans (by rw [LinearMap.comp_apply, show F a = 0 from o, map_zero]))).resolve_left t0
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => F.ker.liftQ _ le (g (Pi.single i 1)), funext fun u => ?_⟩
    have := congrArg (F.ker.liftQ _ le) (LinearMap.congr_fun hg (Submodule.Quotient.mk (Finsupp.single u 1)))
    simp only [LinearMap.comp_apply, Submodule.liftQ_apply, LinearMap.id_apply, F, Finsupp.linearCombination_single, one_smul] at this
    rw [← this, pi_eq_sum_univ' (β u), map_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, w]
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
