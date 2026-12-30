import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.InvariantFormVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.InertiaCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.TraceFormKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.WeightZeroUnipotent

noncomputable section
namespace ProPGrothendieck.SO.S
section
open Module ProPGrothendieck.VirtuallySolubleAction
open scoped Pointwise
theorem exists_fixed_vector_of_unipotent {F V K : Type} [Field F] [AddCommGroup V] [Module F V] [Group K] [CharZero F] [FiniteDimensional F V] [Nontrivial V] {ρ : K →* End F V} (n : ∀ c, IsNilpotent (ρ c - 1)) : ∃ x ≠ 0, ∀ c, ρ c x = x := by
  let Φ := LinearMap.toMatrixAlgEquiv (finBasis F V)
  have j c : Φ (ρ c - 1) ∈ Submodule.span F (Set.range fun c => Φ (ρ c - 1)) := Submodule.subset_span ⟨c, rfl⟩
  obtain ⟨m, hm⟩ := exists_pow_eq_bot_of_trace_zero (I := Submodule.span F (Set.range fun c => Φ (ρ c - 1))) (Submodule.mul_le.1 (by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (j (a * b)) (j a)) (j b)
    rwa [← map_sub, ← map_sub, map_mul, show ρ a * ρ b - 1 - (ρ a - 1) - (ρ b - 1) = (ρ a - 1) * (ρ b - 1) by noncomm_ring, map_mul] at this)) fun a m =>
    (Submodule.span_le (p := LinearMap.ker (Matrix.traceLinearMap _ F F))).2 (by rintro _ ⟨c, rfl⟩; exact (Matrix.isNilpotent_trace_of_isNilpotent ((n c).map Φ)).eq_zero) m
  by_contra! h
  have : ∀ m : ℕ, ∀ x : V, x ≠ 0 → ∃ a ∈ Submodule.span F (Set.range fun c => Φ (ρ c - 1)) ^ m, Φ.symm a x ≠ 0 := fun m x x0 => by
    induction m with
    | zero => exact ⟨1, Submodule.one_le.1 le_rfl, by simpa⟩
    | succ m i =>
      obtain ⟨a, u, w⟩ := i
      obtain ⟨c, e⟩ := h _ w
      exact ⟨Φ (ρ c - 1) * a, by rw [pow_succ']; exact Submodule.mul_mem_mul (j c) u, by simpa [sub_eq_zero] using e⟩
  obtain ⟨x, x0⟩ := exists_ne (0 : V)
  obtain ⟨a, u, w⟩ := this m x x0
  exact w (by simp [(Submodule.mem_bot F).1 (hm ▸ u)])
end
section
open Filter Topology Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
theorem unipotent_cocycle_vanishes_on_inf {D : Subgroup Z.E} {χ} (sw : IsCyclotomicWeightSubgroup D χ) {U : Subgroup Y.Q} (oU : IsOpen (U : Set Y.Q)) (P' : OpenSubgroup Z.E) (c : P' → U) (M : Submodule ℚ_[p] (Y.Q → ℚ_[p]))
    (hM : ∀ l ∈ M, IsZeroExtendedHom U (algebraMap _ ℂ_[p] ∘ l) ∧ Continuous (l <| c ·) ∧ ∀ g : P', l ∘ Z.κ g ∈ M ∧ (∀ g', l (c (g * g')) = l (c g) + l (Z.κ g (c g'))) ∧ ∀ q ∈ U, Z.κ g = MulAut.conj q → l (c g) = 0)
    (P : OpenNormalSubgroup Z.E) (le : ∀ e ∈ P.toSubgroup, e ∈ P') (tv : ∀ l ∈ M, ∀ d ∈ D ⊓ P.toSubgroup, ∀ y : U, l (Z.κ d y) = l y)
    (un : ∀ g ∈ P.toSubgroup, ∃ m : ℕ, ∀ l ∈ M, ((pb (Z.κ g) - 1) ^ m) (algebraMap _ ℂ_[p] ∘ l) = 0) : ∀ g : P', g.1 ∈ D ⊓ P.toSubgroup → ∀ l ∈ M, l (c g) = 0 := by
  classical
  have ai := (algebraMap ℚ_[p] ℂ_[p]).injective
  have := sw.2.1
  have := P.isNormal'
  have nD : (D ⊓ P.toSubgroup).Normal := inferInstance
  obtain ⟨Φ, f1, f0⟩ : ∃ Φ : (Y.Q → ℚ_[p]) →ₗ[ℚ_[p]] Z.E → ℚ_[p], (∀ l (g : P'), g.1 ∈ D ⊓ P.toSubgroup → Φ l g = l (c g)) ∧ ∀ l, ∀ e ∉ D ⊓ P.toSubgroup, Φ l e = 0 :=
    ⟨LinearMap.pi fun e => if h : e ∈ D ⊓ P.toSubgroup then .proj (c ⟨e, le e h.2⟩).1 else 0, fun l g h => by rw [LinearMap.pi_apply, dif_pos h]; rfl, fun l e h => by rw [LinearMap.pi_apply, dif_neg h]; rfl⟩
  obtain ⟨J, _, _, L, x, bs⟩ := exists_bs_of_isOpen (p := p) oU
  have : Module.Finite ℚ_[p] M := .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] x ∘ₗ M.subtype) ((injective_iff_map_eq_zero _).2 fun l z => Subtype.ext (funext fun y =>
    ai (((bs.2 _ (hM _ l.2).1 y).trans (Finset.sum_eq_zero fun i _ => by rw [Function.comp_apply, show l.1 (x i) = 0 from congrFun z i, map_zero, mul_zero])).trans (map_zero _).symm)))
  have cj : ∀ l ∈ M, ∀ (g : P') e, Φ l (g * e * g.1⁻¹) = Φ (l ∘ Z.κ g) e := fun l m g e => by
    by_cases h : e ∈ D ⊓ P.toSubgroup
    · have a := (hM l m).2.2
      have z := (a g).2.1 g⁻¹
      rw [mul_inv_cancel, (a 1).2.2 1 (one_mem _) (by simp)] at z
      have u := (a g).2.1 (⟨e, le e h.2⟩ * g⁻¹)
      have w := ((hM _ (a g).1).2.2 ⟨e, le e h.2⟩).2.1 g⁻¹
      rw [tv _ (a g).1 e h] at w
      rw [← mul_assoc] at u
      refine (f1 l (g * ⟨e, le e h.2⟩ * g⁻¹) (nD.1 e h g)).trans (Eq.trans ?_ (f1 _ ⟨e, le e h.2⟩ h).symm)
      simp only [Function.comp_apply] at w ⊢
      linear_combination u + w - z
    · rw [f0 _ _ h, f0 _ _ fun o => h (by simpa [mul_assoc] using nD.1 _ o g.1⁻¹)]
  let k : P.toSubgroup → End ℚ_[p] (Z.E → ℚ_[p]) := fun g => LinearMap.funLeft _ _ fun e => g.1⁻¹ * e * g.1⁻¹⁻¹
  have ck : ∀ l ∈ M, ∀ g : P.toSubgroup, l ∘ Z.κ g.1⁻¹ ∈ M ∧ k g (Φ l) = Φ (l ∘ Z.κ g.1⁻¹) := fun l m g =>
    ⟨((hM l m).2.2 ⟨_, le _ (inv_mem g.2)⟩).1, funext (cj l m ⟨_, le _ (inv_mem g.2)⟩)⟩
  let r : P.toSubgroup →* End ℚ_[p] (M.map Φ) := ⟨⟨fun g => (k g).restrict (by rintro _ ⟨l, m, rfl⟩; exact ⟨_, (ck l m g).1, (ck l m g).2.symm⟩), by ext; simp [k, LinearMap.funLeft_apply]⟩,
    fun _ _ => by ext; simp [k, LinearMap.funLeft_apply, mul_assoc]⟩
  have nl : ∀ g, IsNilpotent (r g - 1) := fun g => by
    obtain ⟨m, h⟩ := un _ (inv_mem g.2)
    have : ∀ (m : ℕ) l (o : l ∈ M), ((pb (Z.κ g.1⁻¹) - 1) ^ m) (algebraMap _ ℂ_[p] ∘ l) = 0 → ((r g - 1) ^ m) ⟨Φ l, l, o, rfl⟩ = 0 := fun m => by
      induction m with
      | zero => exact fun l o z => Subtype.ext ((congrArg Φ (show l = 0 from funext fun y => ai ((congrFun z y).trans (map_zero _).symm))).trans (map_zero Φ))
      | succ m i =>
        intro l o z
        rw [pow_succ, End.mul_apply] at z ⊢
        have := i (l ∘ Z.κ g.1⁻¹ - l) (sub_mem (ck l o g).1 o) (Eq.trans (congrArg _ (funext fun y => map_sub (algebraMap ℚ_[p] ℂ_[p]) _ _)) z)
        exact Eq.trans (congrArg _ (Subtype.ext ((congrArg (· - Φ l) (ck l o g).2).trans (map_sub Φ _ _).symm))) this
    exact ⟨m, LinearMap.ext fun ⟨_, l, o, e⟩ => by subst e; exact this m l o (h l o)⟩
  intro g d l o
  by_contra n
  have : Nontrivial (M.map Φ) := ⟨⟨Φ l, l, o, rfl⟩, 0, fun z => n ((f1 l g d).symm.trans (congrFun (congrArg Subtype.val z) g))⟩
  obtain ⟨⟨_, l, o, rfl⟩, x0, fx⟩ := exists_fixed_vector_of_unipotent nl
  have a := hM l o
  have ad : ∀ d ∈ D ⊓ P.toSubgroup, ∀ d' ∈ D ⊓ P.toSubgroup, Φ l (d * d') = Φ l d + Φ l d' := fun d u d' v =>
    (f1 l (⟨d, le d u.2⟩ * ⟨d', le d' v.2⟩) (mul_mem u v)).trans (((a.2.2 _).2.1 _).trans (congrArg₂ _ (f1 l ⟨d, le d u.2⟩ u).symm ((tv l o d u _).trans (f1 l ⟨d', le d' v.2⟩ v).symm)))
  have := s_inv sw P (f := Φ l) (continuousOn_iff_continuous_domRestrict.2 ((a.2.1.comp (f := fun d : ↥(D ⊓ P.toSubgroup) => (⟨d.1, le _ d.2.2⟩ : P')) (continuous_subtype_val.subtype_mk _)).congr fun d => (f1 l ⟨d.1, le _ d.2.2⟩ d.2).symm))
    fun d u => ⟨ad d u, fun e v => by simpa [r, k, LinearMap.funLeft_apply] using congrFun (congrArg Subtype.val (fx ⟨e⁻¹, inv_mem v⟩)) d, fun ⟨q, e⟩ => by
      have := U.quotient_finite_of_isOpen oU
      obtain ⟨j, j0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (U.index_ne_zero_of_finite) q
      have pw : ∀ j : ℕ, Φ l (d ^ (j + 1)) = (j + 1 : ℕ) * Φ l d := fun j => by
        induction j with
        | zero => simp
        | succ j i => rw [pow_succ, ad _ (pow_mem u _) _ u, i]; push_cast; ring
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0.ne'
      have z := (f1 l ⟨_, le _ (pow_mem u (j + 1)).2⟩ (pow_mem u _)).trans ((a.2.2 _).2.2 _ m (by rw [map_pow MulAut.conj, e]; exact map_pow Z.κ d _))
      exact (mul_eq_zero.1 ((pw j).symm.trans z)).resolve_left (Nat.cast_ne_zero.2 j.succ_ne_zero)⟩
  exact x0 (Subtype.ext (funext fun e => (em _).elim (this e) (f0 l e)))
end
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
set_option maxHeartbeats 600000 in
theorem automorphismSetCondition_of (vu : CommutatorFlagStatement) (wc : WeightsEqualOne) (rt : U.UnipotentRoots) (t0 : F.T0) (tr : F.RootDifferencesExtendToCocycles) : AutomorphismSetCondition := by
  intro p _ Y Z D χ sw so mo
  rintro _ ⟨e₀, m₀, rfl⟩ U oU
  have sa := fun e => (sw.2.2.2.2.2.1 e).1
  have hm := fun e => (sw.2.2.2.2.2.1 e).2
  have ai := (algebraMap ℚ_[p] ℂ_[p]).injective
  have ck : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  obtain ⟨O, o, le⟩ := exists_Cr_subset_of_isOpen Y oU U.one_mem
  replace le : O ≤ U := le
  have vu' := (vu p Y Z D χ sw so mo).2.2
  obtain ⟨P₀, -, pu⟩ := vu' O o
  obtain ⟨P, hP⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (inter_mem P₀.toOpenSubgroup.mem_nhds_one (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Z.E))
    (P := fun e q => Z.κ e q * q⁻¹ ∈ O) fun q _ => (((k_con Z).mul continuous_snd.inv).tendsto' _ 1 (by simp)).eventually_mem (o.1.mem_nhds O.one_mem))))
  replace hP := fun e m => interior_subset (@hP e m)
  have sm : ∀ e ∈ P, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e _ => sa e
  have ke : ∀ e ∈ P, IsOpenInvariant (Z.κ e) U := fun e m => ⟨oU, fun y => by rw [← U.mul_mem_cancel_left (y := y) (le ((hP e m).2 y trivial)), inv_mul_cancel_right]⟩
  have ko := fun e => Ke_of_Cr o (ck e)
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  let S : Set Z.E := {e | e ∈ P.toSubgroup ∧ e ∈ D}
  have sC : ∀ g, ∀ e ∈ S, g * e * g⁻¹ ∈ S := fun g e ⟨a, b⟩ => ⟨P.isNormal'.conj_mem e a g, sw.2.1.conj_mem e b g⟩
  have sD : ∀ e ∈ S, Z.κ e ∈ Z.κ '' D := fun e a => ⟨e, a.2, rfl⟩
  have sP : ∀ e ∈ D, e ^ P.toSubgroup.index ∈ S := fun e b => ⟨P.toSubgroup.pow_index_mem e, pow_mem b _⟩
  have dl : ∀ T : Subgroup Z.E, IsClosed (T : Set Z.E) → S ⊆ T → P.toSubgroup ⊓ D ≤ T := fun _ _ l => l
  have sd : ∀ e ∈ S, e ∈ P.toSubgroup ⊓ D := fun _ m => m
  have dP : P.toSubgroup ⊓ D ≤ P.toSubgroup := inf_le_left
  have dC : IsClosed ((P.toSubgroup ⊓ D : Subgroup Z.E) : Set Z.E) := P.isClosed.inter sw.1
  have lO : ∀ e ∈ P.toSubgroup ⊓ D, ∃ N, IsUnipotentLogarithm O (Z.κ e) N := fun e m => ((pu 1).2.2.2.1 _ ⟨e, ⟨m.2, (hP e m.1).1⟩, rfl⟩).2
  have lU : ∀ e ∈ P.toSubgroup ⊓ D, ∃ N, IsUnipotentLogarithm U (Z.κ e) N := fun e m => exists_lg_of_le le (ck e) (ke e (dP m)) (ko e) (lO e m)
  have mB : ∀ y, y ∈ LogarithmCommonKernel (Z.κ '' D) U ↔ y ∈ U ∧ ∀ e ∈ S, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (l ∘ Z.κ e - l) y = 0 := by
    let B : Subgroup Y.Q := ⟨⟨⟨{y | y ∈ U ∧ ∀ e ∈ S, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (l ∘ Z.κ e - l) y = 0}, fun a b => ⟨mul_mem a.1 b.1, fun e m l h => by rw [(form_comp_sub h (ck e) (ke e m.1)).2.2 _ a.1 _ b.1, a.2 e m l h, b.2 e m l h, add_zero]⟩⟩,
      one_mem _, by simp⟩, fun {y} a => ⟨inv_mem a.1, fun e m l h => by simpa [a.2 e m l h, -Pi.sub_apply, show (l ∘ Z.κ e - l) 1 = 0 by simp] using form_mul_inv₂ (form_comp_sub h (ck e) (ke e m.1)) (one_mem _) a.1⟩⟩
    refine SetLike.ext_iff.1 ((congrArg Subgroup.closure (Set.ext fun y => and_congr_right fun m => ⟨fun h e a l b => ?_, ?_⟩)).trans B.closure_eq)
    · obtain ⟨n, n0, -, f⟩ := h _ (sD e a)
      exact sub_eq_zero.2 (form_apply_eq_of_pow_apply_eq (ck e) (ke e a.1) (lU e (sd e a)) n0 f l b)
    rintro h _ ⟨e, b, rfl⟩
    have s := sP e b
    refine ⟨_, P.toSubgroup.index_ne_zero_of_finite, ?_, fun l d => map_pow Z.κ e _ ▸ sub_eq_zero.1 (h _ s l d)⟩
    rw [← map_pow]
    exact Subgroup.ext fun y => Subgroup.mem_map_equiv.trans ((ke _ s.1).inv.2 y)
  generalize LogarithmCommonKernel (Z.κ '' D) U = B at mB ⊢
  have cB : IsClosed (B : Set Y.Q) := isClosed_of_closure_subset fun y m => (mB y).2 ⟨closure_minimal (fun y a => ((mB y).1 a).1) (U.isClosed_of_isOpen oU) m, fun e a l b =>
    closure_minimal (t := {y | (l ∘ Z.κ e - l) y = 0}) (fun y c => ((mB y).1 c).2 e a l b) (isClosed_eq (form_comp_sub b (ck e) (ke e a.1)).1 continuous_const) m⟩
  have st : SO.U.IsSaturatedLatticePreimage U B := fun y => ⟨fun m => ⟨((mB y).1 m).1, fun l _ h => h y m⟩, fun h => (mB y).2 ⟨h.1, fun e a l b => h.2 _ (form_comp_sub b (ck e) (ke e a.1)) fun y c => ((mB y).1 c).2 e a l b⟩⟩
  have pB : ∀ g ∈ P, ∀ y ∈ B, Z.κ g y ∈ B := fun g a y m => (mB _).2 ⟨((ke g a).2 y).2 ((mB y).1 m).1, fun e b l c => by simpa using ((mB y).1 m).2 _ (sC g⁻¹ e b) _ (isForm_comp_of_isOpenInvariant c (ck g) (ke g a))⟩
  have du : ∀ s, ¬ IsOfFinOrder (χ s) → _ := fun s b => lg_iterate_comp_sub_eq_zero_and_invariant sw.2.2.2.2.1 hm o (sa s) (sa _) (wc p Y Z D χ sw so mo s b O o) S fun e m => ⟨sD e m, sw.2.2.2.1 m.2, sa _, lO e (sd e m)⟩
  obtain ⟨s₁, n₁, n₂⟩ := exists_character_not_isOfFinOrder sw P
  obtain ⟨_, f₁⟩ := du s₁ n₂
  replace f₁ := fun e a l b => (f₁ e a l b).2 n₁
  have kb : ∀ e ∈ P.toSubgroup ⊓ D, Kb U (Z.κ e) B := fun e m => by
    let T : Subgroup Z.E := ⟨⟨⟨{e | e ∈ P ∧ ∀ y ∈ U, Z.κ e y * y⁻¹ ∈ B}, fun {a b} u v => ⟨mul_mem u.1 v.1, fun y w => by simpa [mul_assoc] using mul_mem (u.2 _ (((ke b v.1).2 y).2 w)) (v.2 y w)⟩⟩, one_mem _, by simp⟩,
      fun {a} u => ⟨inv_mem u.1, fun y w => by simpa using inv_mem (u.2 _ (((ke _ (inv_mem u.1)).2 y).2 w))⟩⟩
    have := dl T (isClosed_of_closure_subset fun e m => ⟨closure_minimal (fun _ a => a.1) P.isClosed m, fun y w => closure_minimal (t := {e | Z.κ e y * y⁻¹ ∈ B}) (fun _ a => a.2 y w)
      (cB.preimage (((k_con Z).comp (.prodMk_left y)).mul continuous_const)) m⟩) (fun e a => ⟨a.1, fun y w => (mB _).2 ⟨le ((hP e a.1).2 y trivial), fun e' a' l b => by
        have h := form_comp_sub b (ck e') (ke e' a'.1)
        rw [form_mul_inv₂ h (((ke e a.1).2 y).2 w) w]
        refine congrFun ((Ho_indicator_and_eq_zero_of_restrict (form_comp_sub h (ck e) (ke e a.1)) o.1 le).2 fun y u => ?_) y
        rw [← Set.indicator_of_mem (s := O) u (_ ∘ _ - _), indicator_comp_sub_eq (ko e), indicator_comp_sub_eq (ko e'), f₁ e' a' _ (Ho_indicator_and_eq_zero_of_restrict b o.1 le).1 e a, sub_self]; rfl⟩⟩) m
    exact ⟨ck e, fun y => ⟨(ke e this.1).2 y, this.2 y⟩⟩
  have dN : (P.toSubgroup ⊓ D).Normal := ⟨fun e m g => sC g e m⟩
  have ij : Z.j.range.map Z.κ = In Y := by rw [← MonoidHom.range_comp]; exact congrArg _ (MonoidHom.ext (k_j Z))
  have un := t0 p Y ((P.toSubgroup ⊓ D).map Z.κ) U B oU st (by
      rw [← ij, ← Subgroup.map_sup]
      exact compactness_condition_map Z.con.1 Z.con.2.1 (fun e q => (Z.inn e q).1) (Subgroup.normal_mul (P.toSubgroup ⊓ D) _ ▸ (dC.isCompact.mul (isCompact_range Z.con.1)).isClosed) fun q => Subgroup.mem_sup_right ⟨q, rfl⟩)
    (so_le so (by rw [← ij, ← Subgroup.map_sup]; exact Subgroup.map_le_range _ _)) (by rintro _ ⟨e, m, rfl⟩; exact ⟨sm e (dP m), kb e m, lU e m⟩)
  have rr : ∀ e ∈ S, ∃ (r : ℕ) (t : Fin r → U), SO.U.HasRootsOnCharacters U (Z.κ e) B t := fun e m => (lU e (sd e m)).elim fun N h => rt p Y U B _ N oU st (kb e (sd e m)) h (vp_of_exists_lg_pow (sm _ (inv_mem m.1)) fun O' o' => by
    obtain ⟨P', -, h⟩ := vu' O' o'
    obtain ⟨n, n0, u⟩ := (h 1).2.2.1 _ (sD e m)
    exact ⟨n, n0, ((h 1).2.2.2.1 _ u).2⟩)
  let W := Submodule.span ℂ_[p] {f : Y.Q → ℂ_[p] | ∃ e ∈ S, ∃ l, IsZeroExtendedHom O l ∧ f = l ∘ Z.κ e - l}
  have wO : ∀ f ∈ W, IsZeroExtendedHom O f := fun f m => Ho_of_mem_span (Submodule.span_mono (by rintro _ ⟨e, -, l, a, rfl⟩; exact form_comp_sub a (ck e) (ko e)) m)
  have wk : ∀ g, ∀ f ∈ W, f ∘ Z.κ g ∈ W := fun g f m => (Submodule.span_le (p := W.comap (pb (Z.κ g)))).2 (by
    rintro _ ⟨e, a, l, b, rfl⟩
    exact Submodule.subset_span ⟨_, sC g⁻¹ e a, _, isForm_comp_of_isOpenInvariant b (ck g) (ko g), funext fun y => by simp [LinearMap.funLeft_apply]⟩) m
  obtain ⟨m, σ, φ, cσ, kσ, li, eW, ac⟩ := k_sub (Z := Z) W o 2 fun f m => ⟨matrixLog_ho (wO f m), fun g => wk g f m, fun τ h => by
    clear h
    obtain ⟨J, _, _, L, x, bs⟩ := exists_bs_of_isOpen (p := p) o.1
    rw [← one_smul ℂ_[p] f]
    generalize (1 : ℂ_[p]) = a
    induction m using Submodule.span_induction generalizing a with
    | mem f m =>
      obtain ⟨e, u, l, b, rfl⟩ := m
      refine Submodule.subset_span ⟨e, u, algebraMap _ _ ∘ τ ∘ (a • l), Ho_of_mem_span ?_, funext fun y => by simp [mul_sub]⟩
      rw [show algebraMap _ ℂ_[p] ∘ τ ∘ (a • l) = ∑ i, algebraMap _ ℂ_[p] (τ (a * l (x i))) • zC p ∘ L i from funext fun y => by
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, bs.2 l b y, Finset.mul_sum, map_sum, mul_left_comm a]
        exact Finset.sum_congr rfl fun i _ => (congrArg _ (dual_apply_algebraMap_mul τ (L i y).1 _)).trans ((map_mul _ _ _).trans (mul_comm _ _))]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (isForm_padicComplex_comp (bs.1 i).1))
    | zero => convert zero_mem W using 1; ext; simp
    | add _ _ _ _ u v => convert add_mem (u a) (v a) using 1; ext; simp
    | smul r _ _ u => rw [smul_smul]; exact u _⟩
  have fW : ∀ x, lgF φ x ∈ W := fun x => eW.ge ⟨x, rfl⟩
  have nσ : ∀ s, ¬ IsOfFinOrder (χ s) → IsNilpotent (lm p (bc (σ s))) := fun s b => by
    obtain ⟨N, h⟩ := du s⁻¹ (by simpa using b)
    have dl := apply_pow_mulVec_eq_iterate (fun x => (ac s⁻¹ x).2 ((inv_inv s).symm ▸ sa s)) N
    rw [inv_inv] at dl
    refine ⟨N, toLin'.injective (LinearMap.ext fun x => ?_)⟩
    obtain ⟨y, u, v⟩ := (Submodule.span_le (p := (LinearMap.ker (toLin' (lm p (bc (σ s)) ^ N))).map (lgF φ))).2 (fun f w => (eW.le (Submodule.subset_span w)).elim fun y v => ⟨y, eq_zero_of_scalarCombination_eq_zero φ li (by
      obtain ⟨e, a, l, b, rfl⟩ := w
      rw [toLin'_apply, dl, v, (h e a l b).1]), v⟩) (fW x)
    rw [← sub_eq_zero.1 (eq_zero_of_scalarCombination_eq_zero φ li ((map_sub ..).trans (sub_eq_zero.2 v))), map_zero]; exact u
  obtain ⟨P₂, uσ⟩ := virtually_unipotent_of_weight_zero sw cσ kσ nσ
  have uW : ∀ e ∈ P₂, ∀ f ∈ W, ((pb (Z.κ e) - 1) ^ m) f = 0 := fun e a f u => by
    obtain ⟨x, rfl⟩ := eW.le u
    rw [← pow_one (Z.κ e)]
    exact (pb_pow_sub_one_pow_eq_zero_iff li (fun x => (ac e x).1) 1 m).2 (uσ _ (inv_mem a)) x
  have uU : ∀ e ∈ P, ∀ (j : ℕ) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom U l → ((pb (Z.κ e) - 1) ^ j) (Set.indicator O l) = 0 → ((pb (Z.κ e) - 1) ^ j) l = 0 := fun e a j => by
    induction j with
    | zero => exact fun l b z => (Ho_indicator_and_eq_zero_of_restrict b o.1 le).2 fun y u => by simpa [u] using congrFun z y
    | succ j i => exact fun l b z => i (l ∘ Z.κ e - l) (form_comp_sub b (ck e) (ke e a)) (by rw [indicator_comp_sub_eq (ko e)]; exact z)
  have s₀ := sP _ m₀
  obtain ⟨r, t, h⟩ := rr _ s₀
  have key : ∀ i j, (t i * (t j)⁻¹).1 ∈ B := fun i j => by
    obtain ⟨P', l', c, n, n0, hc⟩ := tr p Y Z _ U B P.toOpenSubgroup S oU st dN (le_antisymm (fun e a => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure a)) (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 sd) dC)) (fun e a y => ⟨((ke e a).2 y).2, pB e a y⟩) (fun e a => ⟨kb e (sd e a), rr e a⟩) un _ s₀ r t i j h
    let ι : (Y.Q → ℚ_[p]) →ₗ[ℚ_[p]] Y.Q → ℂ_[p] := (Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft _
    let M : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := ⟨⟨⟨{l | IsZeroExtendedHom U l ∧ (∀ b ∈ B, l b = 0) ∧ Set.indicator O l ∈ W}, fun a b => ⟨Ho_of_mem_span (add_mem (Submodule.subset_span a.1) (Submodule.subset_span b.1)), fun y u => by simp [a.2.1 y u, b.2.1 y u],
      by rw [Set.indicator_add']; exact add_mem a.2.2 b.2.2⟩⟩, Ho_of_mem_span (zero_mem _), fun _ _ => rfl, by simp⟩, fun r l a => ⟨Ho_of_mem_span (Submodule.smul_mem _ r (Submodule.subset_span a.1)), fun y u => by simp [a.2.1 y u],
      by convert W.smul_mem r a.2.2 using 1; exact funext (Set.indicator_const_smul_apply _ r l)⟩⟩
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (inter_mem P₂.toOpenSubgroup.mem_nhds_one P'.mem_nhds_one))
    have vn := unipotent_cocycle_vanishes_on_inf sw oU P' c ((M.restrictScalars ℚ_[p]).comap ι) (fun l u => have v := hc _ u.1 u.2.1; ⟨u.1, (algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.continuous_iff.2 v.1, fun g => ⟨⟨isForm_comp_of_isOpenInvariant u.1 (ck g) (ke g (l' g.2)), fun y w => u.2.1 _ (pB g (l' g.2) y w), by
      convert wk g _ u.2.2 using 1; exact funext fun y => by by_cases h : y ∈ O <;> simp [h, (ko g).2, ι]⟩, fun g' => ai (((v.2 g).1 g').trans (map_add (algebraMap ℚ_[p] ℂ_[p]) _ _).symm), fun q a b => ai (((v.2 g).2.1 q a b).trans (map_zero _).symm)⟩⟩)
      N (fun e a => (interior_subset (hN a)).2) (fun l u d a y => ai (by
        have v := (kb d ⟨l' (interior_subset (hN a.2)).2, a.1⟩).2 y
        exact sub_eq_zero.1 ((form_mul_inv₂ u.1 (v.1.2 y.2) y.2).symm.trans (u.2.1 _ (v.2 y.2)))))
      fun g a => ⟨m, fun l u => uU g (l' (interior_subset (hN a)).2) m _ u.1 (uW g (interior_subset (hN a)).1 _ u.2.2)⟩
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    have pm := N.toSubgroup.pow_index_mem (e₀ ^ P.toSubgroup.index)
    have z := vn ⟨_, (interior_subset (hN pm)).2⟩ ⟨pow_mem (pow_mem m₀ _) _, pm⟩
    obtain ⟨J, _, _, L, x, bs⟩ := exists_bs_of_isOpen (p := p) oU
    refine (mB _).2 ⟨(t i * (t j)⁻¹).2, fun e a l b => ?_⟩
    have : ∀ k, (zC p ∘ L k) (Z.κ e (t i * (t j)⁻¹).1) = (zC p ∘ L k) (t i * (t j)⁻¹).1 := fun k => by
      have u := isForm_padicComplex_comp (bs.1 k).1
      have v : (zC p ∘ L k) ∘ Z.κ e - zC p ∘ L k ∈ M := ⟨form_comp_sub u (ck e) (ke e a.1), fun y w => ((mB y).1 w).2 e a _ u, Submodule.subset_span ⟨e, a, _, (Ho_indicator_and_eq_zero_of_restrict u o.1 le).1, indicator_comp_sub_eq (ko e) _⟩⟩
      have q : ι (fun y => (L k (Z.κ e y) : ℚ_[p]) - L k y) = (zC p ∘ L k) ∘ Z.κ e - zC p ∘ L k := funext fun y => map_sub (algebraMap ℚ_[p] ℂ_[p]) _ _
      have w := ((hc _ v.1 v.2.1).2 ⟨_, (interior_subset (hN pm)).2⟩).2.2 _ rfl
      rw [← form_mul_inv₂ v.1 (t i).2 (t j).2, ← congrFun q (c _), show ι _ _ = 0 from (congrArg (algebraMap ℚ_[p] ℂ_[p]) (z _ (show ι _ ∈ M from q ▸ v))).trans (map_zero _)] at w
      exact sub_eq_zero.1 ((mul_eq_zero.1 w.symm).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 n0) (Nat.cast_ne_zero.2 N.toSubgroup.index_ne_zero_of_finite)))
    rw [Pi.sub_apply, Function.comp_apply, bs.2 l b, bs.2 l b (t i * (t j)⁻¹).1, sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (this k)
  obtain ⟨t₀, u⟩ : ∃ t₀ : U, ∀ i, (t i * t₀⁻¹).1 ∈ B := by
    rcases r with _ | r
    exacts [⟨1, (·.elim0)⟩, ⟨t 0, (key · 0)⟩]
  refine ⟨_, P.toSubgroup.index_ne_zero_of_finite, r, t₀, map_pow Z.κ e₀ _ ▸ kb _ (sd _ s₀), map_pow Z.κ e₀ _ ▸ fun k ψ A a b c d e f => (h k ψ A a b c d e f).trans (Finset.prod_congr rfl fun i _ => ?_)⟩
  rw [← inv_mul_cancel_right (t i) t₀, map_mul, show ψ (t i * t₀⁻¹) = 1 from e (u i), one_mul]
end ProPGrothendieck.SO.S
