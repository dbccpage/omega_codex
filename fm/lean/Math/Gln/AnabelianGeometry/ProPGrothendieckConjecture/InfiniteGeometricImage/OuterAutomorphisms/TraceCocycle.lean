import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.GradedPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexTrace

noncomputable section
namespace ProPGrothendieck.SO.H
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc cb ntL)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
section
variable {V : Type} [Group V] (O : Subgroup V) [O.Normal] [Fintype (V ⧸ O)] {t : V →* ℂ_[p]} (h : ∀ o ∈ O, t o = 1)
theorem h5_mv {F : V → ℂ_[p]} (f : ∀ y, ∀ o ∈ O, F (y * o) = F y) (x y : V) : ∑ q : V ⧸ O, F (x * q.out * y) = ∑ q : V ⧸ O, F q.out :=
  Fintype.sum_equiv ((Equiv.mulRight (y : V ⧸ O)).trans (Equiv.mulLeft (x : V ⧸ O))) _ _ fun q => by
    rw [← f _ _ (QuotientGroup.eq.1 (show ((x * q.out * y : V) : V ⧸ O) = (x * (q * y) : V ⧸ O).out by simp [mul_assoc])), mul_inv_cancel_left]; rfl
include h
theorem sum_quotient_character_eq_ite : ∑ q : V ⧸ O, t q.out = if t = 1 then (Fintype.card (V ⧸ O) : ℂ_[p]) else 0 := by
  split_ifs with o
  · simp [o]
  obtain ⟨y, n⟩ := DFunLike.ne_iff.1 o
  have := h5_mv O (F := t) (fun y o m => by rw [map_mul, h o m, mul_one]) y 1
  simp only [mul_one, map_mul, ← Finset.mul_sum] at this
  exact by_contra fun o => n ((mul_eq_right₀ o).1 this)
variable [TopologicalSpace V] [IsTopologicalGroup V]
theorem h5_co (o : IsOpen (O : Set V)) {g : V → ℂ_[p]} (c : Continuous g) (a : ∀ x ∈ O, ∀ y ∈ O, g (x * y) = g x + g y) : ∃ d ∈ ContinuousTwistedCocycles t, ∀ y ∈ O, d y = ∑ q : V ⧸ O, t q.out * g (q.out⁻¹ * y * q.out) := by
  have : DiscreteTopology (V ⧸ O) := QuotientGroup.discreteTopology o
  have hr : ∀ y : V, y * ((y : V ⧸ O).out)⁻¹ ∈ O := fun y => by rw [← QuotientGroup.eq_one_iff]; simp
  obtain ⟨C, c1, c2⟩ : ∃ C : V → ℂ_[p], Continuous C ∧ ∀ u ∈ O, ∀ y, C (u * y) = g u + C y := ⟨fun y => g (y * ((y : V ⧸ O).out)⁻¹),
    c.comp (continuous_id.mul ((continuous_of_discreteTopology (f := fun q : V ⧸ O => q.out)).comp QuotientGroup.continuous_mk).inv), fun u m y => by
      beta_reduce
      rw [← a u m _ (hr y), QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 m, one_mul, mul_assoc]⟩
  refine ⟨fun y => ∑ q : V ⧸ O, t q.out * (C (q.out⁻¹ * y) - C q.out⁻¹), Submodule.subset_span ⟨by fun_prop, fun x y => ?_⟩, fun y m => Finset.sum_congr rfl fun q _ => ?_⟩
  · beta_reduce
    rw [← h5_mv O (F := fun s => t s * (C (s⁻¹ * y) - C s⁻¹)) (fun s u m => by
      simp only [map_mul, h u m, _root_.mul_inv_rev, mul_assoc, c2 _ (inv_mem m)]; ring) x⁻¹ 1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [mul_one, _root_.mul_inv_rev, inv_inv, ← mul_assoc, ← map_mul, mul_inv_cancel, one_mul]
    ring
  · have := c2 _ (Subgroup.Normal.conj_mem' inferInstance y m q.out) q.out⁻¹
    rw [mul_inv_cancel_right] at this
    rw [this, add_sub_cancel_right]
end
set_option maxHeartbeats 500000 in
theorem relIndex_mul_moment_eq_trace_sub_pow {X : Fr p} {e : X.E} {Θ} (w : ℂ_[p]) {U : Subgroup X.Q} (op : SurfaceGroupOuterActions.IsInducedOperator Θ (SurfaceGroupOuterActions.ActionLogarithm e)) (o : IsOpen (U : Set X.Q)) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ φ O} (tf : SurfaceGroupOuterActions.TransformsBy ρ φ) (hm : SurfaceGroupOuterActions.IsHomBasisExtendedByZero O φ) (cr : IsOpenCharacteristicSubgroup O)
    (le : O ≤ U) (j : ℕ) (z : ∀ q ∉ O, (bc (ρ (X.j q)) * Θ ι ρ ^ j).trace = w ^ j + if j = 0 then 1 else 0) {t} (l : t ∈ FiniteOrderCharacters₂ p U) (k : ∀ y : U, y.1 ∈ O → t y = 1) :
    O.relIndex U * P.tj (.single (X.κ e) 1) w j t = (Θ ι ρ ^ j).trace - w ^ j + if j = 0 then (O.relIndex U : ℂ_[p]) - 1 else 0 := by
  obtain ⟨st, -, a3, -, -, inj, ho, -⟩ := SurfaceGroupOuterActions.C.layerCohomology_holds.2 p X ι ρ φ O tf hm
  have := ((SurfaceGroupOuterActions.C.layerCohomology_holds.1 p X O).2 st).1
  have := O.quotient_finite_of_isOpen cr.1
  have := Subgroup.finiteIndex_of_finite_quotient (H := O)
  have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  have eM : (O.relIndex U : ℂ_[p]) = Fintype.card (U ⧸ O.subgroupOf U) := congrArg _ Nat.card_eq_fintype_card
  have m0 : (Fintype.card (U ⧸ O.subgroupOf U) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have cc := fun W => exists_Cr_subgroup_subset_open (W := W) X.pro X.sf
  have g := (outerLog_eq_log_and_log_exists e).2
  have r1 : ∀ (q : X.Q) c y, cb φ (bc (ρ (X.j q)) *ᵥ c) y = cb φ c (q⁻¹ * y * q) := fun q c y => by
    simp only [cb, SurfaceGroupOuterActions.bc_mulVec_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (tf.2 k).2 (X.j q) y
    rw [← map_inv, (X.inn 1 _).2.1, MulAut.conj_apply, inv_inv] at this
    rw [← Finset.sum_smul, this]; simp only [mul_comm]
  have T := fun (c : ContinuousTwistedCocycles t) => (g _ (Pq_odE_of_mem_cocycles cc o l c.2)).2
  choose B b1 b2 using fun c : ContinuousTwistedCocycles t => exists_cocycle_log_extensionByZero cc g o l c.2
  have b3 : ∀ c (y : U), B c y = lg (X.κ e) (odE U c.1) y := fun c y => by rw [b2, extensionByZero_coe]
  have li : ∀ (a : ℂ_[p]) c c', B (a • c + c') = a • B c + B c' := fun a c c' => funext fun y => by
    rw [Pi.add_apply, Pi.smul_apply, b3, b3, b3]
    exact tendsto_nhds_unique (T _ y) ((((T c y).const_mul a).add (T c' y)).congr fun n => by simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have z0 : B 0 = 0 := by simpa using li (-1) 0 0
  let A : End ℂ_[p] (ContinuousTwistedCocycles t) := ⟨⟨fun c => ⟨B c, b1 c⟩, fun c c' => Subtype.ext (by simpa using li 1 c c')⟩, fun a c => Subtype.ext (by simpa [z0] using li a c 0)⟩
  have sp : ∀ c (y : U), (A c).1 y = lw (.single (X.κ e) 1) (Function.extend (↑) c.1 0) y.1 := fun c y => (b3 c y).trans (by simp [lw]; rfl)
  let L : ContinuousTwistedCocycles t →ₗ[ℂ_[p]] X.F := odE O ∘ₗ LinearMap.funLeft _ _ (Subgroup.inclusion le) ∘ₗ (ContinuousTwistedCocycles t).subtype
  have l1 : ∀ c (y : U), y.1 ∈ O → L c y = c.1 y := fun c y m => extensionByZero_coe (U := O) _ ⟨y, m⟩
  obtain ⟨r, hr⟩ : ∃ r : ContinuousTwistedCocycles t →ₗ[ℂ_[p]] ι → ℂ_[p], ∀ c, cb φ (r c) = L c := ⟨(LinearEquiv.ofInjective (ntL φ) inj).symm.toLinearMap ∘ₗ L.codRestrict _ fun c => by
    obtain ⟨a, b, d⟩ := ad_ex (ψ := 1) cr.1 (c := c.1 ∘ Subgroup.inclusion le) (Submodule.subset_span ⟨(continuous_and_map_mul_of_mem_cocycles c.2).1.comp (continuous_subtype_val.subtype_mk _), fun u v => by
      simp only [Function.comp_apply, map_mul, (continuous_and_map_mul_of_mem_cocycles c.2).2, k (Subgroup.inclusion le u) u.2, MonoidHom.one_apply]⟩)
    exact ((ho _).2 ⟨a, b, fun x m y n => by simpa using d ⟨x, m⟩ ⟨y, n⟩⟩).imp fun _ => Eq.symm, fun c => LinearEquiv.ofInjective_symm_apply (ntL φ) (h := inj) _⟩
  have ex : ∀ {a b}, (∀ y : U, y.1 ∈ O → cb φ a y = cb φ b y) → a = b := fun {a b} h => inj (funext fun y => (em (y ∈ O)).elim (fun m => h ⟨y, le m⟩ m)
    fun m => (((ho _).1 ⟨a, rfl⟩).2.1 y m).trans (((ho _).1 ⟨b, rfl⟩).2.1 y m).symm)
  have rA : ∀ c, r (A c) = Θ ι ρ *ᵥ r c := fun c => ex fun y m => by
    rw [← op ι ρ φ tf, hr, hr, l1 _ y m, (outerLog_eq_log_and_log_exists e).1]
    refine (b3 c y).trans (congrArg lim (Filter.map_congr ((eventually_pow_prime_pow_apply_mem_open cc g cr.1 m).mono fun n u => ?_)))
    beta_reduce
    rw [extensionByZero_coe, l1 c y m, show odE U c.1 _ = _ from extensionByZero_coe c.1 ⟨_, le u⟩, show L c _ = _ from l1 c ⟨_, le u⟩ u]
  have rj : ∀ j c, r ((A ^ j) c) = Θ ι ρ ^ j *ᵥ r c := fun j c => by
    induction j with
    | zero => exact (one_mulVec _).symm
    | succ j i => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← i, ← rA]; rfl
  let P₀ := ∑ q : U ⧸ O.subgroupOf U, t q.out • bc (ρ (X.j q.out))
  have p1 : ∀ a y, cb φ (P₀ *ᵥ a) y = ∑ q : U ⧸ O.subgroupOf U, t q.out * cb φ a ((q.out : X.Q)⁻¹ * y * q.out) := fun a y => by
    rw [sum_mulVec]
    refine (congrFun (map_sum (ntL φ) _ _) y).trans ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun q _ => ?_))
    rw [smul_mulVec, map_smul, ← r1]; rfl
  have p2 : ∀ c, P₀ *ᵥ r c = (Fintype.card (U ⧸ O.subgroupOf U) : ℂ_[p]) • r c := fun c => ex fun y m => by
    rw [p1, show cb φ (_ • r c) = _ from map_smul (ntL φ) _ _, Pi.smul_apply, show ntL φ (r c) = _ from hr c, hr, l1 c y m, Finset.sum_congr rfl (g := fun _ => c.1 y) fun q _ => ?_]
    · simp
    have n := Subgroup.Normal.conj_mem' inferInstance y.1 m q.out.1
    have a := (continuous_and_map_mul_of_mem_cocycles c.2).2 q.out (q.out⁻¹ * y * q.out)
    rw [← mul_assoc, mul_inv_cancel_left, (continuous_and_map_mul_of_mem_cocycles c.2).2, k y m] at a
    rw [show L c ((q.out : X.Q)⁻¹ * y * q.out) = _ from l1 c (q.out⁻¹ * y * q.out) n]
    linear_combination -a
  let S : ContinuousTwistedCocycles t →ₗ[ℂ_[p]] ℂ_[p] := ∑ q : U ⧸ O.subgroupOf U, LinearMap.proj q.out ∘ₗ (ContinuousTwistedCocycles t).subtype
  have eS : ∀ c, S c = ∑ q : U ⧸ O.subgroupOf U, c.1 q.out := fun c => LinearMap.sum_apply _ _ _
  let β : ContinuousTwistedCocycles t := ⟨fun u => t u - 1, character_sub_one_mem_Zc (IsLocallyConstant.continuous l)⟩
  have r0 : ∀ c, r c = 0 ↔ ∀ y : U, y.1 ∈ O → c.1 y = 0 := fun c => ⟨fun h y m => by rw [← l1 c y m, ← hr, h]; simp [cb], fun h => ex fun y m => by rw [hr, l1 c y m, h y m]; simp [cb]⟩
  have kr : ∀ c, r c = 0 → (Fintype.card (U ⧸ O.subgroupOf U) : ℂ_[p]) • c + S c • β = 0 := fun c h => Subtype.ext (funext fun y => by
    have := h5_mv (O.subgroupOf U) (F := c.1) (fun y u m => by rw [(continuous_and_map_mul_of_mem_cocycles c.2).2, (r0 c).1 h u m, mul_zero, add_zero]) y 1
    simp only [mul_one, (continuous_and_map_mul_of_mem_cocycles c.2).2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← eS] at this
    show _ * c.1 y + S c * (t y - 1) = 0
    linear_combination this)
  have : Module.Finite ℂ_[p] (ContinuousTwistedCocycles t) := .of_injective (r.prod S) ((injective_iff_map_eq_zero _).2 fun c h => by
    simpa [show S c = 0 from congrArg Prod.snd h] using kr c (congrArg Prod.fst h))
  have rβ := (r0 β).2 fun y m => sub_eq_zero.2 (k y m)
  have aβ : A β = 0 := Subtype.ext (funext fun y => (b3 β y).trans (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ((eventually_pow_prime_pow_apply_mem_open cc g (o.isOpenMap_subtype_val _ (IsLocallyConstant.isOpen_fiber l (t y))) ⟨y, rfl, rfl⟩).mono
    fun n ⟨u, a, b⟩ => by beta_reduce; rw [← b, extensionByZero_coe, extensionByZero_coe]; exact (mul_eq_zero_of_right _ (sub_eq_zero.2 (congrArg (· - 1) a))).symm))))
  have := ad_tr r ((Fintype.card (U ⧸ O.subgroupOf U) : ℂ_[p]) • A ^ j + if j = 0 then S.smulRight β else 0) (toLin' (Θ ι ρ ^ j * P₀))
    (fun c => by rw [toLin'_apply, ← mulVec_mulVec, p2, mulVec_smul, ← rj]; split_ifs <;> simp [rβ]) (fun c h => by
      cases j with
      | zero => simpa using kr c h
      | succ j => rw [if_neg j.succ_ne_zero, add_zero, LinearMap.smul_apply, ← map_smul, eq_neg_of_add_eq_zero_left (kr c h), pow_succ, End.mul_apply, map_neg, map_smul, aβ]; simp) fun a => by
      obtain ⟨h1, -, h2⟩ := (ho _).1 ⟨a, rfl⟩
      obtain ⟨d, m, hd⟩ := h5_co (O.subgroupOf U) (t := t) k (cr.1.preimage continuous_subtype_val) (g := fun y => cb φ a y) (h1.comp continuous_subtype_val) fun x m y n => h2 _ m _ n
      exact ⟨(A ^ j) ⟨d, m⟩, by rw [rj, toLin'_apply, ← mulVec_mulVec, ex (a := P₀ *ᵥ a) (b := r ⟨d, m⟩) fun y n => by rw [p1, hr, l1 _ y n]; exact (hd y n).symm]⟩
  have e1 : ∀ q : U ⧸ O.subgroupOf U, (Θ ι ρ ^ j * t q.out • bc (ρ (X.j q.out))).trace = t q.out * (w ^ j + if j = 0 then 1 else 0) + if q = 1 then (Θ ι ρ ^ j).trace - (w ^ j + if j = 0 then 1 else 0) else 0 := fun q => by
    have i : q.out.1 ∈ O ↔ q = 1 := (QuotientGroup.eq_one_iff (N := O.subgroupOf U) q.out).symm.trans (by rw [QuotientGroup.out_eq'])
    rw [Matrix.mul_smul, trace_smul, trace_mul_comm, smul_eq_mul]
    by_cases n : q = 1
    · rw [if_pos n, k _ (i.2 n), a3 _ (i.2 n), bc, Matrix.map_one _ (map_zero _) (map_one _)]; simp
    · rw [if_neg n, z _ (mt i.1 n), add_zero]
  have sm := sum_quotient_character_eq_ite (O.subgroupOf U) (t := t) k
  rw [trace_toLin'_eq, Matrix.mul_sum, trace_sum, Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_add_distrib, ← Finset.sum_mul, sm, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), map_add, map_smul,
    apply_ite (LinearMap.trace _ _), LinearMap.trace_smulRight, eS, Finset.sum_sub_distrib, sm, map_zero] at this
  have se := Classical.epsilon_spec (p := fun A : End ℂ_[p] (ContinuousTwistedCocycles t) => ∀ c y, (A c).1 y = lw (.single (X.κ e) 1) (Function.extend (↑) c.1 0) y.1) ⟨_, sp⟩
  rw [P.tj, show Classical.epsilon _ = A from LinearMap.ext fun c => Subtype.ext (funext fun y => (se c y).trans (sp c y).symm), eM]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul] at this
  split_ifs at this ⊢ <;> linear_combination -this
theorem h5_holds : H5 := by
  intro p _ X e Θ w U op o tr j t l
  obtain ⟨O, cr, le⟩ := exists_Cr_subgroup_subset_open X.pro X.sf (isOpen_map_ker_of_finiteOrderCharacter o l) (one_mem (t.ker.map U.subtype))
  obtain ⟨-, d, ρ, φ, tf, hm⟩ := (SurfaceGroupOuterActions.C.layerCohomology_holds.1 p X O).2 ⟨cr.1, fun e => cr.2 _ (X.con.2.2.comp (.prodMk_right e))⟩
  have le' : O ≤ U := fun y m => Subgroup.map_subtype_le _ (le m)
  have z : ∀ q ∉ O, (bc (ρ (X.j q)) * Θ _ ρ ^ j).trace = w ^ j + if j = 0 then 1 else 0 := fun q n => by
    cases j with
    | zero =>
      rw [pow_zero, mul_one, bc, ← AddMonoidHom.map_trace (algebraMap ℚ_[p] ℂ_[p]), (SurfaceGroupOuterActions.C.layerCohomology_holds.2 p X _ ρ φ O tf hm).2.2.2.2.1 q n, map_ofNat]
      norm_num
    | succ j => simpa using tr _ ρ φ O tf hm cr q n (j + 1) (by omega)
  have := O.quotient_finite_of_isOpen cr.1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 fun h => O.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero h))
    ((relIndex_mul_moment_eq_trace_sub_pow w op o tf hm cr le' j z l fun y m => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (le m)).trans (relIndex_mul_moment_eq_trace_sub_pow w op o tf hm cr le' j z (IsLocallyConstant.const 1) fun _ _ => rfl).symm)
end ProPGrothendieck.SO.H
