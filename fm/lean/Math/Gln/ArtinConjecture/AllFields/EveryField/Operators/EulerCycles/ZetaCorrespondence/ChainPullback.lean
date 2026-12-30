import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.ZetaCorrespondence.CocycleCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.ZetaCorrespondence₂
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val integralFiniteAdeles₈)
variable {p N : ℕ} [Fact p.Prime] {k K O M W : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing O] [AddCommGroup M] [AddCommGroup W]
  [Module O M] [Module O W] (X : Side p K) {S : Set (Pl K)} {𝒜 : Set (Mat K N N → O)} {𝒮 : Submodule O (GA K N → W)} {f : GA K N → W} {a x u g : GA K N} {y : Mat K N N}
open Tr (carry)

variable (p S 𝒮) in
structure _root_.ArtinAllFields.EF.Op.EulerCycleRatio.IsCoefs : Prop where
  inv : ∀ f ∈ 𝒮, ∀ u ∈ cong p K N, ∀ a, f (a * part Sᶜ u) = f a
  compact : ∀ f ∈ 𝒮, ∃ Y, IsCompact Y ∧ ∀ a, part Sᶜ a ∉ Y → f a = 0
  carry : ∀ f ∈ 𝒮, ∀ x a, Tr.carry S (cong p K N) f x a ∈ 𝒮

theorem carry_mul (hu : u ∈ Tr.off S (cong p K N)) : carry S (cong p K N) f (x * part S u) (a * u) = carry S (cong p K N) f x a := funext fun z => by
  simp only [carry, _root_.mul_inv_rev, mul_assoc, mul_mem_cancel_left (inv_mem hu), ← map_mul, mul_inv_cancel_left]

theorem carry_zero {Y : Set (GA K N)} (h : ∀ a, part Sᶜ a ∉ Y → f a = 0) (n : part Sᶜ x ∉ Y) : carry S (cong p K N) f x a = 0 :=
  funext fun _ => ite_eq_right_iff.2 fun _ => h _ (by rwa [map_mul, part_part, Set.compl_inter_self, part_empty, mul_one])

theorem carry_inv (h : ∀ a, f (a * part Sᶜ u) = f a) : carry S (cong p K N) f (x * part Sᶜ u) a = carry S (cong p K N) f x a := funext fun z => by
  simp only [carry, ← Cv.off_comm (Cv.part_off u), h]

theorem out_mem (q : GA K N ⧸ Tr.off S (cong p K N)) : q.out⁻¹ * a ∈ Tr.off S (cong p K N) ↔ q = a := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']

variable (p) in
theorem exists_finset_lattices_support {Y} (c : IsCompact Y) (h : ∀ a, part Sᶜ a ∉ Y → f a = 0) : ∃ T : Finset (GA K N ⧸ Tr.off S (cong p K N)), ∀ a : GA K N, ↑a ∉ T → f a = 0 :=
  have := QuotientGroup.discreteTopology (Tr.isOpen_off (S := S) (isLv_congruence_group (p := p) (N := N)))
  ⟨(c.image (QuotientGroup.continuous_mk (N := Tr.off S (cong p K N)))).finite_of_discrete.toFinset, fun a n => h a fun m =>
    n ((Set.Finite.mem_toFinset _).2 ⟨_, m, QuotientGroup.eq.2 (by simp [Tr.mem_off, part_part])⟩)⟩

theorem mem_of_carry (inv : ∀ u ∈ cong p K N, ∀ a, f (a * part Sᶜ u) = f a) {Y} (c : IsCompact Y) (h : ∀ a, part Sᶜ a ∉ Y → f a = 0)
    (m : ∀ a, carry S (cong p K N) f a a ∈ 𝒮) : f ∈ 𝒮 := by
  obtain ⟨T, z⟩ := exists_finset_lattices_support p c h
  have e (q : GA K N ⧸ Tr.off S (cong p K N)) (a : GA K N) : carry S (cong p K N) f q.out q.out a = if q = a then f a else 0 :=
    if_ctx_congr (out_mem q) (fun m => by rw [← inv _ ((out_mem q).2 m), part_part, Set.inter_self, mul_assoc, part_mul_compl, mul_inv_cancel_left]) fun _ => rfl
  convert 𝒮.sum_mem (t := T) fun q _ => m q.out using 1
  ext a; simpa [e] using z a

variable (μ : (GA K N → W) → relativeCocycles₂ N K O)

variable (S) in
def kf (u : IdealsPrimeTo S) (f : GA K N → W) (z : LatticeIdealPair p N S × Mat K N N) : relativeCocycles₂ N K O :=
  zs X S z.1.1.out z.2 fun c x => (if dv S c * u = z.1.2 then (1 : O) else 0) • μ (carry S (cong p K N) f x z.1.1.out)

variable (S) in
def lat (j : SubspaceFlagVertex K N) (z : LatticeIdealPair p N S × Mat K N N) : Set (GA K N) := X.zetaLattice S (cong p K N) j (z.1.1.out, natMat X z.2)

variable (S 𝒜 𝒮) in
structure IsMu : Prop where
  lin : LinOn 𝒮 μ
  eqv : ∀ γ, ∀ f ∈ 𝒮, rp O γ (μ f) = μ fun a => f ((X.emb γ)⁻¹ * a)
  mem : ∀ f ∈ 𝒮, ∀ t a o, (fun y => (μ (carry S (cong p K N) f (o * pt X S a y) a)).1 t) ∈ 𝒜

theorem kf_mk (u D) : kf X S μ u f ((a, D), y) = zs X S a y fun c x => (if dv S c * u = D then (1 : O) else 0) • μ (carry S (cong p K N) f x a) := by
  obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul (Tr.off S (cong p K N)) a
  simp only [kf, e, zetaSum_mul X v.2, carry_mul v.2, map_mul, dv_det_eq_one_of_mem_off v.2, mul_one]

theorem lat_mk (lev : IsLev p S) (r : Tr.Rel S y g) (j D) : lat X S j ((a, D), y) = X.zetaLattice S (cong p K N) j (a, natMat X y) :=
  have r := (rel_nat X lev r).1
  (r.zetaLattice_eq_iff X r isLv_congruence_group _ _ _).2 ⟨by simp, (out_mem _).2 rfl⟩

set_option maxHeartbeats 600000 in
theorem isTest_in (lev : IsLev p S) {s : List (SubspaceFlagVertex K N)} (ne : s ≠ []) (a o l) :
    IsTest (invOn N S) {y | s.map (X.zetaLattice S (cong p K N) · (a, natMat X y)) = l ∧ CarriesLatticeInto S a y o} := by
  set V := {y | s.map (X.zetaLattice S (cong p K N) · (a, natMat X y)) = l ∧ CarriesLatticeInto S a y o}
  obtain e | ⟨y₀, rfl, m₀, ho, -⟩ := V.eq_empty_or_nonempty
  · exact e ▸ .empty
  obtain ⟨g₀, r₀⟩ := exists_rel lev.1 m₀
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil s ne
  let Z : Set (GA K N × Mat K N N) := (fun z => X.nat g₀ * (X.nat z.1)⁻¹) ⁻¹' Tr.fix X S (cong p K N) s ∩
    (fun z => idem Sᶜ • (o⁻¹.val * z.2 * a.val)) ⁻¹' (integralFiniteAdeles₈ K : Set (Af K)).matrix
  have cp : IsCompact ((integralFiniteAdeles₈ K : Set (Af K)).matrix : Set (Mat K N N)) := ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.matrix
  have op := Tr.isOpen_fix (S := S) X isLv_congruence_group s
  have c : IsClopen Z := .inter (.preimage ⟨Subgroup.isClosed_of_isOpen _ op, op⟩ (continuous_const.mul ((continuous_nat X).comp continuous_fst).inv))
    (.preimage ⟨cp.isClosed, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix⟩ (((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const).const_smul (idem Sᶜ)))
  have e {y g} (r : Tr.Rel S y g) : y ∈ V ↔ (g, y) ∈ Z := and_congr
    (eq_comm.trans (((rel_nat X lev r₀).1.map_zetaLattice_eq_iff X (rel_nat X lev r).1 isLv_congruence_group ne a a).trans (and_iff_left (by simp)))) ⟨(·.2.2), (⟨r.invOn, ho, ·⟩)⟩
  have := Tr.isSch_of lev.1 (H := V.indicator 1) (LocallyConstant.charFn ℤ c).2 (fun y g r => Set.indicator_eq_indicator (e r) rfl)
    ((isCompact_cong (p := p)).image (f := fun u => X.nat (X.emb j.g * u⁻¹ * (X.emb j.g)⁻¹ * X.nat g₀))
      ((continuous_nat X).comp (((continuous_inv.const_mul _).mul_const _).mul_const _)))
    (cp.image (f := fun m => o.val * m * a⁻¹.val) (mulHomeo o a⁻¹).continuous) fun y n => by
      have m := Set.mem_of_indicator_ne_zero n
      obtain ⟨g, r⟩ := exists_rel lev.1 m.2.1
      refine ⟨_, ⟨_, (Tr.mem_fix X).1 ((e r).1 m).1 j hj, rfl⟩, r.congr ?_, _, m.2.2.2, ?_⟩
      · simp [X.nat_part, X.nat_nat, part_part, mul_assoc]
      · simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  convert this.fibre one_ne_zero using 1
  exact Set.ext fun _ => (Set.indicator_eq_one_iff_mem ℤ).symm

variable {μ} (h : IsCoefs p S 𝒮)
include h

theorem _root_.ArtinAllFields.EF.Op.EulerCycleRatio.IsCoefs.valid : (X.sys 𝒮 ∅).Valid :=
  have v : (X.sys (coef S (cong p K N) 𝒮) ∅).Valid := BorelIwasawa.valid_sys X
  { v with
    sub_anti := fun _ _ _ _ => le_rfl
    sub_act := fun γ _ f m => by
      obtain ⟨Y, c, z⟩ := h.compact f m
      exact mem_of_carry (p := p) (S := S) (f := fun a => f ((X.emb γ)⁻¹ * a)) (fun u hu a => by simp only [← mul_assoc, h.inv f m u hu])
        (c.image (f := (part Sᶜ (X.emb γ) * ·)) (continuous_const_mul _)) (fun a n => z _ fun m => n ⟨_, m, by simp⟩) fun a =>
        (congrArg (· ∈ 𝒮) (funext fun _ => by simp only [carry, mul_assoc])).mp (h.carry f m ((X.emb γ)⁻¹ * a) a) }

variable (lev : IsLev p S)
include lev

theorem carry_hecke {v} (hv : v ∉ S) (n) (m : f ∈ 𝒮) : carry S (cong p K N) (heckeP v n f) x a = conv S (cong p K N) (heckeFn p O S v n) (carry S (cong p K N) f · a) x := by
  obtain ⟨Q, _, g, o, e⟩ := Cv.exists_sum isLv_congruence_group (isConv N O lev hv n)
  have k a := (sum_heckeFn lev hv (h.inv f m) a).symm.trans (e W f a)
  ext z
  simp only [e, Finset.sum_apply, Pi.smul_apply, carry, k, Cv.off_comm (o _), smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]

set_option maxHeartbeats 600000 in
theorem _root_.ArtinAllFields.EF.Op.EulerCycleRatio.IsCoefs.isMap_hecke {v} (hv : v ∉ S) (n) : (X.sys 𝒮 ∅).IsMap (X.sys 𝒮 ∅) id id (heckeP v n) := by
  obtain ⟨Q, _, g, o, e⟩ := Cv.exists_sum isLv_congruence_group (isConv N O lev hv n)
  have k {f} (m : f ∈ 𝒮) a := (sum_heckeFn lev hv (h.inv f m) a).symm.trans (e W f a)
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun f m f' m' => funext fun a => ?_, fun c f m => funext fun a => ?_⟩, fun γ s _ f m => funext fun a => ?_, fun _ _ f m => ?_,
    fun s _ f m z a al => (k m a).trans (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (z (a * g i) (by rw [List.map_id] at al; exact al)))⟩
  · simp only [k (add_mem m m'), Pi.add_apply, k m, k m', smul_add, Finset.sum_add_distrib]
  · simp only [k (𝒮.smul_mem c m), Pi.smul_apply, k m, Finset.smul_sum, smul_comm c]
  · rw [k ((h.valid X).sub_act γ s f m)]; simp only [Side.sys_ρ, k m, mul_assoc, id]
  obtain ⟨Y, c, z⟩ := h.compact f m
  refine mem_of_carry (p := p) (S := S) (fun u hu a => ?_) (isCompact_iUnion fun i => c.image (f := (· * (part Sᶜ (g i))⁻¹)) (continuous_mul_const _))
    (fun a n => (k m a).trans (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (z _ fun m => n (Set.mem_iUnion.2 ⟨i, _, m, by simp⟩)))) fun a => ?_
  · have r u hu := heckeFn_inv (p := p) (R := O) (S := S) (v := v) (i := n) (1 : GA K N) (one_mem _) u hu
    have l := heckeFn_inv (R := O) (S := S) (v := v) (i := n) u hu 1 (one_mem _)
    simp only [map_one, one_mul, mul_one] at r l
    rw [← sum_heckeFn (R := O) lev hv (h.inv f m), ← sum_heckeFn (R := O) lev hv (h.inv f m),
      ← Cv.shift (fun x => heckeFn p O S v n x • f (a * x)) (fun u hu x => by simp only [r u hu, ← mul_assoc, h.inv f m u hu]) (part Sᶜ u)]
    simp only [l, mul_assoc]
  · rw [carry_hecke h lev hv n m, e]; exact sum_mem fun _ _ => 𝒮.smul_mem _ (h.carry f m _ _)

variable (hμ : IsMu X S 𝒜 𝒮 μ)
include hμ

theorem kf_cut (m : f ∈ 𝒮) {u : (Af K)ˣ} (int : ∀ v, val v u.val ≤ 1) {s : List (SubspaceFlagVertex K N)} (ne : s ≠ []) (l) :
    {z | s.map (lat X S · z) = l}.indicator (kf X S μ (dv S u) f) ∈ fns p S 𝒜 := by
  obtain ⟨Y, c, su⟩ := h.compact f m
  obtain ⟨T, e⟩ := exists_finset X S c
  have e (z : LatticeIdealPair p N S × Mat K N N) : kf X S μ (dv S u) f z = _ := e _ (fun _ _ n => by rw [carry_zero su n, hμ.lin.zero, smul_zero]) _ _
  refine ⟨?_, fun q t => ?_, fun z n v hv => ?_⟩
  · have one : {q : GA K N ⧸ Tr.off S (cong p K N) | ∃ y ∈ invOn N S, s.map (X.zetaLattice S (cong p K N) · (q.out, natMat X y)) = l}.Subsingleton := by
      rintro q ⟨y, m, e⟩ q' ⟨y', m', rfl⟩
      obtain ⟨g, r⟩ := exists_rel lev.1 m
      obtain ⟨g', r'⟩ := exists_rel lev.1 m'
      exact ((out_mem _).1 (((rel_nat X lev r).1.map_zetaLattice_eq_iff X (rel_nat X lev r').1 isLv_congruence_group ne _ _).1 e).2).trans q'.out_eq
    refine (one.finite.image2 (fun q (o : GA K N) => (q, dv S (GeneralLinearGroup.det q.out / o.det) * dv S u)) T.finite_toSet).subset fun q n => ?_
    obtain ⟨y, n⟩ := Function.ne_iff.1 n
    obtain ⟨a, n⟩ := Set.indicator_apply_ne_zero.1 n
    obtain ⟨o, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((e _).symm.trans_ne n)
    rw [Finset.mem_filter] at m
    exact ⟨q.1, ⟨y, m.2.1, a⟩, o, m.1, Prod.ext rfl (ite_ne_right_iff.1 (left_ne_zero_of_smul n)).1⟩
  · refine (congrArg (· ∈ locs S 𝒜) (funext fun y => ?_)).mpr ((locs S 𝒜).sum_smul_mem (t := T) (fun o => if dv S (GeneralLinearGroup.det q.1.out / o.det) * dv S u = q.2 then 1 else 0)
      fun o _ => indicator_mem (isTest_in X lev ne q.1.out o l) (Submodule.subset_span (hμ.mem f m t q.1.out o)))
    simp only [Finset.sum_apply, Pi.smul_apply, Set.indicator_apply, Set.mem_setOf_eq, lat]
    split_ifs with c
    swap; · simp [c]
    rw [e, Submodule.coe_sum, Finset.sum_apply, Finset.sum_filter]
    simp only [c, true_and, smul_ite, smul_zero]
    exact Finset.sum_congr rfl fun o _ => ite_congr rfl (fun i => by
      rw [show pt X S q.1.out y * o = o * pt X S q.1.out y by simpa only [one_mul, pt] using Cv.off_comm i.2.1 1 _]; rfl) fun _ => rfl
  · obtain ⟨o, i, n⟩ := in_of_ne X (Set.indicator_apply_ne_zero.1 n).2
    rw [← (ite_ne_right_iff.1 (left_ne_zero_of_smul n)).1, ← map_mul (dv S), (val v).map_mul, val_eq_of_divisor_eq (divisor_rep _) hv, ← (val v).map_mul, Units.val_mul, mul_right_comm, (val v).map_mul]
    exact mul_le_one' (i.le hv) (int v)

variable [NeZero N] (st : Stable 𝒜)
include st

theorem isPull (u : (Af K)ˣ) (int : ∀ v, val v u.val ≤ 1) : (fib K N N).IsPull X.latAct X.good (X.sys 𝒮 ∅) (sys X S 𝒜) (mv X) (kf X S μ (dv S u)) (lat X S) :=
  have rel {f z} (n : kf X S μ (dv S u) f z ≠ 0) : ∃ g, Tr.Rel S z.2 g := (in_of_ne X n).elim fun _ i => exists_rel lev.1 i.1.1
  { base := h.valid X, valid := valid X st, act := fun _ => rfl, mv_one := mv_one X, mv_mul := mv_mul X
    ρ := fun γ z => ⟨.ofBijective _ ((rp O).apply_bijective γ.1), fun H => congrArg (fun z => rp O γ.1 (H z)) (by rw [← mv_mul, inv_mul_cancel, mv_one])⟩
    lin := fun _ _ => by
      have key (r r' : O) f (m : f ∈ 𝒮) f' (m' : f' ∈ 𝒮) : kf X S μ (dv S u) (r • f + r' • f') = r • kf X S μ (dv S u) f + r' • kf X S μ (dv S u) f' := funext fun z => by
        obtain ⟨Y, c, su⟩ := h.compact f m
        obtain ⟨Y', c', su'⟩ := h.compact f' m'
        obtain ⟨T, e⟩ := exists_finset X S (c.union c')
        have k x a : μ (carry S (cong p K N) (r • f + r' • f') x a) = r • μ (carry S (cong p K N) f x a) + r' • μ (carry S (cong p K N) f' x a) := by
          rw [← hμ.lin.smul _ _ (h.carry f m x a), ← hμ.lin.smul _ _ (h.carry f' m' x a), ← hμ.lin.add _ (𝒮.smul_mem _ (h.carry f m x a)) _ (𝒮.smul_mem _ (h.carry f' m' x a))]
          exact congrArg _ (funext fun _ => by simp only [carry, Pi.add_apply, Pi.smul_apply]; split_ifs <;> simp)
        simp only [Pi.add_apply, Pi.smul_apply, kf, k]
        rw [e, e, e]
        · simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm r, smul_comm r']
        all_goals exact fun _ _ n => by simp only [carry_zero su (n ∘ .inl), carry_zero su' (n ∘ .inr), hμ.lin.zero, smul_zero, add_zero]
      exact ⟨fun f m f' m' => by simpa only [one_smul] using key 1 1 f m f' m', fun r f m => by simpa only [zero_smul, add_zero] using key r 0 f m f m⟩
    eqv := fun γ j f m => funext fun z => by
      obtain ⟨⟨⟨a, D⟩, y⟩, rfl⟩ : ∃ w, mv X γ w = z := ⟨mv X γ⁻¹ z, by rw [← mv_mul, mul_inv_cancel, mv_one]⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      change rp O γ.1 (kf X S μ _ f (mv X _ _)) = kf X S μ _ _ (((X.emb γ.1 * a : GA K N), D * dvPrincDetRatio S γ), move .univ γ y)
      rw [← mv_mul, inv_mul_cancel, mv_one, kf_mk, kf_mk, zs_move_eq_zs_princ_det X lev
        (φ := fun c x => (if c * dv S u = D * dvPrincDetRatio S γ then (1 : O) else 0) • μ (carry S (cong p K N) ((X.sys 𝒮 ∅).ρ γ.2 f) x (X.emb γ.1 * a)))
        fun u hu _ _ => by rw [carry_inv (h.inv _ ((h.valid X).sub_act γ.2 [j] f m) u hu)]]
      refine ((rp O γ.1).toAddMonoidHom.map_finsum_of_injective ((rp O).apply_bijective γ.1).1 _).trans (finsum_congr fun x => ?_)
      rw [LinearMap.toAddMonoidHom_coe, apply_ite (rp O γ.1), map_smul, hμ.eqv _ _ (h.carry f m _ _)]
      refine if_congr .rfl (congrArg₂ (fun (r : O) f => r • μ f) (if_congr ?_ rfl rfl) (funext fun _ => ?_)) (map_zero _)
      · rw [mul_right_comm]; exact (mul_left_inj (dvPrincDetRatio S γ)).symm
      · simp only [carry, Side.sys_ρ, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    lat := fun j f _ ((a, D), y) n => by
      obtain ⟨g, r⟩ := rel n
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      have r' := (rel_nat X lev r).1
      rw [lat_mk X lev r]
      refine ⟨r'.zetaLattice_eq_smul X j a ▸ X.coset_good isOpen_cong le_rfl _, fun γ => (lat_mk X lev (KernelFaces.rel_move r γ) _ _).trans ?_⟩
      rw [KernelFaces.nat_move X (rel_mono r (P_le X lev)).invOn]; exact r'.zlat_mv_eq_latAct X γ j a
    fin := fun s ne f _ => (Tr.exists_finset_zetaLattice_orbits X S isLv_congruence_group ne).imp fun _ k z n => (rel n).elim fun _ r => k _ _ _ (rel_nat X lev r).1
    sub := fun s f m l r ne _ le => kf_cut X h lev hμ m int (by rintro rfl; simp [ne] at le) l
    null := fun s f m l r _ ok le bd z n => by
      obtain bd | nl := bd
      · exact (n ⟨ok, .inl bd⟩).elim
      have z x a : carry S (cong p K N) f x a = 0 := carry_zero (Y := ∅) (fun a _ => nl a fun F sh => by_contra fun c =>
        n ⟨ok, .inr ⟨F, c ∘ .inl, c ∘ .inr ∘ .inl, fun v m => sh v (le m)⟩⟩) id
      exact Set.indicator_apply_eq_zero.2 fun _ => by simp only [kf, z, hμ.lin.zero, smul_zero, zs, ite_self, finsum_zero] }

omit h lev hμ st in
variable (S 𝒮 μ) in
def value (b : IdealsPrimeTo S → List (MatrixSiteVertex k K N) → (Mat K N N → O) → M) : (X.sys 𝒮 ∅).Ch →ₗ[O] M :=
  Sys.desc _ fun s f => (fib K N N).pull (dimX K N) (X.fund N N) (lat X S) (co b (dimX K N)) s (kf X S μ (dv S 1) f)

variable {b : IdealsPrimeTo S → List (MatrixSiteVertex k K N) → (Mat K N N → O) → M}

theorem value_of (hb : IsModuleValuedCorrespondence 𝒜 b) (m : f ∈ 𝒮) (s) :
    value X S 𝒮 μ b (Sys.of _ s f) = (fib K N N).pull (dimX K N) (X.fund N N) (lat X S) (co b (dimX K N)) s (kf X S μ (dv S 1) f) :=
  ((isPull X h lev hμ st 1 (by simp)).isCo_pull (X.isFund N N).1 (hb.isCo X _)).desc_of m

theorem value_hecke [Algebra ℤ_[p] O] (hb : IsModuleValuedCorrespondence 𝒜 b) {v} (hv : v ∉ S) (hc : IsModuleValuedCorrespondence 𝒜 fun D r h => b D r ({y | val v (D.rep.val * y.det) = 1}.indicator h)) (z) :
    value X S 𝒮 μ (fun D r h => b D r ({y | val v (D.rep.val * y.det) = 1}.indicator h)) z =
      ∑ n ∈ .range (N + 1), value X S 𝒮 μ (fun D => b (D * dv S (unif v ^ n))) (hecke v n _ z) := by
  suffices value X S 𝒮 μ _ = ∑ n ∈ .range (N + 1), value X S 𝒮 μ (fun D => b (D * dv S (unif v ^ n))) ∘ₗ hecke v n _ from
    (LinearMap.congr_fun this z).trans (LinearMap.sum_apply ..)
  refine Sys.hom_ext fun s ne f m => ?_
  have mp := h.isMap_hecke X lev hv
  have m' n : heckeP v n f ∈ 𝒮 := (mp n).sub s ne f m
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, hecke, (mp _).map_of m, List.map_id, value_of X h lev hμ st (hb.shift _) (m' _), value_of X h lev hμ st hc m]
  have sum := map_sum (Fib.pull_lin (D := dimX K N) (hb.isCo X (dimX K N)).lin s).lm (fun n => ⟨_, (isPull X h lev hμ st (unif v ^ n) fun w => by
    rw [Units.val_pow_eq_pow_val, map_pow, valuation_unif]; exact pow_le_one' (by split_ifs <;> decide) _).pullable (s := s) (X.isFund N N).1 (m' n)⟩) (.range (N + 1))
  simp only [LinOn.lm, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum] at sum
  have tam (z : LatticeIdealPair p N S × Mat K N N) : ∑ n ∈ .range (N + 1), kf X S μ (dv S (unif v ^ n)) (heckeP v n f) z = if val v (z.1.2.rep.val * z.2.det) = 1 then kf X S μ (dv S 1) f z else 0 := by
    have e n x a : μ (carry S (cong p K N) (heckeP v n f) x a) = conv S (cong p K N) (heckeFn p O S v n) (fun x => μ (carry S (cong p K N) f x a)) x := by
      obtain ⟨Q, _, g, -, e⟩ := Cv.exists_sum isLv_congruence_group (isConv N O lev hv n)
      rw [carry_hecke h lev hv n m, e, e]
      exact (congrArg μ (Submodule.coe_sum ..)).symm.trans ((map_sum hμ.lin.lm (fun i => heckeFn p O S v n (g i) • ⟨_, h.carry f m (x * g i) a⟩) _).trans
        (Finset.sum_congr rfl fun _ _ => map_smul ..))
    obtain ⟨Y, c, su⟩ := h.compact f m
    simp only [kf, e]
    rw [zs_heckeFn_eq_zs_ite X lev hv (fun D => if D = z.1.2 then (1 : O) else 0) (fun u hu x => by rw [carry_inv (h.inv f m u hu)]) c fun x n => by rw [carry_zero su n, hμ.lin.zero]]
    have k (D : IdealsPrimeTo S) : (if val v (D.rep.val * z.2.det) = 1 then if D = z.1.2 then (1 : O) else 0 else 0) =
        if val v (z.1.2.rep.val * z.2.det) = 1 then if D = z.1.2 then 1 else 0 else 0 := by by_cases c : D = z.1.2 <;> simp only [c, if_false, ite_self]
    simp only [k (dv S _), map_one, mul_one]
    split_ifs
    exacts [rfl, by simp only [zs, zero_smul, ite_self, finsum_zero]]
  have cg {η η' : _ → _ → M} {H H' : _ → relativeCocycles₂ N K O} (e : ∀ u t r, η r (Ch.Pl.coef (X.fund N N) (lat X S) H u t) = η' r (Ch.Pl.coef (X.fund N N) (lat X S) H' u t)) :
      (fib K N N).pull (dimX K N) (X.fund N N) (lat X S) η s H = (fib K N N).pull (dimX K N) (X.fund N N) (lat X S) η' s H' := by
    conv_lhs => rw [← List.map_id s]
    exact Fib.pull_eq_of_coef id fun u _ t r _ => by simpa only [Prod.map_id, List.map_id] using e u t r
  refine .trans ?_ (sum.trans (Finset.sum_congr rfl fun n _ => cg fun u t r =>
    (finsum_comp_equiv (.prodCongr (.refl _) (.mulRight (dv S (unif v ^ n))))).symm.trans (finsum_congr fun q => congrArg _ (funext fun y => ?_))))
  · refine cg fun u t r => finsum_congr fun q => congrArg (b _ _) (funext fun y => ?_)
    simp only [Ch.Pl.coef, Finset.sum_apply, tam, Set.indicator_apply, Set.mem_setOf_eq]
    split_ifs
    exacts [rfl, by rw [smul_zero]; rfl]
  · simp only [Ch.Pl.coef, lat, kf, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_mulRight, mul_left_inj, map_one, mul_one]

theorem value_d (hb : IsModuleValuedCorrespondence 𝒜 b) (cl : ∀ D r, ∀ h ∈ locs S 𝒜, cob (b D · h) r = 0) (z) : value X S 𝒮 μ b (d z) = 0 := by
  have P := isPull X h lev hμ st 1 (by simp)
  rw [value, (P.isCo (X.isFund N N).1 (hb.isCo X _)).2, LinearMap.comp_apply, ← (P.isHom (X.isFund N N).1).comm]
  generalize (X.sys 𝒮 ∅).desc (M := (sys X S 𝒜).Ch) _ z = Z
  induction Z using Sys.Ch.ind with
  | add x y a b => rw [map_add, map_add, a, b, add_zero]
  | of r H _ =>
    obtain ⟨I, _, c, m, e⟩ := exists_chain (k := k) X st (dimX K N) (Sys.of_mem (s := r) (a := H) (sub_add_cancel _ _).symm)
    rw [(e M b hb).2, Finset.sum_eq_zero fun i _ => cl _ _ _ (m i).1, smul_zero]

variable (k) in
theorem exists_cycle {n : ℤ} {z : (X.sys 𝒮 ∅).Ch} (deg : z ∈ DifferentialGrading.X n) (cyc : d z = 0) : ∃ (I : Type) (_ : Fintype I) (c : I → IdealsPrimeTo S × List (MatrixSiteVertex k K N) × (Mat K N N → O)),
    (∀ i, (c i).2.2 ∈ locs S 𝒜 ∧ ∀ y, (c i).2.2 y ≠ 0 → IsDetIntegralOff (c i).1 y) ∧ ∀ (M : Type) [AddCommGroup M] [Module O M] (b : _ → _ → _ → M), IsModuleValuedCorrespondence 𝒜 b →
      value X S 𝒮 μ b z = ∑ i, b (c i).1 (c i).2.1 (c i).2.2 ∧ ∑ i, cob (b (c i).1 · (c i).2.2) (c i).2.1 = 0 := by
  have P := isPull X h lev hμ st 1 (by simp)
  have H := P.isHom (X.isFund N N).1
  obtain ⟨I, _, c, m, e⟩ := exists_chain (k := k) X st (dimX K N - 1) (H.deg deg)
  rw [Nat.sub_one_add_one (by simp [dimX, NeZero.ne]), H.comm, cyc, map_zero] at e
  refine ⟨I, _, c, m, fun M _ _ b hb => ⟨?_, (isUnit_one.neg.pow _).neg.smul_eq_zero.1 ((e M b hb).2.symm.trans (map_zero _))⟩⟩
  rw [value, (P.isCo (X.isFund N N).1 (hb.isCo X _)).2]; exact (e M b hb).1

end ArtinAllFields.EF.Op.EulerCycleRatio.ZetaCorrespondence₂
