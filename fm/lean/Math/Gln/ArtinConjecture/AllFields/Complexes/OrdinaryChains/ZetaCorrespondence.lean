import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology
namespace ArtinAllFields.Cx.Tr
open Ch Lc
variable {p N : ℕ} [Fact p.Prime] {K R W ι : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [Fintype ι] (X : Side p K) {S T : Set (Pl K)}
  {U U₁ U₂ : Subgroup (GA K N)} {Φ : Mat K N N → R} {la : (Af K)ˣ → R} {χ : Kˣ →* R} {π : Submodule R (GA K N → W)} {o : ι → GA K N} {f : GA K N → W}
  {y : Mat K N N} {g a : GA K N}

theorem smooth_ite {Z : Type} [TopologicalSpace Z] {P : Z → Prop} {_ : DecidablePred P} (c : IsClopen {z | P z}) {F : ι → Z → W}
    (s : ∀ i, IsLocallyConstant (F i)) : IsLocallyConstant fun z => if P z then ∑ i, F i z else 0 := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
  by_cases m : P z
  · filter_upwards [c.2.mem_nhds m, Filter.eventually_all.2 fun i => (s i).eventually_eq z] with x (a : P x) b
    simp [a, b, m]
  · filter_upwards [c.1.compl_mem_nhds m] with x (a : ¬ P x)
    simp [a, m]

variable (S U o f) in
structure Reps : Prop where
  inj : ∀ i j, (o i)⁻¹ * o j ∈ off S U → i = j
  cover : ∀ x, f x ≠ 0 → ∃ i, (o i)⁻¹ * x ∈ off S U

omit [Fintype ι] in
theorem Reps.mono {V : Type} [AddCommGroup V] {f' : GA K N → V} (r : Reps S U o f) (h : ∀ x, f x = 0 → f' x = 0) : Reps S U o f' :=
  ⟨r.1, fun x n => r.2 x (mt (h x) n)⟩

theorem exists_reps₂ {V : Type} [AddCommGroup V] [Module R V] {π' : Submodule R (GA K N → V)} {f'} (lv : IsLevelSubgroup p U) (m : f ∈ coef S U π) (m' : f' ∈ coef S U π') :
    ∃ (ι : Type) (_ : Fintype ι) (o : ι → GA K N), Reps S U o fun x => (f x, f' x) := by
  obtain ⟨C, c, z⟩ := m.2.2.2
  obtain ⟨C', c', z'⟩ := m'.2.2.2
  have := QuotientGroup.discreteTopology (isOpen_off (S := S) lv)
  have fin := ((c.union c').image (QuotientGroup.continuous_mk (N := off S U))).finite_of_discrete
  refine ⟨_, fin.fintype, fun l => l.1.out, fun i j e => Subtype.ext (by simpa using QuotientGroup.eq.2 e),
    fun x n => ⟨⟨x, part Sᶜ x, ?_, QuotientGroup.eq.2 (by simp [mem_off, part_part])⟩, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩⟩
  by_contra h
  exact n (Prod.ext (z x (h ∘ .inl)) (z' x (h ∘ .inr)))

theorem exists_reps (lv : IsLevelSubgroup p U) (m : f ∈ coef S U π) : ∃ (ι : Type) (_ : Fintype ι) (o : ι → GA K N), Reps S U o f :=
  let ⟨ι, i, o, r⟩ := exists_reps₂ lv m m; ⟨ι, i, o, r.mono (by simp)⟩

variable (S U f) in
def carry (x a₀ a : GA K N) : W := if a₀⁻¹ * a ∈ off S U then f (x * part S (a₀⁻¹ * a)) else 0

theorem carry_mem (lv : IsLevelSubgroup p U₁) (m : f ∈ coef S U₂ π) (x a₀) : carry S U₁ f x a₀ ∈ coef S U₁ π := by
  suffices ∀ f ∈ coef S U₂ π, (fun a => if a ∈ off S U₁ then f (part S a) else 0) ∈ coef S U₁ π from BorelIwasawa.coef_left (this _ (BorelIwasawa.coef_left m x)) a₀⁻¹
  refine fun f m => ⟨fun x => ?_, fun u hu a => ?_, ?_, _, lv.isCompact, fun a n => if_neg n⟩
  · simp only [mul_mem_cancel_right (part_mem_off subset_rfl)]
    split_ifs
    exacts [by simpa [part_part] using m.1 (part S x), π.zero_mem]
  · simp [mem_off, part_part, mul_mem_cancel_right (lv.part Sᶜ u hu)]
  · filter_upwards [(isOpen_off (S := S) lv).mem_nhds (one_mem _), ((continuous_part S).tendsto' 1 1 (map_one _)).eventually m.2.2.1] with x hx e a
    simp [(off S U₁).mul_mem_cancel_left hx, e]

theorem carry_smooth (m : f ∈ coef S U₂ π) (a₀) : IsLocallyConstant (carry S U₁ f · a₀) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [((continuous_mul_const x⁻¹).tendsto' x 1 (by simp)).eventually m.2.2.1] with z e
  exact funext fun a => if_congr .rfl (by rw [← e (x * _), mul_assoc, inv_mul_cancel_left]) rfl

variable [Algebra ℤ_[p] R]

variable (S Φ la) in
def wt (a : GA K N) (y : Mat K N N) (x : GA K N) : R := la (X.cls a / X.cls x) * X.orientationGenerator R a x * Φ (idem Sᶜ • (x⁻¹.val * y * a.val))

theorem rel_of_ne (n : X.zetaKernel S U₂ Φ la f (a, y) ≠ 0) : ∃ g, Rel S y g := by
  by_contra h
  refine n (finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun e => h ⟨x.out * a⁻¹, ?_⟩)
  simpa only [Units.mul_inv_cancel_right] using Rel.mul (S := S) (y := y * a.val) e.symm a⁻¹

theorem zker_eq_zero_of_not_rel (h : ¬ ∃ g, Rel S y g) : X.zetaKernel S U₂ Φ la f (a, y) = 0 := not_not.1 (mt (rel_of_ne X) h)

variable (h : IsZData p S χ U₁ U₂ Φ la)
include h

theorem wt_mul {u₁ u₂} (h₁ : u₁ ∈ off S U₁) (h₂ : u₂ ∈ off S U₂) (e : part S u₁ = part S u₂) (x) : wt X S Φ la (a * u₁) y (x * u₂) = wt X S Φ la a y x := by
  have u := isSUnit_cls X S (div_mem (h.lv₁.le h₁) (h.lv₂.le h₂))
  have c : X.cls (a * u₁) / X.cls (x * u₂) = X.cls a / X.cls x * part Sᶜ (X.cls (part Sᶜ u₁ / part Sᶜ u₂)) := by
    rw [← cls_part, show part Sᶜ (part Sᶜ u₁ / part Sᶜ u₂) = u₁ / u₂ by rw [eq_iff S]; simp [part_part, e]]
    simp [mul_div_mul_comm]
  have o (a x : GA K N) : X.orientationGenerator R a x = ↑((eps p X.P R (X.cls a / X.cls x))⁻¹ ^ N) := by rw [← map_inv, ← map_pow, inv_div, div_pow]; rfl
  rw [wt, wt, o, o, c, h.lambda_unramified _ _ u, map_mul, eps_unit _ _ h.lev.wild u, mul_one, ← h.inv _ h₁ _ (mem_off.1 (inv_mem h₂)) (idem Sᶜ • (x⁻¹.val * y * a.val))]
  congr 2
  simp only [val_part]
  simp [-coe_units_inv, add_mul, mul_add, smul_smul, idem_mul, mul_assoc]

theorem zker_mul_eq_sum_over_lattice (inv : ∀ u ∈ U₂, ∀ a, f (a * part Sᶜ u) = f a) (r : Reps S U₂ o f) (hg : Rel S y g) {u} (hu : u ∈ off S U₁) :
    X.zetaKernel S U₂ Φ la f (a * u, y) = ∑ i, wt X S Φ la a y (mix S (g * a, o i)) • f (mix S (g * a, o i) * part S u) := by
  let e (i) : GA K N ⧸ U₂.map (part Sᶜ) := QuotientGroup.mk (mix S (g * a, o i) * part S u)
  have c (x : GA K N) : idem S • x.val = idem S • (y * (a * u).val) ↔ part S x = part S (g * (a * u)) := by rw [hg.mul (a * u), part_eq_iff]
  simp only [Side.zetaKernel, c]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image e), Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨⟨_, v, hv, rfl⟩, q⟩ := QuotientGroup.mk_out_eq_mul (U₂.map (part Sᶜ)) (mix S (g * a, o i) * part S u)
    simp only [e, q]
    rw [if_pos (by simp [part_part, mul_assoc]), inv v hv, ← wt_mul X h hu (u₂ := part S u * part Sᶜ v)
      (by simpa [mem_off, part_part] using h.lv₂.part _ _ hv) (by simp [part_part]), mul_assoc (mix S _)]
    rfl
  · intro i _ j _ q
    obtain ⟨v, hv, q⟩ := QuotientGroup.eq.1 q
    exact r.inj i j (by simpa [q, mem_off, part_part] using (h.lv₂.part Sᶜ _ (q ▸ h.lv₂.part Sᶜ v hv :)))
  · intro x n
    obtain ⟨q, n⟩ := ite_ne_right_iff.1 n
    obtain ⟨i, hi⟩ := r.cover _ (right_ne_zero_of_smul n)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, by simp, Eq.trans ?_ x.out_eq'⟩)
    refine QuotientGroup.eq.2 ⟨_, mem_off.1 hi, ?_⟩
    rw [eq_iff S]; simp [part_part, q, mul_assoc]

theorem zetaKernel_eq_sum (m : f ∈ coef S U₂ π) (r : Reps S U₂ o f) (hg : Rel S y g) :
    X.zetaKernel S U₂ Φ la f (a, y) = ∑ i, wt X S Φ la a y (mix S (g * a, o i)) • f (mix S (g * a, o i)) := by
  simpa using zker_mul_eq_sum_over_lattice X h m.2.1 r hg (one_mem _) (a := a)

theorem sum_carry_eq_ite_zker (m : f ∈ coef S U₂ π) (r : Reps S U₂ o f) (hg : Rel S y g) (a₀ a) :
    (∑ i, wt X S Φ la a₀ y (mix S (g * a₀, o i)) • carry S U₁ f (mix S (g * a₀, o i)) a₀) a =
      if a₀⁻¹ * a ∈ off S U₁ then X.zetaKernel S U₂ Φ la f (a, y) else 0 := by
  split_ifs with n
  · simpa [carry, n] using (zker_mul_eq_sum_over_lattice X h m.2.1 r hg n (a := a₀)).symm
  · simp [carry, n]

theorem linOn_zetaKernel : LinOn (coef S U₂ π) (X.zetaKernel S U₂ Φ la) := by
  refine ⟨fun f m f' m' => ?_, fun c f m => ?_⟩ <;> ext ⟨a, y⟩ <;> obtain n | ⟨g, hg⟩ := em' (∃ g, Rel S y g)
  · simp [zker_eq_zero_of_not_rel X n]
  · obtain ⟨ι, _, o, r⟩ := exists_reps₂ h.lv₂ m m'
    simp [zetaKernel_eq_sum X h m (r.mono (by simp +contextual)) hg, zetaKernel_eq_sum X h m' (r.mono (by simp)) hg,
      zetaKernel_eq_sum X h (add_mem m m') (r.mono (by simp +contextual)) hg, Finset.sum_add_distrib]
  · simp [zker_eq_zero_of_not_rel X n]
  · obtain ⟨ι, _, o, r⟩ := exists_reps h.lv₂ m
    simp [zetaKernel_eq_sum X h m r hg, zetaKernel_eq_sum X h (Submodule.smul_mem _ c m) (r.mono (by simp +contextual)) hg, Finset.smul_sum, smul_comm c]

theorem zker_mv_eq_fac_smul (m : f ∈ coef S U₂ π) (γ z) :
    X.zetaKernel S U₂ Φ la (fun a => f ((X.emb γ.2)⁻¹ * a)) (X.mv γ z) = (X.zetaShape N S T χ).fac γ • X.zetaKernel S U₂ Φ la f z := by
  obtain ⟨a, y⟩ := z
  obtain n | ⟨g, hg⟩ := em' (∃ g, Rel S y g)
  · rw [zker_eq_zero_of_not_rel X n, smul_zero]
    exact zker_eq_zero_of_not_rel X fun ⟨g, hg⟩ => n ⟨_, by simpa only [← mvMat_mul, inv_mul_cancel, mvMat_one] using hg.mv X γ⁻¹⟩
  obtain ⟨ι, _, o, r⟩ := exists_reps h.lv₂ m
  rw [Side.mv, zetaKernel_eq_sum X h m r hg, zetaKernel_eq_sum X h (o := (X.emb γ.2 * o ·)) (BorelIwasawa.coef_left m _)
    ⟨by simpa [mul_assoc] using r.1, fun x n => by simpa [mul_assoc] using r.2 _ n⟩ (hg.mv X γ), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : mix S (X.emb γ.2 * g * (X.emb γ.1)⁻¹ * (X.emb γ.1 * a), X.emb γ.2 * o i) = X.emb γ.2 * mix S (g * a, o i) := by
    rw [eq_iff S]; simp [mul_assoc]
  simp only [e, inv_mul_cancel_left, smul_smul]
  generalize mix S (g * a, o i) = x
  have c : X.cls (X.emb γ.1 * a) / X.cls (X.emb γ.2 * x) = X.cls a / X.cls x * princ (γ.1.det / γ.2.det) := by
    rw [map_mul, map_mul, mul_div_mul_comm, X.cls_emb, X.cls_emb, map_div, mul_comm]
  congr 1
  rw [wt, wt, c, h.lambda_mul_principal]
  simp only [Side.zetaShape, Side.orientationGenerator, map_mul, mul_pow, mul_div_mul_comm, Units.val_mul, Side.mvMat, _root_.mul_inv_rev, mul_assoc, Units.inv_mul_cancel_left]
  ring

theorem wt_smooth (a) : IsLocallyConstant fun z : GA K N × Mat K N N => wt X S Φ la a z.2 z.1 :=
  ((h.lambda_isLocallyConstant.comp_continuous (by fun_prop)).mul (((eps_smooth X.P h.nil).comp Units.val).comp_continuous (by fun_prop))).mul
    (h.smooth.comp_continuous (((Units.continuous_coe_inv.fst'.mul continuous_snd).mul continuous_const).const_smul (idem Sᶜ)))

variable (S U₁ Φ la o f) in
def piece (s : List (SubspaceFlagVertex K N)) (a₀ g₀ : GA K N) (z : GA K N × Mat K N N) : GA K N → W := if g₀ * z.1⁻¹ ∈ fix X S U₁ s then
  ∑ i, wt X S Φ la a₀ z.2 (mix S (z.1 * a₀, o i)) • carry S U₁ f (mix S (z.1 * a₀, o i)) a₀ else 0

theorem piece_smooth (m : f ∈ coef S U₂ π) (s a₀ g₀) : IsLocallyConstant (piece X S U₁ Φ la o f s a₀ g₀) := by
  have c (i) : Continuous fun z : GA K N × Mat K N N => mix S (z.1 * a₀, o i) :=
    ((continuous_mix S).comp' (((continuous_fst (Y := Mat K N N)).mul_const a₀).prodMk (continuous_const (y := o i))) :)
  have c' : Continuous fun z : GA K N × Mat K N N => g₀ * z.1⁻¹ := continuous_fst.inv.const_mul g₀
  have op := isOpen_fix (S := S) X h.lv₁ s
  unfold piece
  refine smooth_ite ?_ fun i => ?_
  · exact (IsClopen.preimage ⟨Subgroup.isClosed_of_isOpen _ op, op⟩ c' :)
  · simpa only [Function.comp] using
      ((wt_smooth X h a₀).comp_continuous ((c i).prodMk continuous_snd)).comp₂ ((carry_smooth (U₁ := U₁) m a₀).comp_continuous (c i)) (· • ·)

variable (o f) in
theorem piece_compact {s} (ne : s ≠ []) (a₀ g₀) : ∃ C C', IsCompact C ∧ IsCompact C' ∧
    ∀ y g, Rel S y g → piece X S U₁ Φ la o f s a₀ g₀ (g, y) ≠ 0 → ∃ g ∈ C, Rel S y g ∧ idem Sᶜ • y ∈ C' := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil s ne
  refine ⟨_, _, h.lv₁.isCompact.image ((continuous_inv.const_mul (X.emb j.g)).mul_const ((X.emb j.g)⁻¹ * g₀)),
    isCompact_iUnion fun i => h.compact.image ((continuous_const_mul (o i).val).mul_const a₀⁻¹.val), fun y g hg n => ?_⟩
  rw [piece, ite_ne_right_iff] at n
  obtain ⟨q, n⟩ := n
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  refine ⟨_, Set.mem_image_of_mem _ ((mem_fix X).1 q j hj), hg.congr (by simp [part_part, mul_assoc]),
    Set.mem_iUnion.2 ⟨i, _, subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_smul n)), ?_⟩⟩
  rw [← map_inv, val_mix]
  simp [-coe_units_inv, add_mul, smul_smul, idem_mul, mul_assoc]

theorem indicator_zker_mem_testsOn (m : f ∈ coef S U₂ π) {s : List (SubspaceFlagVertex K N)} (ne : s ≠ []) (l) :
    {z | s.map (X.zetaLattice S U₁ · z) = l}.indicator (X.zetaKernel S U₂ Φ la f) ∈ schwartzTensorOn (invOn N S) (coef S U₁ π) := by
  generalize hH : {z | s.map (X.zetaLattice S U₁ · z) = l}.indicator (X.zetaKernel S U₂ Φ la f) = H
  have nz {a y} (n : H (a, y) ≠ 0) : s.map (X.zetaLattice S U₁ · (a, y)) = l ∧ ∃ g, Rel S y g := by
    subst hH; exact (Set.indicator_apply_ne_zero.1 n).imp_right (rel_of_ne X)
  obtain rfl | n := eq_or_ne H 0
  · exact zero_mem _
  obtain ⟨⟨a₀, y₀⟩, n⟩ := Function.ne_iff.1 n
  obtain ⟨rfl, g₀, h₀⟩ := nz n
  obtain ⟨ι, _, o, r⟩ := exists_reps h.lv₂ m
  have e (y g) (hg : Rel S y g) : (fun a => H (a, y)) = piece X S U₁ Φ la o f s a₀ g₀ (g, y) := funext fun a => by
    simp only [← hH, Set.indicator_apply, Set.mem_setOf_eq, eq_comm.trans (h₀.map_zetaLattice_eq_iff X hg h.lv₁ ne a₀ a), piece, ite_apply, sum_carry_eq_ite_zker X h m r hg, ite_and, Pi.zero_apply]
  have ex {y} (n : (fun a => H (a, y)) ≠ 0) : ∃ g, Rel S y g := let ⟨_, n⟩ := Function.ne_iff.1 n; (nz n).2
  obtain ⟨C, C', c, c', su⟩ := piece_compact X o f h ne a₀ g₀
  refine mem_testsOn_iff_isSch.2 ⟨isSch_of h.lev.finite (piece_smooth X h m s a₀ g₀) e c c' fun y n => ?_, fun y => ?_⟩
  · obtain ⟨g, hg⟩ := ex n
    exact su y g hg (e y g hg ▸ n)
  · obtain z | n := eq_or_ne (fun a => H (a, y)) 0
    · exact z ▸ zero_mem _
    obtain ⟨g, hg⟩ := ex n
    rw [e y g hg, piece]
    split_ifs
    exacts [sum_mem fun i _ => Submodule.smul_mem _ _ (carry_mem h.lv₁ m _ _), zero_mem _]

theorem _root_.ArtinAllFields.Cx.IsZData.isTransfer (le : T ⊆ S) {A} (hA : X.IsSupp T A) :
    X.IsTransfer' (X.zetaShape N S T χ) A (coef S U₁ π) (X.sys (coef S U₂ π) A) (.id _) id (X.zetaKernel S U₂ Φ la) (X.zetaLattice S U₁) where
  shape := isShape_z X S T χ
  base := BorelIwasawa.valid_sys X
  valid := BorelIwasawa.valid_sys X
  act _ _ := rfl
  lin _ _ := linOn_zetaKernel X h
  eqv γ₁ γ _ f m := funext fun z => by
    have := zker_mv_eq_fac_smul (T := T) X h m (γ₁, γ) (X.mv (γ₁, γ)⁻¹ z)
    rw [← mv_mul, mul_inv_cancel, mv_one] at this
    exact this.symm
  lat := by
    rintro j f - ⟨a, y⟩ n
    obtain ⟨g, hg⟩ := rel_of_ne X n
    exact ⟨hg.zetaLattice_eq_smul X j a ▸ X.coset_good h.lv₁.isOpen h.lv₁.le _, fun γ₁ γ => hg.zlat_mv_eq_latAct X (γ₁, γ) j a⟩
  fin s ne f _ := (exists_finset_zetaLattice_orbits X S h.lv₁ ne).imp fun _ hT ⟨a, y⟩ n => (rel_of_ne X n).elim (hT a y)
  sub _ ne _ m := indicator_zker_mem_testsOn X h m ne
  bd _ _ _ _ _ _ _ := ⟨fun st => (ends_iff st.1.symm).1 rfl, fun st => (ends_iff st.1.symm).2 rfl⟩
  null s _ f _ n z ex := finsum_eq_zero_of_forall_eq_zero fun x => ite_eq_right_iff.2 fun e =>
    smul_eq_zero_of_right _ (n _ (Rel.alive X e.symm le hA ex))
end ArtinAllFields.Cx.Tr
