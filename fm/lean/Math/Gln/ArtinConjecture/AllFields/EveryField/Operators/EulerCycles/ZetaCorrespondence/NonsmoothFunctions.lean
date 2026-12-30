import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocalRules
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.KernelCochain
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ConvolutionFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.HeckePolynomial
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.ZetaCorrespondence₂
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val integralFiniteAdeles₈)
variable {p N : ℕ} [Fact p.Prime] {k K O M W : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing O] [AddCommGroup M] [AddCommGroup W]
  [Module O M] [Module O W] (X : Side p K) {S : Set (Pl K)} {a o u g : GA K N} {y : Mat K N N} {φ ψ : (Af K)ˣ → GA K N → M}

variable (S) in
def lift (y : Mat K N N) : GA K N := Classical.epsilon (Tr.Rel S y)

variable (S) in
def pt (a : GA K N) (y : Mat K N N) : GA K N := part S (X.nat (lift S y) * a)

variable (S) in
def IsInt (m : Mat K N N) : Prop := idem Sᶜ • m ∈ (integralFiniteAdeles₈ K).matrix

variable (S) in
def CarriesLatticeInto (a : GA K N) (y : Mat K N N) (o : GA K N) : Prop := y ∈ invOn N S ∧ part S o = 1 ∧ IsInt S (o⁻¹.val * y * a.val)

variable (S φ a y) in
def zs : M := ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), if CarriesLatticeInto S a y x.out then φ (a.det / GeneralLinearGroup.det x.out) (pt X S a y * x.out) else 0

theorem pt_eq (h : Tr.Rel S y g) : pt X S a y = part S (X.nat g * a) := by
  have : part S (lift S y) = part S g := part_eq_iff.2 ((Classical.epsilon_spec (p := Tr.Rel S y) ⟨g, h⟩).symm.trans h)
  simp only [pt, map_mul, ← X.nat_part, this]

theorem part_pt : part Sᶜ (pt X S a y * o) = part Sᶜ o := by rw [map_mul, pt, part_part, Set.compl_inter_self, part_empty, one_mul]

theorem rel_part (T : Set (Pl K)) (a : GA K N) : idem T • (part T a).val = idem T • a.val := part_eq_iff.1 (by rw [part_part, Set.inter_self])

theorem idem_three (T : Set (Pl K)) (a b : GA K N) (m : Mat K N N) : idem T • (a.val * m * b.val) = (part T a).val * (idem T • m) * (part T b).val := by
  rw [Matrix.mul_smul, ← Matrix.smul_mul _ (part T a).val, rel_part, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul _ _ (part T b).val, rel_part, Matrix.mul_smul]

theorem isInt_mul (hg : g ∈ Tr.off S (cong p K N)) (hu : u ∈ Tr.off S (cong p K N)) (m) : IsInt S (g.val * m * u.val) ↔ IsInt S m := by
  have k {g u} (hg : g ∈ Tr.off S (cong p K N)) (hu : u ∈ Tr.off S (cong p K N)) {m} (h : IsInt S m) : IsInt S (g.val * m * u.val) := by
    rw [IsInt, idem_three]; exact (integralFiniteAdeles₈ K).matrix.mul_mem ((integralFiniteAdeles₈ K).matrix.mul_mem (entry_mem_integers_of_mem_cong hg) h) (entry_mem_integers_of_mem_cong hu)
  exact ⟨fun h => by simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one] using k (inv_mem hg) (inv_mem hu) h, k hg hu⟩

theorem in_left (hu : u ∈ Tr.off S (cong p K N)) : CarriesLatticeInto S (a * u) y o ↔ CarriesLatticeInto S a y o := by
  rw [CarriesLatticeInto, CarriesLatticeInto, ← isInt_mul (one_mem _) hu (_ * a.val)]; simp only [Units.val_one, one_mul, Units.val_mul, mul_assoc]

theorem in_right (hu : u ∈ cong p K N) : CarriesLatticeInto S a y (o * part Sᶜ u) ↔ CarriesLatticeInto S a y o := by
  rw [CarriesLatticeInto, CarriesLatticeInto, ← isInt_mul (g := (part Sᶜ u)⁻¹) (inv_mem (Tr.mem_off.2 (part_mem_cong _ (part_mem_cong _ hu)))) (one_mem _) (o⁻¹.val * y * a.val)]
  simp only [Units.val_one, mul_one, Units.val_mul, mul_assoc, _root_.mul_inv_rev, map_mul, Cv.part_off]

theorem val_det {v} (hv : v ∉ S) : val v (idem Sᶜ • (o⁻¹.val * y * a.val)).det = val v ((a.det / o.det).val * y.det) := by
  refine (congrArg Valued.v (ev_det_congr (S := Sᶜ) (y' := o⁻¹.val * y * a.val) (by rw [smul_smul, idem_sq]) hv)).trans (congrArg (val v) ?_)
  simp only [det_mul, div_eq_mul_inv, ← map_inv, Units.val_mul, GeneralLinearGroup.val_det_apply]; ring

theorem CarriesLatticeInto.le (h : CarriesLatticeInto S a y o) {v} (hv : v ∉ S) : val v ((a.det / o.det).val * y.det) ≤ 1 := by
  have : (idem Sᶜ • (o⁻¹.val * y * a.val)).det ∈ integralFiniteAdeles₈ K := by
    rw [det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => h.2.2 _ _)
  exact (val_det hv).ge.trans (this v)

theorem zs_congr_of_part_eq_one (h : ∀ c o, part S o = 1 → φ c (pt X S a y * o) = ψ c (pt X S a y * o)) : zs X S a y φ = zs X S a y ψ :=
  finsum_congr fun _ => ite_congr rfl (fun i => h _ _ i.2.1) fun _ => rfl

theorem in_of_ne (h : zs X S a y φ ≠ 0) : ∃ o, CarriesLatticeInto S a y o ∧ φ (a.det / o.det) (pt X S a y * o) ≠ 0 := by
  contrapose! h; exact finsum_eq_zero_of_forall_eq_zero fun _ => ite_eq_right_iff.2 (h _)

theorem zs_eq_zero_of_not_mem_invOn (h : y ∉ invOn N S) : zs X S a y φ = 0 := by simp [zs, CarriesLatticeInto, h]

variable (S) in
theorem exists_finset {Y : Set (GA K N)} (c : IsCompact Y) : ∃ s : Finset (GA K N), ∀ {M : Type} [AddCommGroup M] (φ : _ → _ → M), (∀ c x, part Sᶜ x ∉ Y → φ c x = 0) →
    ∀ a y, zs X S a y φ = ∑ o ∈ s with CarriesLatticeInto S a y o, φ (a.det / o.det) (pt X S a y * o) := by
  refine ⟨(Cv.fin_cosets (S := S) (isLv_congruence_group (p := p)) c (idem S • (1 : GA K N).val)).toFinset.map ⟨_, Quotient.out_injective⟩, fun φ z a y => ?_⟩
  rw [Finset.sum_filter, Finset.sum_map]
  refine finsum_eq_sum_of_support_subset _ fun x n => ?_
  obtain ⟨i, n⟩ := ite_ne_right_iff.1 n
  exact (Set.Finite.mem_toFinset _).2 ⟨part_eq_iff.1 (i.2.1.trans (map_one _).symm), by_contra fun h => n (z _ _ (by rwa [part_pt]))⟩

theorem zetaSum_mul (hu : u ∈ Tr.off S (cong p K N)) : zs X S (a * u) y φ = zs X S a y fun c x => φ (c * u.det) (x * part S u) :=
  finsum_congr fun _ => if_ctx_congr (in_left hu) (fun i => by simp only [pt, map_mul, ← mul_assoc, Cv.off_comm i.2.1 _ u, mul_div_right_comm]) fun _ => rfl

variable (S) in
def sUnitSubgroup : Subgroup (Af K)ˣ := ⨅ v ∉ S, ((val v).toMonoidHom.comp (Units.coeHom _)).ker
theorem mem_sUnitSubgroup {x} : x ∈ sUnitSubgroup S ↔ IsSUnit S x := by simp only [sUnitSubgroup, Subgroup.mem_iInf]; rfl

variable (S) in
def IdealsPrimeTo : Type := (Af K)ˣ ⧸ sUnitSubgroup S
instance : CommGroup (IdealsPrimeTo S) := inferInstanceAs (CommGroup (_ ⧸ sUnitSubgroup S))
variable (S) in
def dv : (Af K)ˣ →* IdealsPrimeTo S := QuotientGroup.mk' _
def IdealsPrimeTo.rep (D : IdealsPrimeTo S) : (Af K)ˣ := Quotient.out D
@[simp] theorem divisor_rep (D : IdealsPrimeTo S) : dv S D.rep = D := Quotient.out_eq D
theorem dv_eq_one_iff_isSUnit {x} : dv S x = 1 ↔ IsSUnit S x := (QuotientGroup.eq_one_iff x).trans mem_sUnitSubgroup
theorem exists_unit {x x'} (h : dv S x = dv S x') : ∃ u, IsSUnit S u ∧ x = x' * u := ⟨x'⁻¹ * x, dv_eq_one_iff_isSUnit.1 (by simp [h]), by simp⟩
theorem val_eq_of_divisor_eq {x x'} (h : dv S x = dv S x') {v} (hv : v ∉ S) : val v x.val = val v x'.val := by obtain ⟨u, k, rfl⟩ := exists_unit h; simp [k v hv]
theorem dv_part_eq_one (x) : dv S (part S x) = 1 := dv_eq_one_iff_isSUnit.2 fun v hv => by rw [valuation_part, if_neg hv]
theorem divisor_part_compl (x) : dv S (part Sᶜ x) = dv S x := by conv_rhs => rw [← part_mul_compl S x, map_mul, dv_part_eq_one, one_mul]
theorem dv_det_eq_one_of_mem_off (hu : u ∈ Tr.off S (cong p K N)) : dv S u.det = 1 := by rw [← divisor_part_compl, ← det_part]; exact dv_eq_one_iff_isSUnit.2 (isSUnit_det _ hu)
theorem divisor_cl (h : Tr.Rel S y g) (x) : dv S (cl S x y) = dv S x := by rw [cl, detOn_eq h, map_div, dv_part_eq_one, divisor_part_compl, div_one]

variable (lev : IsLev p S)
include lev

theorem P_le : X.P ⊆ S := X.nonempty.2.le.trans lev.2

theorem part_nat (g : GA K N) : part Sᶜ (X.nat g) = part Sᶜ g := ga_ext fun v => by
  by_cases m : v ∈ S
  exacts [by simp [m], by simp [m, mt (P_le X lev ·) m]]

theorem zs_move_eq_zs_princ_det {φ : IdealsPrimeTo S → GA K N → M} (inv : ∀ u ∈ cong p K N, ∀ D x, φ D (x * part Sᶜ u) = φ D x) (γ : GeneralLinearOver K N × GeneralLinearOver K N) :
    zs X S (X.emb γ.1 * a) (move .univ γ y) (fun c => φ (dv S c)) = zs X S a y fun c x => φ (dv S c * dv S (princ (γ.1.det / γ.2.det))) (X.emb γ.2 * x) := by
  by_cases m : y ∈ invOn N S
  swap; · rw [zs_eq_zero_of_not_mem_invOn X m, zs_eq_zero_of_not_mem_invOn X (mt KernelFaces.move_invOn.1 m)]
  obtain ⟨g, r⟩ := exists_rel lev.1 m
  have pe (γ : GeneralLinearOver K N) : part Sᶜ (X.emb γ) = part Sᶜ (rat γ) := part_nat X lev _
  have de (γ : GeneralLinearOver K N) : dv S (X.emb γ).det = dv S (princ γ.det) := by rw [← divisor_part_compl, ← det_part, pe, det_part, divisor_part_compl, det_rat]
  refine (Cv.shift (S := S) (fun o => if CarriesLatticeInto S (X.emb γ.1 * a) (move .univ γ y) o then φ (dv S ((X.emb γ.1 * a).det / o.det)) (pt X S (X.emb γ.1 * a) (move .univ γ y) * o) else 0)
    (fun u hu x => ?_) (part Sᶜ (X.emb γ.2))).symm.trans (finsum_congr fun x => if_congr (and_congr KernelFaces.move_invOn (and_congr ?_ ?_)) (congrArg₂ φ ?_ ?_) rfl)
  · simp only [in_right hu, ← mul_assoc, inv u hu, map_mul, map_div, dv_eq_one_iff_isSUnit.2 (isSUnit_det S (part_mem_cong Sᶜ hu)), mul_one]
  · rw [map_mul, Cv.part_off, one_mul]
  · rw [IsInt, IsInt, idem_three, move_univ, idem_three, idem_three]
    simp only [map_mul, map_inv, _root_.mul_inv_rev, part_part, Set.inter_self, pe, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  · simp only [map_mul, map_div, det_part, divisor_part_compl, de]; rw [mul_div_mul_comm, mul_comm]
  · have : X.nat (rat γ.2 * g * rat γ.1⁻¹) * (X.emb γ.1 * a) = X.emb γ.2 * (X.nat g * a) := by simp [Side.emb, mul_assoc]
    rw [pt_eq X (KernelFaces.rel_move r γ), pt_eq X r, this, map_mul, ← mul_assoc, Cv.off_comm (Cv.part_off _), part_mul_compl, mul_assoc]

theorem rel_nat (h : Tr.Rel S y g) : Tr.Rel S (natMat X y) (X.nat g) ∧ idem Sᶜ • natMat X y = idem Sᶜ • y := by
  have e v : (natMat X y).map (ev v) = if v ∈ X.P then (g⁻¹.val.map (ev v))ᵀ else y.map (ev v) := by
    rw [natMat, val_rel (rel_mono h (P_le X lev)), ← coe_units_inv, ← map_inv, Matrix.map_add _ (map_add _), map_idem_smul, map_idem_smul, transpose_map, map_part]
    by_cases m : v ∈ X.P <;> simp [m]
  refine ⟨mat_ext fun v => ?_, mat_ext fun v => ?_⟩ <;> simp only [map_idem_smul, e, map_nat] <;> by_cases m : v ∈ S
  exacts [by rw [h.map m], by simp [m], by simp [m], by simp [m, mt (P_le X lev ·) m]]

variable [Algebra ℤ_[p] O] {la : (Af K)ˣ → O} {f : GA K N → M}

omit lev [Algebra ℤ_[p] O] in
theorem std_left : ∀ u ∈ cong p K N, ∀ m : Mat K N N, (stdTest (u.val * m) : O) = stdTest m := fun u h m =>
  if_congr ⟨fun k => u.inv_mul_cancel_left m ▸ (integralFiniteAdeles₈ K).matrix.mul_mem (x := u⁻¹.val) (y := u.val * m) (entry_mem_integers_of_mem_cong (inv_mem h)) k,
    (integralFiniteAdeles₈ K).matrix.mul_mem (x := u.val) (y := m) (entry_mem_integers_of_mem_cong h)⟩ rfl rfl

theorem zetaKernel_natMat (un : ∀ x u, IsSUnit S u → la (x * part Sᶜ u) = la x) (inv : ∀ u ∈ cong p K N, ∀ x, f (x * part Sᶜ u) = f x) (r : Tr.Rel S y g) :
    X.zetaKernel S (cong p K N) stdTest la f (a, natMat X y) = KernelFaces.dens O X y ^ N • zs X S a y fun c x => la (cl S c y) • f x := by
  rw [Cv.zetaKernel_eq_finsum, ← Cv.shift (fun x => Cv.term X S stdTest la a (natMat X y) x • f x)
    (fun u hu x => by simp only [inv u hu, Cv.term_inv X lev un isLv_congruence_group std_left _ _ u hu]) (pt X S a y)]
  refine .trans (finsum_congr fun x => ?_) ((DistribMulAction.toAddEquiv M (KernelFaces.dens O X y ^ N)).map_finsum _).symm
  generalize x.out = o
  change GA K N at o
  obtain ⟨r', e⟩ := rel_nat X lev r
  have c : idem S • (pt X S a y * o).val = idem S • (natMat X y * a.val) ↔ part S o = 1 := by
    rw [r'.mul a, ← part_eq_iff, map_mul, pt_eq X r, part_part, Set.inter_self, mul_eq_left]
  by_cases h : part S o = 1
  swap; · rw [Cv.term, if_neg (mt c.1 h), if_neg fun i => h i.2.1, zero_smul, map_zero]
  have e₁ : X.cls a / X.cls (pt X S a y * o) = cl S (a.det / o.det) y := by
    have k (a : GA K N) : part Sᶜ (X.cls a) = part Sᶜ a.det := by rw [← det_part, ← part_nat X lev, det_part]; rfl
    rw [cl, detOn_eq r, map_div, ← k, ← k, ← cls_part _ _ o, Cv.off_eq h, pt_eq X r, map_mul, cls_part, map_mul, map_mul, cls_nat]
    nth_rw 1 [← part_mul_compl S (X.cls a)]
    rw [mul_rotate, mul_assoc, mul_div_mul_left_eq_div, div_div]
  have e₂ : X.orientationGenerator O a (pt X S a y * o) = (KernelFaces.dens O X y ^ N : Oˣ) := by
    have : part X.P (cl S (a.det / o.det) y)⁻¹ = part X.P g.det := by
      rw [cl, inv_div, map_div, detOn_eq r, part_part, part_part, Set.inter_eq_left.2 (P_le X lev), ← Set.diff_eq, Set.diff_eq_empty.2 (P_le X lev), part_empty, div_one]
    rw [Side.orientationGenerator, ← div_pow, ← inv_div, e₁, map_pow, KernelFaces.dens_eq X (rel_mono r (P_le X lev))]
    simp only [eps, MonoidHom.comp_apply, this]
  rw [Cv.term, if_pos (c.2 h), e₁, e₂, idem_three, e, map_inv, part_pt, ← map_inv, ← idem_three, stdTest]
  split
  next i => rw [if_pos ⟨r.invOn, h, i⟩, mul_one, mul_comm, mul_smul]; rfl
  next i => rw [if_neg fun k => i k.2.2, mul_zero, zero_smul, map_zero]

variable {v : Pl K} (hv : v ∉ S)
include hv

variable (O N) in
omit [Algebra ℤ_[p] O] in
theorem isConv (n) : IsConv S (cong p K N) (cong p K N) (unif v ^ n)⁻¹ (heckeFn p O S v n) :=
  ⟨by rw [map_inv, map_pow, unif, part_part, Set.inter_singleton_eq_empty.2 hv, part_empty, one_pow, inv_one], heckeFn_supp lev hv, heckeFn_compact, heckeFn_inv⟩

theorem zs_heckeFn_eq_zs_ite (la : IdealsPrimeTo S → O) (inv : ∀ u ∈ cong p K N, ∀ x, f (x * part Sᶜ u) = f x) {Y} (cp : IsCompact Y) (su : ∀ x, part Sᶜ x ∉ Y → f x = 0) :
    ∑ n ∈ .range (N + 1), zs X S a y (fun c x => la (dv S c * dv S (unif v ^ n)) • conv S (cong p K N) (heckeFn p O S v n) f x) =
      zs X S a y fun c x => (if val v ((dv S c).rep.val * y.det) = 1 then la (dv S c) else 0) • f x := by
  by_cases m : y ∈ invOn N S
  swap; · simp only [zs_eq_zero_of_not_mem_invOn X m, Finset.sum_const_zero]
  obtain ⟨g, r⟩ := exists_rel lev.1 m
  have un (la : IdealsPrimeTo S → O) x u (h : IsSUnit S u) : la (dv S (x * part Sᶜ u)) = la (dv S x) := by rw [map_mul, divisor_part_compl, dv_eq_one_iff_isSUnit.2 h, mul_one]
  obtain ⟨F, mF, hF⟩ : ∃ F ∈ coef (R := O) S (cong p K N) ⊤, ∀ o, part S o = 1 → F (pt X S a y * o) = f (pt X S a y * o) := by
    let F x := f (pt X S a y * part Sᶜ x)
    have pp (x : GA K N) : part Sᶜ (part Sᶜ x) = part Sᶜ x := by rw [part_part, Set.inter_self]
    have z x (h : part Sᶜ x ∉ Y) : F x = 0 := su _ (by rwa [part_pt, pp])
    refine ⟨F, ⟨fun _ => trivial, fun u hu x => by simp only [F, map_mul, pp, ← mul_assoc, inv u hu], ?_, Y, cp, z⟩, fun o h => by simp only [F, part_pt, Cv.off_eq h]⟩
    have : ∀ᶠ g : GA K N in 𝓝 1, ∀ x ∈ Y, x⁻¹ * g * x ∈ cong p K N := cp.eventually_forall_of_forall_eventually fun x _ =>
      ((isOpen_cong (p := p)).preimage (f := fun z : GA K N × GA K N => z.2⁻¹ * z.1 * z.2) (by fun_prop)).mem_nhds (by simp)
    have : ∀ᶠ g : GA K N in 𝓝 1, ∀ x, F x ≠ 0 → F (g * x) = F x := this.mono fun g h x n => by
      simpa only [F, map_mul, map_inv, pp, mul_assoc, mul_inv_cancel_left] using inv _ (h _ (not_imp_comm.1 (z x) n)) (pt X S a y * part Sᶜ x)
    filter_upwards [this, (continuous_inv.tendsto' 1 1 inv_one).eventually this] with g h h' x
    by_contra n
    have := h' (g * x)
    rw [inv_mul_cancel_left] at this
    exact n ((not_imp_comm.1 this (Ne.symm n)).trans (not_imp_comm.1 (h x) n).symm)
  have ic := isConv N O lev hv
  have tr (la : IdealsPrimeTo S → O) {F f : GA K N → M} (m : F ∈ coef (R := O) S (cong p K N) ⊤) (h : ∀ o, part S o = 1 → F (pt X S a y * o) = f (pt X S a y * o)) :
      KernelFaces.dens O X y ^ N • zs X S a y (fun c x => la (dv S c) • f x) = X.zetaKernel S (cong p K N) stdTest (fun c => la (dv S c)) F (a, natMat X y) := by
    rw [zetaKernel_natMat X lev (un la) m.2.1 r]; exact congrArg _ (zs_congr_of_part_eq_one X fun c o e => by rw [h o e, divisor_cl r])
  refine smul_left_cancel (KernelFaces.dens O X y ^ N) ?_
  rw [tr (fun D => if val v (D.rep.val * y.det) = 1 then la D else 0) mF hF, Finset.smul_sum,
    Finset.sum_congr rfl fun n _ => (tr (fun D => la (D * dv S (unif v ^ n))) (Cv.conv_mem isLv_congruence_group (ic n) mF) fun o h => ?_).trans
      (congrFun (Cv.zker_conv_eq_zker_finsum_inv_mul X lev (un fun D => la (D * dv S (unif v ^ n))) isLv_congruence_group isLv_congruence_group std_left (ic n) mF) _)]
  swap
  · obtain ⟨Q, _, g, k, e⟩ := Cv.exists_sum isLv_congruence_group (ic n)
    rw [e, e]; exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hF _ (by rw [map_mul, h, k, one_mul])]
  obtain ⟨Y, cp, su⟩ := mF.2.2.2
  simp only [Cv.zetaKernel_eq_finsum, ← map_mul (dv S), inv_mul_cancel_right]
  rw [sum_finsum_comm]
  swap; · exact fun n _ => (Cv.fin_cosets isLv_congruence_group cp _).subset fun x n => ⟨(ite_ne_right_iff.1 (left_ne_zero_of_smul n)).1, not_imp_comm.1 (su _) (right_ne_zero_of_smul n)⟩
  refine finsum_congr fun x => ?_
  have k (a : GA K N) : dv S (X.cls a) = dv S a.det := by rw [← divisor_part_compl a.det, ← det_part, ← part_nat X lev, det_part, divisor_part_compl]; rfl
  have e : val v (idem Sᶜ • (x.out⁻¹.val * natMat X y * a.val)).det = val v ((dv S (X.cls a / X.cls x.out)).rep.val * y.det) := by
    rw [idem_three, (rel_nat X lev r).2, ← idem_three, val_det hv, map_mul, map_mul]
    exact congrArg (· * _) (val_eq_of_divisor_eq (by simp only [divisor_rep, map_div, k]) hv)
  simp only [← Finset.sum_smul, Cv.term, Finset.sum_ite_irrel, ← Finset.mul_sum, heckeFn_tamagawa lev hv, e, Finset.sum_const_zero, ite_mul, mul_ite, zero_mul, mul_zero]

end ArtinAllFields.EF.Op.EulerCycleRatio.ZetaCorrespondence₂
