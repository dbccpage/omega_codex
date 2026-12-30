import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.PullbackLattices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift.PullbackLattices
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p q n N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {a a' : GA K (n + 1)} {y y' : Mat K n (n + 1)}
  {b b' : GA K n}
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈)

variable (S) in
def Into (a : GA K (n + 1)) (y : Mat K n (n + 1)) (b : GA K n) : Prop := ∀ i j, (idem Sᶜ • (a⁻¹.val * y * b.val)) i j ∈ integralFiniteAdeles₈ K

theorem part_smul (u : GA K N) (v : GA K n) (m : Mat K n N) : (part S u).val * (idem S • m) * (part S v).val = idem S • (u.val * m * v.val) :=
  mat_ext fun w => by simp only [Matrix.map_mul, map_idem_smul, map_part]; split_ifs <;> simp

theorem Into.congr (h : Into S a y b) (e : (a : _ ⧸ lat p (n + 1) S) = a') (e' : (b : _ ⧸ lat p n S) = b') : Into S a' y b' := fun i j => by
  have M {k l m} {A : Mat K l k} {B : Mat K m l} (a : ∀ i j, A i j ∈ integralFiniteAdeles₈ K) (b : ∀ i j, B i j ∈ integralFiniteAdeles₈ K) (i j) : (A * B) i j ∈ integralFiniteAdeles₈ K := by
    rw [mul_apply]; exact (integralFiniteAdeles₈ K).sum_mem fun l _ => (integralFiniteAdeles₈ K).mul_mem (a i l) (b l j)
  obtain ⟨u, hu, eu⟩ : ∃ u ∈ lat p (n + 1) S, a'⁻¹ = u * a⁻¹ := ⟨_, QuotientGroup.eq.1 e.symm, by rw [mul_inv_cancel_right]⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v ∈ lat p n S, b' = b * v := ⟨_, QuotientGroup.eq.1 e', by rw [mul_inv_cancel_left]⟩
  have H := M (M (entry_mem_integers_of_mem_cong (Lat.mem.1 hu)) h) (entry_mem_integers_of_mem_cong (Lat.mem.1 hv)) i j
  rw [part_smul] at H
  simpa only [eu, Units.val_mul, Matrix.mul_assoc] using H

theorem into_congr (e : (a : _ ⧸ lat p (n + 1) S) = a') (e' : (b : _ ⧸ lat p n S) = b') : Into S a y b ↔ Into S a' y b' :=
  ⟨(·.congr e e'), (·.congr e.symm e'.symm)⟩

theorem into_eventually (a) (y : Mat K n (n + 1)) (b) : ∀ᶠ y' in 𝓝 y, Into S a y' b ↔ Into S a y b := by
  have c : IsClopen {y | Into S a y b} := IsClopen.preimage (s := (integralFiniteAdeles₈ K : Set (Af K)).matrix)
    ⟨ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.matrix.isClosed, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix⟩ (f := fun y : Mat K n (n + 1) => idem Sᶜ • (a⁻¹.val * y * b.val)) (by fun_prop)
  by_cases h : Into S a y b
  exacts [(c.2.eventually_mem h).mono fun _ k => iff_of_true k h, (c.compl.2.eventually_mem h).mono fun _ k => iff_of_false k h]

theorem exists_rep (h : ∃ a, Begins S a y) (b : GA K n) (x : GA K (n + 1) ⧸ lat p (n + 1) S) : ∃ a : GA K (n + 1), a = x ∧ Begins S a (y * b.val) := by
  obtain ⟨a, h⟩ := (exists_iff b).2 h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨_, (QuotientGroup.eq.2 (mix_mem a x)).symm, of_part h Tr.part_mix⟩

variable [Fact p.Prime] [Algebra ℤ_[p] R] {π : Submodule R (GA K n → W)} {f f' : GA K (n + 1) → W} {z : Pt n (n + 1) K}
  {x : GA K (n + 1) ⧸ lat p (n + 1) S}

variable (X R) in
def ec : GA K N →* R := (Units.coeHom R).comp ((eps p X.P R).comp X.cls)

theorem ori_eq_ec_pow_mul : X.orientationGenerator R b a = ec R X b⁻¹ ^ (n + 1) * ec R X a ^ n := by
  rw [Side.orientationGenerator, div_eq_inv_mul, ← inv_pow, ← map_inv, map_mul, map_pow, map_pow]; rfl

theorem ec_part_eq_of_isLev (lev : IsLev p S) (g : GA K N) : ec R X (part S g) = ec R X g := by
  simp only [ec, eps, MonoidHom.comp_apply, cls_part, part_part, Set.inter_eq_left.2 (X.nonempty.2.1.trans lev.wild)]

theorem ec_levi_eq_mul (g : GA K n) (t) : ec R X (levi (g, t)) = ec R X g * ec R X t := by simp only [ec, MonoidHom.comp_apply, cls_levi, map_mul]

theorem eventually_ec_eq_one (nil : IsNilpotent (p : R)) : ∀ᶠ g : GA K N in 𝓝 1, ec R X g = 1 :=
  (((eps_smooth X.P nil X.totallyComplex).comp_continuous (continuous_cls X)).eventually_eq (1 : GA K N)).mono fun _ h =>
    (congrArg Units.val h).trans (map_one (ec R X))

variable (X R) in
def tm (f : GA K (n + 1) → W) (z : Pt n (n + 1) K) (x : GA K (n + 1) ⧸ lat p (n + 1) S) : W :=
  if h : ∃ a : GA K (n + 1), a = x ∧ Begins S a (z.2 * z.1.val) then
    if Into S h.choose z.2 z.1 then ec R X z.1⁻¹ ^ (n + 1) • ec R X h.choose ^ n • f h.choose else 0 else 0

theorem thetaKer_eq : thetaKer (R := R) X S f z = ∑ᶠ x : _ ⧸ lat p _ S, tm R X f z x :=
  finsum_congr fun _ => dite_congr rfl (fun _ => by
    split_ifs with h
    · rw [show stdTest _ = (1 : R) from if_pos h, mul_one, ori_eq_ec_pow_mul, mul_smul]
    · rw [show stdTest _ = (0 : R) from if_neg h, mul_zero, zero_smul]) fun _ => rfl

theorem exists_begins_of_tm_ne_zero (h : tm R X f z x ≠ 0) : ∃ a : GA K (n + 1), a = x ∧ Begins S a (z.2 * z.1.val) ∧ Into S a z.2 z.1 ∧ f a ≠ 0 := by
  obtain ⟨e, h⟩ := dite_ne_right_iff.1 h
  obtain ⟨i, h⟩ := ite_ne_right_iff.1 h
  exact ⟨_, e.choose_spec.1, e.choose_spec.2, i, right_ne_zero_of_smul (right_ne_zero_of_smul h)⟩

theorem of_thetaKer_ne (h : thetaKer (R := R) X S f z ≠ 0) : ∃ a, Begins S a (z.2 * z.1.val) ∧ f a ≠ 0 := by
  rw [thetaKer_eq] at h
  obtain ⟨x, h⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  exact (exists_begins_of_tm_ne_zero h).imp fun _ h => ⟨h.2.1, h.2.2.2⟩

theorem latticeCorrespondenceTerm_add : tm R X (f + f') z x = tm R X f z x + tm R X f' z x := by
  unfold tm; split_ifs <;> simp only [Pi.add_apply, smul_add, add_zero]

theorem latticeCorrespondenceTerm_smul (r : R) : tm R X (r • f) z x = r • tm R X f z x := by
  unfold tm; split_ifs <;> simp only [Pi.smul_apply, smul_comm r, smul_zero]

variable (X) in
theorem thetaKer_sum {π : Submodule R (GA K (n + 1) → W)} (hf : f ∈ coef S (cong p K _) π) :
    ∀ᶠ T : Finset (_ ⧸ lat p _ S) in .atTop, ∀ z, thetaKer (R := R) X S f z = ∑ x ∈ T, tm R X f z x := by
  obtain ⟨T, hT⟩ := Lat.finite hf
  refine (Filter.eventually_ge_atTop T).mono fun T' le z => thetaKer_eq.trans (finsum_eq_sum_of_support_subset _ fun x h => ?_)
  obtain ⟨a, rfl, -, -, h⟩ := exists_begins_of_tm_ne_zero h
  exact le (hT a h)

variable (X R) in
def cut (f : GA K (n + 1) → W) (b : GA K n) (x : GA K (n + 1) ⧸ lat p (n + 1) S) (y : Mat K n (n + 1)) (b' : GA K n) : W :=
  if b⁻¹ * b' ∈ lat p n S then tm R X f (b', y) x else 0

variable (lev : IsLev p S) (hf : f ∈ coef S (cong p K (n + 1)) (X.ind S π 1))
include lev hf

theorem tm_eq_ite_of_begins (h : Begins S a (y * b.val)) (e : a = x) :
    tm R X f (b, y) x = if Into S a y b then ec R X b⁻¹ ^ (n + 1) • ec R X a ^ n • f a else 0 := by
  have ex : ∃ a : GA K (n + 1), a = x ∧ Begins S a (y * b.val) := ⟨a, e, h⟩
  refine (dif_pos ex).trans (if_congr (into_congr (ex.choose_spec.1.trans e.symm) rfl) (congrArg _ ?_) rfl)
  obtain ⟨e', h'⟩ := ex.choose_spec
  change ec R X ex.choose ^ n • f ex.choose = _
  generalize ex.choose = a' at e' h' ⊢
  obtain ⟨w, t, E⟩ := exists_rad h h'
  have m : part Sᶜ (a⁻¹ * a') ∈ cong p K (n + 1) := QuotientGroup.eq.1 (e.trans e'.symm)
  have A : a' = a * part S (rad true w * levi (1, t)) * part Sᶜ (part Sᶜ (a⁻¹ * a')) := by
    rw [← E, part_part, part_part, Set.inter_self, Set.inter_self, mul_assoc, part_mul_compl, mul_inv_cancel_left]
  have B : ec R X a' = ec R X a * ec R X t := by
    rw [← mul_inv_cancel_left a a', map_mul, ← ec_part_eq_of_isLev lev (a⁻¹ * a'), E, map_mul, ec_levi_eq_mul]; simp [ec]
  have r := (hf.1 a 1).1 w
  have l := (hf.1 a (rad true w)).2.1 t
  simp only [map_mul, part_part, Set.inter_self, map_one, mul_one, one_mul] at r l
  rw [B, A, hf.2.1 _ m, map_mul, l, r, smul_smul, mul_pow, mul_assoc, ← ec_part_eq_of_isLev lev t, ← cls_part]
  exact congrArg (· • f a) ((congrArg _ (eps p X.P R (X.cls (part S t)) ^ n).mul_inv).trans (mul_one _))

theorem tm_translate_eq_ori_smul (g : GA K n) (h : GA K (n + 1)) :
    tm R X (fun a => f (h⁻¹ * a)) (g * b, h.val * y * g⁻¹.val) (h • x) = X.orientationGenerator R g h • tm R X f (b, y) x := by
  have E : h.val * y * g⁻¹.val * (g * b).val = h.val * (y * b.val) := by rw [mul_mul, inv_mul_cancel_left, Matrix.mul_assoc]
  by_cases ex : ∃ a, Begins S a y
  · obtain ⟨a, rfl, ha⟩ := exists_rep ex b x
    rw [tm_eq_ite_of_begins lev hf ha rfl, tm_eq_ite_of_begins (a := h * a) lev (BorelIwasawa.coef_left hf h⁻¹) (E.symm ▸ left ha h) (x := h • (a : _ ⧸ lat p (n + 1) S)) rfl, smul_ite_zero]
    refine if_congr ?_ ?_ rfl
    · rw [Into, Into, Matrix.mul_assoc, E, mul_mul', _root_.mul_inv_rev, inv_mul_cancel_right, Matrix.mul_assoc]
    · simp only [inv_mul_cancel_left, ori_eq_ec_pow_mul, _root_.mul_inv_rev, map_mul]; module
  · rw [← exists_iff b] at ex
    rw [tm, tm, dif_neg fun ⟨a, _, k⟩ => ex ⟨h⁻¹ * a, (left_iff h).1 (by rwa [mul_inv_cancel_left, ← E])⟩,
      dif_neg fun ⟨a, _, k⟩ => ex ⟨a, k⟩, smul_zero]

theorem cut_eventually (nil : IsNilpotent (p : R)) (h : ∃ a, Begins S a y) (b) (x : _ ⧸ lat p _ S) : ∀ᶠ y' in 𝓝 y, cut R X f b x y' = cut R X f b x y := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  filter_upwards [near lev.finite h.choose_spec (hf.2.2.1.and ((eventually_ec_eq_one (X := X) nil).and (Lat.eventually (p := p) (S := S) x))),
    into_eventually (S := S) x y b] with y' ⟨g, ⟨gf, ge, gl⟩, e⟩ into
  refine funext fun b' => ite_congr rfl (fun m => ?_) fun _ => rfl
  obtain ⟨a, ax, ha⟩ := exists_rep (p := p) h b' x
  have gx := (QuotientGroup.eq.2 ((gl a).2 (QuotientGroup.eq.1 ax.symm))).symm
  replace m := (QuotientGroup.eq.2 m).symm
  rw [tm_eq_ite_of_begins lev hf ha ax, tm_eq_ite_of_begins lev hf (a := g * a) ((left ha g).trans (by rw [← Matrix.mul_assoc, ← Matrix.smul_mul, ← e, Matrix.smul_mul])) gx,
    into_congr ax m, into_congr gx m, into, gf, map_mul, ge, one_mul]

theorem cut_mem (nil : IsNilpotent (p : R)) (h : ∃ a, Begins S a y) (b) (x : _ ⧸ lat p _ S) : cut R X f b x y ∈ coef S (cong p K n) π := by
  refine ⟨fun b' => ?_, fun u hu b' => ?_, ?_, part Sᶜ b • (cong p K n : Set (GA K n)), isCompact_cong.smul _, fun b' k => if_neg fun m => k ?_⟩
  · obtain ⟨a, rfl, ha⟩ := exists_rep h b' x
    convert π.smul_mem (if b⁻¹ * b' ∈ lat p n S then if Into S a y b' then ec R X b'⁻¹ ^ (n + 1) * ec R X a ^ n else 0 else 0) (hf.1 a 1).2.2 using 1
    funext g
    have e := QuotientGroup.mk_mul_of_mem a (Lat.part_mem (p := p) (S := S) (levi (g, 1)))
    rw [cut, tm_eq_ite_of_begins lev hf (by simpa only [part_levi, map_one, mul_mul] using right ha (part S g)) e,
      into_congr e (QuotientGroup.mk_mul_of_mem b' (Lat.part_mem g)), Pi.smul_apply, ← map_inv X.cls,
      show (eps p X.P R (X.cls g⁻¹) : R) = ec R X g⁻¹ from rfl]
    simp only [← mul_assoc, mul_mem_cancel_right (Lat.part_mem g), ite_zero_smul, one_mul, part_part, Set.inter_self, smul_smul,
      _root_.mul_inv_rev, ← map_inv (part (B := Mat K n n) S), ite_zero_mul, map_mul, ec_part_eq_of_isLev lev, ec_levi_eq_mul, map_one]
    have : (ec R X g⁻¹ * ec R X g) ^ n = 1 := by rw [← map_mul, inv_mul_cancel, map_one, one_pow]
    refine if_congr .rfl (if_congr .rfl (congrArg₂ _ ?_ rfl) rfl) rfl
    linear_combination ec R X b'⁻¹ ^ (n + 1) * ec R X a ^ n * ec R X g⁻¹ * this
  · obtain ⟨a, e, ha⟩ := exists_rep h b' x
    have m := Lat.of_cong (S := S) (part_mem_cong Sᶜ hu)
    have E : part S (b' * part Sᶜ u) = part S b' := by simp [part_part]
    refine if_congr (by rw [← mul_assoc, mul_mem_cancel_right m]) ?_ rfl
    rw [tm_eq_ite_of_begins lev hf ha e, tm_eq_ite_of_begins lev hf (of_part' ha E) e, into_congr rfl (QuotientGroup.mk_mul_of_mem b' m),
      ← ec_part_eq_of_isLev lev (b' * _)⁻¹, map_inv (part (B := Mat K n n) S), E, ← map_inv, ec_part_eq_of_isLev lev]
  · filter_upwards [Lat.eventually (p := p) (S := S) b, eventually_ec_eq_one (X := X) nil,
      (Continuous.tendsto' (f := fun g : GA K n => y * g.val) (by fun_prop) 1 y (by simp)).eventually (cut_eventually lev hf nil h b x)] with g gl ge gc b'
    refine .trans (if_congr (gl b') ?_ rfl) (congrFun gc b')
    have : ec R X g⁻¹ = 1 := (ec R X).ker.inv_mem ge
    simpa only [inv_one, one_mul, Units.val_one, Matrix.one_mul, mul_mul, mul_inv_cancel, Matrix.mul_one, one_smul, ori_eq_ec_pow_mul, this, map_one, one_pow]
      using tm_translate_eq_ori_smul (y := y * g.val) (b := b') (x := x) lev hf g 1
  · rwa [mem_leftCoset_iff, ← map_inv, ← map_mul]

end ArtinAllFields.Zeta.DualThetaLift.PullbackLattices
