import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GeneralTransferDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
noncomputable section
open scoped Classical Pointwise
open Matrix NumberField Function
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Cx
open Ch Lc
variable {p N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K) {S S' : Set (Pl K)}
  {U U₁ U₂ : Subgroup (GA K N)} {Φ Φ' : Mat K N N → R} {la : (Af K)ˣ → R} {π : Submodule R (GA K N → W)} {χ : Kˣ →* R}

variable (S U) in
def conv (h : GA K N → R) (f : GA K N → W) (a : GA K N) : W := ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), h x.out • f (a * x.out)

variable (S) in
structure IsConv (U₁ U₂ : Subgroup (GA K N)) (t : (Af K)ˣ) (h : GA K N → R) : Prop where
  off : part S t = 1
  supp : ∀ x, h x ≠ 0 → part S x = 1 ∧ IsSUnit S (x.det / t)
  compact : HasCompactSupport h
  inv : ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ∀ x, h (part Sᶜ u₁ * x * part Sᶜ u₂) = h x

namespace Cv
variable {t : (Af K)ˣ} {e : GA K N → R} {f : GA K N → W}

theorem out_eq (h : ∀ u ∈ U, ∀ x, f (x * part Sᶜ u) = f x) (x : GA K N) : f (x : GA K N ⧸ U.map (part Sᶜ)).out = f x := by
  obtain ⟨⟨_, u, m, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (U.map (part Sᶜ)) x
  rw [e, h u m]

theorem shift (f : GA K N → W) (h : ∀ u ∈ U, ∀ x, f (x * part Sᶜ u) = f x) (g) :
    ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), f (g * x.out) = ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), f x.out :=
  finsum_eq_of_bijective (g • ·) (MulAction.bijective g) fun x => by rw [← MulAction.Quotient.mk_smul_out, out_eq h]; rfl

theorem fubini {A B : Type} {F : A → B → W} {s : Set A} {t : Set B} (hs : s.Finite) (ht : t.Finite) (h : ∀ a b, F a b ≠ 0 → a ∈ s ∧ b ∈ t) :
    ∑ᶠ a, ∑ᶠ b, F a b = ∑ᶠ b, ∑ᶠ a, F a b := by
  rw [← finsum_curry (fun x : A × B => F x.1 x.2) ((hs.prod ht).subset fun _ => h _ _),
    ← finsum_curry (fun x : B × A => F x.2 x.1) ((ht.prod hs).subset fun _ e => (h _ _ e).symm)]
  exact finsum_eq_of_bijective _ Prod.swap_bijective fun _ => rfl

theorem off_eq {B : Type} [Ring B] [Algebra (Af K) B] {g : Bˣ} (h : part S g = 1) : part Sᶜ g = g := by simpa [h] using part_mul_compl S g

theorem part_off (g : GA K N) : part S (part Sᶜ g) = 1 := by simp [part_part]

theorem idem_off {g : GA K N} (h : part S g = 1) (m : Mat K N N) : idem S • (m * g.val) = idem S • m := by
  rw [← mul_smul_comm, (part_eq_iff (y := 1)).1 (by rwa [map_one])]; simp

theorem fin_cosets (hU : IsLevelSubgroup p U) {C} (c : IsCompact C) (m : Mat K N N) :
    {x : GA K N ⧸ U.map (part Sᶜ) | idem S • x.out.val = m ∧ part Sᶜ x.out ∈ C}.Finite := by
  have := QuotientGroup.discreteTopology hU.isOpen
  refine .of_injOn (f := fun x => (part Sᶜ x.out : GA K N ⧸ U)) (t := QuotientGroup.mk '' C) (fun x m => ⟨_, m.2, rfl⟩) (fun x a y b e => ?_)
    (c.image QuotientGroup.continuous_mk).finite_of_discrete
  have o : part S (x.out⁻¹ * y.out) = 1 := by simp [part_eq_iff.2 (a.1.trans b.1.symm)]
  have e := QuotientGroup.eq.1 e
  rw [← map_inv, ← map_mul, off_eq o] at e
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
  exact QuotientGroup.eq.2 ⟨_, e, off_eq o⟩

theorem fin_supp (hU : IsLevelSubgroup p U) (c : HasCompactSupport e) (o : ∀ x, e x ≠ 0 → part S x = 1) : {x : GA K N ⧸ U.map (part Sᶜ) | e x.out ≠ 0}.Finite :=
  (fin_cosets hU (c.image (continuous_part Sᶜ)) (idem S • 1)).subset fun x n => ⟨by simpa using idem_off (o _ n) 1, _, subset_tsupport e n, rfl⟩

theorem exists_sum (hU : IsLevelSubgroup p U₂) (he : IsConv S U₁ U₂ t e) : ∃ (Q : Type) (_ : Fintype Q) (g : Q → GA K N), (∀ i, part S (g i) = 1) ∧
    ∀ (W : Type) [AddCommGroup W] [Module R W] (f : GA K N → W) a, conv S U₂ e f a = ∑ i, e (g i) • f (a * g i) := by
  have h := fin_supp hU he.compact fun x n => (he.supp x n).1
  refine ⟨h.toFinset, inferInstance, (·.1.out), fun i => (he.supp _ (h.mem_toFinset.1 i.2)).1, fun W _ _ f a => ?_⟩
  rw [conv, finsum_eq_sum_of_support_subset (s := h.toFinset) _ fun x n => h.mem_toFinset.2 (left_ne_zero_of_smul n), ← Finset.sum_coe_sort]

theorem off_comm {g : GA K N} (h : part S g = 1) (x a : GA K N) : x * part S a * g = x * g * part S a := by
  rw [mul_assoc, mul_assoc, ← off_eq h, part_commute S Sᶜ disjoint_compl_right a g]

theorem conv_mem (hU : IsLevelSubgroup p U₂) (he : IsConv S U₁ U₂ t e) (hf : f ∈ coef S U₂ π) : conv S U₂ e f ∈ coef S U₁ π := by
  obtain ⟨Q, _, g, o, k⟩ := exists_sum hU he
  obtain ⟨m, inv, sm, C, c, z⟩ := hf
  refine ⟨fun x => ?_, fun u hu a => ?_, sm.mono fun x h a => by simp only [k, mul_assoc, h],
    ⋃ i, (· / part Sᶜ (g i)) '' C, isCompact_iUnion fun i => c.image (by fun_prop), fun a n => ?_⟩
  · convert π.sum_mem (t := .univ) fun i _ => π.smul_mem (e (g i)) (m (x * g i)) using 1
    ext a; simp only [k, off_comm (o _), Finset.sum_apply, Pi.smul_apply]
  · refine .trans (finsum_congr fun x => ?_) (shift (fun x => e x • f (a * x)) (fun w hw x => ?_) (part Sᶜ u))
    · rw [mul_assoc, ← he.inv u hu 1 (one_mem _), map_one, mul_one]
    · rw [← mul_assoc, inv w hw, ← he.inv 1 (one_mem _) w hw x, map_one, one_mul]
  · rw [k]; exact Finset.sum_eq_zero fun i _ => by rw [z _ fun m => n (Set.mem_iUnion.2 ⟨i, _, m, by simp⟩), smul_zero]

variable [Fact p.Prime] [Algebra ℤ_[p] R]

variable (S Φ la) in
def term (a : GA K N) (y : Mat K N N) (x : GA K N) : R :=
  if idem S • x.val = idem S • (y * a.val) then la (X.cls a / X.cls x) * X.orientationGenerator R a x * Φ (idem Sᶜ • (x⁻¹.val * y * a.val)) else 0

theorem zetaKernel_eq_finsum (a y) : X.zetaKernel S U Φ la f (a, y) = ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), term X S Φ la a y x.out • f x.out := by
  simp only [Side.zetaKernel, term, ite_smul, zero_smul]

theorem term_mul (lev : IsLev p S) {g g' : GA K N} (h : part S g = 1) (h' : part S g' = 1) (a y x) :
    term X S Φ la (a * g) y (x * g') = term X S (fun m => Φ (g'⁻¹.val * m * g.val)) (fun z => la (z * (g / g').det)) a y x := by
  have le : X.P ⊆ S := by obtain ⟨_, _, -, -, e⟩ := X.quad; exact fun v m => lev.wild (e ▸ m).1
  have k {g : GA K N} (h : part S g = 1) : X.cls g = g.det ∧ eps p X.P R g.det = 1 := by
    have h : part X.P g = 1 := by rw [← Set.inter_eq_left.2 le, ← part_part, h, map_one]
    refine ⟨idele_ext fun v => ?_, by simp [eps, ← det_part, h]⟩
    have := congrArg (evG v) h
    by_cases m : v ∈ X.P <;> simp [m] at this <;> simp [*]
  have o : X.orientationGenerator R (a * g) (x * g') = X.orientationGenerator R a x := by simp only [Side.orientationGenerator, map_div, map_mul, map_pow, k h, k h', mul_one]
  simp only [term, o, Units.val_mul, ← mul_assoc, idem_off h, idem_off h', map_mul, map_div, k h, k h', mul_div_mul_comm, _root_.mul_inv_rev, mul_smul_comm, smul_mul_assoc]

variable (lev : IsLev p S) (un : ∀ x u, IsSUnit S u → la (x * part Sᶜ u) = la x)
include un

theorem apply_mul_det_eq_of_isConv (he : IsConv S U₁ U₂ t e) {g} (n : e g ≠ 0) (z) : la (z * g.det) = la (z * t) := by
  rw [← un (z * t) _ (he.supp g n).2, off_eq (by simp [← det_part, he.off, (he.supp g n).1]), mul_assoc, mul_div_cancel]

include lev

theorem term_inv (hU : IsLevelSubgroup p U) (inv : ∀ u ∈ U, ∀ m, Φ (u.val * m) = Φ m) (a y) (u) (hu : u ∈ U) (x) : term X S Φ la a y (x * part Sᶜ u) = term X S Φ la a y x := by
  rw [← mul_one a, term_mul X lev (map_one _) (part_off u)]
  have k (m : Mat K N N) : Φ ((part Sᶜ u⁻¹).val * idem Sᶜ • m) = Φ (idem Sᶜ • m) := by
    rw [← inv _ (inv_mem hu) (idem Sᶜ • m), mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, ← smul_mul_assoc,
      (part_eq_iff (y := u⁻¹)).1 (by rw [part_part, Set.inter_self])]
  simp only [term, one_div, ← map_inv, det_part, un _ _ (isSUnit_det S (hU.le (inv_mem hu))), mul_one, Units.val_one, k]

theorem conv_zker_eq_zker_finsum_mul_right (hU : IsLevelSubgroup p U) (hU₂ : IsLevelSubgroup p U₂) (he : IsConv S U₁ U t e) (hf : f ∈ coef S U₂ π) (a y) :
    conv S U e (fun a => X.zetaKernel S U₂ Φ la f (a, y)) a =
      X.zetaKernel S U₂ (fun y => ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), e x.out * Φ (y * x.out.val)) (fun x => la (x * t)) f (a, y) := by
  obtain ⟨-, -, -, C, c, z⟩ := hf
  obtain ⟨F, hF⟩ := (fin_supp hU he.compact fun x n => (he.supp x n).1).exists_finset
  obtain ⟨G, hG⟩ := (fin_cosets (S := S) hU₂ c (idem S • (y * a.val))).exists_finset
  simp only [Set.mem_setOf_eq] at hF hG
  have k (Φ : Mat K N N → R) (la : (Af K)ˣ → R) : ∑ᶠ x : GA K N ⧸ U₂.map (part Sᶜ), term X S Φ la a y x.out • f x.out = ∑ x ∈ G, term X S Φ la a y x.out • f x.out := by
    refine finsum_eq_sum_of_support_subset _ fun x n => (hG x).2 ?_
    rw [mem_support] at n
    exact ⟨by_contra fun m => n (by rw [term, if_neg m, zero_smul]), by_contra fun m => n (by rw [z _ m, smul_zero])⟩
  rw [conv, finsum_eq_sum_of_support_subset (s := F), zetaKernel_eq_finsum, k]; swap
  · exact fun x n => (hF x).2 (left_ne_zero_of_smul n)
  trans ∑ g ∈ F, e g.out • ∑ x ∈ G, term X S (fun m => Φ (m * g.out.val)) (fun x => la (x * t)) a y x.out • f x.out
  · refine Finset.sum_congr rfl fun g m => ?_
    rw [hF] at m
    have := term_mul (Φ := Φ) (la := la) X lev (he.supp _ m).1 (map_one _) a y
    simp only [mul_one, div_one, apply_mul_det_eq_of_isConv un he m, inv_one, Units.val_one, one_mul] at this
    simp only [zetaKernel_eq_finsum, this, k]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun x m => ?_)
  simp only [term, if_pos ((hG x).1 m).1]
  rw [finsum_eq_sum_of_support_subset (s := F), Finset.mul_sum, Finset.sum_smul]
  · exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm]
  · exact fun x n => (hF x).2 (left_ne_zero_of_mul n)

theorem zker_conv_eq_zker_finsum_inv_mul (hU : IsLevelSubgroup p U) (hU₂ : IsLevelSubgroup p U₂) (inv : ∀ u ∈ U, ∀ m, Φ (u.val * m) = Φ m) (he : IsConv S U U₂ t e) (hf : f ∈ coef S U₂ π) :
    X.zetaKernel S U Φ la (conv S U₂ e f) =
      X.zetaKernel S U₂ (fun y => ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), e x.out⁻¹ * Φ (x.out⁻¹.val * y)) (fun x => la (x * t)) f := by
  ext ⟨a, y⟩
  obtain ⟨-, fi, -, C, c, z⟩ := hf
  have F := fin_supp hU₂ he.compact fun x n => (he.supp x n).1
  have o x (n : e x⁻¹ ≠ 0) : part S x = 1 := by simpa using (he.supp _ n).1
  have F' := fin_supp (e := fun x => e x⁻¹) hU (he.compact.comp_homeomorph (.inv _)) o
  rw [zetaKernel_eq_finsum, zetaKernel_eq_finsum]
  refine ((finsum_congr fun x => ?_).trans (fubini (F := fun x x' => term X S Φ la a y x.out • e (x.out⁻¹ * x'.out) • f x'.out)
    (fin_cosets (S := S) hU (c.mul he.compact.isCompact.inv) (idem S • (y * a.val))) (fin_cosets (S := S) hU₂ c (idem S • (y * a.val))) fun x x' n => ?_)).trans
      (finsum_congr fun x => ?_)
  · rw [conv, smul_finsum' _ (F.subset fun _ => left_ne_zero_of_smul), ← shift (fun x' => term X S Φ la a y x.out • e (x.out⁻¹ * x') • f x') _ x.out]
    · simp only [inv_mul_cancel_left]
    · intro u m g; rw [fi u m, ← he.inv 1 (one_mem _) u m (_ * g), map_one, one_mul, mul_assoc]
  · have n' := right_ne_zero_of_smul n
    have q := (he.supp _ (left_ne_zero_of_smul n')).1
    have m := by_contra fun m => right_ne_zero_of_smul n' (z _ m)
    have k := (ite_ne_right_iff.1 (left_ne_zero_of_smul n)).1
    refine ⟨⟨k, _, m, _, Set.inv_mem_inv.2 (subset_tsupport e (left_ne_zero_of_smul n')), ?_⟩, ?_, m⟩
    · rw [← off_eq q]; simp
    · rw [← k, ← idem_off q x.out.val, ← Units.val_mul, mul_inv_cancel_left]
  rw [← shift (fun g => term X S Φ la a y g • e (g⁻¹ * x.out) • f x.out) _ x.out]; swap
  · intro u m g; rw [term_inv X lev un hU inv a y u m, ← he.inv _ (inv_mem m) 1 (one_mem _) (g⁻¹ * _)]; simp [mul_assoc]
  trans ∑ᶠ g : GA K N ⧸ U.map (part Sᶜ), term X S (fun m => e g.out⁻¹ * Φ (g.out⁻¹.val * m)) (fun x => la (x * t)) a y x.out • f x.out
  · refine finsum_congr fun g => ?_
    rw [_root_.mul_inv_rev, inv_mul_cancel_right, smul_smul]; congr 1
    by_cases n : e g.out⁻¹ = 0
    · simp [term, n]
    rw [← mul_one a, term_mul X lev (map_one _) (o _ n)]
    simp only [term, one_div, apply_mul_det_eq_of_isConv un he n, mul_one, Units.val_one]; split_ifs <;> ring
  unfold term; split_ifs; swap; simp
  exact (((smulAddHom R W).flip (f x.out) |>.comp (.mulLeft _)).map_finsum (F'.subset fun _ => left_ne_zero_of_mul)).symm

theorem zker_eq_zker_of_level_indicator (le : S ⊆ S') (hU : IsLevelSubgroup p U) (inv : ∀ u ∈ U, ∀ m, Φ (u.val * m) = Φ m) (hf : f ∈ coef S U π)
    (h : ∀ m : Mat K N N, idem S • m = idem S • 1 → Φ (idem Sᶜ • m) = if ∃ u ∈ U, idem S' • m = idem S' • u.val then Φ' (idem S'ᶜ • m) else 0) :
    X.zetaKernel S' U Φ' la f = X.zetaKernel S U Φ la f := by
  ext ⟨a, y⟩
  have dn {m m' : Mat K N N} (e : idem S' • m = idem S' • m') : idem S • m = idem S • m' := by
    rw [← Set.inter_eq_left.2 le, ← idem_mul, mul_smul, e, mul_smul]
  have tr (S : Set (Pl K)) (x u : GA K N) : idem S • (x⁻¹.val * y * a.val) = idem S • u.val ↔ idem S • (x * u).val = idem S • (y * a.val) := by
    rw [mul_assoc, ← mul_smul_comm, Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, eq_comm, Units.val_mul]
  have h (x : GA K N) (k : idem S • x.val = idem S • (y * a.val)) := h _ ((tr S x 1).2 (by rwa [mul_one]))
  have ou := out_eq (U := U) (S := S) (f := fun x => term X S Φ la a y x • f x) fun u m x => by rw [term_inv X lev un hU inv a y u m, hf.2.1 u m]
  rw [zetaKernel_eq_finsum, zetaKernel_eq_finsum]
  trans ∑ᶠ x ∈ (fun x : GA K N ⧸ U.map (part S'ᶜ) => (x.out : GA K N ⧸ U.map (part Sᶜ))) '' {x | idem S' • x.out.val = idem S' • (y * a.val)},
    term X S Φ la a y x.out • f x.out
  · rw [finsum_mem_image]
    · refine finsum_congr fun x => ?_
      rw [ou, finsum_eq_if]; split_ifs with k
      · have k : idem S' • x.out.val = _ := k
        rw [term, term, if_pos k, if_pos (dn k), h _ (dn k), if_pos ⟨1, one_mem _, (tr _ _ 1).2 (by rwa [mul_one])⟩]
      · rw [term, if_neg (by exact k), zero_smul]
    · intro x k x' k' e
      obtain ⟨u, m, e⟩ := QuotientGroup.eq.1 e
      rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' x']
      exact QuotientGroup.eq.2 ⟨_, e ▸ hU.part Sᶜ u m, off_eq (by simp [part_eq_iff.2 (Eq.trans k (Eq.symm k'))])⟩
  rw [finsum_mem_def, Set.indicator_eq_self.2]
  intro x n
  obtain ⟨k, n⟩ := ite_ne_right_iff.1 (left_ne_zero_of_smul n)
  rw [h _ k] at n
  obtain ⟨u, m, e⟩ := (ite_ne_right_iff.1 (right_ne_zero_of_mul n)).1
  obtain ⟨⟨_, w, mw, rfl⟩, q⟩ := QuotientGroup.mk_out_eq_mul (U.map (part S'ᶜ)) (x.out * u)
  have e : idem S' • (x.out * u * part S'ᶜ w).val = _ := (idem_off (part_off w) _).trans ((tr _ _ _).1 e)
  refine ⟨(x.out * u : GA K N), by rwa [← q] at e, ?_⟩
  dsimp only; rw [q, mul_assoc, QuotientGroup.mk_mul_of_mem, QuotientGroup.out_eq']
  exact ⟨_, mul_mem m (hU.part S'ᶜ w mw), off_eq (by simpa [mul_assoc] using part_eq_iff.2 ((dn e).trans k.symm))⟩

omit un in
open ArtinSoluble.Z.K.Ad in
theorem std_level {v} (hv : v ∉ S) (m : Mat K N N) (h : idem S • m = idem S • 1) :
    (if val v (idem Sᶜ • m).det = 1 then stdTest (idem Sᶜ • m) else 0 : R) =
      if ∃ u ∈ cong p K N, idem (insert v S) • m = idem (insert v S) • u.val then stdTest (idem (insert v S)ᶜ • m) else 0 := by
  have vi (T : Set (Pl K)) w : val w (idem T) = if w ∈ T then 1 else 0 := by rw [val_eq, ev_idem]; split_ifs <;> simp
  have int (T : Set (Pl K)) : (∀ i j, (idem T • m) i j ∈ integralFiniteAdeles₈ K) ↔ ∀ i j, ∀ w ∈ T, val w (m i j) ≤ 1 :=
    forall₂_congr fun i j => forall_congr' fun w => by by_cases q : w ∈ T <;> simp [vi, q]
  have dt {w} {a b : Mat K N N} (e : a.map (ev w) = b.map (ev w)) : val w a.det = val w b.det ∧ ∀ i j, val w (a i j) = val w (b i j) :=
    ⟨by simp only [val_eq, RingHom.map_det, RingHom.mapMatrix_apply, e], fun i j => congrArg Valued.v (congrFun₂ e i j)⟩
  suffices (∃ u ∈ cong p K N, idem (insert v S) • m = idem (insert v S) • u.val) ↔ val v m.det = 1 ∧ ∀ i j, val v (m i j) ≤ 1 by
    simp only [stdTest, ← ite_and, this, int, det_smul, map_mul, map_pow, vi, if_pos (Set.mem_compl hv), one_pow, one_mul]
    exact if_congr (by grind) rfl rfl
  constructor
  · rintro ⟨u, mu, e⟩
    obtain ⟨a, b⟩ := dt (w := v) (a := m) (b := u.val) (by simpa [map_idem_smul] using congrArg (Matrix.map · (ev v)) e)
    exact ⟨a.trans (isSUnit_det S mu v hv), fun i j => (b i j).trans_le (entry_mem_integers_of_mem_cong mu i j v)⟩
  rintro ⟨a, b⟩
  obtain ⟨n, hn⟩ : ∃ n : Mat K N N, ∀ w, n.map (ev w) = (if w = v then m else 1).map (ev w) :=
    ⟨idem {v} • m + idem {v}ᶜ • 1, fun w => by by_cases q : w = v <;> simp [Matrix.map_add, map_idem_smul, q]⟩
  have one w : val w n.det = 1 := by rw [(dt (hn w)).1]; split_ifs with q <;> simp [q, a]
  obtain ⟨n, rfl⟩ : ∃ k : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ K), (integralFiniteAdeles₈ K).subtype.mapMatrix k = n := ⟨.of fun i j => ⟨n i j, fun w => by
    rw [(dt (hn w)).2]; split_ifs with q; exacts [q ▸ b i j, entry_mem_integers_of_mem_cong (one_mem (cong p K N)) i j w]⟩, rfl⟩
  rw [← RingHom.map_det] at one
  obtain ⟨r, hr⟩ := ((IsDedekindDomain.FiniteAdeleRing.isUnit_iff (a := n.det.1)).2
    ⟨fun w e => one_ne_zero ((one w).symm.trans ((congrArg Valued.v e).trans (map_zero _))), .of_forall one⟩).exists_right_inv
  obtain ⟨n, rfl⟩ := (isUnit_iff_isUnit_det n).2 (.of_mul_eq_one ⟨r, fun w => by
    have := congrArg (val w) hr; rw [map_mul, map_one] at this; rw [← this]; exact le_mul_of_one_le_left' (one w).ge⟩ (Subtype.ext hr))
  refine ⟨part {v} (GeneralLinearGroup.map (integralFiniteAdeles₈ K).subtype n), part_mem_cong_of_tame (by simpa using fun m => hv (lev.wild m))
    (mem_cong_one.2 ⟨fun i j => (n.val i j).2, fun i j => (n⁻¹.val i j).2⟩), mat_ext fun w => ?_⟩
  simp only [map_idem_smul, map_part, Set.mem_singleton_iff]; split_ifs with x y
  · exact ((hn w).trans (by rw [if_pos y])).symm
  · simpa [map_idem_smul, x.resolve_left y] using congrArg (Matrix.map · (ev w)) h
  · rfl

end ArtinAllFields.Cx.Cv
