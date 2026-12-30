import Gln.ArtinConjecture.AllFields.EveryField.Operators.FourierTransform.GoodSets
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.FourierTransform₂
open Filter Topology Function Tm
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsTest)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem ev_ext)
open ArtinSoluble.L.Op (away)
variable {K C : Type} [Field K] [NumberField K] [Field C] [CharZero C] {p j a b N n m : ℕ} [hp : Fact p.Prime] [hj : Fact j.Prime] {T T' : Set (Pl K)} {r : ℚ}
variable {e : AddChar ℚ C} {Y : Set (Mat K (a + b) (a + b))} [NeZero a] [NeZero b]

variable (K C a b) in
theorem exists_split (cop : ¬ p ∣ j) (n0 : n ≠ 0) : ∃ (I : Type) (S : Finset I) (w : I → Mx K a b) (c : C), ∀ F : Mx K a b → Mx K a b → C,
    (∀ z ∈ ball (wild (p * j) K)ᶜ n, Periodic F z) → (∀ w x, F w x ≠ 0 → w ∈ ball (wild (p * j) K)ᶜ (n : ℚ)⁻¹) → (∀ w, IsSchwartzOfLevel j (dirs K a b) n (F w)) →
    HasCosetSum (ball (wild p K)ᶜ n) (fun w => F w w) (∑ i ∈ S, c * int j (dirs K a b) (F (w i))) := by
  have r0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n0
  obtain ⟨L, hL, le⟩ := exists_lattice (K := K) (a := a) (b := b) (p * j) (inv_ne_zero r0)
  let H : AddSubgroup (Mx K a b) := ball (wild (p * j) K)ᶜ n
  have fin := ArtinSoluble.L.Op.Tm.finite_image (m := p * j) (φ := QuotientAddGroup.mk (s := H)) hL (lattice_lt K a b n0).full fun w m x => by
    have m : w ∈ H := (away_eq _ n0).le m
    simpa
  refine ⟨_, fin.toFinset, Quotient.out, md j C n ^ Fintype.card (Dir K a b), fun F per bd s => ?_⟩
  have := HasCosetSum.sum fin.toFinset fun y => (HasCosetSum.one (H := H) (m := (1 : C)) (f := fun x => if x - y.out ∈ H then 1 else 0) y.out fun _ => ⟨(if_pos ·), (if_neg ·)⟩).mul
    ((s y.out).cs r0 (fun _ => ball_O r0) fun _ => (s _).per') (chineseRemainder_ball n0 compl_wild_mul_subset_right)
  simp only [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq] at this
  rw [ball_split cop]
  convert this using 2 with w
  split_ifs with m
  · obtain ⟨z, e⟩ := QuotientAddGroup.mk_out_eq_mul H w
    rw [e, per _ z.2]
  · exact by_contra fun z => m (fin.mem_toFinset.2 ⟨w, le _ (bd _ _ z), rfl⟩)

theorem tri_shift {B : Type} [CommRing B] (l) (w z : Mx B a b) : tri l (w + z) = tri l w + tri 0 z := by rw [tri_add, add_zero]

theorem map_cosetSum {G M : Type} [AddCommGroup G] [AddCommGroup M] (φ : M →+ C) (i : Injective φ) (Δ : Set G) (f) : φ (cosetSum Δ f) = cosetSum Δ fun x => φ (f x) :=
  φ.map_finsum_of_injective i _

theorem Lev.isSchwartzOfLevel_indicator (h : Lev p j n Y) (l) : IsSchwartzOfLevel j (dirs K _ _) n fun x => if qt p j l x ∈ Y then (1 : C) else 0 :=
  isSchwartzOfLevel_of_periodic_of_bounded (Nat.cast_ne_zero.2 h.ne) (fun _ m _ => by simp only [h.pJ m]) fun _ z => h.bJ (ite_ne_right_iff.1 z).1

theorem Lev.int_den (h : Lev p j n Y) (l A D) : (int j (dirs K a b) fun x => den C p j Y l (tri (A, D) x)) =
    nd C j A ^ a * nd C j D ^ b * int j (dirs K a b) fun x => if qt p j l (tri (A⁻¹, D⁻¹) x) ∈ Y then (1 : C) else 0 := by
  have d (x : Mx K a b) : nd C j (tri (A, D) x) = nd C j A * nd C j D := by simp only [detModulus_eq_modulus_norm, det_tri, map_mul]
  by_cases z : nd C j A = 0 ∨ nd C j D = 0
  · rcases z with z | z <;> simp [den, d, z, int_zero, NeZero.ne a, NeZero.ne b]
  obtain ⟨A0, D0⟩ := not_or.1 z
  have uA : IsUnit A.det := Ne.isUnit (mt detModulus_eq_zero_iff.2 A0)
  have uD : IsUnit D.det := Ne.isUnit (mt detModulus_eq_zero_iff.2 D0)
  have iv {N} {A : SquareMatrix₁₃ N K} (u : IsUnit A.det) : nd C j A⁻¹ = (nd C j A)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul, A.nonsing_inv_mul u, map_one])
  have ng : nd C j (-A⁻¹) = (nd C j A)⁻¹ := by
    rw [← iv uA, detModulus_eq_modulus_norm, detModulus_eq_modulus_norm, Matrix.det_neg, show (-1 : K) = algebraMap ℚ K (-1) by simp]
    simp only [map_mul, map_pow, Algebra.norm_algebraMap, modulus_neg₂, map_one, one_pow, one_mul]
  have i (x : Mx K a b) : (tri (A, D) x)⁻¹ = tri (A⁻¹, D⁻¹) (-A⁻¹ * x * D⁻¹) := Matrix.inv_eq_left_inv (by
    simp [tri_mul, A.nonsing_inv_mul uA, D.nonsing_inv_mul uD, Matrix.mul_assoc, Prod.mk_one_one, tri_one])
  have := ((((h.isSchwartzOfLevel_indicator (C := C) l).tri (A⁻¹, D⁻¹)).has.mulMul (mt detModulus_eq_zero_iff.2 (ng.trans_ne (inv_ne_zero A0))) (mt detModulus_eq_zero_iff.2 ((iv uD).trans_ne (inv_ne_zero D0)))).mul
    ((nd C j A * nd C j D) ^ (a + b))).eq
  simp only [mul_ite, mul_one, mul_zero] at this
  simp only [den, i, d]
  rw [this, ng, iv uD, inv_pow, inv_pow, mul_pow, pow_add, pow_add]; field_simp

theorem Big.term (h : Big p j n e Y) (l) : ∀ᶠ m in atTop, ∀ Δ, AddSubgroup.closure Δ = away p (lt K a b n) →
    md j C (dual₁ K).toLinearMap.det ^ (a * b) * (cosetSum Δ fun w => fou p j e Y (tri l w)) = rs j (dirs K a a) m fun A => nd C j A ^ a * e (pr A l.1) *
      rs j (dirs K b b) m fun D => nd C j D ^ b * e (pr D l.2) * tameTerm p n Y (qt p j l.1 A⁻¹, qt p j l.2 D⁻¹) := by
  obtain ⟨I, S, w, c, sp⟩ := exists_split K C a b h.cop h.ne
  have L := sp (fun w x => ft j e (den C p j Y (tri l w)) (tri l x)) (fun z m w => by simp only [tri_shift, h.den_add (ball_tri m)])
    (fun w x z => (exists_ne_zero_of_fourierTransform_ne_zero z).elim fun _ z => of_tri (h.bT (den_ne z))) fun w => (h.isSchwartz_ft' _).tri l
  have R (A D) : (tameTerm p n Y (qt p j l.1 A, qt p j l.2 D) : C) = ∑ i ∈ S, c * int j (dirs K a b) fun x => if qt p j (tri l (w i)) (tri (A, D) x) ∈ Y then (1 : C) else 0 := by
    refine (map_cosetSum (Int.castAddHom C) Int.cast_injective _ _).trans (cs_adele h.ne (fun z m y => ?_) ?_)
    · have := h.per _ le_rfl (tri 0 z) (by simpa [mem_adelicBall, tri, blk, Fin.forall_fin_add] using m)
      rw [tri_smul, smul_zero] at this
      simp only [smul_add, tri_shift, Set.indicator_apply, this, Pi.one_apply]
    simp only [tri_qt_eq_qt_tri h.cop l (A, D), Set.indicator_apply, Pi.one_apply, Int.coe_castAddHom, Int.cast_ite, Int.cast_one, Int.cast_zero]
    exact sp (fun w x => if qt p j (tri l w) (tri (A, D) x) ∈ Y then 1 else 0) (fun z m w => by simp only [tri_shift, h.pT (ball_tri m)])
      (fun w x z => of_tri (h.bT (ite_ne_right_iff.1 z).1)) fun w => (h.isSchwartzOfLevel_indicator _).tri _
  filter_upwards [S.eventually_all.2 fun i _ => (h.sch (tri l (w i))).along h.he l] with m al Δ cl
  simp only [fou, R]
  rw [L.eq (cl.trans (away_eq p h.ne)), Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i hi => (mul_left_comm ..).trans (congrArg (c * ·) (al i hi))).trans ?_
  simp only [← riemannSum_const_mul₂, ← riemannSum_sum₂, h.int_den, Finset.mul_sum]
  exact congrArg _ (funext fun A => congrArg _ (funext fun D => Finset.sum_congr rfl fun i _ => by ring))

variable (n) in
theorem isSch_tameTerm (t : IsTest (dom p j K _) Y) : (IsSch (dom p j K a) fun x y => tameTerm p n Y (x, y)) ∧ ∀ x, IsSch (dom p j K b) fun y => tameTerm p n Y (x, y) := by
  have cp := t.compact.image (f := dg (Af K) a b) ((continuous_id.matrix_submatrix _ _).prodMk (continuous_id.matrix_submatrix _ _))
  have su {l} (h : tameTerm p n Y l ≠ 0) : l ∈ dg _ a b '' Y ∧ l.1 ∈ dom p j K a ∧ l.2 ∈ dom p j K b := by
    obtain ⟨w, m⟩ : ∃ w, tri l w ∈ Y := by_contra fun z => h (finsum_eq_zero_of_forall_eq_zero fun _ => Set.indicator_of_notMem (not_exists.1 z _) _)
    obtain ⟨d, v, nv, d'⟩ := t.sub m
    simp only [det_tri, map_mul, mul_ne_zero_iff] at d d'
    exact ⟨⟨_, m, diagonalBlocks_blockTriangular ..⟩, ⟨fun v m => (d v m).1, v, nv, d'.1⟩, fun v m => (d v m).2, v, nv, d'.2⟩
  have per : ∀ᶠ l in 𝓝 0, Periodic (tameTerm p n Y) l := by
    obtain ⟨V, v, le⟩ := compact_open_separated_add_right t.compact t.isOpen le_rfl
    have c : Continuous fun l : Mat K a a × Mat K b b => tri l 0 := continuous_tri.comp (.prodMk_left 0)
    filter_upwards [c.tendsto' 0 0 tri_zero v, c.neg.tendsto' 0 0 (by simp) v] with l m m' x
    have this (y) : y + tri l 0 ∈ Y ↔ y ∈ Y := ⟨fun h => le ⟨_, h, _, m', by simp⟩, fun h => le ⟨_, h, _, m, rfl⟩⟩
    exact congrArg (cosetSum _) (funext fun w => if_congr (by rw [← this (tri x _), tri_add, add_zero]) rfl rfl)
  refine ⟨?_, fun x => ?_⟩
  · exact ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ((Continuous.tendsto' (f := fun z => (z - x, 0)) (by fun_prop) x 0 (by simp)).eventually per).mono
      fun z h => funext fun y => by simpa using h (x, y),
      .of_support_subset_isCompact (cp.image continuous_fst) fun x h => (ne_iff.1 h).elim fun y h => ⟨_, (su h).1, rfl⟩, fun x h => (ne_iff.1 h).elim fun y h => (su h).2.1⟩
  · exact ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ((Continuous.tendsto' (f := fun z => (0, z - y)) (by fun_prop) y 0 (by simp)).eventually per).mono
      fun z h => by simpa using h (x, y), .of_support_subset_isCompact (cp.image continuous_snd) fun y h => ⟨_, (su h).1, rfl⟩, fun y h => (su h).2.2⟩

end ArtinAllFields.EF.Op.FourierTransform₂
