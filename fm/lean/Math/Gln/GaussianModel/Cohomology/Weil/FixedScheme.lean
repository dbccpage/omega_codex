import Gln.GaussianModel.Cohomology.Weil.Frobenius
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

namespace RamanujanBound.Variety.Map.IsFrobenius

open Polynomial (Splits)

variable {k : Type} [Field k] {X : Variety k} {q : ℕ} {Φ : Map X X} (h : Φ.IsFrobenius q) (sp : Splits (.X ^ q - .X : Polynomial k))
  {x : X.Point} {g : X.G} {a b : X.A}
include h sp

theorem exists_generator (hx : x ∈ Φ.fixed) (hg : g ∈ x.cone) :
    ∃ b ∈ X.deg g, b ∉ x.ideal ∧ ∀ a ∈ X.deg g, ∃ c : k, ∃ u ∉ x.ideal, u * (a - c • b) ∈ Φ.fixIdeal := by
  obtain ⟨b, ⟨hb, eb⟩, nb⟩ : ∃ b, (b ∈ X.deg g ∧ Φ.ring b = b ^ q) ∧ b ∉ x.ideal := by
    by_contra! H
    obtain ⟨a, m, n⟩ := hg
    exact n ((Submodule.span_le (p := x.ideal.restrictScalars k)).2 H (h.le_span g m))
  refine ⟨b, hb, nb, fun a ha => Submodule.span_induction ?_ ⟨0, 1, x.ideal.one_notMem, by simp⟩ ?_ ?_ (h.le_span g ha)⟩
  · rintro a ⟨ha, ea⟩
    have m : a * Φ.ring b - b * Φ.ring a ∈ Φ.fixIdeal := Ideal.subset_span ⟨g, a, ha, b, hb, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : X.A →ₐ[k] x.ideal.ResidueField, ∀ a, v a = 0 ↔ a ∈ x.ideal := ⟨x.coords.eval, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
    have b0 := (hv b).not.2 nb
    have root : (v a / v b) ^ q = v a / v b := by
      have := (hv _).2 (hx m)
      rw [div_pow, div_eq_div_iff (pow_ne_zero _ b0) b0]
      simp only [ea, eb, map_sub, map_mul, map_pow] at this
      linear_combination -this
    obtain ⟨c, e⟩ := sp.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero k h.one_lt) (i := algebraMap k _) (x := v a / v b) (by simp [root])
    have hc : c ^ q = c := (algebraMap k x.ideal.ResidueField).injective (by rwa [map_pow, e])
    have pow := h.add_pow (a - c • b) (c • b)
    rw [sub_add_cancel, smul_pow, hc, ← mul_pow_sub_one h.primePow.ne_zero (a - c • b)] at pow
    refine ⟨c, b ^ q - b * (a - c • b) ^ (q - 1), fun m => nb (x.isPrime.mem_of_pow_mem q ((Submodule.sub_mem_iff_left _ ?_).1 m)), ?_⟩
    · refine Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ((hv _).1 ?_) _ (Nat.sub_pos_of_lt h.one_lt))
      rw [map_sub, map_smul, Algebra.smul_def, e, div_mul_cancel₀ _ b0, sub_self]
    · convert m using 1
      simp only [ea, eb, pow, Algebra.smul_def]; ring
  · rintro a a' - - ⟨c, u, n, m⟩ ⟨c', u', n', m'⟩
    refine ⟨c + c', _, x.isPrime.mul_notMem n n', ?_⟩
    convert add_mem (Ideal.mul_mem_left _ u' m) (Ideal.mul_mem_left _ u m') using 1
    rw [add_smul]; ring
  · rintro t a - ⟨c, u, n, m⟩
    exact ⟨t * c, u, n, by simpa only [mul_smul, ← smul_sub, mul_smul_comm] using Submodule.smul_of_tower_mem _ t m⟩

theorem exists_mul_mem_of_cone (hx : x ∈ Φ.fixed) (hg : g ∈ x.cone) (ha : a ∈ X.deg g) (m : a ∈ x.ideal) : ∃ u ∉ x.ideal, u * a ∈ Φ.fixIdeal := by
  obtain ⟨b, -, nb, H⟩ := h.exists_generator sp hx hg
  obtain ⟨c, u, n, e⟩ := H a ha
  obtain rfl : c = 0 := by_contra fun c0 => nb <| ((x.ideal.restrictScalars k).smul_mem_iff c0).1 <|
    (Submodule.sub_mem_iff_right x.ideal m).1 ((x.isPrime.mem_or_mem (hx e)).resolve_left n)
  exact ⟨u, n, by simpa using e⟩

variable [X.Projective]

theorem exists_mul_mem (hx : x ∈ Φ.fixed) (ha : a ∈ X.deg g) (m : a ∈ x.ideal) : ∃ u ∉ x.ideal, u * a ∈ Φ.fixIdeal := by
  obtain ⟨l, ⟨b, hb, nb⟩, c⟩ := x.exists_add_mem_cone g
  obtain ⟨u, n, e⟩ := h.exists_mul_mem_of_cone sp hx c (X.mul_mem ha hb) (Ideal.mul_mem_right _ _ m)
  exact ⟨_, x.isPrime.mul_notMem n nb, by rwa [mul_right_comm, mul_assoc]⟩

theorem isMax (hx : x ∈ Φ.fixed) : IsMax x := fun _ l => le_of_forms fun s m =>
  let ⟨_, n, e⟩ := h.exists_mul_mem sp (mem_zeros_of_le hx l) s.mem m; (x.isPrime.mem_or_mem (hx e)).resolve_left (n <| l ·)

theorem finite_fixed : Φ.fixed.Finite := (finite_minimal (isClosed_zeros Φ.fixIdeal)).subset fun _ m => ⟨m, fun _ m l => h.isMax sp m l⟩

theorem euler_point (hx : x ∈ Φ.fixed) (g : X.G) : (X.O.quot x.ideal).euler g = 1 := by
  obtain ⟨e, he, -⟩ := X.exists_polarises_generated
  obtain ⟨n, good, gen⟩ := ((he.eventually_good (X.O.quot x.ideal) 0).and (he.ample.eventually_generated 0)).exists
  obtain ⟨b, hb, nb, H⟩ := h.exists_generator sp hx (gen x)
  refine (Coherent.fwdDiff_euler_const (M := X.O.quot x.ideal) .of_finite [] (fun y m => ?_) g (0 + n • e)).trans (good.euler.trans ?_)
  · exact (Point.dim_eq_zero.2 (h.isMax sp (mem_zeros_of_le hx (supp_quot_ring.le m)))).le
  refine Nat.cast_eq_one.2 (finrank_eq_one ⟨_, b, hb, rfl⟩ (fun e => nb (Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val e))) ?_)
  rintro ⟨_, a, ha, rfl⟩
  exact (H a ha).imp fun c ⟨u, n, e⟩ => Subtype.ext (Ideal.Quotient.eq.2 ((x.isPrime.mem_or_mem (hx e)).resolve_left n)).symm

theorem euler_fixed (g : X.G) : (X.O.quot Φ.fixIdeal).euler g = Φ.fixed.ncard := by
  have := (h.finite_fixed sp).fintype
  let u : X.O.quot Φ.fixIdeal ⟶ .pi fun x : Φ.fixed => X.O.quot x.1.ideal := Mod.piLift fun x => Mod.quotMap (CategoryTheory.CategoryStruct.id X.O) _ _ x.2
  rw [Mod.euler_congr u (.mk (Mod.injOn_of_deg u ?_) (surjOn_iff.2 fun x _ f => ?_)), Mod.euler_pi fun _ => .of_finite]
  · simp only [fun x : Φ.fixed => h.euler_point sp x.2]
    simp
  · rintro x - l _ ⟨a, ha, rfl⟩ e
    suffices ∃ u ∉ x.ideal, u * a ∈ Φ.fixIdeal from this.imp fun _ => And.imp_right Ideal.Quotient.eq_zero_iff_mem.2
    by_cases hx : x ∈ Φ.fixed
    · exact h.exists_mul_mem sp hx ha (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun e ⟨x, hx⟩))
    · exact (Set.not_subset.1 hx).imp fun _ m => ⟨m.2, Ideal.mul_mem_right _ _ m.1⟩
  classical
  obtain ⟨s, m, n⟩ := Set.not_subset.1 fun l : ({y | y.1 ≠ x} : Finset Φ.fixed).inf (·.1.ideal) ≤ x.ideal =>
    let ⟨y, n, l⟩ := x.isPrime.inf_le'.1 l; (Finset.mem_filter.1 n).2 ((h.isMax sp y.2).eq_of_le l)
  obtain ⟨a, e⟩ : ∃ a : X.A, ∀ y : Φ.fixed, y.1 = x → Submodule.Quotient.mk a = f y := by
    by_cases hx : x ∈ Φ.fixed
    · exact (Submodule.Quotient.mk_surjective _ (f ⟨x, hx⟩)).imp fun a e => by rintro y rfl; exact e
    · exact ⟨0, fun y e => (hx (e ▸ y.2)).elim⟩
  refine ⟨s, n, Submodule.Quotient.mk (s * a), funext fun y => ?_⟩
  by_cases c : y.1 = x
  · exact congrArg (s • ·) (e y c)
  · obtain ⟨b, e⟩ := Submodule.Quotient.mk_surjective _ (f y)
    replace m : s ∈ y.1.ideal := Submodule.mem_finsetInf.1 m y (by simpa)
    exact ((Submodule.Quotient.eq _).2 (sub_mem (Ideal.mul_mem_right a _ m) (Ideal.mul_mem_right b _ m))).trans (congrArg (s • ·) e)

end Map.IsFrobenius

variable {F : Type} [Field F] [Fintype F] (X₀ : Variety F) (k : Type) [Field k] [Algebra F k]

variable (F) in
theorem splits_card : Polynomial.Splits (.X ^ Fintype.card F - .X : Polynomial k) := by
  simpa using (Polynomial.splits_iff_card_roots (f := (.X ^ Fintype.card F - .X : Polynomial F)).2 (by
    rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]; rfl)).map (algebraMap F k)

variable {X₀ k} in
@[elab_as_elim] private theorem extend_induction {g : X₀.G} {P : (X₀.extend k).A → Prop} {a} (h : a ∈ (X₀.extend k).deg g)
    (mem : ∀ (c : k), ∀ a ∈ X₀.deg g, P (c • (X₀.extendMap k).ring a)) (add : ∀ a b, P a → P b → P (a + b)) : P a :=
  Submodule.closure_induction (p := fun a _ => P a) (by have := mem 0 0 (zero_mem _); rwa [zero_smul] at this) (fun a b _ _ => add a b)
    (by rintro c _ ⟨a, m, rfl⟩; exact mem c a m) ((Submodule.baseChange_eq_span ..).le h)

theorem fixed_frob : (X₀.frob k).fixed = (X₀.extendMap k).pt ⁻¹' X₀.qPowerFrobenius.fixed := by
  ext y
  rw [Map.mem_fixed, Set.mem_preimage, Map.fixed, mem_zeros, Map.le_pt, Ideal.map_le_iff_le_comap]
  refine ⟨fun H => Ideal.span_le.2 ?_, fun H g a ha b hb => ?_⟩
  · rintro _ ⟨g, a, ha, b, hb, rfl⟩
    simpa [-extendMap_ring, frob_extendMap] using H _ _ ((X₀.extendMap k).map_mem ha) _ ((X₀.extendMap k).map_mem hb)
  refine extend_induction ha (fun c a ha => extend_induction hb (fun d b hb => ?_) fun _ _ m n => ?_) fun _ _ m n => ?_
  rotate_left
  · convert y.ideal.mul_mem_left (algebraMap k _ (c * d)) (Ideal.mem_comap.1 (H (Ideal.subset_span ⟨g, a, ha, b, hb, rfl⟩))) using 1
    simp [-extendMap_ring, Algebra.smul_def, frob_extendMap, (isFrobenius_frob k X₀).linear.commutes]; ring
  all_goals convert add_mem m n using 1; rw [map_add]; ring

theorem bijOn_fixed_frob [X₀.Projective] : Set.BijOn (X₀.extendMap k).pt (X₀.frob k).fixed X₀.qPowerFrobenius.fixed := by
  rw [fixed_frob]
  suffices ∀ y z, (X₀.extendMap k).pt y ∈ X₀.qPowerFrobenius.fixed → (X₀.extendMap k).pt y = (X₀.extendMap k).pt z → y ≤ z from
    ⟨fun _ => id, fun y m z n e => (this y z m e).antisymm (this z y n e.symm), (Set.image_preimage_eq _ (X₀.pt_extend_surjective k)).ge⟩
  refine fun y z hy e => le_of_forms fun s m => ?_
  obtain ⟨l, ⟨t, ht, nt⟩, c⟩ := ((X₀.extendMap k).pt y).exists_add_mem_cone s.deg
  obtain ⟨b, hb, nb, H⟩ := X₀.isFrobenius_qPowerFrobenius.exists_generator (splits_card F F) hy c
  obtain ⟨c, hc⟩ : ∃ c : k, s.val * (X₀.extendMap k).ring t - c • (X₀.extendMap k).ring b ∈ ((X₀.extendMap k).pt y).ideal.map (X₀.extendMap k).ring := by
    refine extend_induction ((X₀.extend k).mul_mem s.mem ((X₀.extendMap k).map_mem ht) rfl) (fun c a ha => ?_)
      fun _ _ ⟨c, m⟩ ⟨d, n⟩ => ⟨c + d, by rw [add_smul, add_sub_add_comm]; exact add_mem m n⟩
    obtain ⟨d, u, n, e⟩ := H a ha
    refine ⟨c * algebraMap F k d, ?_⟩
    convert Submodule.smul_of_tower_mem _ c (Ideal.mem_map_of_mem (X₀.extendMap k).ring ((Ideal.IsPrime.mem_or_mem inferInstance (hy e)).resolve_left n)) using 1
    simp only [Algebra.smul_def, map_sub, map_mul, Map.Linear.commutes]; ring
  obtain rfl : c = 0 := by_contra fun c0 => nb <| (Map.mem_pt _ hb).2 <| ((y.ideal.restrictScalars k).smul_mem_iff c0).1 <|
    (Submodule.sub_mem_iff_right y.ideal (Ideal.mul_mem_right _ _ m)).1 ((Map.le_pt _).1 le_rfl hc)
  rw [zero_smul, sub_zero, e] at hc
  exact (z.isPrime.mem_or_mem ((Map.le_pt _).1 le_rfl hc)).resolve_right fun m => nt (e ▸ (Map.mem_pt _ ht).2 m)

end RamanujanBound.Variety
