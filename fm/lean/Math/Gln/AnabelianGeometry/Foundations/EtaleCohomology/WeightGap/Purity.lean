import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.CompositionFactors
import Gln.AnabelianGeometry.Foundations.FieldTheory.Fibration.Main
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Centre
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem ab (g : FractionFieldGaloisGroup A) (x : Ab A) : ∃ y : Ab A, g x = y :=
  ⟨⟨g x, IsIntegral.map_of_comp_eq (RingHom.id A) (g : FractionFieldClosure A →+* FractionFieldClosure A) (RingHom.ext fun a => (galois_apply_algebraMap g a).symm) x.2⟩, rfl⟩
theorem isFrobenius_pow₂ {z : A →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup A} (h : Frb z n g) (m : ℕ) : Frb z (n * m) (g ^ m) := by
  obtain ⟨ph, h1, h2⟩ := h
  refine ⟨ph, h1, ?_⟩
  induction m with
  | zero => intro x y e; simp [Subtype.ext (show y.1 = x.1 from e.symm)]
  | succ m ih =>
    intro x y e
    obtain ⟨x', hx⟩ := ab (g ^ m) x
    rw [h2 x' y (by rw [← hx, ← e, pow_succ']; rfl), ih x x' hx, ← pow_mul, ← pow_add, mul_add, mul_one]
theorem rat_of_frb {z : A →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup A} (h : Frb z n g) : Rat n z := fun a => by
  obtain ⟨ph, h1, h2⟩ := h
  rw [← h1, ← h2 _ (algebraMap A _ a) (galois_apply_algebraMap g a)]
theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₁₂ {R : Type} [Monoid R] {x : R} {q n : ℕ} (h : x ^ q ^ n = x) (m : ℕ) : x ^ q ^ (n * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]
omit [IsDomain A] in
theorem mem_PQ_mul {a : A} {z : A →ₐ[ka] kb} {n : ℕ} (h : z ∈ RationalPointsOfBasicOpen ka kb a n) (m : ℕ) : z ∈ RationalPointsOfBasicOpen ka kb a (n * m) := ⟨h.1, fun x => pow_pow_mul_eq_self_of_pow_pow_eq_self₁₂ (h.2 x) m⟩
theorem deg_mul {g h : FractionFieldGaloisGroup A} {n m : ℕ} (a : Deg ka g n) (b : Deg ka h m) : Deg ka (g * h) (n + m) := fun x hx => by
  rw [AlgEquiv.mul_apply, b x hx, map_pow, a x hx, ← pow_mul, pow_add]
theorem deg0 {g : FractionFieldGaloisGroup A} : Deg ka g 0 ↔ Geo g := by simp [Deg, Geo]
theorem deg_pow {g : FractionFieldGaloisGroup A} {n : ℕ} (a : Deg ka g n) (m : ℕ) : Deg ka (g ^ m) (n * m) := by
  induction m with
  | zero => intro x _; simp
  | succ m ih => rw [pow_succ]; exact deg_mul ih a
theorem deg_geo {g h : FractionFieldGaloisGroup A} {n : ℕ} (a : Deg ka g n) (b : Deg ka h n) : Geo (g⁻¹ * h) := fun x hx => by
  rw [AlgEquiv.mul_apply, b x hx, ← a x hx]; simp
abbrev GeometricElements (A : Type) [CommRing A] [IsDomain A] : Set (FractionFieldGaloisGroup A) := {g | Geo g}
theorem nl_ge : IsConjugationStable (GeometricElements A) := fun g h hh x hx => by
  have := hh (g⁻¹ x) ((g⁻¹ : FractionFieldGaloisGroup A).toMonoidHom.isOfFinOrder hx)
  simp only [AlgEquiv.mul_apply, this]; simp
def GeS (A : Type) [CommRing A] [IsDomain A] : Subgroup (FractionFieldGaloisGroup A) where
  carrier := GeometricElements A
  one_mem' := fun _ _ => rfl
  mul_mem' := fun a b x hx => by rw [AlgEquiv.mul_apply, b x hx, a x hx]
  inv_mem' := fun {g} a x hx => g.injective (by rw [a x hx]; simp)
theorem ct_ge_inv_eq_of_deg_eq (Z : LadicGaloisSystem l A) {g h : FractionFieldGaloisGroup A} {n : ℕ} (a : Deg ka g n) (b : Deg ka h n) : ct (GeometricElements A) Z g⁻¹ = ct (GeometricElements A) Z h⁻¹ := cofixTrace_congr_of_mul_inv_mem (by simpa using deg_geo a b)
theorem q2 (hb : Base ka kb l) : 2 ≤ Nat.card ka := have := hb.1; Finite.one_lt_card
theorem ff (k : Type) [CommRing k] [IsDomain k] [Algebra ka k] [Finite k] (hb : Base ka kb l) :
    ∃ c, 1 ≤ c ∧ Nat.card (k →ₐ[ka] kb) = c ∧ Nat.card k = Nat.card ka ^ c ∧ ∀ n, (∀ x : k, x ^ Nat.card ka ^ n = x) ↔ c ∣ n := by
  obtain ⟨_, _, -⟩ := hb
  have : IsAlgClosed kb := IsAlgClosure.isAlgClosed ka
  let _ := (Finite.isField_of_domain k).toField
  have := Fintype.ofFinite ka
  refine ⟨Module.finrank ka k, Module.finrank_pos, by rw [Nat.card_eq_fintype_card]; exact AlgHom.card ka k kb, Module.natCard_eq_pow_finrank, fun n => ?_⟩
  rw [← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one, AlgHom.ext_iff]
  simp [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
theorem fin_alg (hb : Base ka kb l) [Algebra.FiniteType ka A] [Algebra.IsAlgebraic ka A] : Finite A := by
  have := hb.1
  have : Module.Finite ka A := Algebra.IsIntegral.finite
  exact Module.finite_of_finite ka
omit [IsDomain A] in
theorem fin_range (hb : Base ka kb l) [Algebra.FiniteType ka A] (z : A →ₐ[ka] kb) : Finite z.range := by
  have := hb.2.1
  have := Algebra.FiniteType.of_surjective z.rangeRestrict z.rangeRestrict_surjective
  have : Algebra.IsAlgebraic ka z.range := Algebra.IsAlgebraic.of_injective z.range.val Subtype.val_injective
  exact fin_alg hb
omit [IsDomain A] in
theorem rat_ex (hb : Base ka kb l) [Algebra.FiniteType ka A] (z : A →ₐ[ka] kb) : ∃ n, 1 ≤ n ∧ Rat n z := by
  have := fin_range hb z
  obtain ⟨c, h1, -, -, h2⟩ := ff z.range hb
  exact ⟨c, h1, fun a => congrArg Subtype.val ((h2 c).2 dvd_rfl ⟨z a, a, rfl⟩)⟩
theorem pt_ex (hb : Base ka kb l) [Algebra.FiniteType ka A] {a : A} (ha : a ≠ 0) : ∃ n, 1 ≤ n ∧ ∃ z, z ∈ RationalPointsOfBasicOpen ka kb a n := by
  have := hb.2.1
  have : IsAlgClosed kb := IsAlgClosure.isAlgClosed ka
  obtain ⟨z, -, h, -⟩ := SpecializationCoordinateChart.pt (ka := ka) (kb := kb) (D := A) ⊥ a ha
  obtain ⟨n, h1, h2⟩ := rat_ex hb z
  exact ⟨n, h1, z, h, h2⟩
theorem Ker.unr {X Y : LadicGaloisSystem l A} {a : A} (h : Ker X Y) (hu : X.Unr kb ka a) : Y.Unr kb ka a := fun z hz g hg => M_one.2 (h g (M_one.1 (hu z hz g hg)))
theorem unr_dvd {X : LadicGaloisSystem l A} {a a' : A} (hu : X.Unr kb ka a) (h : a ∣ a') : X.Unr kb ka a' := fun z hz => hu z fun e => hz (eq_zero_of_zero_dvd (e ▸ map_dvd z h))
theorem unramified_tensor₅ {X Y : LadicGaloisSystem l A} {a : A} (h : X.Unr kb ka a) (h' : Y.Unr kb ka a) : (tensorSystem X Y).Unr kb ka a := fun z hz g hg =>
  M_one.2 (by rw [M_ten_eq_kr, M_one.1 (h z hz g hg), M_one.1 (h' z hz g hg)]; exact finKronecker_one₄)
theorem unr_one (a : A) : (LocalSystemEquidistribution.one l A).Unr kb ka a := fun _ _ _ _ => rfl
variable (ka kb) in
def IsPureOfModulus (X : LadicGaloisSystem l A) (a : A) (io : PadicAlgCl l →+* ℂ) (s : ℝ) : Prop := ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → ∀ x ∈ rt X g⁻¹, ‖io x‖ = s ^ n
variable {io : PadicAlgCl l →+* ℂ} {s s' : ℝ} {a a' : A} {X Y : LadicGaloisSystem l A}
theorem IsPureOfModulus.le (h : IsPureOfModulus ka kb X a io s) (e : ∀ g, rt Y g ≤ rt X g) : IsPureOfModulus ka kb Y a io s := fun n hn z hz g hg x hx => h n hn z hz g hg x (Multiset.mem_of_le (e _) hx)
theorem IsPureOfModulus.dvd (h : IsPureOfModulus ka kb X a io s) (e : a ∣ a') : IsPureOfModulus ka kb X a' io s := fun n hn z hz => h n hn z fun e' => hz (eq_zero_of_zero_dvd (e' ▸ map_dvd z e))
theorem IsPureOfModulus.pure_tensor (h : IsPureOfModulus ka kb X a io s) (h' : IsPureOfModulus ka kb Y a io s') : IsPureOfModulus ka kb (tensorSystem X Y) a io (s * s') := fun n hn z hz g hg x hx => by
  rw [eigenvalues_tensorSystem, mem_pairwiseMul] at hx
  obtain ⟨x, hx, y, hy, rfl⟩ := hx
  rw [map_mul, norm_mul, h n hn z hz g hg x hx, h' n hn z hz g hg y hy, mul_pow]
theorem IsPureOfModulus.dual (h : IsPureOfModulus ka kb X a io s) : IsPureOfModulus ka kb (dual X) a io s⁻¹ := fun n hn z hz g hg x hx => by
  rw [system_eigenvalues_dual, system_eigenvalues_inv, Multiset.mem_map] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  rw [map_inv₀, norm_inv, h n hn z hz g hg x hx, inv_pow]
theorem isPureOfModulus_one : IsPureOfModulus ka kb (LocalSystemEquidistribution.one l A) a io 1 := fun n hn z hz g hg x hx => by
  rw [rt_one_eq_singleton, Multiset.mem_singleton] at hx; simp [hx]
theorem IsPureOfModulus.ev (h : IsPureOfModulus ka kb X a io s) {n : ℕ} (hn : 1 ≤ n) {z : A →ₐ[ka] kb} (hz : z a ≠ 0) : ∀ x ∈ X.ev n z, ‖io x‖ = s ^ n := by
  unfold LadicGaloisSystem.ev; split_ifs with e
  exacts [h n hn z hz _ e.choose_spec, by simp]
theorem ev_card (X : LadicGaloisSystem l A) (n : ℕ) (z : A →ₐ[ka] kb) : (X.ev n z).card ≤ X.d := by
  unfold LadicGaloisSystem.ev; split_ifs with e
  exacts [(card_system_eigenvalues X _).le, by simp]
theorem ev_ne (X : LadicGaloisSystem l A) (n : ℕ) (z : A →ₐ[ka] kb) : 0 ∉ X.ev n z := by
  unfold LadicGaloisSystem.ev; split_ifs with e
  exacts [zero_notMem_system_eigenvalues X _, by simp]
theorem tr_le {n : ℕ} {z : A →ₐ[ka] kb} {t : ℝ} (ht : 0 ≤ t) (h : ∀ x ∈ X.ev n z, ‖io x‖ ≤ t) : ‖io (X.tr n z)‖ ≤ X.d * t := by
  have := ps_le (B := (X.ev n z).map io) (ρ := t) (by simpa using h) 1
  rw [ps_map, ps_one, Multiset.card_map, pow_one] at this
  exact this.trans (by gcongr; exact ev_card _ _ _)
theorem IsPureOfModulus.pure (hb : Base ka kb l) (hs : 0 < s) (h : IsPureOfModulus ka kb X a io s) : ∃ w, X.Pure kb ka a io w := by
  have : (1 : ℝ) < Nat.card ka := by exact_mod_cast q2 hb
  refine ⟨Real.logb (Nat.card ka) (s ^ 2), fun n hn z hz x hx => ?_⟩
  rw [h.ev hn hz x hx, Real.rpow_mul_natCast (by positivity), Real.rpow_logb (by positivity) this.ne' (by positivity)]; ring
section
variable (hP : Pts) (hb : Base ka kb l) (hN : Nice ka A a)
include hP hb hN
theorem exists_frb_of_mem_PQ {n : ℕ} {z : A →ₐ[ka] kb} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) : ∃ g, Frb z n g := ((hP ka kb l A hb hN.2.1).2.2 a n hN z hz).1
theorem deg_of_frb {n : ℕ} {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {g} (h : Frb z n g) : Deg ka g n :=
  (((hP ka kb l A hb hN.2.1).2.2 a n hN z ⟨hz, rat_of_frb h⟩).2 g _ h (unr_one a)).1
theorem ev_eq (hu : X.Unr kb ka a) {n : ℕ} {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {g} (h : Frb z n g) : X.ev n z = rt X g⁻¹ :=
  (((hP ka kb l A hb hN.2.1).2.2 a n hN z ⟨hz, rat_of_frb h⟩).2 g _ h hu).2
theorem tr_eq (hu : X.Unr kb ka a) {n : ℕ} {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {g} (h : Frb z n g) : X.tr n z = (M X g⁻¹).trace := by
  rw [LadicGaloisSystem.tr, ev_eq hP hb hN hu hz h, ← ps_one, powerSum_eigenvalues_eq_trace_pow, pow_one]
theorem ev_pow (hu : X.Unr kb ka a) {n : ℕ} {z : A →ₐ[ka] kb} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) (m : ℕ) : X.ev (n * m) z = (X.ev n z).map (· ^ m) := by
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN hz
  rw [ev_eq hP hb hN hu hz.1 hg, ev_eq hP hb hN hu hz.1 (isFrobenius_pow₂ hg m), ← inv_pow, system_eigenvalues_pow]
theorem tr_pow (hu : X.Unr kb ka a) {n : ℕ} {z : A →ₐ[ka] kb} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) (m : ℕ) : X.tr (n * m) z = ps (X.ev n z) m := by
  rw [LadicGaloisSystem.tr, ev_pow hP hb hN hu hz]; rfl
theorem isPureOfModulus_of_pure (hu : X.Unr kb ka a) {w : ℝ} (h : X.Pure kb ka a io w) : IsPureOfModulus ka kb X a io ((Nat.card ka : ℝ) ^ (w / 2)) := fun n hn z hz g hg x hx => by
  have := h n hn z hz x (by rwa [ev_eq hP hb hN hu hz hg])
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [this, ← pow_mul, ← Real.rpow_mul_natCast (by positivity)]; congr 1; push_cast; ring
end
theorem exists_ncard_rational_points_le (hP : Pts) (hb : Base ka kb l) [hf : Algebra.FiniteType ka A] {d : ℕ} (hd : Algebra.trdeg ka A = d) : ∃ C : ℕ, ∀ n, 1 ≤ n →
    ∀ T : Set (A →ₐ[ka] kb), (∀ z ∈ T, Rat n z) → T.Finite ∧ T.ncard ≤ C * (Nat.card ka ^ n) ^ d := by
  obtain ⟨C, h⟩ := (hP ka kb l A hb hf).2.1 d hd
  refine ⟨C, fun n hn T hT => ?_⟩
  have : T ⊆ RationalPointsOfBasicOpen ka kb 1 n := fun z hz => ⟨by simp, hT z hz⟩
  exact ⟨(h n hn).1.subset this, (Set.ncard_le_ncard this (h n hn).1).trans (h n hn).2⟩
theorem fs_le {ι : Type} {T : Set ι} (hT : T.Finite) {f : ι → ℂ} {t : ℝ} (h : ∀ z ∈ T, ‖f z‖ ≤ t) : ‖∑ᶠ z ∈ T, f z‖ ≤ T.ncard * t := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hT, Set.ncard_eq_toFinset_card _ hT, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun z hz => h z (by simpa using hz))
end PadicSections.G.FunctionFieldLanglands.GenericPurity
