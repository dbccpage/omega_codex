import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.GeometricallyIrreducibleSets
noncomputable section
open Classical MvPolynomial Filter
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.TwistedCharacters
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ ClosedSpanComparison RealPushforwardPurity ProductConstantExtension ProductIrreducibleLimit
variable {k : Type} [Field k] {kb : Type} [Field kb] [Algebra k kb] {τ : Type} {l : ℕ} [Fact l.Prime]
section
variable {A : Type} [CommRing A] [IsDomain A] [Algebra k A]
variable (k) in
def HaveEqualTwistedCharacters (ga : PadicAlgCl l) (R : LadicGaloisSystem l A) (ga' : PadicAlgCl l) (R' : LadicGaloisSystem l A) : Prop :=
  ∀ g n, Deg k g n → ga ^ n * (R.ρ g⁻¹).val.trace = ga' ^ n * (R'.ρ g⁻¹).val.trace
theorem eqc (hp : Pts) (hc : Cheb) (hb : Base k kb l) {a : A} (h : Nice k A a) {R R' : LadicGaloisSystem l A} {ga ga'} (hR : R.IsNormalizedPureSystem k kb a) (hR' : R'.IsNormalizedPureSystem k kb a) (h0 : ga ≠ 0) (h0' : ga' ≠ 0)
    (H : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen k kb a n, ga ^ n * R.tr n z = ga' ^ n * R'.tr n z) : HaveEqualTwistedCharacters k ga R ga' R' := by
  by_contra hn
  have := key hp hc hb h ![R, R'] ![1, -1] ![ga, ga'] (Fin.forall_fin_two.2 ⟨hR.1, hR'.1⟩) (Fin.forall_fin_two.2 ⟨h0, h0'⟩) (fun n hn z hz g hg => by
    have := H n hn z hz
    rw [tr_eq hp hb h hR.2.2.1 hz.1 hg, tr_eq hp hb h hR'.2.2.1 hz.1 hg] at this
    rw [Fin.sum_univ_two]
    show 1 * ga ^ n * (R.ρ g⁻¹).val.trace + -1 * ga' ^ n * (R'.ρ g⁻¹).val.trace = 0
    linear_combination this) 1
  rw [Finset.sum_filter, Fin.sum_univ_two, if_neg (by exact hn), if_pos fun _ _ _ => rfl] at this
  simp at this
theorem merge (hp : Pts) (hb : Base k kb l) {Λ : Subring (PadicAlgCl l)} {a : A} {f : ℕ → (A →ₐ[k] kb) → PadicAlgCl l} (H : IsCombinationOfNormalizedSystems Λ a f) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → LadicGaloisSystem l A) (c ga : ι → PadicAlgCl l), (∀ i, ((R i).IsNormalizedPureSystem k kb a ∧ c i ≠ 0 ∧ ga i ≠ 0) ∧ c i ∈ Λ ∧ IsAlgebraic ℚ (ga i)) ∧
      (∀ i j, HaveEqualTwistedCharacters k (ga i) (R i) (ga j) (R j) → i = j) ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen k kb a n, f n z = ∑ i, c i * ga i ^ n * (R i).tr n z := by
  obtain ⟨h, L, h1, h2⟩ := H
  have h1 := fun t => h1 _ (L.get_mem t)
  let ψ := fun t (p : {p : FractionFieldGaloisGroup A × ℕ // Deg k p.1 p.2}) => (L.get t).2.1 ^ p.1.2 * ((L.get t).2.2.ρ p.1.1⁻¹).val.trace
  obtain ⟨rp, r1, r2⟩ : ∃ rp : Fin L.length → Fin L.length, (∀ t, ψ (rp t) = ψ t) ∧ ∀ t t', ψ t = ψ t' → rp t = rp t' :=
    ⟨fun t => (⟨t, rfl⟩ : ∃ r, ψ r = ψ t).choose, fun t => (⟨t, rfl⟩ : ∃ r, ψ r = ψ t).choose_spec, fun t t' h => by simp only [h]⟩
  let c := fun r => ∑ t with rp t = r, ((L.get t).1 : PadicAlgCl l)
  refine ⟨{r // c r ≠ 0}, inferInstance, fun r => (L.get r).2.2, fun r => c r, fun r => (L.get r).2.1,
    fun r => ⟨⟨(h1 r).2.2, r.2, (h1 r).1⟩, sum_mem fun t _ => (L.get t).1.2, (h1 r).2.1⟩, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_, fun n hn z hz => ?_⟩
  · obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨t', ht', -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    obtain rfl := (Finset.mem_filter.1 ht).2
    obtain rfl := (Finset.mem_filter.1 ht').2
    exact Subtype.ext (r2 _ _ ((r1 t).symm.trans ((funext fun p => hij _ _ p.2).trans (r1 t'))))
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
  have e : ∀ t, (L.get t).2.1 ^ n * (L.get t).2.2.tr n z = ψ t ⟨(g, n), deg_of hp hb h hz.1 hg⟩ := fun t => by rw [tr_eq hp hb h (h1 t).2.2.2.2.1 hz.1 hg]
  rw [h2 n hn z hz, ← Fin.sum_univ_fun_getElem, ← Finset.sum_fiberwise Finset.univ rp,
    ← Finset.sum_subtype (Finset.univ.filter fun r => c r ≠ 0) (by simp) fun r => c r * (L.get r).2.1 ^ n * (L.get r).2.2.tr n z,
    Finset.sum_filter_of_ne fun r _ h => left_ne_zero_of_mul (left_ne_zero_of_mul h)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [e, ← (Finset.mem_filter.1 ht).2, r1, ← e, mul_assoc]; rfl
theorem exists_geo_trace_ne_zero_of_gs {R : LadicGaloisSystem l A} (h : R.IsGeometricallySimple) (F : FractionFieldGaloisGroup A) : ∃ w, Geo w ∧ (R.ρ (F * w)⁻¹).val.trace ≠ 0 := by
  by_contra hn
  push Not at hn
  have : ∀ M ∈ Submodule.span (PadicAlgCl l) ((fun g => (R.ρ g).val) '' {g | Geo g}), (M * (R.ρ F⁻¹).val).trace = 0 := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      simpa only [mul_inv_rev, inv_inv, map_mul, Units.val_mul] using hn g⁻¹ ((G0 A).inv_mem hg)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, Matrix.trace_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_mul_assoc, Matrix.trace_smul, hx, smul_zero]
  have := this (R.ρ F).val (by rw [h.2]; trivial)
  rw [← Units.val_mul, ← map_mul] at this
  have h1 := h.1
  simp at this; omega
theorem pow_ne (R : LadicGaloisSystem l A) (h : 1 ≤ R.d) (g : FractionFieldGaloisGroup A) : ∃ N, 1 ≤ N ∧ ∀ j, (R.ρ (g ^ (N * j))⁻¹).val.trace ≠ 0 := by
  have : CompactSpace (FractionFieldGaloisGroup A) := absoluteGaloisCompact_holds _
  have : {g | (R.ρ g).val.trace ≠ 0} ∈ nhds (1 : FractionFieldGaloisGroup A) := (isOpen_ne_fun (continuous_matrix R.cont).matrix_trace continuous_const).mem_nhds (by simp; omega)
  obtain ⟨E, hE, hV⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 this
  have := E.fixingSubgroup.quotient_finite_of_isOpen E.fixingSubgroup_isOpen
  obtain ⟨N, hN, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := E.fixingSubgroup)) g
  exact ⟨N, hN, fun j => hV (inv_mem (by rw [pow_mul]; exact pow_mem h j))⟩
end
variable {Y : Set (τ → kb)} {s : ℕ} (h : IsFrobeniusStableSet k Y)
def fr (e : Fin s → ℕ) (x : CartesianPowerSet Y s) : CartesianPowerSet Y s := ⟨fun p => x.1 p ^ Nat.card k ^ e p.1, fun i => h.it (x.2 i) (e i)⟩
omit [Algebra k kb] [Field k] in
theorem fr_fr (e e' : Fin s → ℕ) (x) : fr h e' (fr h e x) = fr h (e + e') x := Subtype.ext (funext fun p => by simp [fr, pow_add, pow_mul])
omit [Algebra k kb] [Field k] in
theorem fr_zero (x : CartesianPowerSet Y s) : fr h 0 x = x := Subtype.ext (funext fun p => by simp [fr])
omit [Algebra k kb] [Field k] in
theorem polynomialMap_partialFrobenius (k' : Type) [Field k'] [Algebra k' kb] (e : Fin s → ℕ) : IsPolynomialMapOver k' (fr h e) := ⟨fun p => X p ^ Nat.card k ^ e p.1, fun y u => by simp [fr]⟩
theorem pt_fr [Finite k] (n : ℕ) (x : CartesianPowerSet Y s) (a) : pt k (fr h (fun _ => n) x) a = pt k x a ^ Nat.card k ^ n := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ev_pow k n _ a
omit [Algebra k kb] [Field k] in
theorem rat_fr {k' : Type} [Field k'] [Finite k'] [Algebra k' kb] (e : Fin s → ℕ) {x : CartesianPowerSet Y s} {n} (hx : Rat n (pt k' x)) : Rat n (pt k' (fr h e x)) :=
  rat_pt.2 fun u => by simp only [fr]; rw [pow_right_comm, rat_pt.1 hx]
variable [Finite τ] [Irr Y]
omit [Fact l.Prime] in
theorem tend_fr (hb : Base k kb l) (e : Fin s → ℕ) : Tendsto (fr h e) (gen _) (gen _) := (polynomialMap_partialFrobenius h kb e).tend fun x => by
  obtain ⟨n, hn, hx⟩ := per hb x.1
  refine ⟨fr h (fun i => n * e i - e i) x, (fr_fr ..).trans (Subtype.ext (funext fun p => ?_))⟩
  simp only [fr, Pi.add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hn), GeometricSubgroupClosure.fix_mul (hx p)]
def Kb (f : ℕ → CartesianPowerSet Y s → PadicAlgCl l) (e : Fin s → ℕ) : Prop := ∀ᶠ x in gen _, ∀ n, 1 ≤ n → Rat n (pt k x) → f n (fr h e x) = f n x
variable {h}
theorem Kb.mul (hb : Base k kb l) {f : ℕ → CartesianPowerSet Y s → PadicAlgCl l} {e} (H : Kb h f e) (m : ℕ) : Kb h f (m • e) := by
  have := hb.1
  induction m with
  | zero => exact Eventually.of_forall fun x n _ _ => by rw [zero_smul, fr_zero]
  | succ m ih =>
    filter_upwards [ih, (tend_fr h hb (m • e)).eventually H] with x h1 h2 n hn hx
    rw [succ_nsmul, ← fr_fr, h2 n hn (rat_fr h _ hx), h1 n hn hx]
theorem exists_multiple_each_trace_of_twisted_sum (hp : Pts) (hc : Cheb) (hk : Kep) (hb : Base k kb l) (hY : IsZariskiClosedOver k Y) {a : V k (CartesianPowerSet Y s)} (ha : Nice k _ a) {ι : Type} [Fintype ι] (R : ι → LadicGaloisSystem l (V k (CartesianPowerSet Y s)))
    (c ga : ι → PadicAlgCl l) (h1 : ∀ i, (R i).IsNormalizedPureSystem k kb a ∧ c i ≠ 0 ∧ ga i ≠ 0) (h2 : ∀ i j, HaveEqualTwistedCharacters k (ga i) (R i) (ga j) (R j) → i = j) {e : Fin s → ℕ}
    (H : Kb h (fun n x => ∑ i, c i * ga i ^ n * (R i).tr n (pt k x)) e) : ∃ m, 1 ≤ m ∧ ∀ i, Kb h (fun n x => (R i).tr n (pt k x)) (m • e) := by
  have := hb.1
  obtain ⟨a', a0, H⟩ := of_gen hb H
  have d := dvd_mul_right a a'
  have hN := nice ha d (mul_ne_zero ha.1 a0)
  obtain ⟨φ, hφ⟩ := (polynomialMap_partialFrobenius h k e).hom
  obtain ⟨φ', hφ'⟩ := (polynomialMap_partialFrobenius h k fun i => ∑ j, e j - e i).hom
  have e1 : (e + fun i => ∑ j, e j - e i) = fun _ => ∑ j, e j := funext fun i => Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have e2 : ∀ m x, (pt k x).comp (φ ^ m) = pt k (fr h (m • e) x) := fun m x => by
    induction m with
    | zero => rw [zero_smul, fr_zero]; rfl
    | succ m ih => refine AlgHom.ext fun u => ?_; rw [pow_succ, succ_nsmul, ← fr_fr]; exact (DFunLike.congr_fun ih _).trans (hφ _ _)
  let q := (Fintype.equivFin ι).symm
  obtain ⟨m, hm, b, b0, hb'⟩ := hk k kb l _ (a * a') φ φ' (∑ j, e j) _ (R ∘ q) (c ∘ q) (ga ∘ q) hb hN
    (fun x => ⟨sub_eq_zero.1 (sep fun y => by rw [map_sub, hφ, hφ', fr_fr, e1, pt_fr, map_pow, sub_self]),
      sub_eq_zero.1 (sep fun y => by rw [map_sub, hφ', hφ, fr_fr, add_comm, e1, pt_fr, map_pow, sub_self])⟩)
    (fun i => ⟨functionFieldLFunctionRoots_mono_of_dvd d (h1 _).1, (h1 _).2⟩) (fun i j hij => q.injective (h2 _ _ (eqc hp hc hb hN (functionFieldLFunctionRoots_mono_of_dvd d (h1 _).1) (functionFieldLFunctionRoots_mono_of_dvd d (h1 _).1) (h1 _).2.2 (h1 _).2.2 hij)))
    fun n hn z hz => by
      obtain ⟨x, rfl⟩ := (hY.pw s).sur z
      have := H x (ne_of ((dvd_mul_left a' a).mul_right _) hz.1) n hn hz.2
      rw [show (pt k x).comp φ = _ from AlgHom.ext (hφ x)]
      exact (q.sum_comp fun i => c i * ga i ^ n * (R i).tr n _).trans (this.trans (q.sum_comp fun i => c i * ga i ^ n * (R i).tr n _).symm)
  refine ⟨m, hm, fun i => ?_⟩
  obtain ⟨i, rfl⟩ := q.surjective i
  filter_upwards [gen_ne b0] with x hx n hn hr
  rw [← e2]; exact hb' i n hn _ ⟨hx, hr⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.TwistedCharacters
