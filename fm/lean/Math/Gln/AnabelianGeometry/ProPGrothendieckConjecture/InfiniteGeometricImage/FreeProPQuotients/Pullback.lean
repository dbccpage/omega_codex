import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Action

noncomputable section
namespace ProPGrothendieck.SO.V
open Subgroup Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open LinearMap (trace funLeft)
section
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] {A : End K W}
omit [FiniteDimensional K W] in
theorem trace_eq_sum_of_eigenbasis {r : ℕ} (β : Basis (Fin r) K W) {w : Fin r → K} (d : ∀ i, A (β i) = w i • β i) : trace K W A = ∑ i, w i := by
  rw [LinearMap.trace_eq_matrix_trace K β, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, d]
theorem trace_pow_eq_trace_of_semilinear [IsAlgClosed K] [CharZero K] {N n : ℕ} (N0 : N ≠ 0) (a : A ^ N = 1) (σ : K →+* K) (s : Function.Surjective σ) (g : W →+ W) (i : Function.Injective g) (e : ∀ c w, g (c • w) = σ c • g w)
    (c : ∀ w, A (g w) = g (A w)) (z : ∀ x, x ^ N = 1 → σ x = x ^ n) : trace K W (A ^ n) = trace K W A := by
  have t : Submodule.span K {v | ∃ x : K, A v = x • v} = ⊤ := by
    refine eq_top_iff.2 ((End.isSemisimple_of_squarefree_aeval_eq_zero (f := A) (Polynomial.separable_X_pow_sub_C (1 : K) (Nat.cast_ne_zero.2 N0) one_ne_zero).squarefree (by simp [a])).iSup_eigenspace_eq_top.ge.trans ?_)
    exact iSup_le fun x v m => Submodule.subset_span ⟨x, End.mem_eigenspace_iff.1 m⟩
  have u := Submodule.exists_fun_fin_finrank_span_eq K {v | ∃ x : K, A v = x • v}
  rw [t, finrank_top] at u
  obtain ⟨β, m, u, li⟩ := u
  choose w d using m
  obtain ⟨β, rfl⟩ : ∃ γ : Basis _ K W, ⇑γ = β := ⟨Basis.mk li u.ge, Basis.coe_mk _ _⟩
  have dp (k i) : (A ^ k) (β i) = w i ^ k • β i := by simpa using End.aeval_apply_of_mem_apply_eq_smul (p := Polynomial.X ^ k) (d i)
  have lj : LinearIndependent K (g ∘ β) := Fintype.linearIndependent_iff.2 fun x o j => by
    choose y h using fun j => s (x j)
    rw [← h, Fintype.linearIndependent_iff.1 li y (i (by simpa [e, h] using o)) j, map_zero]
  rw [trace_eq_sum_of_eigenbasis β (dp n), trace_eq_sum_of_eigenbasis (Basis.mk lj (lj.span_eq_top_of_card_eq_finrank' (by simp)).ge) (w := fun i => w i ^ n) fun i => ?_]
  rw [Basis.coe_mk, Function.comp, c, d, e, z]
  have := dp N i
  rw [a, End.one_apply, eq_comm, ← sub_eq_zero] at this
  nth_rw 2 [← one_smul K (β i)] at this
  rw [← sub_smul, smul_eq_zero, sub_eq_zero] at this
  exact this.resolve_right (β.ne_zero i)
end
variable {p : ℕ} [Fact p.Prime]
theorem exists_galois_smul_rootOfUnity_eq_pow (k : ℕ) {n : ℕ} (h : ¬ p ∣ n) : ∃ σ : padicAbsGaloisGroup p, ∀ x : ℂ_[p], x ^ p ^ (k + 1) = 1 → σ • x = x ^ n := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ξ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (k + 1))
  have z' := z.pow_of_coprime n (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h).symm.pow_right _)
  obtain ⟨σ, e⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) ξ) (x := ξ ^ n)
    (by rw [← z.minpoly_eq_cyclotomic_of_irreducible (AbsoluteGenusZero.N.s1_irr p k), z'.minpoly_eq_cyclotomic_of_irreducible (AbsoluteGenusZero.N.s1_irr p k), minpoly.aeval])
  refine ⟨σ, fun x h => ?_⟩
  obtain ⟨j, -, rfl⟩ := (z.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective).eq_pow_of_pow_eq_one h
  rw [padicAbsGalois_smul_def, map_pow, ← pow_mul, mul_comm, pow_mul, ← map_pow (algebraMap (PadicAlgCl p) ℂ_[p]) ξ n, ← e]
  exact congrArg (· ^ j) (padicAbsGalois_smul_coe σ ξ)
variable {B B' : Type} [Group B] [TopologicalSpace B] [Group B'] [TopologicalSpace B'] {O U : Subgroup B} {g : B}
theorem mem_homomorphismSpan {l : B → ℂ_[p]} : l ∈ HomomorphismSpan p O ↔ IsZeroExtendedHom O l := ⟨fun m => by
  induction m using Submodule.span_induction with
  | mem _ a => exact a
  | zero => exact ⟨continuous_const, by simp, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun x n => by simp [a.2.1 x n, b.2.1 x n], fun x m y n => by simp only [Pi.add_apply, a.2.2 x m y n, b.2.2 x m y n]; ring⟩
  | smul t _ _ a => exact ⟨a.1.const_smul t, fun x n => by simp [a.2.1 x n], fun x m y n => by simp [a.2.2 x m y n, mul_add]⟩, fun m => Submodule.subset_span m⟩
theorem form_map_one {l : B → ℂ_[p]} (h : IsZeroExtendedHom O l) : l 1 = 0 := by simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
theorem form_map_inv₂ {l : B → ℂ_[p]} (h : IsZeroExtendedHom O l) {x} (m : x ∈ O) : l x⁻¹ = -l x := eq_neg_of_add_eq_zero_left (by rw [← h.2.2 _ (inv_mem m) _ m, inv_mul_cancel, form_map_one h])
variable (p) in
def taC (O : Subgroup B) (f : B' →* B) (c : Continuous f) {O' : Subgroup B'} (h : ∀ y, y ∈ O' ↔ f y ∈ O) : HomomorphismSpan p O →ₗ[ℂ_[p]] HomomorphismSpan p O' := (funLeft _ _ f).restrict fun l m => mem_homomorphismSpan.2 (by
  have := mem_homomorphismSpan.1 m
  exact ⟨this.1.comp c, fun x n => this.2.1 _ (mt (h x).2 n), fun x a y b => show l (f (x * y)) = _ by rw [map_mul]; exact this.2.2 _ ((h x).1 a) _ ((h y).1 b)⟩)
variable (p O g) in
def conjActionEnd : End ℂ_[p] (HomomorphismSpan p O) := Classical.epsilon fun A => ∀ l, (A l).1 = fun y => l.1 (g⁻¹ * y * g)
variable [MeasureValuedCocycles.Pf B]
theorem conjActionEnd_apply (m : g ∈ normalizer (O : Set B)) (l y) : (conjActionEnd p O g l).1 y = l.1 (g⁻¹ * y * g) :=
  congrFun (Classical.epsilon_spec (p := fun A : End ℂ_[p] (HomomorphismSpan p O) => ∀ l, (A l).1 = fun y => l.1 (g⁻¹ * y * g)) ⟨taC p O (MulAut.conj g⁻¹).toMonoidHom (show Continuous fun y => g⁻¹ * y * g⁻¹⁻¹ by fun_prop)
    (mem_normalizer_iff.1 (inv_mem m)), fun l => funext fun y => show l.1 (g⁻¹ * y * g⁻¹⁻¹) = _ by rw [inv_inv]⟩ l) y
theorem conjActionEnd_mul {g'} (m : g ∈ normalizer (O : Set B)) (m' : g' ∈ normalizer (O : Set B)) : conjActionEnd p O (g * g') = conjActionEnd p O g * conjActionEnd p O g' := by
  ext l y; simp [conjActionEnd_apply, m, m', mul_mem m m', mul_assoc]
theorem conjActionEnd_eq_one_of_mem (m : g ∈ O) : conjActionEnd p O g = 1 := by
  ext l y
  have h := mem_homomorphismSpan.1 l.2
  rw [conjActionEnd_apply (le_normalizer m), End.one_apply]
  by_cases n : y ∈ O
  · rw [h.2.2 _ (mul_mem (inv_mem m) n) _ m, h.2.2 _ (inv_mem m) _ n, form_map_inv₂ h m]; ring
  · rw [h.2.1 y n, h.2.1 _ (mt (mem_normalizer_iff''.1 (le_normalizer m) y).2 n)]
theorem conjActionEnd_pow (m : g ∈ normalizer (O : Set B)) (n : ℕ) : conjActionEnd p O (g ^ n) = conjActionEnd p O g ^ n := by
  induction n with
  | zero => simpa using conjActionEnd_eq_one_of_mem (one_mem _)
  | succ n i => rw [pow_succ, conjActionEnd_mul (pow_mem m n) m, i, pow_succ]
theorem finiteDimensional_homomorphismSpan {s : Finset B} (d : Dense (Subgroup.closure (s : Set B) : Set B)) (o : IsOpen (O : Set B)) : FiniteDimensional ℂ_[p] (HomomorphismSpan p O) := by
  obtain ⟨t, d⟩ := fg_sub d o
  refine .of_injective (funLeft ℂ_[p] ℂ_[p] (fun x : t => (x.1 : B)) ∘ₗ (HomomorphismSpan p O).subtype) ((injective_iff_map_eq_zero _).2 fun ⟨l, m⟩ z => Subtype.ext (funext fun y => ?_))
  have h := mem_homomorphismSpan.1 m
  by_cases n : y ∈ O
  · refine congrFun ((h.1.comp continuous_subtype_val).ext_on d continuous_zero fun y m => ?_) ⟨y, n⟩
    induction m using Subgroup.closure_induction with
    | mem x a => exact congrFun z ⟨x, a⟩
    | one => exact (form_map_one h :)
    | mul u v _ _ a b => exact (h.2.2 _ u.2 _ v.2).trans (by simpa using congrArg₂ (· + ·) a b)
    | inv u _ a => exact (form_map_inv₂ h u.2).trans (neg_eq_zero.2 a)
  · exact h.2.1 y n
theorem form_of_eqOn_continuous (o : IsOpen (O : Set B)) (le : O ≤ U) {l l' : B → ℂ_[p]} (c : Continuous l') (e : ∀ y ∈ O, l y = l' y) (a : ∀ x ∉ U, l x = 0) (b : ∀ x ∈ U, ∀ y ∈ U, l (x * y) = l x + l y) : IsZeroExtendedHom U l := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, a, b⟩
  by_cases n : x ∈ U
  · refine (show ContinuousAt (fun y => l x + l' (x⁻¹ * y)) x by fun_prop).congr ?_
    filter_upwards [(o.preimage (continuous_const_mul x⁻¹)).mem_nhds (show x⁻¹ * x ∈ O by simp)] with y m
    rw [← e _ m, ← b _ n _ (le m), mul_inv_cancel_left]
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [(isClosed_of_isOpen _ (isOpen_mono le o)).isOpen_compl.mem_nhds n] with y m using (a y m).symm
theorem tk_comap_eq_tk_map [MeasureValuedCocycles.Pf B'] [FiniteDimensional ℂ_[p] (HomomorphismSpan p O)] (o : IsOpen (O : Set B)) (π : B' →* B) {g'} (c : Continuous π) (le : O ≤ π.range) (m : π g' ∈ normalizer (O : Set B)) (k : ∀ l : B' → ℂ_[p], IsZeroExtendedHom (O.comap π) l → ∀ y ∈ π.ker, l y = 0) :
    tk p (O.comap π) g' = tk p O (π g') := by
  classical
  let e := LinearEquiv.ofBijective (taC p O π c (O' := O.comap π) fun _ => .rfl) ⟨(injective_iff_map_eq_zero _).2 fun l z => Subtype.ext (funext fun y => by
    by_cases n : y ∈ O
    · obtain ⟨x, rfl⟩ := le n
      exact congrFun (congrArg Subtype.val z) x
    · exact (mem_homomorphismSpan.1 l.2).2.1 y n), fun ⟨l, m⟩ => by
    have h := mem_homomorphismSpan.1 m
    choose! r hr using fun y (n : y ∈ O) => le n
    have e (x) : (O : Set B).indicator (l ∘ r) (π x) = l x := by
      by_cases n : π x ∈ O
      · have : (r (π x))⁻¹ * x ∈ π.ker := by simp [MonoidHom.mem_ker, hr _ n]
        have := h.2.2 (r (π x)) (by simpa [hr _ n] using n) _ (ker_le_comap π O this) |>.trans (congrArg _ (k l h _ this))
        rw [Set.indicator_of_mem n, Function.comp, ← add_zero (l _), ← this, mul_inv_cancel_left]
      · rw [Set.indicator_of_notMem n, h.2.1 x n]
    refine ⟨⟨(O : Set B).indicator (l ∘ r), mem_homomorphismSpan.2 ⟨continuous_iff_isClosed.2 fun C cl => ?_, fun y => Set.indicator_of_notMem (s := O) (f := l ∘ r), fun x a y b => ?_⟩⟩, Subtype.ext (funext e)⟩
    · convert ((cl.preimage h.1).isCompact.image c).isClosed.union (o.isClosed_compl.inter (isClosed_const (p := (0 : ℂ_[p]) ∈ C))) using 1
      refine Set.ext fun y => ⟨fun z => ?_, ?_⟩
      · by_cases n : y ∈ O
        · obtain ⟨x, rfl⟩ := le n
          exact .inl ⟨x, by rwa [Set.mem_preimage, e] at z, rfl⟩
        · exact .inr ⟨n, by rwa [Set.mem_preimage, Set.indicator_of_notMem n] at z⟩
      · rintro (⟨x, z, rfl⟩ | ⟨n, z⟩)
        · rwa [Set.mem_preimage, e]
        · rwa [Set.mem_preimage, Set.indicator_of_notMem n]
    · obtain ⟨x, rfl⟩ := le a
      obtain ⟨y, rfl⟩ := le b
      rw [← map_mul, e, e, e, h.2.2 x a y b]⟩
  have m' : g' ∈ normalizer (O.comap π : Set B') := mem_normalizer_iff.2 fun y => by simpa using mem_normalizer_iff.1 m (π y)
  refine (congrArg _ (LinearMap.ext (e.surjective.forall.2 fun l => Subtype.ext (funext fun y => ?_)))).trans (LinearMap.trace_conj' (conjActionEnd p O (π g')) e)
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  refine (conjActionEnd_apply m' _ y).trans (.trans ?_ (conjActionEnd_apply m l (π y)).symm)
  exact congrArg l.1 (by simp)
theorem relIndex_mul_trace_eq_finsum [FiniteDimensional ℂ_[p] (HomomorphismSpan p O)] [FiniteDimensional ℂ_[p] (HomomorphismSpan p U)] (o : IsOpen (O : Set B)) (le : O ≤ U) (nm : U ≤ normalizer (O : Set B)) (m : g ∈ normalizer (U : Set B)) (m' : g ∈ normalizer (O : Set B)) :
    O.relIndex U * tk p U g = ∑ᶠ q : U ⧸ O.subgroupOf U, tk p O (g * q.out.1) := by
  classical
  have := finiteIndex_of_isOpen_subgroup o
  have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  let t (q : U ⧸ O.subgroupOf U) (y : B) : B := if h : y ∈ U then ((⟨y, h⟩ : U) • q).out.1⁻¹ * y * q.out.1 else y
  have t0 (q) {y} (n : y ∉ U) : t q y = y := dif_neg n
  have t1 (q) (y : U) : t q y = (y • q).out.1⁻¹ * y * q.out.1 := dif_pos y.2
  have t2 (q) (y : U) : t q y ∈ O := by
    rw [t1, mul_assoc]
    exact (QuotientGroup.eq (s := O.subgroupOf U) (a := (y • q).out) (b := y * q.out)).1 (((y • q).out_eq').trans (MulAction.Quotient.mk_smul_out _ y q).symm)
  have t3 (q) {y} (n : y ∈ O) : t q y = q.out.1⁻¹ * y * q.out.1 := by
    have : (⟨y, le n⟩ : U) • q = q := (MulAction.Quotient.mk_smul_out _ _ q).symm.trans ((QuotientGroup.eq.2 (by
      simpa [mem_subgroupOf] using (mem_normalizer_iff''.1 (nm q.out.2) _).1 (inv_mem n))).trans q.out_eq')
    rw [t1 q ⟨y, le n⟩, this]
  let R : HomomorphismSpan p U →ₗ[ℂ_[p]] HomomorphismSpan p O := (LinearMap.mulLeft _ ((O : Set B).indicator 1)).restrict fun l m => mem_homomorphismSpan.2 (form_of_eqOn_continuous o le_rfl (mem_homomorphismSpan.1 m).1 (fun y n => by simp [n]) (fun y n => by simp [n])
    fun x a y b => by simpa [a, b, mul_mem a b] using (mem_homomorphismSpan.1 m).2.2 x (le a) y (le b))
  let T : HomomorphismSpan p O →ₗ[ℂ_[p]] HomomorphismSpan p U := (∑ q, funLeft _ _ (t q)).restrict fun l m => mem_homomorphismSpan.2 (by
    have h := mem_homomorphismSpan.1 m
    have c := h.1
    refine form_of_eqOn_continuous o le (l' := fun y => ∑ q : U ⧸ O.subgroupOf U, l (q.out.1⁻¹ * y * q.out.1)) (by fun_prop) (fun y n => by simp [LinearMap.funLeft_apply, t3 _ n])
      (fun y n => by simp [LinearMap.funLeft_apply, t0 _ n, h.2.1 y (mt (@le y) n)]) fun x a y b => ?_
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply]
    rw [← Equiv.sum_comp (MulAction.toPerm (⟨y, b⟩ : U)) fun q => l (t q x), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← h.2.2 _ (t2 _ ⟨x, a⟩) _ (t2 _ ⟨y, b⟩), show t q (x * y) = _ from t1 q (⟨x, a⟩ * ⟨y, b⟩), t1 _ ⟨x, a⟩, t1 _ ⟨y, b⟩, mul_smul]
    simp [mul_assoc])
  have r (l y) : (R l).1 y = (O : Set B).indicator 1 y * l.1 y := rfl
  have s (l y) : (T l).1 y = ∑ q, l.1 (t q y) := by simp [T, LinearMap.restrict_apply, LinearMap.funLeft_apply]
  have a : T ∘ₗ R = (O.relIndex U : ℂ_[p]) • 1 := by
    ext l y
    have h := mem_homomorphismSpan.1 l.2
    change (T (R l)).1 y = _ * l.1 y
    rw [s]
    by_cases n : y ∈ U
    · have (q : U ⧸ O.subgroupOf U) : (R l).1 (t q y) = l.1 y + (l.1 q.out.1 - l.1 ((⟨y, n⟩ : U) • q).out.1) := by
        rw [r, Set.indicator_of_mem (t2 q ⟨y, n⟩), t1 q ⟨y, n⟩, h.2.2 _ (mul_mem (inv_mem (SetLike.coe_mem _)) n) _ q.out.2, h.2.2 _ (inv_mem (SetLike.coe_mem _)) _ n, form_map_inv₂ h (SetLike.coe_mem _)]
        simp only [Pi.one_apply]; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Equiv.sum_comp (MulAction.toPerm (⟨y, n⟩ : U)) fun q : U ⧸ O.subgroupOf U => l.1 q.out.1]
      simp [relIndex, index]
    · simp [t0 _ n, r, h.2.1 y n]
  have b : R ∘ₗ T = ∑ q : U ⧸ O.subgroupOf U, conjActionEnd p O q.out.1 := by
    ext l y
    change (R (T l)).1 y = _
    rw [r, s]
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, fun q : U ⧸ O.subgroupOf U => conjActionEnd_apply (p := p) (nm q.out.2)]
    by_cases n : y ∈ O
    · simp [n, t3 _ n]
    · rw [Set.indicator_of_notMem n, zero_mul, Finset.sum_eq_zero fun q _ => (mem_homomorphismSpan.1 l.2).2.1 _ (mt (mem_normalizer_iff''.1 (nm q.out.2) y).2 n)]
  have c : conjActionEnd p O g ∘ₗ R = R ∘ₗ conjActionEnd p U g := by
    ext l y
    change (conjActionEnd p O g (R l)).1 y = (R (conjActionEnd p U g l)).1 y
    rw [conjActionEnd_apply m', r, r, conjActionEnd_apply m]
    simp [Set.indicator_apply, ← mem_normalizer_iff''.1 m' y]
  rw [finsum_eq_sum_of_fintype]
  change _ * trace _ _ (conjActionEnd p U g) = ∑ q : U ⧸ O.subgroupOf U, trace _ _ (conjActionEnd p O (g * q.out.1))
  simp only [fun q : U ⧸ O.subgroupOf U => conjActionEnd_mul (p := p) m' (nm q.out.2)]
  rw [← map_sum, ← Finset.mul_sum, ← b, End.mul_eq_comp, ← LinearMap.comp_assoc, c, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, a]
  rw [LinearMap.smul_comp, map_smul]; rfl
theorem freeProPQuotients_pullback_holds : TA := by
  intro p _ B _ _ _ s h d U O le o nm
  have := finiteDimensional_homomorphismSpan (p := p) d o
  have := finiteDimensional_homomorphismSpan (p := p) d (isOpen_mono le o)
  refine ⟨‹_›, ?_, fun g ⟨m, m'⟩ => ⟨relIndex_mul_trace_eq_finsum o le nm m m', fun x a => ?_, fun n z => ?_, fun B' _ _ _ π g' c l e k => e ▸ tk_comap_eq_tk_map o π c l (e ▸ m') k⟩⟩
  · change trace _ _ (conjActionEnd p O 1) = _
    rw [conjActionEnd_eq_one_of_mem (one_mem _), LinearMap.trace_one]
  · change trace _ _ (conjActionEnd p O _) = trace _ _ (conjActionEnd p O g)
    rw [conjActionEnd_mul m' (le_normalizer a), conjActionEnd_eq_one_of_mem a, mul_one]
  change trace _ _ (conjActionEnd p O _) = trace _ _ (conjActionEnd p O g)
  obtain ⟨N, oN, nN, l⟩ := exists_open_normal_subset₂ o (one_mem O)
  obtain ⟨k, hk⟩ := h N oN nN
  obtain ⟨σ, e⟩ := exists_galois_smul_rootOfUnity_eq_pow k z
  let G : HomomorphismSpan p O →+ HomomorphismSpan p O := .mk' (fun l => ⟨galoisExtendCompletion σ ∘ l.1, mem_homomorphismSpan.2 ⟨(galoisExtendCompletion_continuous σ).comp (mem_homomorphismSpan.1 l.2).1, fun x n => by simp [(mem_homomorphismSpan.1 l.2).2.1 x n],
    fun x a y b => by simp [(mem_homomorphismSpan.1 l.2).2.2 x a y b]⟩⟩) fun _ _ => Subtype.ext (funext fun y => map_add (galoisExtendCompletion σ) _ _)
  rw [conjActionEnd_pow m']
  refine trace_pow_eq_trace_of_semilinear (N := p ^ (k + 1)) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) ?_ (galoisExtendCompletion σ) (fun x => ⟨_, smul_inv_smul σ x⟩) G (fun a b x => Subtype.ext (funext fun y => (galoisExtendCompletion σ).injective (congrFun (congrArg Subtype.val x) y)))
    (fun c w => Subtype.ext (funext fun y => map_mul (galoisExtendCompletion σ) _ _)) (fun w => Subtype.ext (funext fun y => (conjActionEnd_apply m' _ y).trans (congrArg (galoisExtendCompletion σ) (conjActionEnd_apply m' w y).symm))) e
  rw [← conjActionEnd_pow m', conjActionEnd_eq_one_of_mem]
  rw [pow_succ, pow_mul, ← hk]
  exact pow_mem (l (N.pow_index_mem g)) p
end ProPGrothendieck.SO.V
