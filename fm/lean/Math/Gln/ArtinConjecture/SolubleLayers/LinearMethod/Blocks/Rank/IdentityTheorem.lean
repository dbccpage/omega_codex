import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.BlockBundleRank
variable {p : ℕ} [Fact p.Prime] {R C : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

theorem exists_abv {k : Type} [Field k] (ν : RingSeminorm k) (h1 : ν 1 = 1) (hn : IsNonarchimedean ν) : ∃ v : AbsoluteValue k ℝ, ∀ x, v x ≤ ν x := by
  let S : Set (k → ℝ) := {f | f 0 = 0 ∧ f 1 = 1 ∧ ∀ x, 0 ≤ f x ∧ f (-x) = f x ∧ ∀ y, f (x + y) ≤ max (f x) (f y) ∧ f (x * y) ≤ f x * f y}
  have mem : ∀ μ : RingSeminorm k, μ 1 = 1 → IsNonarchimedean μ → ⇑μ ∈ S := fun μ a b =>
    ⟨map_zero μ, a, fun x => ⟨apply_nonneg μ x, map_neg_eq_map μ x, fun y => ⟨b x y, map_mul_le_mul μ x y⟩⟩⟩
  have cl : IsClosed S := by
    simp only [S, Set.setOf_and, Set.setOf_forall]
    refine (isClosed_eq ?_ ?_).inter ((isClosed_eq ?_ ?_).inter (isClosed_iInter fun x => (isClosed_le ?_ ?_).inter ((isClosed_eq ?_ ?_).inter
      (isClosed_iInter fun y => (isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_))))) <;> fun_prop
  have ch : ∀ c ⊆ S, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ b ∈ S, ∀ z ∈ c, b ≤ z := fun c sub ch y hy => by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have : IsDirected c (· ≥ ·) := ⟨ch.directedOn.directed_val⟩
    have b : BddBelow (Set.range fun f : c => f.1) := ⟨0, Set.forall_mem_range.2 fun f x => ((sub f.2).2.2 x).1⟩
    exact ⟨_, cl.mem_of_tendsto (tendsto_atBot_ciInf (f := fun f : c => f.1) (fun _ _ h => h) b) (.of_forall fun f => sub f.2), fun z hz => ciInf_le b ⟨z, hz⟩⟩
  obtain ⟨f, le, m⟩ : ∃ f : k → ℝ, f ≤ ν ∧ Minimal (· ∈ S) f := zorn_le_nonempty₀ (α := (k → ℝ)ᵒᵈ) S ch _ (mem ν h1 hn)
  obtain ⟨f0, f1, h⟩ := m.1
  have na : IsNonarchimedean f := fun x y => ((h x).2.2 y).1
  obtain ⟨μ, rfl⟩ : ∃ μ : RingSeminorm k, ⇑μ = f :=
    ⟨⟨⟨f, f0, fun x y => (na x y).trans (max_le_add_of_nonneg (h x).1 (h y).1), fun x => (h x).2.1⟩, fun x y => ((h x).2.2 y).2⟩, rfl⟩
  have e : smoothingFun μ = μ := m.eq_of_le (mem (smoothingSeminorm μ f1.le na) ((smoothingFun_of_powMul μ f1.le (by simp [f1])).trans f1)
    (isNonarchimedean_smoothingFun μ f1.le na)) (smoothingFun_le_self μ)
  have pm : IsPowMul μ := e ▸ isPowMul_smoothingFun μ f1.le
  have z : ∀ x, μ x = 0 ↔ x = 0 := fun x => ⟨fun h => by_contra fun n => by have := map_mul_le_mul μ x x⁻¹; norm_num [n, h, f1] at this, fun h => h ▸ f0⟩
  refine ⟨⟨⟨μ, fun x y => ?_⟩, apply_nonneg μ, z, map_add_le_add μ⟩, le⟩
  by_cases n : μ x = 0
  · simp [(z x).1 n]
  have e : seminormFromConst' x μ = μ := m.eq_of_le (mem (CompatibilityTheory.seminormFromConst f1.le n pm) (CompatibilityTheory.seminormFromConst_one f1.le n pm)
    (CompatibilityTheory.seminormFromConst_isNonarchimedean f1.le n pm na)) (CompatibilityTheory.seminormFromConst_le_seminorm f1.le n pm)
  simpa only [e] using CompatibilityTheory.seminormFromConst_const_mul f1.le n pm y

variable (p) in
theorem point {I : Ideal R} (h : I ≠ ⊤) : ∃ (C : Type) (_ : NormedField C) (_ : NormedAlgebra (PadicAlgCl p) C) (_ : IsUltrametricDist C) (_ : CompleteSpace C)
    (f : R →+* C), (∀ a, f (algebraMap (PadicAlgCl p) R a) = algebraMap _ _ a) ∧ (∀ x, ‖f x‖ ≤ ‖x‖) ∧ I ≤ RingHom.ker f := by
  obtain ⟨k, _, f, f1, f2⟩ : ∃ (k : Type) (_ : NormedField k) (f : R →+* k), (∀ x, ‖f x‖ ≤ ‖x‖) ∧ ∀ x ∈ I, f x = 0 := by
    obtain ⟨M, hM, le⟩ := I.exists_le_maximal h
    have := hM.isClosed
    have o : ‖(1 : R ⧸ M)‖ = 1 := le_antisymm ((Ideal.Quotient.norm_mk_le M 1).trans norm_one.le) (one_le_norm_one _)
    have n : ∀ x y : R ⧸ M, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => le_of_forall_pos_le_add fun r hr => by
      obtain ⟨a, rfl, ha⟩ := Ideal.Quotient.norm_mk_lt x hr
      obtain ⟨b, rfl, hb⟩ := Ideal.Quotient.norm_mk_lt y hr
      rw [← max_add_add_right]
      exact (Ideal.Quotient.norm_mk_le M (a + b)).trans ((IsUltrametricDist.norm_add_le_max a b).trans (max_le_max ha.le hb.le))
    let _ := Ideal.Quotient.field M
    obtain ⟨v, hv⟩ := exists_abv (normRingSeminorm (R ⧸ M)) o n
    exact ⟨R ⧸ M, v.toNormedField, Ideal.Quotient.mk M, fun x => (hv _).trans (Ideal.Quotient.norm_mk_le M x), fun x h => Ideal.Quotient.eq_zero_iff_mem.2 (le h)⟩
  obtain ⟨C, _, _, f, f1, f2⟩ : ∃ (C : Type) (_ : NormedField C) (_ : CompleteSpace C) (f : R →+* C), (∀ x, ‖f x‖ ≤ ‖x‖) ∧ ∀ x ∈ I, f x = 0 :=
    ⟨UniformSpace.Completion k, inferInstance, inferInstance, UniformSpace.Completion.coeRingHom.comp f,
      fun x => (UniformSpace.Completion.norm_coe _).trans_le (f1 x), fun x h => by simp [f2 x h]⟩
  let _ := (f.comp (algebraMap (PadicAlgCl p) R)).toAlgebra
  let i : NormedAlgebra (PadicAlgCl p) C := ⟨fun a x => norm_mul_le_of_le ((f1 _).trans (norm_algebraMap' R a).le) le_rfl⟩
  exact ⟨C, _, i, .of_normedAlgebra (PadicAlgCl p), ‹_›, f, fun _ => rfl, f1, f2⟩

open BoundedContinuousFunction in
theorem exists_banach {X B : Type} [Nonempty X] [CommRing B] [Algebra (PadicAlgCl p) B] (φ : X → B →ₐ[PadicAlgCl p] R) (bd : ∀ b, ∃ M, ∀ x, ‖φ x b‖ ≤ M) :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra (PadicAlgCl p) A) (_ : CompleteSpace A) (j : B → A) (ev : X → A →ₐ[PadicAlgCl p] R),
      DenseRange j ∧ (∀ x b, ev x (j b) = φ x b) ∧ ∀ a r, ‖a‖ ≤ r ↔ ∀ x, ‖ev x a‖ ≤ r := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  choose M hM using bd
  obtain ⟨j, hj⟩ : ∃ j : B →ₐ[PadicAlgCl p] X →ᵇ R, ∀ x b, j b x = φ x b :=
    ⟨⟨⟨⟨⟨fun b => ofNormedAddCommGroupDiscrete _ _ (hM b), ext fun x => map_one (φ x)⟩, fun a b => ext fun x => map_mul (φ x) a b⟩,
      ext fun x => map_zero (φ x), fun a b => ext fun x => map_add (φ x) a b⟩, fun a => ext fun x => (φ x).commutes a⟩, fun _ _ => rfl⟩
  refine ⟨j.range.topologicalClosure, inferInstance, inferInstance, j.range.isClosed_topologicalClosure.completeSpace_coe,
    fun b => ⟨j b, subset_closure ⟨b, rfl⟩⟩, fun x => ⟨⟨⟨⟨fun a => a.1 x, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, ?_, hj,
    fun a r => norm_le_of_nonempty (f := a.1)⟩
  exact Metric.denseRange_iff.2 fun a => (Metric.mem_closure_range_iff (e := j) (a := a.1)).1 a.2

variable (p) in
abbrev Root : Type := {ζ : PadicAlgCl p // IsOfFinOrder ζ}

theorem cauchy {s : Finset ℤ} {a : ℤ → C} {β : C} {M} (h : ∀ ζ : Root p, ‖∑ n ∈ s, a n * (β * algebraMap _ C ζ.1) ^ n‖ ≤ M) {m} (hm : m ∈ s) : ‖a m * β ^ m‖ ≤ M := by
  obtain ⟨N, le, hN⟩ := Nat.exists_infinite_primes (p + 1 + s.sup fun n => (n - m).natAbs)
  have : NeZero N := ⟨hN.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) N
  have n1 : ‖(N : C)‖ = 1 := by
    rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff,
      Nat.coprime_primes Fact.out hN]; omega
  have h := fun i : ℕ => h ⟨ζ ^ i, (hζ.isOfFinOrder hN.ne_zero).pow⟩
  have hz := hζ.map_of_injective (algebraMap _ C).injective
  simp only [map_pow] at h
  generalize algebraMap _ C ζ = z at h hz
  have : ‖∑ i ∈ .range N, (∑ n ∈ s, a n * (β * z ^ i) ^ n) / (z ^ i) ^ m‖ ≤ M := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ => by simpa [(hz.isOfFinOrder hN.ne_zero).norm_eq_one] using h i
  have e : ∀ (i : ℕ) n, a n * (β * z ^ i) ^ n / (z ^ i) ^ m = a n * β ^ n * (z ^ (n - m)) ^ i := fun i n => by
    simp only [← zpow_natCast, zpow_sub₀ (hz.ne_zero hN.ne_zero), mul_zpow, div_zpow, ← zpow_mul]; ring_nf
  simp only [Finset.sum_div, e] at this
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem m hm fun n hn ne => ?_] at this
  · simpa [n1] using this
  have l := Finset.le_sup (f := fun n => (n - m).natAbs) hn
  rw [← Finset.mul_sum, geom_sum_eq fun h => sub_ne_zero.2 ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hz.zpow_eq_one_iff_dvd _).1 h) (by omega)),
    ← zpow_natCast, zpow_comm, hz.zpow_eq_one]
  simp

theorem gauss_le {β : C} (h : ∀ c : PadicAlgCl p, ‖β‖ ≤ ‖β + algebraMap _ C c‖) {α : C} (e : ‖α‖ = ‖β‖) (s : Finset ℤ) (a : ℤ → PadicAlgCl p) :
    ‖∑ n ∈ s, algebraMap _ C (a n) * α ^ n‖ ≤ ‖∑ n ∈ s, algebraMap _ C (a n) * β ^ n‖ := by
  by_cases b0 : β = 0
  · simp_all
  have : ∀ P : Polynomial (PadicAlgCl p), ‖P.aeval α‖ ≤ ‖P.aeval β‖ := fun P => by
    induction IsAlgClosed.splits P using Submonoid.closure_induction with
    | one => simp
    | mul _ _ _ _ a b => simp only [map_mul, norm_mul]; gcongr
    | mem P hP =>
      obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hP <;> simp
      rw [show α + algebraMap _ C c = α + -β + (β + algebraMap _ C c) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (by simp [e, h])) le_rfl)
  obtain ⟨m, hm⟩ := s.bddBelow
  have k : ∀ x : C, x ≠ 0 → ∑ n ∈ s, algebraMap _ C (a n) * x ^ n = (∑ n ∈ s, Polynomial.monomial (n - m).toNat (a n)).aeval x * x ^ m := fun x x0 => by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn => by rw [Polynomial.aeval_monomial, mul_assoc, ← zpow_natCast, ← zpow_add₀ x0]; have := hm hn; congr 2; omega
  rw [k β b0, k α (by rwa [← norm_ne_zero_iff, e, norm_ne_zero_iff]), norm_mul, norm_mul, norm_zpow, norm_zpow, e]; gcongr; exact this _

variable (p R) in
theorem norm_p : ‖(p : R)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (PadicAlgCl p) R), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]

variable (p) in
theorem one_lt_p : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

variable (p) in
abbrev ClosedAnnulusPoints : Type := {z : PadicAlgCl p // z ≠ 0 ∧ ‖z‖ ≤ p ∧ ‖z‖⁻¹ ≤ p}
def Root.up (ζ : Root p) : ClosedAnnulusPoints p := ⟨ζ, ζ.2.isUnit.ne_zero, by simp [ζ.2.norm_eq_one, (one_lt_p p).le]⟩

theorem three_circles (α : C) {β : C} (b0 : β ≠ 0) (M) {r : ℝ} (r0 : 0 < r) : ∀ᶠ ε in 𝓝 0, ∀ (s : Finset ℤ) (a : ℤ → C),
    (∀ z : ClosedAnnulusPoints p, ‖∑ n ∈ s, a n * (α * algebraMap _ C z.1) ^ n‖ ≤ M) → (∀ ζ : Root p, ‖∑ n ∈ s, a n * (β * algebraMap _ C ζ.1) ^ n‖ ≤ ε) →
      ‖∑ n ∈ s, a n * α ^ n‖ ≤ r := by
  have p1 := one_lt_p p
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / r) p1
  filter_upwards [(Finset.Icc (-N : ℤ) N).eventually_all.2 fun n _ => ((tendsto_id (x := 𝓝 0)).mul_const ‖(α / β) ^ n‖).eventually_le_const (u := r) (by simpa)] with ε hε s a h1 h2
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0.le fun n hn => ?_
  by_cases i : n ∈ Finset.Icc (-N : ℤ) N
  · simpa only [mul_assoc, ← mul_zpow, mul_div_cancel₀ _ b0] using (norm_mul_le_of_le (cauchy h2 hn) le_rfl).trans (hε n i)
  obtain ⟨z, hz⟩ : ∃ z : ClosedAnnulusPoints p, (p : ℝ) ^ (N : ℤ) ≤ ‖z.1‖ ^ n := by
    have np : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
    have := (inv_le_one_of_one_le₀ p1.le).trans p1.le
    rw [Finset.mem_Icc] at i
    obtain h | h := le_total n 0
    · exact ⟨⟨p, by simp [np, this, NeZero.ne]⟩, by rw [np, inv_zpow']; exact zpow_le_zpow_right₀ p1.le (by omega)⟩
    · exact ⟨⟨(p : PadicAlgCl p)⁻¹, by simp [np, this, NeZero.ne]⟩, by rw [norm_inv, np, inv_inv]; exact zpow_le_zpow_right₀ p1.le (by omega)⟩
  have := cauchy (p := p) (a := a) (M := M) (β := α * algebraMap _ C z.1) (fun ζ => by
    simpa only [map_mul, mul_assoc] using h1 ⟨z * ζ, by simpa [ζ.2.norm_eq_one, ζ.2.isUnit.ne_zero] using z.2⟩) hn
  rw [mul_zpow, ← mul_assoc, norm_mul, norm_zpow, norm_algebraMap'] at this
  exact (lt_of_mul_lt_mul_right (this.trans_lt ((div_lt_iff₀' r0).1 (hN.trans_le hz))) (by positivity)).le

open LaurentPolynomial in
theorem exists_line_le {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (δ : G →ₜ* Rˣ) (v : G → ℤ) (hv : ∀ a b, v (a * b) = v a + v b)
    (v0 : ∀ᶠ a in 𝓝 1, v a = 0) (E : Subalgebra (PadicAlgCl p) R) (β γ : Rˣ) (hE : ∀ g, (δ g / β ^ v g).1 ∈ E) :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra (PadicAlgCl p) A) (_ : NormOneClass A) (_ : IsUltrametricDist A) (_ : CompleteSpace A)
      (Δ : G →ₜ* Aˣ) (π : A →ₐ[PadicAlgCl p] R) (ev : Root p → A →ₐ[PadicAlgCl p] R), (∀ a, ‖π a‖ ≤ ‖a‖) ∧
      Continuous π ∧ (∀ ζ, Continuous (ev ζ)) ∧ (∀ g, π (Δ g) = δ g) ∧
      (∀ ζ g, v g = 1 → ev ζ (Δ g) = δ g * γ * algebraMap _ R ζ.1) ∧
      ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (f : R →ₐ[PadicAlgCl p] C), (∀ x, ‖f x‖ ≤ ‖x‖) →
        ∀ a, ((∀ ζ, f (ev ζ a) = 0) → f (π a) = 0) ∧
          (E = ⊥ → (∀ c : PadicAlgCl p, ‖f β‖ ≤ ‖f β + algebraMap _ C c‖) → f (π a) = 0 → f (ev ⟨1, .one⟩ a) = 0) := by
  let o : ClosedAnnulusPoints p := Root.up ⟨1, .one⟩
  have o1 : o.1 = 1 := rfl
  have : Nonempty (ClosedAnnulusPoints p) := ⟨o⟩
  obtain ⟨u, hu, bu⟩ : ∃ u : Bool × ClosedAnnulusPoints p → Rˣ, (∀ x, (u x).1 = (cond x.1 γ 1).1 * algebraMap _ R x.2.1) ∧ ∀ n : ℤ, ∃ M, ∀ x, ‖((β * u x) ^ n).1‖ ≤ M := by
    refine ⟨fun x => cond x.1 γ 1 * .map (algebraMap _ R).toMonoidHom (.mk0 _ x.2.2.1), fun _ => rfl, fun n => ?_⟩
    obtain ⟨M, hM⟩ := Finite.exists_le fun b => ‖((β * cond b γ 1) ^ n).1‖
    refine ⟨M * p ^ n.natAbs, fun x => ?_⟩
    rw [← mul_assoc, mul_zpow, ← map_zpow]; refine norm_mul_le_of_le (hM _) ((norm_algebraMap' R _).trans_le ?_)
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    exacts [by simpa using pow_le_pow_left₀ (by simp) x.2.2.2.1 n, by simpa using pow_le_pow_left₀ (by simp) x.2.2.2.2 n]
  obtain ⟨B, _, _, φ, mon, rep⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra (PadicAlgCl p) B) (φ : Rˣ → B →ₐ[PadicAlgCl p] R),
      (∀ (e : E) (n : ℤ), ∃ b, ∀ u, φ u b = e * (u ^ n).1) ∧ ∀ b, ∃ a : ℤ →₀ E, ∀ u, φ u b = a.sum fun n e => e * (u ^ n).1 := by
    refine ⟨E[T;T⁻¹], _, inferInstance, fun u => ⟨eval₂ E.val.toRingHom u, fun a => eval₂_C _ _ (algebraMap _ E a)⟩, fun e n => ⟨_, fun u => eval₂_C_mul_T _ u e n⟩, fun b => ?_⟩
    induction b using LaurentPolynomial.induction_on' with
    | add _ _ a b => exact a.elim fun a h => b.elim fun b k => ⟨a + b, fun u => by rw [map_add, h, k, Finsupp.sum_add_index'] <;> simp [add_mul]⟩
    | C_mul_T n e => exact ⟨.single n e, by simp⟩
  obtain ⟨A, _, _, _, j, ev, dense, hj, nm⟩ := exists_banach (fun x => φ (β * u x)) fun b => by
    obtain ⟨a, ha⟩ := rep b
    choose M hM using bu
    exact ⟨∑ n ∈ a.support, ‖(a n).1‖ * M n, fun x => by rw [ha]; exact norm_sum_le_of_le _ fun n _ => norm_mul_le_of_le le_rfl (hM n x)⟩
  have le := fun x a => (nm a _).1 le_rfl x
  have cont := fun x => AddMonoidHomClass.continuous_of_bound (ev x) 1 (by simp [le])
  have ext : ∀ a b, (∀ x, ev x a = ev x b) → a = b := fun a b h => eq_of_norm_sub_le_zero ((nm _ _).2 (by simp [h]))
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : G →ₜ* Aˣ, ∀ g x, ev x (Δ g) = (δ g * u x ^ v g).1 := by
    have : ∀ g, ∃ a, ∀ x, ev x a = (δ g * u x ^ v g).1 := fun g => (mon ⟨_, hE g⟩ (v g)).elim fun b h =>
      ⟨j b, fun x => by rw [hj, h, ← Units.val_mul, mul_zpow, ← mul_assoc, div_mul_cancel]⟩
    choose d hd using this
    obtain ⟨d, rfl⟩ : ∃ d' : G →* A, ⇑d' = d := ⟨⟨⟨d, ext _ _ (by simp [hd, v0.self_of_nhds])⟩, fun a b => ext _ _ fun x => by simp [hd, hv, zpow_add]; ring⟩, rfl⟩
    have c : Continuous d := continuous_of_continuousAt_one d (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (by simp)
      (v0.mono fun g h => (nm _ _).2 (by simp [hd, h])) (tendsto_iff_norm_sub_tendsto_zero.1 ((Units.continuous_val.comp (map_continuous δ)).tendsto 1))))
    exact ⟨⟨d.toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩, hd⟩
  refine ⟨A, _, _, ⟨eq_of_forall_ge_iff fun r => by simp only [nm, map_one, norm_one, forall_const]⟩,
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => (nm _ _).2 fun x => by
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (le _ _) (le _ _)), ‹_›, Δ, ev (false, o), fun ζ => ev (true, ζ.up), le _, cont _, fun _ => cont _,
    by simp [hΔ, show u (false, o) = 1 from Units.ext (by rw [hu]; simp [o1])], fun ζ g h => by simp [hΔ, h, hu, Root.up, mul_assoc], fun C _ _ _ _ f hf a => ?_⟩
  choose co hco using rep
  have val : ∀ b i z, ∑ n ∈ (co b).support, f (co b n) * (f (β * cond i γ 1).1 * algebraMap _ C z.1) ^ n = f (ev (i, z) (j b)) := fun b i z => by
    have : ∀ (u : Rˣ) (n : ℤ), f (u ^ n).1 = f u ^ n := map_zpow (f.toMonoidHom.comp (Units.coeHom R))
    cases i <;> simp [hj, hco, Finsupp.sum, this, hu, mul_assoc]
  have near : ∀ x b, ‖f (ev x a) - f (ev x (j b))‖ ≤ ‖a - j b‖ := fun x b => by simpa using (hf _).trans (le x (a - j b))
  have key : ∀ i i', (∀ b (ζ : Root p), ‖f (ev (i, ζ.up) (j b))‖ ≤ ‖a - j b‖) → f (ev (i', o) a) = 0 := fun i i' h => by
    refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun r r0 => ?_)
    obtain ⟨b, h1, h2⟩ := dense.mem_nhds ((Continuous.tendsto' (f := fun x => ‖a - x‖) (by fun_prop) a 0 (by simp)).eventually
      ((three_circles (p := p) (f (β * cond i' γ 1).1) ((β * cond i γ 1).isUnit.map f).ne_zero (‖a‖ + r) (half_pos r0)).and (ge_mem_nhds (half_pos r0))))
    have := h1 (co b).support (f <| co b ·) (fun z => by rw [val]; exact (hf _).trans ((le _ _).trans (by linarith [norm_le_insert a (j b)])))
      fun ζ => (congrArg norm (val b i ζ.up)).trans_le (h b ζ)
    have e := val b i' o
    simp only [o1, map_one, mul_one] at e
    rw [e] at this; linarith [(norm_sub_norm_le _ _).trans (near (i', o) b)]
  refine ⟨fun h => key true _ fun b ζ => by simpa [h ζ] using near (true, ζ.up) b, fun bot g h => key false _ fun b ζ => le_trans ?_ (near (false, o) b)⟩
  choose c hc using fun n => Algebra.mem_bot.1 (bot.le (co b n).2)
  simp only [h, zero_sub, norm_neg, ← val, ← hc, f.commutes, o1, map_one, cond_false, mul_one]
  exact gauss_le g (by simp [Root.up, ζ.2.norm_eq_one]) _ _

theorem exists_line {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (δ : G →ₜ* Rˣ) (v : G → ℤ) (hv : ∀ a b, v (a * b) = v a + v b)
    (v0 : ∀ᶠ a in 𝓝 1, v a = 0) (E : Subalgebra (PadicAlgCl p) R) (β γ : Rˣ) (hE : ∀ g, (δ g / β ^ v g).1 ∈ E) :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra (PadicAlgCl p) A) (_ : NormOneClass A) (_ : IsUltrametricDist A) (_ : CompleteSpace A)
      (Δ : G →ₜ* Aˣ) (π : A →ₐ[PadicAlgCl p] R) (ev : Root p → A →ₐ[PadicAlgCl p] R), Continuous π ∧ (∀ ζ, Continuous (ev ζ)) ∧ (∀ g, π (Δ g) = δ g) ∧
      (∀ ζ g, v g = 1 → ev ζ (Δ g) = δ g * γ * algebraMap _ R ζ.1) ∧
      ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (f : R →ₐ[PadicAlgCl p] C), (∀ x, ‖f x‖ ≤ ‖x‖) →
        ∀ a, ((∀ ζ, f (ev ζ a) = 0) → f (π a) = 0) ∧
          (E = ⊥ → (∀ c : PadicAlgCl p, ‖f β‖ ≤ ‖f β + algebraMap _ C c‖) → f (π a) = 0 → f (ev ⟨1, .one⟩ a) = 0) := by
  obtain ⟨A, a, b, c, d, e, Δ, π, ev, -, h⟩ := exists_line_le (p := p) δ v hv v0 E β γ hE
  exact ⟨A, a, b, c, d, e, Δ, π, ev, h⟩

end ArtinSoluble.L.Blk.BlockBundleRank
